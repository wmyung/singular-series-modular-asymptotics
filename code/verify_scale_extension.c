#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <sys/stat.h>

/*
 * Large-Scale Out-of-Sample Verification for Track A (Candidates A-1 & A-2)
 * Strictly disjoint intervals spanning 10^8 .. 10^12 using a multithreaded
 * odd-only segmented bit-sieve with exact per-block disjoint partitioning.
 *
 * Compile check:
 *   cc -O3 -Wall -Wextra -Wconversion -pthread verify_scale_extension.c -lm -o verify_scale_extension
 */

#define NBLK        180
#define MAXK        60
#define MAXH        8192
#define NHBIN       (MAXH / 2)   /* stores even h = 2*idx for idx in [0, NHBIN-1] */
#define NQ_A1       10
#define NA2K        3
#define PAIR_MAXH   1050
#define PAIR_BINS   (PAIR_MAXH / 2 + 1)
#define RING_SZ     512
#define RING_MASK   (RING_SZ - 1U)
#define LOOKAHEAD   200U
#define SEG_BYTES   (1U << 18)   /* 256 KB bit-sieve segment = 2^21 odd integers */
#define SEG_ODDS    ((uint64_t)SEG_BYTES * 8ULL)
#define NTHREADS    16

static const int A1_QS[NQ_A1] = {11, 13, 17, 19, 23, 29, 35, 55, 65, 77};
static const int A2_KS[NA2K]  = {12, 20, 30};

typedef struct {
    const char *name;
    uint64_t lo;
    uint64_t hi;
    int do_a2;
    int do_pairs;
} WindowSpec;

static const WindowSpec WINDOWS[5] = {
    {"W0_1e8",  100002000ULL,        1000000000ULL,        0, 0},
    {"W1_1e9",  1000100000ULL,       3000000000ULL,        0, 0},
    {"W2_1e10", 10000100000ULL,      15000000000ULL,       1, 1},
    {"W3_1e11", 100000100000ULL,     105000000000ULL,      1, 1},
    {"W4_1e12", 1000000100000ULL,    1003000000000ULL,     0, 0}
};

static double singular_series(int h) {
    if (h <= 0 || (h & 1)) return 0.0;
    double s = 1.0;
    int m = h;
    while ((m & 1) == 0) m >>= 1;
    for (int d = 3; d * d <= m; d += 2) {
        if (m % d == 0) {
            s *= (double)(d - 1) / (double)(d - 2);
            while (m % d == 0) m /= d;
        }
    }
    if (m > 1) s *= (double)(m - 1) / (double)(m - 2);
    return s;
}

static int euler_phi(int q) {
    int res = q, m = q;
    for (int d = 2; d * d <= m; d++) {
        if (m % d == 0) {
            while (m % d == 0) m /= d;
            res -= res / d;
        }
    }
    if (m > 1) res -= res / m;
    return res;
}

static int gcd_int(int a, int b) {
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}

static int lcm_int(int a, int b) {
    return (a / gcd_int(a, b)) * b;
}

/* Solve nxn linear system via Gaussian elimination with partial pivoting (n <= 10) */
static void solve_linear(int n, const double A_in[10][10], const double b_in[10], double x[10]) {
    double M[10][11];
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) M[i][j] = A_in[i][j];
        M[i][n] = b_in[i];
    }
    for (int i = 0; i < n; i++) {
        int piv = i;
        for (int r = i + 1; r < n; r++) {
            if (fabs(M[r][i]) > fabs(M[piv][i])) piv = r;
        }
        if (piv != i) {
            for (int c = i; c <= n; c++) {
                double tmp = M[i][c]; M[i][c] = M[piv][c]; M[piv][c] = tmp;
            }
        }
        for (int r = i + 1; r < n; r++) {
            double f = M[r][i] / M[i][i];
            for (int c = i; c <= n; c++) M[r][c] -= f * M[i][c];
        }
    }
    for (int i = n - 1; i >= 0; i--) {
        double s = M[i][n];
        for (int c = i + 1; c < n; c++) s -= M[i][c] * x[c];
        x[i] = s / M[i][i];
    }
}

/* Evaluate orthogonal Legendre polynomials P_0(t) .. P_deg(t) for t in [-1, 1] */
static void legendre_eval(int deg, double t, double P[10]) {
    P[0] = 1.0;
    if (deg >= 1) P[1] = t;
    for (int n = 1; n < deg; n++) {
        P[n + 1] = ((double)(2 * n + 1) * t * P[n] - (double)n * P[n - 1]) / (double)(n + 1);
    }
}

/* Evaluate first derivative dP_n(t)/dt for Legendre polynomials P_0 .. P_deg */
static void legendre_deriv(int deg, double t, const double P[10], double dP[10]) {
    dP[0] = 0.0;
    if (deg >= 1) dP[1] = 1.0;
    for (int n = 1; n < deg; n++) {
        /* Standard identity: P'_{n+1}(t) = (n+1) P_n(t) + t P'_n(t) */
        dP[n + 1] = (double)(n + 1) * P[n] + t * dP[n];
    }
}

/* Compute numerical 3-point conditional singular series Sigma_3(h) and smooth-detrended Delta_Sigma_3(h)
   for even h <= hmax (primes up to 200000 + asymptotic tail for K5). */
static void compute_delta_sigma3_c(int hmax, double *ds3_out) {
    const int PLIM = 200000;
    uint8_t *isp = malloc((size_t)(PLIM + 1));
    if (!isp) { fprintf(stderr, "OOM isp\n"); exit(1); }
    memset(isp, 1, (size_t)(PLIM + 1));
    isp[0] = 0; isp[1] = 0;
    for (int p = 2; p * p <= PLIM; p++) {
        if (isp[p]) {
            for (int m = p * p; m <= PLIM; m += p) isp[m] = 0;
        }
    }
    double K5 = 1.0;
    for (int p = 5; p <= PLIM; p++) {
        if (isp[p]) {
            K5 *= ((double)p * (double)(p - 3)) / ((double)(p - 1) * (double)(p - 2));
        }
    }
    K5 *= exp(-2.0 / ((double)PLIM * log((double)PLIM)));

    /* Smallest prime factor >= 5 table for integers <= hmax */
    int (*pf5)[8] = calloc((size_t)(hmax + 1), sizeof(*pf5));
    int *npf5 = calloc((size_t)(hmax + 1), sizeof(int));
    if (!pf5 || !npf5) { fprintf(stderr, "OOM pf5\n"); exit(1); }
    for (int p = 5; p <= hmax; p++) {
        if (isp[p]) {
            for (int m = p; m <= hmax; m += p) {
                pf5[m][npf5[m]++] = p;
            }
        }
    }
    free(isp);

    double *sig3 = calloc((size_t)(hmax + 1), sizeof(double));
    uint8_t *in_h = calloc((size_t)(hmax + 1), 1);
    if (!sig3 || !in_h) { fprintf(stderr, "OOM sig3\n"); exit(1); }

    for (int h = 2; h <= hmax; h += 2) {
        double base_h = 2.0 * K5;
        for (int i = 0; i < npf5[h]; i++) {
            int p = pf5[h][i];
            in_h[p] = 1;
            double pm2 = (double)(p - 2);
            base_h *= (pm2 * pm2) / ((double)(p - 1) * (double)(p - 3));
        }
        int div3 = (h % 3 == 0);
        double tot = 0.0;
        for (int j = 2; j < h; j += 2) {
            double f3;
            if (div3) {
                f3 = (j % 3 == 0) ? 1.5 : 0.75;
            } else {
                if ((j % 3 == 0) || ((h - j) % 3 == 0)) f3 = 1.5;
                else continue;
            }
            double prod = f3;
            for (int i = 0; i < npf5[j]; i++) {
                int p = pf5[j][i];
                if (in_h[p]) prod *= (double)(p - 1) / (double)(p - 2);
                else         prod *= (double)(p - 2) / (double)(p - 3);
            }
            int r = h - j;
            for (int i = 0; i < npf5[r]; i++) {
                int p = pf5[r][i];
                if (!in_h[p]) prod *= (double)(p - 2) / (double)(p - 3);
            }
            tot += prod;
        }
        sig3[h] = base_h * tot;
        for (int i = 0; i < npf5[h]; i++) in_h[pf5[h][i]] = 0;
    }

    /* Fit smooth trend Sigma_3(h) - h ~ b0 + b1*log(h) + b2/h on even h in [120..hmax] */
    double A[10][10], bvec[10], beta[10];
    memset(A, 0, sizeof(A));
    memset(bvec, 0, sizeof(bvec));
    for (int h = 120; h <= hmax; h += 2) {
        double x[3] = {1.0, log((double)h), 1.0 / (double)h};
        double y = sig3[h] - (double)h;
        for (int i = 0; i < 3; i++) {
            bvec[i] += x[i] * y;
            for (int j = 0; j < 3; j++) A[i][j] += x[i] * x[j];
        }
    }
    solve_linear(3, A, bvec, beta);
    ds3_out[0] = 0.0;
    for (int h = 2; h <= hmax; h += 2) {
        double smooth = (double)h + beta[0] + beta[1] * log((double)h) + beta[2] / (double)h;
        ds3_out[h] = sig3[h] - smooth;
    }
    free(in_h); free(sig3); free(npf5); free(pf5);
}

/* Joint primorial interior-slot deviation averaged over even h mod M (M | P) */
static void compute_joint_primorial_modM(int P, int M, double *out) {
    int ncls = M / 2;
    uint8_t *cop = calloc((size_t)(2 * P), 1);
    int *pref = calloc((size_t)(2 * P + 1), sizeof(int));
    if (!cop || !pref) { fprintf(stderr, "OOM in primorial\n"); exit(1); }
    int phiP = 0;
    for (int a = 0; a < 2 * P; a++) {
        cop[a] = (gcd_int(a, P) == 1) ? 1U : 0U;
        if (a < P) phiP += (int)cop[a];
        pref[a + 1] = pref[a] + (int)cop[a];
    }
    double *sum = calloc((size_t)ncls, sizeof(double));
    int *cnt = calloc((size_t)ncls, sizeof(int));
    if (!sum || !cnt) { fprintf(stderr, "OOM in primorial sum\n"); exit(1); }
    double scale = (double)P / (double)phiP;
    for (int h = 2; h <= P; h += 2) {
        double tot = 0.0;
        int n_adm = 0;
        for (int a = 1; a < P; a += 2) {
            if (cop[a] && cop[a + h]) {
                tot += (double)(pref[a + h] - pref[a + 1]);
                n_adm++;
            }
        }
        double mean = tot / (double)n_adm;
        double base = (double)h * ((double)phiP / (double)P) - 1.0;
        int c = (h % M) / 2;
        sum[c] += (mean - base) * scale;
        cnt[c]++;
    }
    for (int c = 0; c < ncls; c++) out[c] = sum[c] / (double)cnt[c];
    free(cnt); free(sum); free(pref); free(cop);
}

static double pearson_n(int n, const double *a, const double *b) {
    double ma = 0.0, mb = 0.0;
    for (int i = 0; i < n; i++) { ma += a[i]; mb += b[i]; }
    ma /= (double)n; mb /= (double)n;
    double num = 0.0, da = 0.0, db = 0.0;
    for (int i = 0; i < n; i++) {
        double xa = a[i] - ma, xb = b[i] - mb;
        num += xa * xb; da += xa * xa; db += xb * xb;
    }
    if (da <= 0.0 || db <= 0.0) return 0.0;
    return num / sqrt(da * db);
}

/* Shared window context for multithreaded block sieving */
typedef struct {
    const WindowSpec *spec;
    const uint32_t *base_p;
    int n_bp;
    /* Per-block A-1 & global stats (indexed by block b in [0, NBLK-1]) */
    uint64_t blk_n[NBLK];
    uint64_t blk_same[NBLK][NQ_A1][MAXK + 1];
    double   blk_sum_h[NBLK][MAXK + 1];
    double   blk_sum_h2[NBLK][MAXK + 1];
    uint64_t (*blk_hist_allk)[MAXK + 1][NHBIN]; /* [NTHREADS][MAXK+1][NHBIN] */
    uint64_t blk_drop_allk[NBLK][MAXK + 1];
    /* Per-block A-2 histograms (only allocated if do_a2) */
    uint64_t (*a2_blk)[NBLK][NHBIN]; /* [NA2K][NBLK][NHBIN] */
    uint64_t a2_drop[NA2K][NBLK];
    /* Per-thread conditional interior-prime stats (only allocated if do_pairs) */
    uint64_t (*pair_cnt)[PAIR_BINS];
    uint64_t (*pair_nin)[PAIR_BINS];
    uint64_t (*pair_nin2)[PAIR_BINS];
    uint64_t pair_lookahead_fail[NTHREADS];
    int pad_error[NTHREADS];
} WindowCtx;

typedef struct {
    WindowCtx *ctx;
    int tid;
} ThreadArg;

static void *sieve_worker(void *arg) {
    ThreadArg *ta = (ThreadArg *)arg;
    WindowCtx *ctx = ta->ctx;
    int tid = ta->tid;
    const WindowSpec *ws = ctx->spec;
    const uint64_t LO = ws->lo;
    const uint64_t HI = ws->hi;
    const uint64_t span = HI - LO + 1ULL;
    const uint64_t PAD = 60000ULL;

    uint8_t *seg = malloc(SEG_BYTES);
    if (!seg) { fprintf(stderr, "OOM seg\n"); exit(1); }

    uint64_t ring[RING_SZ];

    for (int b = tid; b < NBLK; b += NTHREADS) {
        uint64_t blo = LO + (uint64_t)(((__uint128_t)(uint64_t)b * span) / (uint64_t)NBLK);
        uint64_t bhi = (b == NBLK - 1)
                       ? HI
                       : (LO + (uint64_t)(((__uint128_t)(uint64_t)(b + 1) * span) / (uint64_t)NBLK) - 1ULL);
        uint64_t lim = bhi + PAD;

        /* Start odd sieve at smallest odd >= blo (blo >= 10^8 > 2) */
        uint64_t start_odd = (blo & 1ULL) ? blo : (blo + 1ULL);
        uint64_t rp = 0;
        uint64_t n_in_blk = 0;
        uint64_t primes_after_bhi = 0;

        for (uint64_t s_lo = start_odd; s_lo <= lim; s_lo += 2ULL * SEG_ODDS) {
            uint64_t s_hi = s_lo + 2ULL * (SEG_ODDS - 1ULL);
            if (s_hi > lim) s_hi = (lim & 1ULL) ? lim : (lim - 1ULL);
            if (s_hi < s_lo) break;
            uint64_t n_odds = ((s_hi - s_lo) >> 1) + 1ULL;
            size_t n_bytes = (size_t)((n_odds + 7ULL) >> 3);
            memset(seg, 0, n_bytes);

            for (int bi = 0; bi < ctx->n_bp; bi++) {
                uint64_t p = ctx->base_p[bi];
                uint64_t pp = p * p;
                if (pp > s_hi) break;
                uint64_t st;
                if (pp >= s_lo) {
                    st = pp;
                } else {
                    st = ((s_lo + p - 1ULL) / p) * p;
                    if ((st & 1ULL) == 0ULL) st += p;
                }
                uint64_t idx = (st - s_lo) >> 1;
                for (; idx < n_odds; idx += p) {
                    seg[idx >> 3] |= (uint8_t)(1U << (idx & 7U));
                }
            }

            /* Mask out trailing bits beyond n_odds in last byte */
            if (n_odds & 7ULL) {
                uint8_t mask = (uint8_t)(~((1U << (n_odds & 7ULL)) - 1U));
                seg[n_bytes - 1] |= mask;
            }

            /* Extract primes using 64-bit word scan */
            size_t n_words = n_bytes / 8;
            const uint64_t *words = (const uint64_t *)seg;
            for (size_t wi = 0; wi < n_words; wi++) {
                uint64_t inv = ~words[wi];
                while (inv) {
                    unsigned bit = (unsigned)__builtin_ctzll(inv);
                    uint64_t oidx = (uint64_t)wi * 64ULL + (uint64_t)bit;
                    uint64_t pval = s_lo + (oidx << 1);
                    inv &= (inv - 1ULL);

                    if (pval > bhi) primes_after_bhi++;
                    ring[rp & RING_MASK] = pval;
                    rp++;

                    if (rp > (uint64_t)LOOKAHEAD) {
                        uint64_t base_idx = rp - 1ULL - (uint64_t)LOOKAHEAD;
                        uint64_t p0 = ring[base_idx & RING_MASK];
                        if (p0 >= blo && p0 <= bhi) {
                            n_in_blk++;
                            for (int k = 1; k <= MAXK; k++) {
                                uint64_t h = ring[(base_idx + (uint64_t)k) & RING_MASK] - p0;
                                ctx->blk_sum_h[b][k] += (double)h;
                                ctx->blk_sum_h2[b][k] += (double)h * (double)h;
                                if (h < (uint64_t)MAXH) {
                                    ctx->blk_hist_allk[tid][k][h >> 1]++;
                                } else {
                                    ctx->blk_drop_allk[b][k]++;
                                }
                                for (int qi = 0; qi < NQ_A1; qi++) {
                                    if (h % (uint64_t)A1_QS[qi] == 0ULL) {
                                        ctx->blk_same[b][qi][k]++;
                                    }
                                }
                            }
                            if (ws->do_a2) {
                                for (int ki = 0; ki < NA2K; ki++) {
                                    uint64_t h = ring[(base_idx + (uint64_t)A2_KS[ki]) & RING_MASK] - p0;
                                    if (h < (uint64_t)MAXH) {
                                        ctx->a2_blk[ki][b][h >> 1]++;
                                    } else {
                                        ctx->a2_drop[ki][b]++;
                                    }
                                }
                            }
                            if (ws->do_pairs) {
                                uint64_t hmax_la = ring[(base_idx + (uint64_t)LOOKAHEAD) & RING_MASK] - p0;
                                if (hmax_la <= (uint64_t)PAIR_MAXH) {
                                    ctx->pair_lookahead_fail[tid]++;
                                }
                                for (uint64_t j = 1ULL; j <= (uint64_t)LOOKAHEAD; j++) {
                                    uint64_t h = ring[(base_idx + j) & RING_MASK] - p0;
                                    if (h > (uint64_t)PAIR_MAXH) break;
                                    uint64_t bin = h >> 1;
                                    uint64_t nin = j - 1ULL;
                                    ctx->pair_cnt[tid][bin]++;
                                    ctx->pair_nin[tid][bin] += nin;
                                    ctx->pair_nin2[tid][bin] += nin * nin;
                                }
                            }
                        }
                    }
                }
            }
            /* Handle remaining bytes beyond n_words*8 */
            for (size_t bi2 = n_words * 8; bi2 < n_bytes; bi2++) {
                uint8_t inv = (uint8_t)(~seg[bi2]);
                while (inv) {
                    unsigned bit = (unsigned)__builtin_ctz((unsigned)inv);
                    uint64_t oidx = (uint64_t)bi2 * 8ULL + (uint64_t)bit;
                    inv &= (uint8_t)(inv - 1U);
                    if (oidx >= n_odds) break;
                    uint64_t pval = s_lo + (oidx << 1);

                    if (pval > bhi) primes_after_bhi++;
                    ring[rp & RING_MASK] = pval;
                    rp++;

                    if (rp > (uint64_t)LOOKAHEAD) {
                        uint64_t base_idx = rp - 1ULL - (uint64_t)LOOKAHEAD;
                        uint64_t p0 = ring[base_idx & RING_MASK];
                        if (p0 >= blo && p0 <= bhi) {
                            n_in_blk++;
                            for (int k = 1; k <= MAXK; k++) {
                                uint64_t h = ring[(base_idx + (uint64_t)k) & RING_MASK] - p0;
                                ctx->blk_sum_h[b][k] += (double)h;
                                ctx->blk_sum_h2[b][k] += (double)h * (double)h;
                                if (h < (uint64_t)MAXH) {
                                    ctx->blk_hist_allk[tid][k][h >> 1]++;
                                } else {
                                    ctx->blk_drop_allk[b][k]++;
                                }
                                for (int qi = 0; qi < NQ_A1; qi++) {
                                    if (h % (uint64_t)A1_QS[qi] == 0ULL) {
                                        ctx->blk_same[b][qi][k]++;
                                    }
                                }
                            }
                            if (ws->do_a2) {
                                for (int ki = 0; ki < NA2K; ki++) {
                                    uint64_t h = ring[(base_idx + (uint64_t)A2_KS[ki]) & RING_MASK] - p0;
                                    if (h < (uint64_t)MAXH) {
                                        ctx->a2_blk[ki][b][h >> 1]++;
                                    } else {
                                        ctx->a2_drop[ki][b]++;
                                    }
                                }
                            }
                            if (ws->do_pairs) {
                                uint64_t hmax_la = ring[(base_idx + (uint64_t)LOOKAHEAD) & RING_MASK] - p0;
                                if (hmax_la <= (uint64_t)PAIR_MAXH) {
                                    ctx->pair_lookahead_fail[tid]++;
                                }
                                for (uint64_t j = 1ULL; j <= (uint64_t)LOOKAHEAD; j++) {
                                    uint64_t h = ring[(base_idx + j) & RING_MASK] - p0;
                                    if (h > (uint64_t)PAIR_MAXH) break;
                                    uint64_t bin = h >> 1;
                                    uint64_t nin = j - 1ULL;
                                    ctx->pair_cnt[tid][bin]++;
                                    ctx->pair_nin[tid][bin] += nin;
                                    ctx->pair_nin2[tid][bin] += nin * nin;
                                }
                            }
                        }
                    }
                }
            }
        }

        if (primes_after_bhi < (uint64_t)LOOKAHEAD) {
            ctx->pad_error[tid] = 1;
        }
        ctx->blk_n[b] = n_in_blk;
    }

    free(seg);
    return NULL;
}

/* Global Legendre polynomial fit to log(H[h]/S[h]) on even h in [hmin, hmax] */
static void fit_poly_logHS(const uint64_t *H, const double *S,
                           int hmin, int hmax, int deg, double coef[10]) {
    double A[10][10];
    double bvec[10];
    memset(A, 0, sizeof(A));
    memset(bvec, 0, sizeof(bvec));
    double P[10];
    for (int h = hmin; h <= hmax; h += 2) {
        uint64_t cnt = H[h >> 1];
        if (cnt < 50ULL) continue;
        double y = log((double)cnt / S[h >> 1]);
        double t = 2.0 * (double)(h - hmin) / (double)(hmax - hmin) - 1.0;
        legendre_eval(deg, t, P);
        for (int i = 0; i <= deg; i++) {
            bvec[i] += P[i] * y;
            for (int j = 0; j <= deg; j++) A[i][j] += P[i] * P[j];
        }
    }
    solve_linear(deg + 1, A, bvec, coef);
}

static double eval_poly_legendre(int deg, const double coef[10], int h, int hmin, int hmax) {
    double t = 2.0 * (double)(h - hmin) / (double)(hmax - hmin) - 1.0;
    double P[10];
    legendre_eval(deg, t, P);
    double v = 0.0;
    for (int d = 0; d <= deg; d++) v += coef[d] * P[d];
    return v;
}

static double eval_poly_legendre_deriv(int deg, const double coef[10], int h, int hmin, int hmax) {
    double t = 2.0 * (double)(h - hmin) / (double)(hmax - hmin) - 1.0;
    double dt_dh = 2.0 / (double)(hmax - hmin);
    double P[10], dP[10];
    legendre_eval(deg, t, P);
    legendre_deriv(deg, t, P, dP);
    double dv = 0.0;
    for (int d = 0; d <= deg; d++) dv += coef[d] * dP[d];
    return dv * dt_dh;
}

/* Multi-block jackknife SE for a 1D array of 180 leave-one-block-out?
   Here we compute exact leave-one-group-out jackknife for B in {30, 90, 180} on A-1 counts */
static void a1_jackknife(uint64_t tot_s, uint64_t tot_n,
                         const uint64_t blk_s[NBLK], const uint64_t blk_n[NBLK],
                         double base, double se_out[3]) {
    const int b_sizes[3] = {30, 90, 180};
    for (int bi = 0; bi < 3; bi++) {
        int B = b_sizes[bi];
        int grp = NBLK / B;
        double theta[NBLK];
        double mean_t = 0.0;
        for (int g = 0; g < B; g++) {
            uint64_t gs = 0, gn = 0;
            for (int u = 0; u < grp; u++) {
                gs += blk_s[g * grp + u];
                gn += blk_n[g * grp + u];
            }
            theta[g] = (double)(tot_s - gs) / (double)(tot_n - gn) - base;
            mean_t += theta[g];
        }
        mean_t /= (double)B;
        double var_jk = 0.0;
        for (int g = 0; g < B; g++) {
            double d = theta[g] - mean_t;
            var_jk += d * d;
        }
        var_jk *= (double)(B - 1) / (double)B;
        se_out[bi] = sqrt(var_jk);
    }
}

/* Compute jackknife SE from array of B leave-one-out estimates */
static double jk_se_from_vals(int B, const double *vals) {
    double m = 0.0, v = 0.0;
    for (int g = 0; g < B; g++) m += vals[g];
    m /= (double)B;
    for (int g = 0; g < B; g++) {
        double d = vals[g] - m;
        v += d * d;
    }
    return sqrt(v * (double)(B - 1) / (double)B);
}

static void run_a2_analysis(const WindowSpec *ws,
                            uint64_t (*a2_blk)[NBLK][NHBIN],
                            const uint64_t a2_drop[NA2K][NBLK],
                            const double *S,
                            const double *ds3,
                            int ds3_hmax,
                            const double th_naive30[15],
                            const double th_p30[15],
                            const double th_p210_30[15],
                            const double th_p2310_30[15],
                            const double th_naive210[105],
                            const double th_p210[105],
                            const double th_p2310[105],
                            const double th_single14[7],
                            const double th_p210_14[7],
                            const double th_p2310_14[7],
                            const char *outdir) {
    printf("\n================================================================================\n");
    printf("A-2 DEEP ANALYSIS ON %s [%llu, %llu]\n",
           ws->name, (unsigned long long)ws->lo, (unsigned long long)ws->hi);
    printf("================================================================================\n");

    const int degs[3] = {4, 6, 8};
    const int bsizes[3] = {30, 90, 180};

    for (int ki = 0; ki < NA2K; ki++) {
        int k = A2_KS[ki];
        uint64_t H_tot[NHBIN];
        memset(H_tot, 0, sizeof(H_tot));
        uint64_t tot_drop = 0, tot_n = 0;
        double sum_h = 0.0, sum_h2 = 0.0;
        for (int b = 0; b < NBLK; b++) {
            tot_drop += a2_drop[ki][b];
            for (int i = 1; i < NHBIN; i++) {
                uint64_t c = a2_blk[ki][b][i];
                H_tot[i] += c;
                tot_n += c;
                double h = (double)(2 * i);
                sum_h += (double)c * h;
                sum_h2 += (double)c * h * h;
            }
        }
        double mu = sum_h / (double)tot_n;
        double sd = sqrt(sum_h2 / (double)tot_n - mu * mu);

        /* Save full histogram for Python theory modeling */
        char hpath[512];
        snprintf(hpath, sizeof(hpath), "%s/%s_hist_k%d.csv", outdir, ws->name, k);
        FILE *fh = fopen(hpath, "w");
        if (fh) {
            fprintf(fh, "h,count,S_h\n");
            for (int i = 1; i < NHBIN; i++) {
                if (H_tot[i] > 0ULL) {
                    fprintf(fh, "%d,%llu,%.10f\n", 2 * i, (unsigned long long)H_tot[i], S[i]);
                }
            }
            fclose(fh);
        }

        /* Choose clean fit range (counts >= 200) and balanced tail windows */
        int fit_lo = 0, fit_hi = 0;
        for (int i = 1; i < NHBIN; i++) {
            if (H_tot[i] >= 200ULL) {
                if (fit_lo == 0) fit_lo = 2 * i;
                fit_hi = 2 * i;
            }
        }
        /* Round fit bounds to even */
        printf("\n--- %s | k = %d (N=%llu, dropped=%llu, mu=%.2f, sd=%.2f, fit=[%d..%d]) ---\n",
               ws->name, k, (unsigned long long)tot_n, (unsigned long long)tot_drop,
               mu, sd, fit_lo, fit_hi);

        /* Pre-specified balanced tail windows (multiple of 30 for mod30; multiple of 210 for k=20,30 mod210) */
        int rlo30[3], rhi30[3];
        if (k == 12) {
            /* mu ~ 279 (1e10) / 304 (1e11), sd ~ 67..73 */
            int mid = ((int)(mu / 30.0)) * 30;
            rlo30[0] = mid - 150; rhi30[0] = mid - 62;  /* width 90 (3*30) */
            rlo30[1] = mid - 30;  rhi30[1] = mid + 28;  /* width 60 (2*30) */
            rlo30[2] = mid + 90;  rhi30[2] = mid + 268; /* width 180 (6*30) */
        } else if (k == 20) {
            /* mu ~ 465 (1e10) / 507 (1e11), sd ~ 85..93 -> width 210 tails! */
            int mid = ((int)(mu / 30.0)) * 30;
            rlo30[0] = mid - 240; rhi30[0] = mid - 32;  /* width 210 (1*210) */
            rlo30[1] = mid - 30;  rhi30[1] = mid + 58;  /* width 90 */
            rlo30[2] = mid + 120; rhi30[2] = mid + 328; /* width 210 (1*210) */
        } else {
            /* k == 30: mu ~ 698 (1e10) / 760 (1e11), sd ~ 105..115 -> width 210 tails! */
            int mid = ((int)(mu / 30.0)) * 30;
            rlo30[0] = mid - 270; rhi30[0] = mid - 62;  /* width 210 */
            rlo30[1] = mid - 30;  rhi30[1] = mid + 58;  /* width 90 */
            rlo30[2] = mid + 150; rhi30[2] = mid + 358; /* width 210 */
        }
        const char *rnames[3] = {"LEFT ", "CENT ", "RIGHT"};

        /* 1. Degree sensitivity (deg = 4, 6, 8) + Multi-block jackknife (B = 30, 90, 180) on mod 30 / mod 10 / mod 6 */
        for (int reg = 0; reg < 3; reg++) {
            int rl = rlo30[reg], rh = rhi30[reg];
            if (rl < fit_lo || rh > fit_hi || rl < 2 || rh >= MAXH) {
                fprintf(stderr, "ERROR: region [%d..%d] outside fit [%d..%d]\n", rl, rh, fit_lo, fit_hi);
                exit(1);
            }
            printf("\n  [%s h in [%d..%d], width=%d]\n", rnames[reg], rl, rh, rh - rl + 2);

            for (int di = 0; di < 3; di++) {
                int deg = degs[di];
                double coef[10];
                fit_poly_logHS(H_tot, S, fit_lo, fit_hi, deg, coef);

                double sum30[15] = {0};
                int cnt30[15] = {0};
                for (int h = rl; h <= rh; h += 2) {
                    double y = log(((double)H_tot[h >> 1] + 0.5) / S[h >> 1]);
                    double yhat = eval_poly_legendre(deg, coef, h, fit_lo, fit_hi);
                    int c30 = (h % 30) / 2;
                    sum30[c30] += (y - yhat);
                    cnt30[c30]++;
                }
                double m30[15], m30_mean = 0.0;
                for (int c = 0; c < 15; c++) { m30[c] = sum30[c] / (double)cnt30[c]; m30_mean += m30[c]; }
                m30_mean /= 15.0;
                for (int c = 0; c < 15; c++) m30[c] -= m30_mean;

                double m10[5] = {0}, m6[3] = {0};
                for (int c = 0; c < 15; c++) {
                    m10[((2 * c) % 10) / 2] += m30[c] / 3.0;
                    m6[((2 * c) % 6) / 2]   += m30[c] / 5.0;
                }

                /* Multi-block jackknife (B = 30, 90, 180) */
                double se10[3][5], se6[3][3], se_adj[3][4], se_dr30[3];
                const int ord10[5] = {1, 3, 0, 2, 4}; /* 2, 6, 0, 4, 8 */
                double sgn_reg = (reg == 0) ? 1.0 : -1.0;
                double dr30_full = sgn_reg * (pearson_n(15, m30, th_p2310_30) - pearson_n(15, m30, th_naive30));
                for (int bi = 0; bi < 3; bi++) {
                    int B = bsizes[bi];
                    int grp = NBLK / B;
                    double jk10[5][NBLK], jk6[3][NBLK], jk_adj[4][NBLK], jk_dr30[NBLK];
                    for (int g = 0; g < B; g++) {
                        uint64_t H_loo[NHBIN];
                        for (int i = fit_lo >> 1; i <= (fit_hi >> 1); i++) {
                            uint64_t drop_g = 0;
                            for (int u = 0; u < grp; u++) drop_g += a2_blk[ki][g * grp + u][i];
                            H_loo[i] = H_tot[i] - drop_g;
                        }
                        double c_loo[10];
                        fit_poly_logHS(H_loo, S, fit_lo, fit_hi, deg, c_loo);
                        double s30[15] = {0};
                        int n30[15] = {0};
                        for (int h = rl; h <= rh; h += 2) {
                            double y = log(((double)H_loo[h >> 1] + 0.5) / S[h >> 1]);
                            double yhat = eval_poly_legendre(deg, c_loo, h, fit_lo, fit_hi);
                            int c30 = (h % 30) / 2;
                            s30[c30] += (y - yhat);
                            n30[c30]++;
                        }
                        double v30[15], vm = 0.0;
                        for (int c = 0; c < 15; c++) { v30[c] = s30[c] / (double)n30[c]; vm += v30[c]; }
                        vm /= 15.0;
                        for (int c = 0; c < 15; c++) v30[c] -= vm;
                        double v10[5] = {0}, v6[3] = {0};
                        for (int c = 0; c < 15; c++) {
                            v10[((2 * c) % 10) / 2] += v30[c] / 3.0;
                            v6[((2 * c) % 6) / 2]   += v30[c] / 5.0;
                        }
                        for (int c = 0; c < 5; c++) jk10[c][g] = v10[c];
                        for (int c = 0; c < 3; c++) jk6[c][g] = v6[c];
                        for (int a = 0; a < 4; a++) {
                            jk_adj[a][g] = v10[ord10[a]] - v10[ord10[a + 1]];
                        }
                        jk_dr30[g] = sgn_reg * (pearson_n(15, v30, th_p2310_30) - pearson_n(15, v30, th_naive30));
                    }
                    for (int c = 0; c < 5; c++) se10[bi][c] = jk_se_from_vals(B, jk10[c]);
                    for (int c = 0; c < 3; c++) se6[bi][c]  = jk_se_from_vals(B, jk6[c]);
                    for (int a = 0; a < 4; a++) se_adj[bi][a] = jk_se_from_vals(B, jk_adj[a]);
                    se_dr30[bi] = jk_se_from_vals(B, jk_dr30);
                }

                const int lbl10[5] = {2, 6, 0, 4, 8};
                printf("    deg=%d m10(2,6,0,4,8): ", deg);
                for (int j = 0; j < 5; j++) {
                    int c = ord10[j];
                    printf("%d:%+.4f(z90=%+5.1f) ", lbl10[j], m10[c], m10[c] / se10[1][c]);
                }
                printf("| r30: naive=%+.4f P30=%+.4f P210=%+.4f P2310=%+.4f",
                       pearson_n(15, m30, th_naive30),
                       pearson_n(15, m30, th_p30),
                       pearson_n(15, m30, th_p210_30),
                       pearson_n(15, m30, th_p2310_30));
                if (reg != 1) {
                    printf(" | dr30(P2310-naive)=%+.4f(z:%+.1f/%+.1f/%+.1f)",
                           dr30_full, dr30_full / se_dr30[0], dr30_full / se_dr30[1], dr30_full / se_dr30[2]);
                }
                printf("\n");

                if (deg == 6) {
                    printf("    deg=6 m10 JK z [B=30/90/180]:");
                    for (int j = 0; j < 5; j++) {
                        int c = ord10[j];
                        printf(" %d:(%+.1f/%+.1f/%+.1f)",
                               lbl10[j], m10[c] / se10[0][c], m10[c] / se10[1][c], m10[c] / se10[2][c]);
                    }
                    printf("\n");
                    printf("    deg=6 m6(2,0,4): 2:%+.4f(%+.1f/%+.1f/%+.1f) | 0:%+.4f(%+.1f/%+.1f/%+.1f) | 4:%+.4f(%+.1f/%+.1f/%+.1f)\n",
                           m6[1], m6[1]/se6[0][1], m6[1]/se6[1][1], m6[1]/se6[2][1],
                           m6[0], m6[0]/se6[0][0], m6[0]/se6[1][0], m6[0]/se6[2][0],
                           m6[2], m6[2]/se6[0][2], m6[2]/se6[1][2], m6[2]/se6[2][2]);
                }
                /* Pairwise adjacent class differences for deg=4,6,8 */
                const char *pnames[4] = {"2-6", "6-0", "0-4", "4-8"};
                printf("    deg=%d PAIRWISE ADJ m10 [B30/B90/B180]:", deg);
                for (int a = 0; a < 4; a++) {
                    double diff = m10[ord10[a]] - m10[ord10[a + 1]];
                    printf(" %s:%+.4f(%+.1f/%+.1f/%+.1f)",
                           pnames[a], diff,
                           diff / se_adj[0][a], diff / se_adj[1][a], diff / se_adj[2][a]);
                }
                printf("\n");
            }

            /* 2. q=7 (mod 14 & mod 210) analysis when width is a multiple of 210 (k=20, 30 LEFT & RIGHT) */
            if (((rh - rl + 2) % 210 == 0) && reg != 1) {
                printf("    === q=7 (mod 14 & 105-class mod 210) on balanced width-%d [%d..%d] ===\n",
                       rh - rl + 2, rl, rh);
                for (int di = 0; di < 3; di++) {
                    int deg = degs[di];
                    double coef[10];
                    fit_poly_logHS(H_tot, S, fit_lo, fit_hi, deg, coef);

                    double sum210[105] = {0};
                    int cnt210[105] = {0};
                    for (int h = rl; h <= rh; h += 2) {
                        double y = log(((double)H_tot[h >> 1] + 0.5) / S[h >> 1]);
                        double yhat = eval_poly_legendre(deg, coef, h, fit_lo, fit_hi);
                        int c210 = (h % 210) / 2;
                        sum210[c210] += (y - yhat);
                        cnt210[c210]++;
                    }
                    double m210[105], m210_mean = 0.0;
                    for (int c = 0; c < 105; c++) { m210[c] = sum210[c] / (double)cnt210[c]; m210_mean += m210[c]; }
                    m210_mean /= 105.0;
                    for (int c = 0; c < 105; c++) m210[c] -= m210_mean;

                    double m14[7] = {0};
                    for (int c = 0; c < 105; c++) {
                        m14[((2 * c) % 14) / 2] += m210[c] / 15.0;
                    }

                    /* Multi-block jackknife (B = 30, 90, 180) on mod 14 + key inversion pairs + formal dr14 / dr210 model comparison */
                    double se14[3][7], se14_pair[3][6], se_dr14[3], se_dr210[3];
                    const int ord14[7] = {3, 1, 2, 0, 5, 6, 4}; /* Joint primorial order: 6, 2, 4, 0, 10, 12, 8 */
                    double sgn_q7 = (reg == 0) ? 1.0 : -1.0;
                    double dr14_full = sgn_q7 * (pearson_n(7, m14, th_p2310_14) - pearson_n(7, m14, th_single14));
                    double dr210_full = sgn_q7 * (pearson_n(105, m210, th_p2310) - pearson_n(105, m210, th_naive210));
                    for (int bi = 0; bi < 3; bi++) {
                        int B = bsizes[bi];
                        int grp = NBLK / B;
                        double jk14[7][NBLK], jk14_p[6][NBLK], jk_dr14[NBLK], jk_dr210[NBLK];
                        for (int g = 0; g < B; g++) {
                            uint64_t H_loo[NHBIN];
                            for (int i = fit_lo >> 1; i <= (fit_hi >> 1); i++) {
                                uint64_t drop_g = 0;
                                for (int u = 0; u < grp; u++) drop_g += a2_blk[ki][g * grp + u][i];
                                H_loo[i] = H_tot[i] - drop_g;
                            }
                            double c_loo[10];
                            fit_poly_logHS(H_loo, S, fit_lo, fit_hi, deg, c_loo);
                            double s210[105] = {0};
                            int n210[105] = {0};
                            for (int h = rl; h <= rh; h += 2) {
                                double y = log(((double)H_loo[h >> 1] + 0.5) / S[h >> 1]);
                                double yhat = eval_poly_legendre(deg, c_loo, h, fit_lo, fit_hi);
                                int c210 = (h % 210) / 2;
                                s210[c210] += (y - yhat);
                                n210[c210]++;
                            }
                            double v210[105], vm = 0.0;
                            for (int c = 0; c < 105; c++) { v210[c] = s210[c] / (double)n210[c]; vm += v210[c]; }
                            vm /= 105.0;
                            for (int c = 0; c < 105; c++) v210[c] -= vm;
                            double v14[7] = {0};
                            for (int c = 0; c < 105; c++) v14[((2 * c) % 14) / 2] += v210[c] / 15.0;
                            for (int c = 0; c < 7; c++) jk14[c][g] = v14[c];
                            for (int a = 0; a < 6; a++) {
                                jk14_p[a][g] = v14[ord14[a]] - v14[ord14[a + 1]];
                            }
                            jk_dr14[g] = sgn_q7 * (pearson_n(7, v14, th_p2310_14) - pearson_n(7, v14, th_single14));
                            jk_dr210[g] = sgn_q7 * (pearson_n(105, v210, th_p2310) - pearson_n(105, v210, th_naive210));
                        }
                        for (int c = 0; c < 7; c++) se14[bi][c] = jk_se_from_vals(B, jk14[c]);
                        for (int a = 0; a < 6; a++) se14_pair[bi][a] = jk_se_from_vals(B, jk14_p[a]);
                        se_dr14[bi] = jk_se_from_vals(B, jk_dr14);
                        se_dr210[bi] = jk_se_from_vals(B, jk_dr210);
                    }

                    const int lbl14[7] = {6, 2, 4, 0, 10, 12, 8};
                    printf("      deg=%d m14(6,2,4,0,10,12,8):", deg);
                    for (int j = 0; j < 7; j++) {
                        int c = ord14[j];
                        printf(" %d:%+.4f(%+.1f)", lbl14[j], m14[c], m14[c] / se14[1][c]);
                    }
                    printf("\n");
                    printf("      deg=%d r_mod14: single(q7)=%+.4f | P210=%+.4f | P2310=%+.4f [dr14=%+.4f z:%+.1f/%+.1f/%+.1f]  ||  r_mod210: naive=%+.4f | P210=%+.4f | P2310=%+.4f [dr210=%+.4f z:%+.1f/%+.1f/%+.1f]\n",
                           deg,
                           pearson_n(7, m14, th_single14),
                           pearson_n(7, m14, th_p210_14),
                           pearson_n(7, m14, th_p2310_14),
                           dr14_full, dr14_full / se_dr14[0], dr14_full / se_dr14[1], dr14_full / se_dr14[2],
                           pearson_n(105, m210, th_naive210),
                           pearson_n(105, m210, th_p210),
                           pearson_n(105, m210, th_p2310),
                           dr210_full, dr210_full / se_dr210[0], dr210_full / se_dr210[1], dr210_full / se_dr210[2]);
                    if (deg == 6) {
                        const char *p14[6] = {"6-2", "2-4", "4-0", "0-10", "10-12", "12-8"};
                        printf("      deg=6 m14 PAIRWISE [B30/B90/B180]:");
                        for (int a = 0; a < 6; a++) {
                            double diff = m14[ord14[a]] - m14[ord14[a + 1]];
                            printf(" %s:%+.4f(%+.1f/%+.1f/%+.1f)",
                                   p14[a], diff,
                                   diff / se14_pair[0][a], diff / se14_pair[1][a], diff / se14_pair[2][a]);
                        }
                        printf("\n");
                        /* Also save 105-class mod 210 residual vector for Python */
                        char p210_path[512];
                        snprintf(p210_path, sizeof(p210_path), "%s/%s_m210_k%d_%s.csv",
                                 outdir, ws->name, k, (reg == 0) ? "left" : "right");
                        FILE *fp210 = fopen(p210_path, "w");
                        if (fp210) {
                            fprintf(fp210, "h_mod210,obs_deg6,th_naive210,th_p210,th_p2310\n");
                            for (int c = 0; c < 105; c++) {
                                fprintf(fp210, "%d,%.8f,%.8f,%.8f,%.8f\n",
                                        2 * c, m210[c], th_naive210[c], th_p210[c], th_p2310[c]);
                            }
                            fclose(fp210);
                        }
                    }
                }
            }
        }

        /* 3. A-1/A-2 Unification with EXACT 90-block jackknife SE on residuals (ALL 10 moduli, no selective filtering) */
        {
            int uh_lo = fit_lo;
            int uh_hi = (fit_hi <= ds3_hmax) ? fit_hi : ds3_hmax;
            const int B = 90;
            const int grp = NBLK / B;
            double res2_full[NQ_A1], res3_full[NQ_A1], obs_full[NQ_A1], p2_full[NQ_A1], p3_full[NQ_A1];
            double jk_res2[NQ_A1][90], jk_res3[NQ_A1][90];

            for (int pass = -1; pass < B; pass++) {
                uint64_t H_cur[NHBIN];
                for (int i = uh_lo >> 1; i <= (uh_hi >> 1); i++) {
                    if (pass < 0) {
                        H_cur[i] = H_tot[i];
                    } else {
                        uint64_t drop_g = 0;
                        for (int u = 0; u < grp; u++) drop_g += a2_blk[ki][pass * grp + u][i];
                        H_cur[i] = H_tot[i] - drop_g;
                    }
                }
                double coef[10];
                fit_poly_logHS(H_cur, S, uh_lo, uh_hi, 6, coef);
                double max_lp = -1e30;
                for (int h = uh_lo; h <= uh_hi; h += 2) {
                    double lp = eval_poly_legendre(6, coef, h, uh_lo, uh_hi);
                    if (lp > max_lp) max_lp = lp;
                }
                uint64_t c_tot = 0, c_q[NQ_A1] = {0};
                double w2_tot = 0.0, w3_tot = 0.0;
                double w2_q[NQ_A1] = {0}, w3_q[NQ_A1] = {0};
                for (int h = uh_lo; h <= uh_hi; h += 2) {
                    uint64_t cnt = H_cur[h >> 1];
                    double lp = eval_poly_legendre(6, coef, h, uh_lo, uh_hi);
                    double dlp = eval_poly_legendre_deriv(6, coef, h, uh_lo, uh_hi);
                    double w2 = exp(lp - max_lp) * S[h >> 1];
                    double w3 = exp(lp + dlp * ds3[h] - max_lp) * S[h >> 1];
                    c_tot += cnt;
                    w2_tot += w2;
                    w3_tot += w3;
                    for (int qi = 0; qi < NQ_A1; qi++) {
                        if (h % A1_QS[qi] == 0) {
                            c_q[qi] += cnt;
                            w2_q[qi] += w2;
                            w3_q[qi] += w3;
                        }
                    }
                }
                for (int qi = 0; qi < NQ_A1; qi++) {
                    double base = 1.0 / (double)euler_phi(A1_QS[qi]);
                    double d_obs = (double)c_q[qi] / (double)c_tot - base;
                    double d_2 = w2_q[qi] / w2_tot - base;
                    double d_3 = w3_q[qi] / w3_tot - base;
                    if (pass < 0) {
                        obs_full[qi] = d_obs;
                        p2_full[qi] = d_2;
                        p3_full[qi] = d_3;
                        res2_full[qi] = d_obs - d_2;
                        res3_full[qi] = d_obs - d_3;
                    } else {
                        jk_res2[qi][pass] = d_obs - d_2;
                        jk_res3[qi][pass] = d_obs - d_3;
                    }
                }
            }
            printf("\n  [UNIFICATION 90-BLK JACKKNIFE ON RESIDUALS: %s k=%d, h in [%d..%d], ALL 10 MODULI]\n",
                   ws->name, k, uh_lo, uh_hi);
            printf("    %3s | %10s | %10s %10s %7s | %10s %10s %7s\n",
                   "q", "obs_D", "2pt_Poly6", "res2", "z90_r2", "3pt_Poly6", "res3", "z90_r3");
            for (int qi = 0; qi < NQ_A1; qi++) {
                double se2 = jk_se_from_vals(B, jk_res2[qi]);
                double se3 = jk_se_from_vals(B, jk_res3[qi]);
                printf("    %3d | %+10.6f | %+10.6f %+10.6f %+7.2f | %+10.6f %+10.6f %+7.2f\n",
                       A1_QS[qi], obs_full[qi],
                       p2_full[qi], res2_full[qi], res2_full[qi] / se2,
                       p3_full[qi], res3_full[qi], res3_full[qi] / se3);
            }
        }
    }
}

int main(int argc, char **argv) {
    const char *outdir = (argc > 1) ? argv[1] : "./results_scale";
    mkdir(outdir, 0755);

    /* Generate base odd primes up to sqrt(10^12 + 3*10^9 + 100000) */
    uint64_t max_lim = WINDOWS[4].hi + 100000ULL;
    uint32_t sq = (uint32_t)sqrt((double)max_lim) + 100U;
    uint8_t *bc = calloc((size_t)sq + 1U, 1);
    uint32_t *bp = malloc((size_t)sq * sizeof(uint32_t));
    if (!bc || !bp) { fprintf(stderr, "OOM base primes\n"); return 1; }
    int nbp = 0;
    for (uint32_t i = 2; i <= sq; i++) {
        if (!bc[i]) {
            if (i >= 3U) bp[nbp++] = i;
            for (uint64_t j = (uint64_t)i * i; j <= sq; j += i) bc[j] = 1U;
        }
    }
    free(bc);

    /* Precompute S(h) for even h = 2*idx and numerical Delta_Sigma_3(h) up to DS3_HMAX */
    double *S = calloc(NHBIN, sizeof(double));
    const int DS3_HMAX = 1800;
    double *ds3 = calloc((size_t)(DS3_HMAX + 1), sizeof(double));
    if (!S || !ds3) { fprintf(stderr, "OOM S/ds3\n"); return 1; }
    for (int i = 1; i < NHBIN; i++) S[i] = singular_series(2 * i);
    compute_delta_sigma3_c(DS3_HMAX, ds3);

    /* Precompute theoretical vectors for A-2 (mod 30, mod 210, mod 14) */
    double th_naive30[15], th_p30[15], th_p210_30[15], th_p2310_30[15];
    double th_naive210[105], th_p210[105], th_p2310[105];
    double th_single14[7], th_p210_14[7], th_p2310_14[7];

    for (int c = 0; c < 15; c++) {
        int s3 = c % 3, s5 = c % 5;
        double d3 = (s3 == 0) ? 0.0 : (3.0 - 2.0 * (double)s3) / 3.0;
        double d5 = (s5 == 0) ? 0.0 : (5.0 - 2.0 * (double)s5) / 15.0;
        th_naive30[c] = d3 + d5;
    }
    for (int c = 0; c < 105; c++) {
        int s3 = c % 3, s5 = c % 5, s7 = c % 7;
        double d3 = (s3 == 0) ? 0.0 : (3.0 - 2.0 * (double)s3) / 3.0;
        double d5 = (s5 == 0) ? 0.0 : (5.0 - 2.0 * (double)s5) / 15.0;
        double d7 = (s7 == 0) ? 0.0 : (7.0 - 2.0 * (double)s7) / 35.0;
        th_naive210[c] = d3 + d5 + d7;
    }
    for (int c = 0; c < 7; c++) {
        th_single14[c] = (c == 0) ? 0.0 : (7.0 - 2.0 * (double)c) / 35.0;
    }
    compute_joint_primorial_modM(30, 30, th_p30);
    compute_joint_primorial_modM(210, 30, th_p210_30);
    compute_joint_primorial_modM(2310, 30, th_p2310_30);
    compute_joint_primorial_modM(210, 210, th_p210);
    compute_joint_primorial_modM(2310, 210, th_p2310);
    compute_joint_primorial_modM(210, 14, th_p210_14);
    compute_joint_primorial_modM(2310, 14, th_p2310_14);

    /* Open A-1 summary CSV for downstream scaling regression */
    char a1_csv_path[512];
    snprintf(a1_csv_path, sizeof(a1_csv_path), "%s/a1_multiscale.csv", outdir);
    FILE *fa1 = fopen(a1_csv_path, "w");
    if (fa1) {
        fprintf(fa1, "window,lo,hi,N,mean_gap,q,phi_q,L_q,k_star,k_pred,mu_k,sd_k,obs_D,se_nom,se_B30,se_B90,se_B180,gamma_S,poly4_S,poly6_S,poly8_S,drop_k\n");
    }

    for (int wi = 0; wi < 5; wi++) {
        const WindowSpec *ws = &WINDOWS[wi];
        WindowCtx *ctx = calloc(1, sizeof(WindowCtx));
        if (!ctx) { fprintf(stderr, "OOM ctx\n"); return 1; }
        ctx->spec = ws;
        ctx->base_p = bp;
        ctx->n_bp = nbp;
        ctx->blk_hist_allk = calloc(NTHREADS, sizeof(*ctx->blk_hist_allk));
        if (!ctx->blk_hist_allk) { fprintf(stderr, "OOM blk_hist_allk\n"); return 1; }
        if (ws->do_a2) {
            ctx->a2_blk = calloc(NA2K, sizeof(*ctx->a2_blk));
            if (!ctx->a2_blk) { fprintf(stderr, "OOM a2_blk\n"); return 1; }
        }
        if (ws->do_pairs) {
            ctx->pair_cnt  = calloc(NTHREADS, sizeof(*ctx->pair_cnt));
            ctx->pair_nin  = calloc(NTHREADS, sizeof(*ctx->pair_nin));
            ctx->pair_nin2 = calloc(NTHREADS, sizeof(*ctx->pair_nin2));
            if (!ctx->pair_cnt || !ctx->pair_nin || !ctx->pair_nin2) {
                fprintf(stderr, "OOM pair arrays\n"); return 1;
            }
        }

        pthread_t threads[NTHREADS];
        ThreadArg args[NTHREADS];
        for (int t = 0; t < NTHREADS; t++) {
            args[t].ctx = ctx;
            args[t].tid = t;
            if (pthread_create(&threads[t], NULL, sieve_worker, &args[t]) != 0) {
                fprintf(stderr, "pthread_create failed\n"); return 1;
            }
        }
        for (int t = 0; t < NTHREADS; t++) pthread_join(threads[t], NULL);

        for (int t = 0; t < NTHREADS; t++) {
            if (ctx->pad_error[t]) {
                fprintf(stderr, "ERROR: PAD too small on window %s thread %d\n", ws->name, t);
                return 1;
            }
            if (ctx->pair_lookahead_fail[t] > 0ULL) {
                fprintf(stderr, "ERROR: LOOKAHEAD too small on %s (%llu fails)\n",
                        ws->name, (unsigned long long)ctx->pair_lookahead_fail[t]);
                return 1;
            }
        }

        /* Aggregate N_tot, dropped, histograms across threads & blocks */
        uint64_t N_tot = 0;
        for (int b = 0; b < NBLK; b++) N_tot += ctx->blk_n[b];

        double sum_h[MAXK + 1] = {0}, sum_h2[MAXK + 1] = {0};
        uint64_t drop_k[MAXK + 1] = {0};
        uint64_t tot_drop_allk = 0;
        for (int k = 1; k <= MAXK; k++) {
            for (int b = 0; b < NBLK; b++) {
                sum_h[k] += ctx->blk_sum_h[b][k];
                sum_h2[k] += ctx->blk_sum_h2[b][k];
                drop_k[k] += ctx->blk_drop_allk[b][k];
            }
            tot_drop_allk += drop_k[k];
        }
        double mean_gap = sum_h[1] / (double)N_tot;

        uint64_t (*H_all)[NHBIN] = calloc(MAXK + 1, sizeof(*H_all));
        if (!H_all) { fprintf(stderr, "OOM H_all\n"); return 1; }
        for (int t = 0; t < NTHREADS; t++) {
            for (int k = 1; k <= MAXK; k++) {
                for (int i = 1; i < NHBIN; i++) H_all[k][i] += ctx->blk_hist_allk[t][k][i];
            }
        }

        printf("\n################################################################################\n");
        printf("WINDOW %s: [%llu, %llu] | N = %llu primes | mean_gap = %.5f | total_dropped(k=1..%d, h>=%d) = %llu\n",
               ws->name, (unsigned long long)ws->lo, (unsigned long long)ws->hi,
               (unsigned long long)N_tot, mean_gap, MAXK, MAXH, (unsigned long long)tot_drop_allk);
        printf("################################################################################\n");

        /* A-1 Analysis: peak lag k*, multi-block JK SE, Gamma*S(h), Poly(deg=4,6,8)*S(h) */
        printf("\n=== A-1 PEAK SCALING & 2-POINT HL RESIDUALS (%s) ===\n", ws->name);
        printf("%3s %4s %3s %5s | %10s %7s %7s %7s %7s | %10s %10s %10s %10s | %7s %7s\n",
               "q", "L_q", "k*", "L/g", "obs_D", "z_nom", "z_B30", "z_B90", "z_B180",
               "Gamma*S", "Poly4*S", "Poly6*S", "Poly8*S", "resG_z90", "resP6_z90");

        for (int qi = 0; qi < NQ_A1; qi++) {
            int q = A1_QS[qi];
            int phi = euler_phi(q);
            /* Dominant first-harmonic primorial period: lcm(q, 30) for primes & multiples of 5; lcm(q, 6) for q=77 (coprime to 5) */
            int Lq = (q == 77) ? lcm_int(q, 6) : lcm_int(q, 30);
            double base = 1.0 / (double)phi;
            double k_pred = (double)Lq / mean_gap;

            /* Search peak near predicted first harmonic [max(5, k_pred-5), min(MAXK, k_pred+5)] */
            int k_lo = (int)floor(k_pred) - 5;
            if (k_lo < 5) k_lo = 5;
            if (k_lo > MAXK) k_lo = MAXK;
            int k_hi = (int)ceil(k_pred) + 5;
            if (k_hi < k_lo) k_hi = k_lo;
            if (k_hi > MAXK) k_hi = MAXK;

            int best_k = k_lo;
            double best_D = -1e9;
            for (int k = k_lo; k <= k_hi; k++) {
                uint64_t ts = 0;
                for (int b = 0; b < NBLK; b++) ts += ctx->blk_same[b][qi][k];
                double obs = (double)ts / (double)N_tot - base;
                if (obs > best_D) { best_D = obs; best_k = k; }
            }
            if (best_k < 1 || best_k > MAXK) {
                fprintf(stderr, "ERROR: best_k=%d out of range [1,%d]\n", best_k, MAXK);
                return 1;
            }

            uint64_t blk_s[NBLK];
            uint64_t tot_s = 0;
            for (int b = 0; b < NBLK; b++) {
                blk_s[b] = ctx->blk_same[b][qi][best_k];
                tot_s += blk_s[b];
            }
            double obs = (double)tot_s / (double)N_tot - base;
            double se_nom = sqrt(base * (1.0 - base) / (double)N_tot);
            double se_jk[3];
            a1_jackknife(tot_s, N_tot, blk_s, ctx->blk_n, base, se_jk);

            /* 2-point HL convolution: Gamma*S(h) */
            double mh = sum_h[best_k] / (double)N_tot;
            double vh = sum_h2[best_k] / (double)N_tot - mh * mh;
            double alpha = mh * mh / vh;
            double beta = mh / vh;
            double mode = (alpha > 1.0) ? (alpha - 1.0) / beta : 2.0;
            double lw0 = (alpha - 1.0) * log(mode) - beta * mode;
            double g_tot = 0.0, g_same = 0.0;
            for (int i = 1; i < NHBIN; i++) {
                int h = 2 * i;
                double w = exp((alpha - 1.0) * log((double)h) - beta * (double)h - lw0) * S[i];
                g_tot += w;
                if (h % q == 0) g_same += w;
            }
            double pred_gamma = g_same / g_tot - base;

            /* 2-point HL convolution: global Legendre PolySmooth(deg=4,6,8) * S(h) */
            int hmin = 0, hmax = 0;
            for (int i = 1; i < NHBIN; i++) {
                if (H_all[best_k][i] >= 50ULL) {
                    if (hmin == 0) hmin = 2 * i;
                    hmax = 2 * i;
                }
            }
            double pred_poly[3] = {0.0, 0.0, 0.0};
            const int pdegs[3] = {4, 6, 8};
            for (int di = 0; di < 3; di++) {
                double coef[10];
                fit_poly_logHS(H_all[best_k], S, hmin, hmax, pdegs[di], coef);
                double p_tot = 0.0, p_same = 0.0;
                double max_lp = -1e30;
                for (int h = hmin; h <= hmax; h += 2) {
                    double lp = eval_poly_legendre(pdegs[di], coef, h, hmin, hmax);
                    if (lp > max_lp) max_lp = lp;
                }
                for (int h = hmin; h <= hmax; h += 2) {
                    double lp = eval_poly_legendre(pdegs[di], coef, h, hmin, hmax);
                    double w = exp(lp - max_lp) * S[h >> 1];
                    p_tot += w;
                    if (h % q == 0) p_same += w;
                }
                pred_poly[di] = p_same / p_tot - base;
            }

            printf("%3d %4d %3d %5.2f | %+10.6f %+7.2f %+7.2f %+7.2f %+7.2f | %+10.6f %+10.6f %+10.6f %+10.6f | %+7.2f %+7.2f\n",
                   q, Lq, best_k, k_pred, obs,
                   obs / se_nom, obs / se_jk[0], obs / se_jk[1], obs / se_jk[2],
                   pred_gamma, pred_poly[0], pred_poly[1], pred_poly[2],
                   (obs - pred_gamma) / se_jk[1], (obs - pred_poly[1]) / se_jk[1]);

            if (fa1) {
                fprintf(fa1, "%s,%llu,%llu,%llu,%.8f,%d,%d,%d,%d,%.6f,%.6f,%.6f,%.10f,%.10f,%.10f,%.10f,%.10f,%.10f,%.10f,%.10f,%.10f,%llu\n",
                        ws->name, (unsigned long long)ws->lo, (unsigned long long)ws->hi,
                        (unsigned long long)N_tot, mean_gap, q, phi, Lq, best_k, k_pred,
                        mh, sqrt(vh), obs, se_nom, se_jk[0], se_jk[1], se_jk[2],
                        pred_gamma, pred_poly[0], pred_poly[1], pred_poly[2],
                        (unsigned long long)drop_k[best_k]);
            }
        }

        if (ws->do_a2) {
            run_a2_analysis(ws, ctx->a2_blk, ctx->a2_drop, S, ds3, DS3_HMAX,
                            th_naive30, th_p30, th_p210_30, th_p2310_30,
                            th_naive210, th_p210, th_p2310,
                            th_single14, th_p210_14, th_p2310_14,
                            outdir);
        }

        if (ws->do_pairs) {
            char ppath[512];
            snprintf(ppath, sizeof(ppath), "%s/%s_cond_interior.csv", outdir, ws->name);
            FILE *fp = fopen(ppath, "w");
            if (fp) {
                fprintf(fp, "h,pair_cnt,mean_nin,var_nin,fano_nin,S_h\n");
                for (int bin = 1; bin < PAIR_BINS; bin++) {
                    uint64_t pc = 0, s1 = 0, s2 = 0;
                    for (int t = 0; t < NTHREADS; t++) {
                        pc += ctx->pair_cnt[t][bin];
                        s1 += ctx->pair_nin[t][bin];
                        s2 += ctx->pair_nin2[t][bin];
                    }
                    double m = (pc > 0ULL) ? (double)s1 / (double)pc : 0.0;
                    double v = (pc > 0ULL) ? ((double)s2 / (double)pc - m * m) : 0.0;
                    double fano = (m > 0.0) ? (v / m) : 0.0;
                    fprintf(fp, "%d,%llu,%.8f,%.8f,%.8f,%.10f\n",
                            2 * bin, (unsigned long long)pc, m, v, fano, S[bin]);
                }
                fclose(fp);
            }
            printf("\n  [Saved conditional interior prime stats h=2..%d to %s]\n", PAIR_MAXH, ppath);
        }

        free(H_all);
        free(ctx->blk_hist_allk);
        if (ctx->a2_blk) free(ctx->a2_blk);
        if (ctx->pair_cnt) free(ctx->pair_cnt);
        if (ctx->pair_nin) free(ctx->pair_nin);
        if (ctx->pair_nin2) free(ctx->pair_nin2);
        free(ctx);
        fflush(stdout);
    }

    if (fa1) fclose(fa1);
    free(ds3);
    free(S);
    free(bp);
    return 0;
}
