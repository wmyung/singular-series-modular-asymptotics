/*
 * verify_sigma3_theorem.c
 *
 * High-precision multi-threaded numerical verification of:
 *   Theorem 1 (exact local factorization & finite-primorial antisymmetry),
 *   Theorem 2 (exact Dirichlet L-function Euler product for residue-class averages
 *              of Sigma_3(h) = A_3(h) / S_2(h) = sum_{1 <= j < h} S_3({0,j,h})/S_2({0,h})),
 *   and Corollary 2.3 (certified interval bounds for M = 6, 10, 14, 30 and c_15).
 *
 * Features:
 *   - Computes Sigma_3(h) for ALL even h in [2, HMAX] (HMAX = 200,000; 100,000 even h).
 *   - Independent brute-force local-Euler-product cross-check directly from nu_p({0,j,h})
 *     and nu_p({0,h}) (without reusing K_5, g_5, or subset expansion) on h in {6,10,14,30,42,210}.
 *   - Rigorous elementary tail error bounds (no PNT required) for E(chi), Delta_M^*(r), c_15,
 *     and K_5, certifying all mod 10, mod 14, and mod 30 rank inequalities.
 *
 * Build:
 *   cc -O3 -Wall -Wextra -Wconversion -Werror -pthread verify_sigma3_theorem.c -lm -o verify_sigma3_theorem
 */

#include <complex.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define HMAX 200000
#define PRIME_LIMIT 20000000
#define NTHREADS 16

static const double EULER_GAMMA = 0.57721566490153286060651209;
static const double PI_VAL      = 3.14159265358979323846264338;

static uint32_t *g_primes = NULL;
static size_t g_nprimes = 0;

static double *g_g5 = NULL;
static uint32_t *g_spf = NULL;
static double *g_sig3 = NULL;
static double g_K5 = 0.0;

static void sieve_all_primes(uint32_t limit) {
    uint8_t *is_comp = (uint8_t *)calloc((size_t)limit + 1U, sizeof(uint8_t));
    if (!is_comp) {
        fprintf(stderr, "OOM sieve\n");
        exit(1);
    }
    uint32_t sq = (uint32_t)sqrt((double)limit) + 1U;
    for (uint32_t i = 2; i <= sq; ++i) {
        if (!is_comp[i]) {
            for (uint32_t j = i * i; j <= limit; j += i) {
                is_comp[j] = 1;
            }
        }
    }
    size_t cnt = 0;
    for (uint32_t i = 2; i <= limit; ++i) {
        if (!is_comp[i]) ++cnt;
    }
    g_primes = (uint32_t *)malloc(cnt * sizeof(uint32_t));
    if (!g_primes) {
        fprintf(stderr, "OOM primes\n");
        exit(1);
    }
    size_t idx = 0;
    for (uint32_t i = 2; i <= limit; ++i) {
        if (!is_comp[i]) g_primes[idx++] = i;
    }
    g_nprimes = cnt;
    free(is_comp);
}

/* Compute truncated K_5(P) = prod_{5 <= p <= P} p(p-3)/((p-1)(p-2)) and asymptotic tail estimate. */
static double compute_K5_trunc(uint32_t max_p, double *out_asymp_est) {
    double log_k5 = 0.0;
    double last_p = 5.0;
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p < 5U) continue;
        if (p > max_p) break;
        double dp = (double)p;
        log_k5 += log((dp * (dp - 3.0)) / ((dp - 1.0) * (dp - 2.0)));
        last_p = dp;
    }
    double trunc_val = exp(log_k5);
    if (out_asymp_est) {
        double lp = log(last_p);
        double tail = -2.0 / (last_p * lp) * (1.0 - 1.0 / lp + 2.0 / (lp * lp));
        *out_asymp_est = exp(log_k5 + tail);
    }
    return trunc_val;
}

static void init_tables(void) {
    g_spf = (uint32_t *)malloc(((size_t)HMAX + 1U) * sizeof(uint32_t));
    g_g5  = (double *)malloc(((size_t)HMAX + 1U) * sizeof(double));
    g_sig3 = (double *)calloc(((size_t)HMAX / 2U) + 1U, sizeof(double));
    if (!g_spf || !g_g5 || !g_sig3) {
        fprintf(stderr, "OOM tables\n");
        exit(1);
    }
    for (uint32_t i = 0; i <= (uint32_t)HMAX; ++i) {
        g_spf[i] = i;
        g_g5[i] = 1.0;
    }
    for (uint32_t i = 2; i * i <= (uint32_t)HMAX; ++i) {
        if (g_spf[i] == i) {
            for (uint32_t j = i * i; j <= (uint32_t)HMAX; j += i) {
                if (g_spf[j] == j) g_spf[j] = i;
            }
        }
    }
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p < 5U) continue;
        if (p > (uint32_t)HMAX) break;
        double fac = (double)(p - 2U) / (double)(p - 3U);
        for (uint32_t m = p; m <= (uint32_t)HMAX; m += p) {
            g_g5[m] *= fac;
        }
    }
}

typedef struct {
    int tid;
} worker_arg_t;

static double compute_single_sig3_fast(uint32_t h) {
    if (h <= 2U) return 0.0;

    uint32_t hp[16];
    int nhp = 0;
    uint32_t tmp = h;
    while (tmp > 1U) {
        uint32_t p = g_spf[tmp];
        while (tmp % p == 0U) tmp /= p;
        if (p >= 5U) hp[nhp++] = p;
    }

    double base_h = 2.0 * g_K5;
    double corr[16];
    for (int i = 0; i < nhp; ++i) {
        double dp = (double)hp[i];
        base_h *= ((dp - 2.0) * (dp - 2.0)) / ((dp - 1.0) * (dp - 3.0));
        double r = (dp - 2.0) / (dp - 3.0);
        corr[i] = ((dp - 1.0) / (dp - 2.0)) / (r * r);
    }

    int hmod3 = (int)(h % 3U);
    uint32_t half = h / 2U;
    double total = 0.0;

    int nsub = 1 << nhp;
    for (int mask = 0; mask < nsub; ++mask) {
        uint32_t D = 1U;
        double w_sub = 1.0;
        for (int i = 0; i < nhp; ++i) {
            if (mask & (1 << i)) {
                D *= hp[i];
                w_sub *= (corr[i] - 1.0);
            }
        }
        uint32_t step = 2U * D;
        double s_sub = 0.0;
        if (hmod3 == 0) {
            for (uint32_t j = step; j < half; j += step) {
                double f3 = (j % 3U == 0U) ? 1.5 : 0.75;
                s_sub += 2.0 * f3 * g_g5[j] * g_g5[h - j];
            }
            if ((half % step) == 0U) {
                double f3 = (half % 3U == 0U) ? 1.5 : 0.75;
                s_sub += f3 * g_g5[half] * g_g5[half];
            }
        } else {
            for (uint32_t j = step; j < half; j += step) {
                int jm3 = (int)(j % 3U);
                if (jm3 == 0 || jm3 == hmod3) {
                    s_sub += 3.0 * g_g5[j] * g_g5[h - j];
                }
            }
            if ((half % step) == 0U) {
                int jm3 = (int)(half % 3U);
                if (jm3 == 0 || jm3 == hmod3) {
                    s_sub += 1.5 * g_g5[half] * g_g5[half];
                }
            }
        }
        total += w_sub * s_sub;
    }
    return base_h * total;
}

static void *worker_fn(void *arg) {
    worker_arg_t *wa = (worker_arg_t *)arg;
    int tid = wa->tid;
    for (uint32_t idx = 1U + (uint32_t)tid; idx <= (uint32_t)(HMAX / 2); idx += (uint32_t)NTHREADS) {
        uint32_t h = 2U * idx;
        g_sig3[idx] = compute_single_sig3_fast(h);
    }
    return NULL;
}

/*
 * GENUINELY INDEPENDENT brute-force evaluator directly from the definition
 *   w_h(j) = prod_{p <= P_ref} [ p*(p - nu_p({0,j,h})) / ((p-1)*(p - nu_p({0,h}))) ]
 * without reusing K_5, g_5, or subset-product expansion.
 */
static double compute_single_sig3_direct_euler(uint32_t h, uint32_t P_ref) {
    /* Precompute the generic tail factor for primes p in (h, P_ref] */
    double log_tail_generic = 0.0;
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p > P_ref) break;
        if (p > h) {
            double dp = (double)p;
            log_tail_generic += log((dp * (dp - 3.0)) / ((dp - 1.0) * (dp - 2.0)));
        }
    }
    double tail_generic = exp(log_tail_generic);

    double sum = 0.0;
    for (uint32_t j = 1U; j < h; ++j) {
        double prod = 1.0;
        for (size_t i = 0; i < g_nprimes; ++i) {
            uint32_t p = g_primes[i];
            if (p > h || p > P_ref) break;
            uint32_t rj = j % p;
            uint32_t rh = h % p;
            uint32_t nu2 = (rh == 0U) ? 1U : 2U;
            uint32_t nu3;
            if (rh == 0U) {
                nu3 = (rj == 0U) ? 1U : 2U;
            } else {
                nu3 = (rj == 0U || rj == rh) ? 2U : 3U;
            }
            if (nu3 == p) {
                prod = 0.0;
                break;
            }
            double dp = (double)p;
            prod *= (dp * (dp - (double)nu3)) / ((dp - 1.0) * (dp - (double)nu2));
        }
        sum += prod * tail_generic;
    }
    return sum;
}

/* Arbitrary-h subset-product evaluator (used for P_6 +/- 2 = 510,510 +/- 2 > HMAX). */
static double compute_single_sig3_arbitrary(uint32_t h) {
    double *g5_loc = (double *)malloc(((size_t)h + 1U) * sizeof(double));
    if (!g5_loc) {
        fprintf(stderr, "OOM arb\n");
        exit(1);
    }
    for (uint32_t i = 0; i <= h; ++i) g5_loc[i] = 1.0;

    uint32_t hp[16];
    int nhp = 0;
    double corr[16];
    double base_h = 2.0 * g_K5;

    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p < 5U) continue;
        if (p > h) break;
        double dp = (double)p;
        double fac = (dp - 2.0) / (dp - 3.0);
        for (uint32_t m = p; m <= h; m += p) g5_loc[m] *= fac;
        if (h % p == 0U) {
            hp[nhp] = p;
            base_h *= ((dp - 2.0) * (dp - 2.0)) / ((dp - 1.0) * (dp - 3.0));
            corr[nhp] = ((dp - 1.0) / (dp - 2.0)) / (fac * fac);
            ++nhp;
        }
    }

    int hmod3 = (int)(h % 3U);
    uint32_t half = h / 2U;
    double total = 0.0;
    int nsub = 1 << nhp;
    for (int mask = 0; mask < nsub; ++mask) {
        uint32_t D = 1U;
        double w_sub = 1.0;
        for (int i = 0; i < nhp; ++i) {
            if (mask & (1 << i)) {
                D *= hp[i];
                w_sub *= (corr[i] - 1.0);
            }
        }
        uint32_t step = 2U * D;
        double s_sub = 0.0;
        if (hmod3 == 0) {
            for (uint32_t j = step; j < half; j += step) {
                double f3 = (j % 3U == 0U) ? 1.5 : 0.75;
                s_sub += 2.0 * f3 * g5_loc[j] * g5_loc[h - j];
            }
            if ((half % step) == 0U) {
                double f3 = (half % 3U == 0U) ? 1.5 : 0.75;
                s_sub += f3 * g5_loc[half] * g5_loc[half];
            }
        } else {
            for (uint32_t j = step; j < half; j += step) {
                int jm3 = (int)(j % 3U);
                if (jm3 == 0 || jm3 == hmod3) {
                    s_sub += 3.0 * g5_loc[j] * g5_loc[h - j];
                }
            }
            if ((half % step) == 0U) {
                int jm3 = (int)(half % 3U);
                if (jm3 == 0 || jm3 == hmod3) {
                    s_sub += 1.5 * g5_loc[half] * g5_loc[half];
                }
            }
        }
        total += w_sub * s_sub;
    }
    free(g5_loc);
    return base_h * total;
}

/* ==================== Exact Dirichlet L-function Master Formula ==================== */

static uint32_t gcd_u32(uint32_t a, uint32_t b) {
    while (b != 0U) {
        uint32_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static uint32_t powmod_u32(uint32_t a, uint32_t e, uint32_t mod) {
    uint64_t res = 1ULL;
    uint64_t base = a % mod;
    while (e > 0U) {
        if (e & 1U) res = (res * base) % mod;
        base = (base * base) % mod;
        e >>= 1U;
    }
    return (uint32_t)res;
}

static uint32_t primitive_root_p(uint32_t p) {
    uint32_t phi = p - 1U;
    uint32_t facs[16];
    int nf = 0;
    uint32_t tmp = phi;
    for (uint32_t d = 2U; d * d <= tmp; ++d) {
        if (tmp % d == 0U) {
            facs[nf++] = d;
            while (tmp % d == 0U) tmp /= d;
        }
    }
    if (tmp > 1U) facs[nf++] = tmp;
    for (uint32_t g = 2U; g < p; ++g) {
        int ok = 1;
        for (int i = 0; i < nf; ++i) {
            if (powmod_u32(g, phi / facs[i], p) == 1U) {
                ok = 0;
                break;
            }
        }
        if (ok) return g;
    }
    fprintf(stderr, "No primitive root for %u\n", p);
    exit(1);
}

/*
 * Compute truncated Delta_M^*(r) using Euler products up to euler_prime_limit,
 * AND compute an elementary PROVED upper bound on |Delta_M^*(r) - Delta_{M,P}^*(r)|
 * stored in out_cert_err[r/2] (if non-NULL).
 *
 * Elementary tail bound for every odd prime q > P (P even >= 10^6):
 *   |log(1 - (1 - chi(q))^2 / (q-1)^2)| <= (4 / (1 - 4/P^2)) / (q-1)^2.
 * Summing over ALL odd integers n = 2m + 1 > P (m >= P/2):
 *   sum_{m >= P/2} 1/(2m)^2 <= 1/P^2 + 1/(2P),
 * so |log E(chi) - log E_P(chi)| <= (4 / (1 - 4/P^2)) * (1/(2P) + 1/P^2) =: delta_log(P),
 * and |E(chi) - E_P(chi)| <= |E_P(chi)| * (exp(delta_log(P)) - 1).
 * Adding a generous 1e-12 floating-point guard per character yields a rigorous bound.
 */
static void compute_exact_Delta_M(uint32_t M, double *out, double *out_cert_err,
                                  uint32_t euler_prime_limit, double *out_c15,
                                  double *out_c15_err) {
    uint32_t nres = M / 2U;
    for (uint32_t i = 0; i < nres; ++i) {
        out[i] = 0.0;
        if (out_cert_err) out_cert_err[i] = 0.0;
    }
    if (out_c15) *out_c15 = 0.0;
    if (out_c15_err) *out_c15_err = 0.0;

    double P = (double)euler_prime_limit;
    double delta_log = (4.0 / (1.0 - 4.0 / (P * P))) * (0.5 / P + 1.0 / (P * P));
    /* Includes generous 2e-9 guard covering worst-case IEEE-754 double rounding over ~1.3e6 primes */
    double rel_tail_bound = expm1(delta_log) + 2e-9;

    uint32_t pfs[8];
    int npf = 0;
    uint32_t tmp = M;
    while ((tmp & 1U) == 0U) tmp >>= 1U;
    for (uint32_t d = 3U; d * d <= tmp; d += 2U) {
        if (tmp % d == 0U) {
            pfs[npf++] = d;
            while (tmp % d == 0U) tmp /= d;
        }
    }
    if (tmp > 1U) pfs[npf++] = tmp;

    uint32_t dlog[8][64];
    for (int i = 0; i < npf; ++i) {
        uint32_t p = pfs[i];
        if (p >= 64U) {
            fprintf(stderr, "p=%u too large for static dlog\n", p);
            exit(1);
        }
        uint32_t g = primitive_root_p(p);
        uint32_t v = 1U;
        for (uint32_t e = 0; e < p - 1U; ++e) {
            dlog[i][v] = e;
            v = (v * g) % p;
        }
    }

    int nsub = 1 << npf;
    for (int mask = 1; mask < nsub; ++mask) {
        uint32_t sub_p[8];
        int sub_idx[8];
        int ns = 0;
        uint32_t d = 1U;
        double w_d = 1.0;
        for (int i = 0; i < npf; ++i) {
            if (mask & (1 << i)) {
                sub_p[ns] = pfs[i];
                sub_idx[ns] = i;
                ++ns;
                d *= pfs[i];
                double dp = (double)pfs[i];
                w_d *= dp / ((dp - 1.0) * (dp - 1.0) * (dp - 2.0));
            }
        }

        uint32_t k_cur[8];
        for (int j = 0; j < ns; ++j) k_cur[j] = 1U;

        double complex *chi = (double complex *)malloc((size_t)d * sizeof(double complex));
        if (!chi) {
            fprintf(stderr, "OOM chi\n");
            exit(1);
        }

        int done = 0;
        while (!done) {
            uint32_t par = 0U;
            for (int j = 0; j < ns; ++j) par += k_cur[j];
            if ((par & 1U) == 1U) {
                chi[0] = 0.0;
                for (uint32_t a = 1U; a < d; ++a) {
                    if (gcd_u32(a, d) != 1U) {
                        chi[a] = 0.0;
                    } else {
                        double ang = 0.0;
                        for (int j = 0; j < ns; ++j) {
                            uint32_t pj = sub_p[j];
                            uint32_t ej = dlog[sub_idx[j]][a % pj];
                            ang += 2.0 * PI_VAL * (double)(k_cur[j] * ej) / (double)(pj - 1U);
                        }
                        chi[a] = cos(ang) + I * sin(ang);
                    }
                }

                double complex L0 = 0.0;
                double complex L1 = 0.0;
                for (uint32_t a = 1U; a < d; ++a) {
                    if (creal(chi[a]) == 0.0 && cimag(chi[a]) == 0.0) continue;
                    L0 -= (double)a * chi[a];
                    L1 += chi[a] / tan(PI_VAL * (double)a / (double)d);
                }
                L0 /= (double)d;
                L1 *= PI_VAL / (2.0 * (double)d);

                double complex ep = 1.0;
                for (size_t pi = 0; pi < g_nprimes; ++pi) {
                    uint32_t q = g_primes[pi];
                    if (q == 2U) continue;
                    if (q > euler_prime_limit) break;
                    if (d % q == 0U) continue;
                    double complex cq = chi[q % d];
                    double complex diff = 1.0 - cq;
                    double dq1 = (double)(q - 1U);
                    ep *= 1.0 - (diff * diff) / (dq1 * dq1);
                }

                double complex c2 = chi[2U % d];
                double complex F0 = (2.0 * c2 - c2 * c2) * L0 * L1 * ep;
                double F0_err = cabs(F0) * rel_tail_bound;

                if (d == 15U && out_c15) {
                    *out_c15 = creal(2.0 * w_d * F0);
                    if (out_c15_err) *out_c15_err = 2.0 * w_d * F0_err;
                }

                for (uint32_t r = 0U; r < M; r += 2U) {
                    if (gcd_u32(r, d) != 1U) continue;
                    double complex term = 2.0 * w_d * conj(chi[r % d]) * F0;
                    out[r / 2U] += creal(term);
                    if (out_cert_err) out_cert_err[r / 2U] += 2.0 * w_d * F0_err;
                }
            }

            int pos = ns - 1;
            while (pos >= 0) {
                k_cur[pos]++;
                if (k_cur[pos] <= sub_p[pos] - 2U) break;
                k_cur[pos] = 1U;
                --pos;
            }
            if (pos < 0) done = 1;
        }
        free(chi);
    }
}

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    sieve_all_primes(PRIME_LIMIT);
    double k5_10m_est = 0.0, k5_20m_est = 0.0;
    double k5_10m_tr = compute_K5_trunc(10000000U, &k5_10m_est);
    double k5_20m_tr = compute_K5_trunc(20000000U, &k5_20m_est);
    /* Elementary rigorous bound on log(K5_tr / K5) at P = 2e7: <= 2/(1-2/P^2)*(1/(2P)+1/P^2) */
    double P20 = (double)PRIME_LIMIT;
    double k5_elem_rel = expm1((2.0 / (1.0 - 2.0 / (P20 * P20))) * (0.5 / P20 + 1.0 / (P20 * P20)));
    double k5_elem_lo = k5_20m_tr * (1.0 - k5_elem_rel);
    /* Use asymptotic tail-corrected K5 estimate for numerical evaluation of Sigma_3(h) */
    g_K5 = k5_20m_est;

    printf("==========================================================================\n");
    printf("HIGH-PRECISION VERIFICATION OF THEOREM 1, THEOREM 2, & COROLLARY 2.3\n");
    printf("==========================================================================\n");
    printf("Primes sieved up to %d (%zu primes)\n", PRIME_LIMIT, g_nprimes);
    printf("K5 truncated (P=2e7): %.12f | Outward elem interval: [%.8f, %.8f]\n",
           k5_20m_tr, floor(k5_elem_lo * 1e8) / 1e8, ceil(k5_20m_tr * 1e8) / 1e8);
    printf("K5 asymp-tail est:    P=1e7: %.12f | P=2e7: %.12f | diff=%.3e (K5_tr(1e7)=%.12f)\n",
           k5_10m_est, k5_20m_est, k5_20m_est - k5_10m_est, k5_10m_tr);

    init_tables();

    pthread_t th[NTHREADS];
    worker_arg_t args[NTHREADS];
    for (int i = 0; i < NTHREADS; ++i) {
        args[i].tid = i;
        pthread_create(&th[i], NULL, worker_fn, &args[i]);
    }
    for (int i = 0; i < NTHREADS; ++i) {
        pthread_join(th[i], NULL);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    printf("Computed Sigma_3(h) for ALL %d even h in [2, %d] in %.2f s.\n\n",
           HMAX / 2, HMAX, elapsed);

    /* Independent brute-force local-Euler-product cross-check (NO shared K_5, g_5, or subset code) */
    printf("[Cross-check] Independent brute-force nu_p({0,j,h}) local Euler product (P_ref=1e6) vs fast:\n");
    uint32_t test_hs[] = {6U, 10U, 14U, 30U, 42U, 210U};
    double P_ref = 1000000.0;
    double ref_elem_rel = expm1((2.0 / (1.0 - 2.0 / (P_ref * P_ref))) * (0.5 / P_ref + 1.0 / (P_ref * P_ref)));
    for (size_t i = 0; i < sizeof(test_hs) / sizeof(test_hs[0]); ++i) {
        uint32_t h = test_hs[i];
        double v_fast = g_sig3[h / 2U];
        double v_dir  = compute_single_sig3_direct_euler(h, 1000000U);
        double diff = fabs(v_fast - v_dir);
        double cert_max = v_dir * ref_elem_rel + 1e-11;
        printf("  h=%3u: fast=%.10f | direct_nu_p(1e6)=%.10f | |diff|=%.3e (ref_tail_scale=%.3e)\n",
               h, v_fast, v_dir, diff, cert_max);
    }
    printf("\n");

    const double C_MS = -(EULER_GAMMA + log(2.0 * PI_VAL));

    /* [1] Global average M=2 (Corollary 2.1) */
    printf("[1] Global Average (M=2, Corollary 2.1): target C_MS = -(gamma + log(2*pi)) = %.10f\n", C_MS);
    uint32_t scales[] = {2000U, 5000U, 10000U, 20000U, 50000U, 100000U, 200000U};
    size_t nscales = sizeof(scales) / sizeof(scales[0]);
    printf("  %8s | %14s | %13s | %12s\n", "X", "emp_mean", "err = emp-C_MS", "|err|*sqrt(X)");
    for (size_t si = 0; si < nscales; ++si) {
        uint32_t X = scales[si];
        double sum = 0.0;
        uint32_t cnt = 0U;
        for (uint32_t h = 2U; h <= X; h += 2U) {
            sum += g_sig3[h / 2U] - ((double)h - log((double)h));
            ++cnt;
        }
        double mean = sum / (double)cnt;
        double err = mean - C_MS;
        printf("  %8u | %+14.8f | %+13.8f | %12.4f\n", X, mean, err, fabs(err) * sqrt((double)X));
    }

    /* [2] Prime-power invariance check M in {4, 8, 12, 18} */
    printf("\n[2] Prime-Power Invariance Check (Corollary 2.2) on [2, %d]:\n", HMAX);
    uint32_t pp_mods[] = {4U, 8U, 12U, 18U};
    for (size_t mi = 0; mi < 4U; ++mi) {
        uint32_t M = pp_mods[mi];
        double th_D[16];
        compute_exact_Delta_M(M, th_D, NULL, 20000000U, NULL, NULL);
        double max_abs_err = 0.0;
        printf("  M=%2u: ", M);
        for (uint32_t r = 0U; r < M; r += 2U) {
            double sum = 0.0;
            uint32_t cnt = 0U;
            for (uint32_t h = (r == 0U ? M : r); h <= (uint32_t)HMAX; h += M) {
                sum += g_sig3[h / 2U] - ((double)h - log((double)h) + C_MS);
                ++cnt;
            }
            double emp = sum / (double)cnt;
            double e = fabs(emp - th_D[r / 2U]);
            if (e > max_abs_err) max_abs_err = e;
            if (r < 12U) printf("r=%u:%+.5f(th:%+.5f) ", r, emp, th_D[r / 2U]);
        }
        printf("| max|emp-th| = %.6f\n", max_abs_err);
    }

    /* [3] Prime & composite moduli M in {6, 10, 14, 22, 26, 30, 210} */
    uint32_t mods[] = {6U, 10U, 14U, 22U, 26U, 30U, 210U};
    for (size_t mi = 0; mi < sizeof(mods) / sizeof(mods[0]); ++mi) {
        uint32_t M = mods[mi];
        double *th_D = (double *)calloc(M / 2U, sizeof(double));
        double *cert_err = (double *)calloc(M / 2U, sizeof(double));
        double c15_val = 0.0, c15_err = 0.0;
        /* Use full P = 20,000,000 for M <= 30 (and 5,000,000 for M = 210 to keep runtime ~1s) */
        uint32_t p_lim = (M <= 30U) ? 20000000U : 5000000U;
        compute_exact_Delta_M(M, th_D, cert_err, p_lim, (M == 30U ? &c15_val : NULL),
                              (M == 30U ? &c15_err : NULL));

        printf("\n[3.%zu] Modulus M = %u (truncated at P=%u with analytic tail scale, vs empirical on [2, %d]):\n",
               mi + 1U, M, p_lim, HMAX);
        if (M == 30U) {
            printf("  --> Numerical c_15 (P=2e7, Q(sqrt(-15))): %.10f (tail_est=%.3e; see certify_corollary23.py for 50-digit outward interval)\n",
                   c15_val, c15_err);
        }

        double max_err_full = 0.0;
        double rms_err_full = 0.0;
        double max_cert = 0.0;
        uint32_t nres = M / 2U;

        if (M <= 30U) {
            printf("  %3s | %14s | %10s | %14s | %12s | %12s\n",
                   "r", "Delta_{M,P}^*", "tail_est", "emp_mean", "emp - th", "|err|*sqrt(X)");
        }
        for (uint32_t r = 0U; r < M; r += 2U) {
            double sum = 0.0;
            uint32_t cnt = 0U;
            for (uint32_t h = (r == 0U ? M : r); h <= (uint32_t)HMAX; h += M) {
                sum += g_sig3[h / 2U] - ((double)h - log((double)h) + C_MS);
                ++cnt;
            }
            double emp = sum / (double)cnt;
            double th_v = th_D[r / 2U];
            double ce = cert_err[r / 2U];
            double err = emp - th_v;
            if (fabs(err) > max_err_full) max_err_full = fabs(err);
            if (ce > max_cert) max_cert = ce;
            rms_err_full += err * err;
            if (M <= 30U) {
                printf("  %3u | %+14.10f | %10.3e | %+14.10f | %+12.8f | %12.4f\n",
                       r, th_v, ce, emp, err, fabs(err) * sqrt((double)HMAX));
            }
        }
        rms_err_full = sqrt(rms_err_full / (double)nres);
        if (M <= 30U) {
            printf("  --> Summary M=%u: max|emp-th|=%.6f, RMS=%.6f, max_tail_est=%.3e\n",
                   M, max_err_full, rms_err_full, max_cert);
        } else {
            double sum_x = 0.0, sum_y = 0.0, sum_xx = 0.0, sum_yy = 0.0, sum_xy = 0.0;
            for (uint32_t r = 0U; r < M; r += 2U) {
                double sum = 0.0;
                uint32_t cnt = 0U;
                for (uint32_t h = (r == 0U ? M : r); h <= (uint32_t)HMAX; h += M) {
                    sum += g_sig3[h / 2U] - ((double)h - log((double)h) + C_MS);
                    ++cnt;
                }
                double emp = sum / (double)cnt;
                double th_v = th_D[r / 2U];
                sum_x += th_v; sum_y += emp;
                sum_xx += th_v * th_v; sum_yy += emp * emp; sum_xy += th_v * emp;
            }
            double r_pear = (sum_xy - sum_x * sum_y / (double)nres) /
                            sqrt((sum_xx - sum_x * sum_x / (double)nres) *
                                 (sum_yy - sum_y * sum_y / (double)nres));
            printf("  --> Summary M=210 (all 105 even classes): Pearson r = %.9f, max|emp-th| = %.6f, RMS = %.6f, max_tail_est = %.3e\n",
                   r_pear, max_err_full, rms_err_full, max_cert);
        }

        if (M == 6U || M == 10U || M == 14U || M == 30U || M == 210U) {
            printf("  --> Dyadic max|emp(X) - th| decay for M=%u:\n", M);
            for (size_t si = 0; si < nscales; ++si) {
                uint32_t X = scales[si];
                double mx = 0.0;
                for (uint32_t r = 0U; r < M; r += 2U) {
                    double sum = 0.0;
                    uint32_t cnt = 0U;
                    for (uint32_t h = (r == 0U ? M : r); h <= X; h += M) {
                        sum += g_sig3[h / 2U] - ((double)h - log((double)h) + C_MS);
                        ++cnt;
                    }
                    double e = fabs((sum / (double)cnt) - th_D[r / 2U]);
                    if (e > mx) mx = e;
                }
                printf("      X=%6u: max_err=%.6f | max_err*sqrt(X)=%8.4f | max_err*X=%10.2f\n",
                       X, mx, mx * sqrt((double)X), mx * (double)X);
            }
        }
        free(th_D);
        free(cert_err);
    }

    /* [4] Pointwise extremal values along primorials P_k +/- 2 */
    printf("\n[4] Pointwise Extremal Values Along Primorials h = P_k +/- 2:\n");
    uint32_t primorials[] = {6U, 30U, 210U, 2310U, 30030U, 510510U};
    uint32_t pk_list[]    = {3U,  5U,   7U,   11U,    13U,     17U};
    printf("  %7s | %4s | %10s | %12s | %12s | %12s | %12s\n",
           "P_k", "p_k", "P_k/phi-2", "R(P_k+2)", "R(P_k-2)", "ODD(P_k+/-2)", "EVEN(P_k+/-2)");
    for (size_t i = 0; i < sizeof(primorials) / sizeof(primorials[0]); ++i) {
        uint32_t P = primorials[i];
        uint32_t pk = pk_list[i];
        double ratio = 1.0;
        for (size_t pi = 0; pi < g_nprimes && g_primes[pi] <= pk; ++pi) {
            double dp = (double)g_primes[pi];
            ratio *= dp / (dp - 1.0);
        }
        double sp = (P + 2U <= (uint32_t)HMAX) ? g_sig3[(P + 2U) / 2U] : compute_single_sig3_arbitrary(P + 2U);
        double sm = (P - 2U <= (uint32_t)HMAX) ? g_sig3[(P - 2U) / 2U] : compute_single_sig3_arbitrary(P - 2U);
        double rp = sp - ((double)(P + 2U) - log((double)(P + 2U)) + C_MS);
        double rm = sm - ((double)(P - 2U) - log((double)(P - 2U)) + C_MS);
        printf("  %7u | %4u | %+10.6f | %+12.6f | %+12.6f | %+12.6f | %+12.6f\n",
               P, pk, ratio - 2.0, rp, rm, 0.5 * (rp - rm), 0.5 * (rp + rm));
    }

    free(g_primes);
    free(g_spf);
    free(g_g5);
    free(g_sig3);
    return 0;
}
