#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define H_MAX 360
#define P_TAIL 2000000

static int is_comp[P_TAIL + 1];
static int primes_list[200000];
static int n_primes = 0;

/* Prime factors >= 7 for each d in [1..H_MAX]. Since 7*11*13 = 1001 > H_MAX,
   every d <= H_MAX has at most 2 distinct prime factors >= 7. */
static int pf7[H_MAX + 1][2];
static int npf7[H_MAX + 1];

/* Precomputed base factors for p >= 7:
   base_ndiv[p] = p^3 (p-5) / ((p-1)^3 (p-2))
   base_div[p]  = p^3 (p-4) / (p-1)^4
*/
static double K5_7 = 1.0;        /* prod_{p>=7} p^3(p-5)/((p-1)^3(p-2)) */
static double K3_5 = 1.0;        /* prod_{p>=5} p(p-3)/((p-1)(p-2)) */
static double C2_val = 1.0;      /* prod_{p>=3} p(p-2)/(p-1)^2 */

static void init_sieve(void) {
    for (int i = 2; i * i <= P_TAIL; i++) {
        if (!is_comp[i]) {
            for (int j = i * i; j <= P_TAIL; j += i) is_comp[j] = 1;
        }
    }
    for (int i = 2; i <= P_TAIL; i++) {
        if (!is_comp[i]) primes_list[n_primes++] = i;
    }
    double prod_c2 = 1.0, prod_k3 = 1.0, prod_k5 = 1.0;
    for (int idx = 0; idx < n_primes; idx++) {
        double p = (double)primes_list[idx];
        if (primes_list[idx] >= 3) {
            prod_c2 *= (p * (p - 2.0)) / ((p - 1.0) * (p - 1.0));
        }
        if (primes_list[idx] >= 5) {
            prod_k3 *= (p * (p - 3.0)) / ((p - 1.0) * (p - 2.0));
        }
        if (primes_list[idx] >= 7) {
            double pm1 = p - 1.0;
            prod_k5 *= (p * p * p * (p - 5.0)) / (pm1 * pm1 * pm1 * (p - 2.0));
        }
    }
    /* Asymptotic tail corrections for p > P_TAIL:
       C2: 1 - 1/p^2 -> tail ~ -1/(P log P)
       K3: 1 - 2/p^2 -> tail ~ -2/(P log P)
       K5: 1 - 9/p^2 -> tail ~ -9/(P log P) (since binom(5,2)-1 = 9)
    */
    double P = (double)P_TAIL;
    double inv_PlogP = 1.0 / (P * log(P));
    C2_val = prod_c2 * exp(-1.0 * inv_PlogP);
    K3_5 = prod_k3 * exp(-2.0 * inv_PlogP);
    K5_7 = prod_k5 * exp(-9.0 * inv_PlogP);

    for (int d = 1; d <= H_MAX; d++) {
        int x = d;
        while (x % 2 == 0) x /= 2;
        while (x % 3 == 0) x /= 3;
        while (x % 5 == 0) x /= 5;
        int cnt = 0;
        for (int p = 7; p * p <= x; p += 2) {
            if (x % p == 0) {
                pf7[d][cnt++] = p;
                while (x % p == 0) x /= p;
            }
        }
        if (x > 1) pf7[d][cnt++] = x;
        npf7[d] = cnt;
    }
}

static inline int distinct5(int a, int b, int c, int d, int p) {
    /* Distinct residues of {0, a, b, c, d} mod p */
    int r[5];
    r[0] = 0;
    r[1] = a % p;
    r[2] = b % p;
    r[3] = c % p;
    r[4] = d % p;
    int cnt = 1;
    for (int i = 1; i < 5; i++) {
        int dup = 0;
        for (int j = 0; j < i; j++) {
            if (r[i] == r[j]) { dup = 1; break; }
        }
        if (!dup) cnt++;
    }
    return cnt;
}

static inline double f5_local_small(int j1, int j2, int j3, int h, int p) {
    int nu_h = (h % p == 0) ? 1 : 2;
    int nu = distinct5(j1, j2, j3, h, p);
    if (nu >= p) return 0.0;
    double dp = (double)p;
    double pm1 = dp - 1.0;
    return (dp * dp * dp * (dp - (double)nu)) / (pm1 * pm1 * pm1 * (dp - (double)nu_h));
}

static double S2_val(int d) {
    if (d % 2 != 0) return 0.0;
    double val = 2.0 * C2_val;
    int x = d;
    while (x % 2 == 0) x /= 2;
    for (int p = 3; p * p <= x; p += 2) {
        if (x % p == 0) {
            val *= (double)(p - 1) / (double)(p - 2);
            while (x % p == 0) x /= p;
        }
    }
    if (x > 1) val *= (double)(x - 1) / (double)(x - 2);
    return val;
}

static double Sigma3_val(int h) {
    double base = 2.0 * K3_5;
    for (int idx = 0; idx < npf7[h]; idx++) {
        double p = (double)pf7[h][idx];
        base *= ((p - 2.0) * (p - 2.0)) / ((p - 1.0) * (p - 3.0));
    }
    if (h % 5 == 0) base *= (3.0 * 3.0) / (4.0 * 2.0);
    double sum = 0.0;
    for (int j = 2; j < h; j += 2) {
        /* p = 3 */
        double f3;
        if (h % 3 == 0) {
            f3 = (j % 3 == 0) ? 1.5 : 0.75;
        } else {
            f3 = (j % 3 == 0 || (h - j) % 3 == 0) ? 1.5 : 0.0;
        }
        if (f3 == 0.0) continue;
        double w = base * f3;
        /* p = 5 */
        if (h % 5 == 0) {
            if (j % 5 == 0) w *= 4.0 / 3.0;
        } else {
            if (j % 5 == 0 || (h - j) % 5 == 0) w *= 3.0 / 2.0;
        }
        /* primes >= 7 dividing j or h-j */
        int plist[6];
        int np = 0;
        for (int k = 0; k < npf7[j]; k++) plist[np++] = pf7[j][k];
        for (int k = 0; k < npf7[h - j]; k++) {
            int p = pf7[h - j][k];
            int dup = 0;
            for (int m = 0; m < np; m++) if (plist[m] == p) { dup = 1; break; }
            if (!dup) plist[np++] = p;
        }
        for (int k = 0; k < np; k++) {
            double p = (double)plist[k];
            if (h % plist[k] == 0) {
                /* j divisible by p since h and j or h-j divisible */
                w *= (p - 1.0) / (p - 2.0);
            } else {
                w *= (p - 2.0) / (p - 3.0);
            }
        }
        sum += w;
    }
    return sum;
}

static double res_6S5[H_MAX + 1];
static double res_S3[H_MAX + 1];
static double res_R2[H_MAX + 1];

typedef struct {
    int tid;
    int nthreads;
} WorkerArg;

static void *worker(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    for (int h = 10 + 2 * wa->tid; h <= H_MAX; h += 2 * wa->nthreads) {
        /* Base product for p >= 7 assuming nu_p = 5 if p nmid h, nu_p = 4 if p | h */
        double base = 8.0 * K5_7;
        for (int idx = 0; idx < npf7[h]; idx++) {
            double p = (double)pf7[h][idx];
            /* ratio of (p-4)/(p-1)^4 to (p-5)/((p-1)^3(p-2)) = (p-4)(p-2)/((p-1)(p-5)) */
            base *= ((p - 4.0) * (p - 2.0)) / ((p - 1.0) * (p - 5.0));
        }

        double sum = 0.0;
        for (int j1 = 2; j1 < h; j1 += 2) {
            for (int j2 = j1 + 2; j2 < h; j2 += 2) {
                int d12 = j2 - j1;
                for (int j3 = j2 + 2; j3 < h; j3 += 2) {
                    double f3 = f5_local_small(j1, j2, j3, h, 3);
                    if (f3 == 0.0) continue;
                    double f5 = f5_local_small(j1, j2, j3, h, 5);
                    if (f5 == 0.0) continue;
                    double w = base * f3 * f5;

                    /* Collect distinct primes p >= 7 dividing any of the 9 non-h diffs */
                    int diffs[9] = {j1, j2, j3, h - j1, h - j2, h - j3, d12, j3 - j1, j3 - j2};
                    int plist[18];
                    int np = 0;
                    for (int di = 0; di < 9; di++) {
                        int d = diffs[di];
                        for (int k = 0; k < npf7[d]; k++) {
                            int p = pf7[d][k];
                            int dup = 0;
                            for (int m = 0; m < np; m++) {
                                if (plist[m] == p) { dup = 1; break; }
                            }
                            if (!dup) plist[np++] = p;
                        }
                    }
                    for (int k = 0; k < np; k++) {
                        int p = plist[k];
                        int nu = distinct5(j1, j2, j3, h, p);
                        double dp = (double)p;
                        if (h % p == 0) {
                            /* default was nu = 4 */
                            w *= (dp - (double)nu) / (dp - 4.0);
                        } else {
                            /* default was nu = 5 */
                            w *= (dp - (double)nu) / (dp - 5.0);
                        }
                    }
                    sum += w;
                }
            }
        }
        /* sum is over ordered j1 < j2 < j3, so Sigma_5(h) = sum, and 6*Sigma_5(h) = 6*sum */
        res_6S5[h] = 6.0 * sum;
        res_S3[h] = Sigma3_val(h);
    }
    return NULL;
}

int main(void) {
    init_sieve();
    /* Standalone direct prime-product cross-check at h=12 and h=30 over primes <= 10000 */
    double brute_vals[2] = {0.0, 0.0};
    {
        int test_hs[2] = {12, 30};
        for (int ti = 0; ti < 2; ti++) {
            int h = test_hs[ti];
            double brute = 0.0;
            for (int j1 = 2; j1 < h; j1 += 2) {
                for (int j2 = j1 + 2; j2 < h; j2 += 2) {
                    for (int j3 = j2 + 2; j3 < h; j3 += 2) {
                        double prod = 8.0;
                        for (int pi = 1; pi < n_primes && primes_list[pi] <= 10000; pi++) {
                            int p = primes_list[pi];
                            int nu_h = (h % p == 0) ? 1 : 2;
                            int vals[5] = {0, j1 % p, j2 % p, j3 % p, h % p};
                            int nu = 0;
                            for (int a = 0; a < 5; a++) {
                                int seen = 0;
                                for (int b = 0; b < a; b++) {
                                    if (vals[a] == vals[b]) { seen = 1; break; }
                                }
                                if (!seen) nu++;
                            }
                            if (nu >= p) { prod = 0.0; break; }
                            double dp = (double)p;
                            double pm1 = dp - 1.0;
                            prod *= (dp * dp * dp * (dp - (double)nu)) / (pm1 * pm1 * pm1 * (dp - (double)nu_h));
                        }
                        brute += prod;
                    }
                }
            }
            brute_vals[ti] = 6.0 * brute;
            printf("Direct prime-product check (P<=10000) 6*Sigma5(%d) = %.6f\n", h, brute_vals[ti]);
        }
    }

    int nthreads = 8;
    pthread_t th[8];
    WorkerArg args[8];
    for (int t = 0; t < nthreads; t++) {
        args[t].tid = t;
        args[t].nthreads = nthreads;
        pthread_create(&th[t], NULL, worker, &args[t]);
    }
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);

    /* Compute R2(h) */
    double s2_arr[H_MAX + 1];
    for (int d = 1; d <= H_MAX; d++) s2_arr[d] = S2_val(d);
    for (int h = 10; h <= H_MAX; h += 2) {
        double r2 = 0.0;
        for (int d = 2; d < h; d += 2) r2 += (double)(h - d) * s2_arr[d];
        res_R2[h] = 2.0 * r2 - (double)h * (double)h;
    }

    printf("Fast check 6*Sigma5(12) = %.6f (rel_diff=%.2e), 6*Sigma5(30) = %.6f (rel_diff=%.2e)\n",
           res_6S5[12], fabs(res_6S5[12] - brute_vals[0]) / brute_vals[0],
           res_6S5[30], fabs(res_6S5[30] - brute_vals[1]) / brute_vals[1]);
    if (fabs(res_6S5[12] - brute_vals[0]) / brute_vals[0] > 2e-4 ||
        fabs(res_6S5[30] - brute_vals[1]) / brute_vals[1] > 2e-4) {
        fprintf(stderr, "ERROR: brute-force cross-check tolerance exceeded!\n");
        return 1;
    }

    double CMS = -(0.57721566490153286 + log(2.0 * M_PI));
    double target_global = 3.0 + 6.0 * CMS; /* -11.490556 */
    printf("\nTarget global constant 3 + 6*C_MS = %.6f\n", target_global);

    /* Windowed global ratio and pointwise reduction ratio */
    int bands[4][2] = {{60, 140}, {142, 220}, {222, 300}, {302, 360}};
    for (int b = 0; b < 4; b++) {
        double sum_q = 0.0, max_red = 0.0, max_cum = 0.0;
        int cnt = 0;
        for (int h = bands[b][0]; h <= bands[b][1]; h += 2) {
            double dh = (double)h;
            double q = (res_6S5[h] - dh * dh * dh + 6.0 * dh * dh * log(dh)) / (dh * dh);
            sum_q += q;
            double pred = 3.0 * dh * dh * res_S3[h] - 2.0 * dh * dh * dh + 3.0 * dh * res_R2[h];
            double red_err = fabs(res_6S5[h] - pred) / pow(dh, 1.5);
            double cum_err = fabs(res_6S5[h] - pow(res_S3[h], 3.0) - 3.0 * dh * res_R2[h]) / pow(dh, 1.5);
            if (red_err > max_red) max_red = red_err;
            if (cum_err > max_cum) max_cum = cum_err;
            cnt++;
        }
        printf("Band [%3d,%3d]: mean_q=%+.4f (diff=%+.4f), max|red|/h^1.5=%.4f, max|cum|/h^1.5=%.4f\n",
               bands[b][0], bands[b][1], sum_q / cnt, sum_q / cnt - target_global, max_red, max_cum);
    }

    /* Residue-class shifts for M=6, 10, 14 on [150, 360] */
    int mods[3] = {6, 10, 14};
    double delta6[6] = {0.0, 0.0, 0.626085, 0.0, -0.626085, 0.0};
    double delta10[10] = {0.0, 0.0, 0.543324, 0.0, -0.184755, 0.0, 0.184755, 0.0, -0.543324, 0.0};
    double delta14[14] = {0.0, 0.0, 0.180637, 0.0, 0.132798, 0.0, 0.313435, 0.0, -0.313435, 0.0, -0.132798, 0.0, -0.180637, 0.0};
    double *deltas[3] = {delta6, delta10, delta14};
    for (int mi = 0; mi < 3; mi++) {
        int M = mods[mi];
        double sum_all = 0.0; int cnt_all = 0;
        double sum_r[14] = {0}; int cnt_r[14] = {0};
        for (int h = 150; h <= H_MAX; h += 2) {
            double dh = (double)h;
            double q = (res_6S5[h] - dh * dh * dh + 6.0 * dh * dh * log(dh)) / (dh * dh);
            sum_all += q; cnt_all++;
            sum_r[h % M] += q; cnt_r[h % M]++;
        }
        double mean_all = sum_all / cnt_all;
        printf("\nM=%d residue shifts on [150,%d] (emp vs 3*Delta_M*(r)):\n", M, H_MAX);
        for (int r = 0; r < M; r += 2) {
            double emp = sum_r[r] / cnt_r[r] - mean_all;
            double pred = 3.0 * deltas[mi][r];
            printf("  r=%2d: emp=%+.4f, 3*Delta=%+.4f (diff=%+.4f)\n", r, emp, pred, emp - pred);
        }
    }
    return 0;
}
