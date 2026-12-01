/*
 * explore_sigma4_and_extremal.c
 *
 * Fast multi-threaded exploration of:
 *   Part A: Exact Riesz-mean evaluation of Delta_{P_k}^*(2) for p_k = 3, 5, 7, 11, 13, 17
 *           using Y = 4,000,000 (>> P_5 = 30,030 and > P_6 = 510,510), plus comparison to
 *           P_k / phi(P_k) - 2 ~ e^gamma * log(p_k).
 *   Part B: Exact conditional 4-point singular series Sigma_4(h) = A_4(h)/S_2(h) for ALL
 *           even h in [6, 1200], testing:
 *             (1) (2*Sigma_4(h) - [h^2 - 3*h*log(h) + (1 + 3*C_MS)*h]) / h  vs  2 * Delta_M^*(r),
 *             (2) Conditional 2nd factorial cumulant D_2(h) = 2*Sigma_4(h) - Sigma_3(h)^2
 *                 vs -h*log(h) + (1 + C_MS)*h + c_2*(log h)^2 + (c_1 + b_1*Delta_M^*(r))*log(h)!
 *
 * Build:
 *   cc -O3 -Wall -Wextra -Wconversion -Werror -pthread explore_sigma4_and_extremal.c -lm -o explore_sigma4_and_extremal
 */

#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define HMAX4 1200
#define Y_RIESZ 4000000
#define PRIME_LIMIT 5000000
#define NTHREADS 16

static const double EULER_GAMMA = 0.57721566490153286060651209;
static const double PI_VAL      = 3.14159265358979323846264338;

static uint32_t *g_primes = NULL;
static size_t g_nprimes = 0;

static double g_K3_5 = 0.0; /* prod_{p>=5} p(p-3)/((p-1)(p-2)) */
static double g_K4_5 = 0.0; /* prod_{p>=5} p^2(p-4)/((p-1)^2(p-2)) */

/* For Part B: prime factor lists >= 5 up to HMAX4 */
static uint32_t g_pf5[HMAX4 + 1][8];
static uint8_t  g_npf5[HMAX4 + 1];

static double g_sig3[HMAX4 / 2 + 1];
static double g_sig4_2[HMAX4 / 2 + 1];

static void sieve_primes(uint32_t limit) {
    uint8_t *comp = (uint8_t *)calloc((size_t)limit + 1U, sizeof(uint8_t));
    if (!comp) exit(1);
    uint32_t sq = (uint32_t)sqrt((double)limit) + 1U;
    for (uint32_t i = 2U; i <= sq; ++i) {
        if (!comp[i]) {
            for (uint32_t j = i * i; j <= limit; j += i) comp[j] = 1U;
        }
    }
    size_t cnt = 0;
    for (uint32_t i = 2U; i <= limit; ++i) if (!comp[i]) ++cnt;
    g_primes = (uint32_t *)malloc(cnt * sizeof(uint32_t));
    if (!g_primes) exit(1);
    size_t idx = 0;
    for (uint32_t i = 2U; i <= limit; ++i) if (!comp[i]) g_primes[idx++] = i;
    g_nprimes = cnt;
    free(comp);
}

static void run_part_a(void) {
    printf("==========================================================================\n");
    printf("PART A: High-Precision Riesz-Mean Evaluation of Delta_{P_k}^*(2) (Y=%d)\n", Y_RIESZ);
    printf("==========================================================================\n");

    double C2 = 1.0;
    double last_p = 3.0;
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p < 3U) continue;
        double dp = (double)p;
        C2 *= 1.0 - 1.0 / ((dp - 1.0) * (dp - 1.0));
        last_p = dp;
    }
    double lp = log(last_p);
    C2 *= exp(-1.0 / (last_p * lp) * (1.0 - 1.0 / lp));

    double *s2 = (double *)calloc((size_t)Y_RIESZ + 1U, sizeof(double));
    double *cur = (double *)calloc((size_t)Y_RIESZ + 1U, sizeof(double));
    if (!s2 || !cur) exit(1);

    for (uint32_t j = 2U; j <= (uint32_t)Y_RIESZ; j += 2U) s2[j] = 2.0 * C2;
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p < 3U || p > (uint32_t)Y_RIESZ) continue;
        double fac = (double)(p - 1U) / (double)(p - 2U);
        for (uint32_t m = 2U * p; m <= (uint32_t)Y_RIESZ; m += 2U * p) s2[m] *= fac;
    }

    /* Initialize cur = s2 adjusted for p = 3 */
    for (uint32_t j = 2U; j <= (uint32_t)Y_RIESZ; j += 2U) {
        uint32_t r3 = j % 3U;
        if (r3 == 0U) cur[j] = s2[j];
        else if (r3 == 2U) cur[j] = 2.0 * s2[j];
        else cur[j] = 0.0;
    }

    uint32_t targets[] = {3U, 5U, 7U, 11U, 13U, 17U, 19U};
    size_t n_tgt = sizeof(targets) / sizeof(targets[0]);
    size_t ti = 0;

    printf("  %4s | %10s | %12s | %12s | %12s | %14s | %14s\n",
           "p_k", "P_k", "P_k/phi-2", "Delta(Y/2)", "Delta(Y)", "Delta - (P/phi-2)", "diff(Y, Y/2)");

    double ratio = 2.0; /* p=2 */
    uint64_t P_cur = 2ULL;

    for (size_t i = 0; i < g_nprimes && ti < n_tgt; ++i) {
        uint32_t p = g_primes[i];
        if (p < 3U) continue;
        ratio *= (double)p / (double)(p - 1U);
        P_cur *= (uint64_t)p;

        if (p > 3U) {
            double dp = (double)p;
            double r_hit = (dp - 1.0) / (dp - 2.0);
            double r_gen = ((dp - 1.0) * (dp - 3.0)) / ((dp - 2.0) * (dp - 2.0));
            double undo_gen = 1.0 / r_gen;
            double hit_over_gen = r_hit / r_gen;
            for (uint32_t j = 2U; j <= (uint32_t)Y_RIESZ; j += 2U) cur[j] *= r_gen;
            for (uint32_t j = 2U * p; j <= (uint32_t)Y_RIESZ; j += 2U * p) cur[j] *= undo_gen;
            for (uint32_t j = 2U; j <= (uint32_t)Y_RIESZ; j += 2U * p) cur[j] *= hit_over_gen;
        }

        if (p == targets[ti]) {
            double sum_full = 0.0;
            double sum_half = 0.0;
            uint32_t Yh = (uint32_t)(Y_RIESZ / 2);
            for (uint32_t j = 2U; j <= (uint32_t)Y_RIESZ; j += 2U) {
                double d = cur[j] - s2[j];
                sum_full += 2.0 * (double)((uint32_t)Y_RIESZ - j) / (double)Y_RIESZ * d;
                if (j <= Yh) {
                    sum_half += 2.0 * (double)(Yh - j) / (double)Yh * d;
                }
            }
            printf("  %4u | %10llu | %+12.6f | %+12.6f | %+12.6f | %+17.6f | %+14.6f\n",
                   p, (unsigned long long)P_cur, ratio - 2.0, sum_half, sum_full,
                   sum_full - (ratio - 2.0), sum_full - sum_half);
            ++ti;
        }
    }

    free(s2);
    free(cur);
}

typedef struct {
    int tid;
} arg4_t;

static void *worker_part_b(void *arg) {
    arg4_t *a = (arg4_t *)arg;
    int tid = a->tid;

    for (uint32_t idx = 3U + (uint32_t)tid; idx <= (uint32_t)(HMAX4 / 2); idx += (uint32_t)NTHREADS) {
        uint32_t h = 2U * idx;
        uint32_t hm3 = h % 3U;
        uint8_t nhp = g_npf5[h];
        const uint32_t *hp = g_pf5[h];

        /* 1. Compute Sigma_3(h) */
        double base3 = 2.0 * g_K3_5;
        for (uint8_t i = 0; i < nhp; ++i) {
            double dp = (double)hp[i];
            base3 *= ((dp - 2.0) * (dp - 2.0)) / ((dp - 1.0) * (dp - 3.0));
        }
        double s3 = 0.0;
        for (uint32_t j = 2U; j < h; j += 2U) {
            double f3;
            if (hm3 == 0U) {
                f3 = (j % 3U == 0U) ? 1.5 : 0.75;
            } else {
                uint32_t jm3 = j % 3U;
                if (jm3 == 0U || jm3 == hm3) f3 = 1.5;
                else continue;
            }
            double prod = f3;
            for (uint8_t k = 0; k < g_npf5[j]; ++k) {
                uint32_t p = g_pf5[j][k];
                double dp = (double)p;
                prod *= (h % p == 0U) ? ((dp - 1.0) / (dp - 2.0)) : ((dp - 2.0) / (dp - 3.0));
            }
            uint32_t hj = h - j;
            for (uint8_t k = 0; k < g_npf5[hj]; ++k) {
                uint32_t p = g_pf5[hj][k];
                if (h % p != 0U) {
                    double dp = (double)p;
                    prod *= (dp - 2.0) / (dp - 3.0);
                }
            }
            s3 += prod;
        }
        g_sig3[idx] = base3 * s3;

        /* 2. Compute 2 * Sigma_4(h) */
        double base4 = 4.0 * g_K4_5;
        for (uint8_t i = 0; i < nhp; ++i) {
            double dp = (double)hp[i];
            base4 *= (dp - 2.0) / (dp - 1.0);
        }

        /* Precompute g4_single[j] = prod_{p|j, p>=5} (p-3)/(p-4) ?
         * Wait: careful! If p divides TWO of {j1, j2, h, h-j1, h-j2, j2-j1} then nu4 drops by 2, not 1!
         * Collect distinct primes in small stack array ps[32] (at most ~15 primes for h <= 1200). */
        double tot4 = 0.0;
        for (uint32_t j1 = 2U; j1 < h - 2U; j1 += 2U) {
            uint32_t j1m3 = j1 % 3U;
            if (hm3 != 0U && j1m3 != 0U && j1m3 != hm3) continue;
            uint32_t hj1 = h - j1;

            /* Build base prime list from h, j1, h-j1 */
            uint32_t base_ps[24];
            int n_base = 0;
            for (uint8_t k = 0; k < nhp; ++k) base_ps[n_base++] = hp[k];
            for (uint8_t k = 0; k < g_npf5[j1]; ++k) {
                uint32_t p = g_pf5[j1][k];
                int dup = 0;
                for (int u = 0; u < n_base; ++u) if (base_ps[u] == p) { dup = 1; break; }
                if (!dup) base_ps[n_base++] = p;
            }
            for (uint8_t k = 0; k < g_npf5[hj1]; ++k) {
                uint32_t p = g_pf5[hj1][k];
                int dup = 0;
                for (int u = 0; u < n_base; ++u) if (base_ps[u] == p) { dup = 1; break; }
                if (!dup) base_ps[n_base++] = p;
            }

            for (uint32_t j2 = j1 + 2U; j2 < h; j2 += 2U) {
                uint32_t j2m3 = j2 % 3U;
                double f3;
                if (hm3 == 0U) {
                    if (j1m3 == 0U && j2m3 == 0U) f3 = 2.25;
                    else if (j1m3 == 0U || j2m3 == 0U || j1m3 == j2m3) f3 = 1.125;
                    else continue;
                } else {
                    if (j2m3 != 0U && j2m3 != hm3) continue;
                    f3 = 2.25;
                }

                uint32_t ps[36];
                int nps = n_base;
                for (int u = 0; u < n_base; ++u) ps[u] = base_ps[u];

                uint32_t d1 = j2;
                uint32_t d2 = h - j2;
                uint32_t d3 = j2 - j1;
                const uint32_t arr_d[3] = {d1, d2, d3};
                for (int t = 0; t < 3; ++t) {
                    uint32_t val = arr_d[t];
                    for (uint8_t k = 0; k < g_npf5[val]; ++k) {
                        uint32_t p = g_pf5[val][k];
                        int dup = 0;
                        for (int u = 0; u < nps; ++u) if (ps[u] == p) { dup = 1; break; }
                        if (!dup) ps[nps++] = p;
                    }
                }

                double prod = f3;
                for (int u = 0; u < nps; ++u) {
                    uint32_t p = ps[u];
                    uint32_t r1 = j1 % p;
                    uint32_t r2 = j2 % p;
                    uint32_t rh = h % p;
                    uint32_t nu4 = 1U;
                    if (r1 != 0U) ++nu4;
                    if (r2 != 0U && r2 != r1) ++nu4;
                    if (rh != 0U && rh != r1 && rh != r2) ++nu4;
                    prod *= (double)(p - nu4) / (double)(p - 4U);
                }
                tot4 += prod;
            }
        }
        g_sig4_2[idx] = 2.0 * base4 * tot4;
    }
    return NULL;
}

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    sieve_primes(PRIME_LIMIT);

    double log_k3 = 0.0, log_k4 = 0.0, last_p = 5.0;
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p < 5U) continue;
        double dp = (double)p;
        log_k3 += log((dp * (dp - 3.0)) / ((dp - 1.0) * (dp - 2.0)));
        log_k4 += log((dp * dp * (dp - 4.0)) / ((dp - 1.0) * (dp - 1.0) * (dp - 2.0)));
        last_p = dp;
    }
    double lp = log(last_p);
    g_K3_5 = exp(log_k3 - 2.0 / (last_p * lp) * (1.0 - 1.0 / lp));
    g_K4_5 = exp(log_k4 - 5.0 / (last_p * lp) * (1.0 - 1.0 / lp));

    run_part_a();

    /* Initialize prime factor tables for Part B */
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p < 5U) continue;
        if (p > (uint32_t)HMAX4) break;
        for (uint32_t m = p; m <= (uint32_t)HMAX4; m += p) {
            g_pf5[m][g_npf5[m]++] = p;
        }
    }

    pthread_t th[NTHREADS];
    arg4_t args[NTHREADS];
    for (int i = 0; i < NTHREADS; ++i) {
        args[i].tid = i;
        pthread_create(&th[i], NULL, worker_part_b, &args[i]);
    }
    for (int i = 0; i < NTHREADS; ++i) pthread_join(th[i], NULL);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);

    const double C_MS = -(EULER_GAMMA + log(2.0 * PI_VAL));

    printf("\n==========================================================================\n");
    printf("PART B: Exact Conditional 4-Point Singular Series Sigma_4(h) (h <= %d, %.2fs)\n",
           HMAX4, elapsed);
    printf("==========================================================================\n");

    /* B1: Test global asymptotic of 2*Sigma_4(h) and D_2(h) = 2*Sigma_4(h) - Sigma_3(h)^2 */
    /* Also compute EXACT R_2(h) = sum_{1 <= j1 != j2 < h} (S_2(|j2 - j1|) - 1) = 2*sum_{d=1}^{h-1}(h-d)*(S_2(d)-1) */
    double C2_loc = 1.0;
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p < 3U) continue;
        double dp = (double)p;
        C2_loc *= 1.0 - 1.0 / ((dp - 1.0) * (dp - 1.0));
    }
    C2_loc *= exp(-1.0 / (last_p * lp) * (1.0 - 1.0 / lp));
    double s2_small[HMAX4 + 1];
    for (uint32_t d = 0U; d <= (uint32_t)HMAX4; ++d) s2_small[d] = (d > 0U && (d & 1U) == 0U) ? (2.0 * C2_loc) : 0.0;
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p < 3U) continue;
        if (p > (uint32_t)HMAX4) break;
        double fac = (double)(p - 1U) / (double)(p - 2U);
        for (uint32_t m = 2U * p; m <= (uint32_t)HMAX4; m += 2U * p) s2_small[m] *= fac;
    }
    double R2_exact[HMAX4 / 2 + 1];
    for (uint32_t h = 6U; h <= (uint32_t)HMAX4; h += 2U) {
        double r2 = 0.0;
        for (uint32_t d = 1U; d < h; ++d) {
            r2 += 2.0 * (double)(h - d) * (s2_small[d] - 1.0);
        }
        /* Wait: notice sum_{1<=j1!=j2<h} 1 = (h-1)(h-2), whereas h^2 in 2*Sigma_4 vs Sigma_3^2:
         * Let's keep exact R2(h) = sum_{1<=j1!=j2<h} (S_2(|j2-j1|) - 1) + (h-1)*(h-2) - (h-1)^2 = ...
         * Actually exact unconditioned pair sum over 1<=j1!=j2<=h-1 is sum S_2(|j2-j1|) - (h-1)^2!
         * Let's store exact R2_sum(h) = 2*sum_{d=1}^{h-1}(h-d)*(S_2(d) - 1) - (h - 1) (= sum_{1<=j1!=j2<h} S_2 - (h-1)^2)?
         * Let's just store exact R2_raw(h) = 2*sum_{d=1}^{h-1}(h-d)*(S_2(d)-1) (recall MS eq. 47:
         *   2*sum_{d=1}^{h}(h-d)*S_2(d) = h^2 - h*log h + (1+C_MS)*h =>
         *   2*sum_{d=1}^{h-1}(h-d)*(S_2(d)-1) = 2*sum(h-d)S_2(d) - h(h-1) = -h*log h + (2+C_MS)*h !!).
         * Subtract h to get R2_MS(h) = 2*sum_{d=1}^{h-1}(h-d)*S_2(d) - h^2 ~ -h*log h + (1+C_MS)*h! */
        R2_exact[h / 2U] = r2 - (double)h;
    }

    printf("[B1] Global Asymptotic of D_2(h) := 2*Sigma_4(h) - Sigma_3(h)^2 AND EXACT D_2(h) - R_2(h):\n");
    printf("     Compare D_2(h) - R_2(h) against c2*(log h)^2 + c1*log(h) + c0:\n");
    uint32_t bands[][2] = {{200U, 400U}, {400U, 600U}, {600U, 800U}, {800U, 1000U}, {1000U, 1200U}};
    for (size_t b = 0; b < 5U; ++b) {
        double s_div_h = 0.0, s_s4_div_h = 0.0, s_ex_l2 = 0.0;
        int cnt = 0;
        for (uint32_t h = bands[b][0]; h <= bands[b][1]; h += 2U) {
            double dh = (double)h;
            double lh = log(dh);
            double s3 = g_sig3[h / 2U];
            double s4 = g_sig4_2[h / 2U];
            double d2 = s4 - s3 * s3;
            double ex_rem = d2 - R2_exact[h / 2U];
            s_div_h += (d2 + dh * lh) / dh;
            s_ex_l2 += ex_rem / (lh * lh);
            s_s4_div_h += (s4 - dh * dh + 3.0 * dh * lh) / dh;
            ++cnt;
        }
        printf("     h in [%4u,%4u]: (D2+h log h)/h = %+.5f | (D2-R2_ex)/(log h)^2 = %+.5f | (2Sig4-h^2+3h log h)/h = %+.5f\n",
               bands[b][0], bands[b][1], s_div_h / cnt, s_ex_l2 / cnt, s_s4_div_h / cnt);
    }

    /* Fit D2(h) - R2_exact(h) = a * (log h)^2 + b * log(h) + c on h in [300, 1200] via OLS */
    double XTX[3][3] = {{0}}, XTY[3] = {0};
    for (uint32_t h = 300U; h <= (uint32_t)HMAX4; h += 2U) {
        double dh = (double)h;
        double lh = log(dh);
        double d2 = g_sig4_2[h / 2U] - g_sig3[h / 2U] * g_sig3[h / 2U];
        double rem = d2 - R2_exact[h / 2U];
        double phi[3] = {lh * lh, lh, 1.0};
        for (int i = 0; i < 3; ++i) {
            XTY[i] += phi[i] * rem;
            for (int j = 0; j < 3; ++j) XTX[i][j] += phi[i] * phi[j];
        }
    }
    double M3[3][4];
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) M3[i][j] = XTX[i][j];
        M3[i][3] = XTY[i];
    }
    for (int p = 0; p < 3; ++p) {
        double piv = M3[p][p];
        for (int j = p; j < 4; ++j) M3[p][j] /= piv;
        for (int i = 0; i < 3; ++i) {
            if (i == p) continue;
            double f = M3[i][p];
            for (int j = p; j < 4; ++j) M3[i][j] -= f * M3[p][j];
        }
    }
    printf("     OLS fit on [300,1200]: (D2 - R2_exact) ~= %+.5f*(log h)^2 %+.5f*log(h) %+.5f\n",
           M3[0][3], M3[1][3], M3[2][3]);

    /* Also check (D2 - R2_exact) residue-class dependence mod 6 and 10! */
    printf("\n[B2b] Exact (D2(h) - R2_exact(h)) / log(h) residue-class shifts on [400, %d]:\n", HMAX4);
    for (uint32_t M = 6U; M <= 10U; M += 4U) {
        double b0 = 0.0; int c0 = 0;
        for (uint32_t h = 400U; h <= (uint32_t)HMAX4; h += 2U) if (h % M == 0U) {
            b0 += (g_sig4_2[h/2U] - g_sig3[h/2U]*g_sig3[h/2U] - R2_exact[h/2U]) / log((double)h);
            ++c0;
        }
        b0 /= c0;
        printf("  M=%2u: ", M);
        for (uint32_t r = 0U; r < M; r += 2U) {
            double s = 0.0, s3r = 0.0; int c = 0;
            for (uint32_t h = 400U; h <= (uint32_t)HMAX4; h += 2U) if (h % M == r) {
                s += (g_sig4_2[h/2U] - g_sig3[h/2U]*g_sig3[h/2U] - R2_exact[h/2U]) / log((double)h);
                s3r += g_sig3[h/2U] - ((double)h - log((double)h) + C_MS);
                ++c;
            }
            printf("r=%u: %+.4f (R_S3=%+.4f, ratio=%+.3f) | ", r, s/c - b0, s3r/c,
                   (fabs(s3r/c) > 0.05) ? ((s/c - b0)/(s3r/c)) : 0.0);
        }
        printf("\n");
    }

    /* B2: Test residue-class average of (2*Sigma_4(h) - [h^2 - 3*h*log(h) + (1+3*C_MS)*h]) / h vs 2*Delta_M^*(r),
     *     AND residue-class average of rem_D2(h) / log(h) vs Delta_M^*(r)! */
    printf("\n[B2] Residue-Class Structure of 2*Sigma_4(h) and D_2(h) on h in [400, %d]:\n", HMAX4);
    uint32_t mods[] = {6U, 10U, 14U};
    for (size_t mi = 0; mi < 3U; ++mi) {
        uint32_t M = mods[mi];
        printf("  --- Modulus M = %u ---\n", M);
        /* Compute r=0 baseline for rem_D2 / log(h) */
        double base_d2_l = 0.0, base_s4_h = 0.0;
        int cnt0 = 0;
        for (uint32_t h = 400U; h <= (uint32_t)HMAX4; h += 2U) {
            if (h % M != 0U) continue;
            double dh = (double)h, lh = log(dh);
            double s3 = g_sig3[h / 2U], s4 = g_sig4_2[h / 2U];
            double rem_d2 = (s4 - s3 * s3) - (-dh * lh + (1.0 + C_MS) * dh);
            double rem_s4_h = (s4 - (dh * dh - 3.0 * dh * lh + (1.0 + 3.0 * C_MS) * dh)) / dh;
            base_d2_l += rem_d2 / lh;
            base_s4_h += rem_s4_h;
            ++cnt0;
        }
        base_d2_l /= cnt0;
        base_s4_h /= cnt0;

        printf("    %3s | %12s | %14s | %14s | %14s\n",
               "r", "mean(R_S3)", "2*mean(R_S3)", "rel(2S4)/h", "rel(D2)/log h");
        for (uint32_t r = 0U; r < M; r += 2U) {
            double s_r3 = 0.0, s_s4_h = 0.0, s_d2_l = 0.0;
            int cnt = 0;
            for (uint32_t h = 400U; h <= (uint32_t)HMAX4; h += 2U) {
                if (h % M != r) continue;
                double dh = (double)h, lh = log(dh);
                double s3 = g_sig3[h / 2U], s4 = g_sig4_2[h / 2U];
                s_r3 += s3 - (dh - lh + C_MS);
                s_s4_h += (s4 - (dh * dh - 3.0 * dh * lh + (1.0 + 3.0 * C_MS) * dh)) / dh;
                s_d2_l += ((s4 - s3 * s3) - (-dh * lh + (1.0 + C_MS) * dh)) / lh;
                ++cnt;
            }
            printf("    %3u | %+12.6f | %+14.6f | %+14.6f | %+14.6f\n",
                   r, s_r3 / cnt, 2.0 * s_r3 / cnt,
                   (s_s4_h / cnt) - base_s4_h, (s_d2_l / cnt) - base_d2_l);
        }
    }

    free(g_primes);
    return 0;
}
