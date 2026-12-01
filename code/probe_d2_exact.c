/*
 * probe_d2_exact.c
 *
 * Ultra-fast probe of U_2(h) = D_2(h) - R_2(h) and W_2(h) = U_2(h) - (Sigma_3(h) - h)^2
 * across wide log-scales h from 200 up to 16,000 (selected residue-balanced blocks of 60 even h
 * at each dyadic scale) to pin down exact coefficients of (log h)^2, log h, and Delta_M^*(r)*log h!
 */

#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define MAX_H 16200
#define PRIME_LIMIT 2000000
#define NTHREADS 16

static const double EULER_GAMMA = 0.57721566490153286060651209;
static const double PI_VAL      = 3.14159265358979323846264338;

static uint32_t *g_primes = NULL;
static size_t g_nprimes = 0;
static double g_C2 = 0.0, g_K3_5 = 0.0, g_K4_5 = 0.0;

static uint32_t g_pf5[MAX_H + 1][8];
static uint8_t  g_npf5[MAX_H + 1];
static double   g_s2[MAX_H + 1];

/* Job list of specific even h values */
static uint32_t g_jobs[2048];
static int g_njobs = 0;
static double g_res_s3[2048], g_res_s42[2048], g_res_R2[2048];

static void sieve_primes(uint32_t limit) {
    uint8_t *comp = (uint8_t *)calloc((size_t)limit + 1U, sizeof(uint8_t));
    if (!comp) exit(1);
    uint32_t sq = (uint32_t)sqrt((double)limit) + 1U;
    for (uint32_t i = 2U; i <= sq; ++i)
        if (!comp[i]) for (uint32_t j = i * i; j <= limit; j += i) comp[j] = 1U;
    size_t cnt = 0;
    for (uint32_t i = 2U; i <= limit; ++i) if (!comp[i]) ++cnt;
    g_primes = (uint32_t *)malloc(cnt * sizeof(uint32_t));
    size_t idx = 0;
    for (uint32_t i = 2U; i <= limit; ++i) if (!comp[i]) g_primes[idx++] = i;
    g_nprimes = cnt;
    free(comp);
}

typedef struct { int tid; } arg_t;

static void *worker(void *arg) {
    int tid = ((arg_t *)arg)->tid;
    for (int ji = tid; ji < g_njobs; ji += NTHREADS) {
        uint32_t h = g_jobs[ji];
        uint32_t hm3 = h % 3U;
        uint8_t nhp = g_npf5[h];
        uint32_t *hp = g_pf5[h];

        /* R_2(h) */
        double sum_hd = 0.0;
        for (uint32_t d = 2U; d < h; d += 2U) sum_hd += (double)(h - d) * g_s2[d];
        g_res_R2[ji] = 2.0 * sum_hd - (double)h * (double)h;

        /* Sigma_3(h) */
        double base3 = 2.0 * g_K3_5;
        for (uint8_t i = 0; i < nhp; ++i) {
            double dp = (double)hp[i];
            base3 *= ((dp - 2.0) * (dp - 2.0)) / ((dp - 1.0) * (dp - 3.0));
        }
        double s3 = 0.0;
        for (uint32_t j = 2U; j < h; j += 2U) {
            double f3;
            if (hm3 == 0U) f3 = (j % 3U == 0U) ? 1.5 : 0.75;
            else {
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
        g_res_s3[ji] = base3 * s3;

        /* 2 * Sigma_4(h) */
        double base4 = 4.0 * g_K4_5;
        for (uint8_t i = 0; i < nhp; ++i) {
            double dp = (double)hp[i];
            base4 *= (dp - 2.0) / (dp - 1.0);
        }
        double tot4 = 0.0;
        for (uint32_t j1 = 2U; j1 < h - 2U; j1 += 2U) {
            uint32_t j1m3 = j1 % 3U;
            if (hm3 != 0U && j1m3 != 0U && j1m3 != hm3) continue;
            uint32_t hj1 = h - j1;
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
                const uint32_t arr_d[3] = {j2, h - j2, j2 - j1};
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
                    uint32_t r1 = j1 % p, r2 = j2 % p, rh = h % p;
                    uint32_t nu4 = 1U;
                    if (r1 != 0U) ++nu4;
                    if (r2 != 0U && r2 != r1) ++nu4;
                    if (rh != 0U && rh != r1 && rh != r2) ++nu4;
                    prod *= (double)(p - nu4) / (double)(p - 4U);
                }
                tot4 += prod;
            }
        }
        g_res_s42[ji] = 2.0 * base4 * tot4;
    }
    return NULL;
}

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    sieve_primes(PRIME_LIMIT);

    double log_c2 = 0.0, log_k3 = 0.0, log_k4 = 0.0, last_p = 5.0;
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        double dp = (double)p;
        if (p >= 3U) log_c2 += log(1.0 - 1.0 / ((dp - 1.0) * (dp - 1.0)));
        if (p >= 5U) {
            log_k3 += log((dp * (dp - 3.0)) / ((dp - 1.0) * (dp - 2.0)));
            log_k4 += log((dp * dp * (dp - 4.0)) / ((dp - 1.0) * (dp - 1.0) * (dp - 2.0)));
            last_p = dp;
        }
    }
    double lp = log(last_p);
    g_C2   = exp(log_c2 - 1.0 / (last_p * lp) * (1.0 - 1.0 / lp));
    g_K3_5 = exp(log_k3 - 2.0 / (last_p * lp) * (1.0 - 1.0 / lp));
    g_K4_5 = exp(log_k4 - 5.0 / (last_p * lp) * (1.0 - 1.0 / lp));

    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p < 5U) continue;
        if (p > (uint32_t)MAX_H) break;
        for (uint32_t m = p; m <= (uint32_t)MAX_H; m += p) g_pf5[m][g_npf5[m]++] = p;
    }
    for (uint32_t d = 0U; d <= (uint32_t)MAX_H; ++d)
        g_s2[d] = (d > 0U && (d & 1U) == 0U) ? (2.0 * g_C2) : 0.0;
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint32_t p = g_primes[i];
        if (p < 3U) continue;
        if (p > (uint32_t)MAX_H) break;
        double fac = (double)(p - 1U) / (double)(p - 2U);
        for (uint32_t m = 2U * p; m <= (uint32_t)MAX_H; m += 2U * p) g_s2[m] *= fac;
    }

    /* 7 dyadic scales, each with 90 consecutive even h (3 full periods of 30!) */
    const uint32_t starts[7] = {210, 420, 900, 1800, 3600, 7200, 14400};
    const int block_len = 90; /* 90 even h = width 180 = 6 periods of 30 */
    for (int s = 0; s < 7; ++s) {
        for (int k = 0; k < block_len; ++k) {
            g_jobs[g_njobs++] = starts[s] + 2U * (uint32_t)k;
        }
    }

    pthread_t th[NTHREADS];
    arg_t args[NTHREADS];
    for (int i = 0; i < NTHREADS; ++i) {
        args[i].tid = i;
        pthread_create(&th[i], NULL, worker, &args[i]);
    }
    for (int i = 0; i < NTHREADS; ++i) pthread_join(th[i], NULL);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    const double C_MS = -(EULER_GAMMA + log(2.0 * PI_VAL));
    printf("Done %d values up to h=%u in %.2fs (C_MS=%.6f)\n\n", g_njobs, g_jobs[g_njobs - 1], elapsed, C_MS);

    printf("%10s | %6s | %9s %9s %9s | %9s %9s | %9s %9s\n",
           "h_block", "L=logh", "mean(U2)", "mean(S3^2)", "W2=U2-S3^2", "U2/L^2", "W2/L", "oddU/(D*L)", "oddW/(D*L)");
    for (int s = 0; s < 7; ++s) {
        double sU = 0, sS3sq = 0, sW = 0, sL = 0;
        double sU2 = 0, sU4 = 0, sW2 = 0, sW4 = 0, sR2 = 0, sR4 = 0;
        int c2 = 0, c4 = 0;
        for (int k = 0; k < block_len; ++k) {
            int ji = s * block_len + k;
            uint32_t h = g_jobs[ji];
            double dh = (double)h, lh = log(dh);
            double s3 = g_res_s3[ji], s42 = g_res_s42[ji], R2 = g_res_R2[ji];
            double U2 = (s42 - s3 * s3) - R2;
            double S3sq = (s3 - dh) * (s3 - dh);
            double W2 = U2 - S3sq;
            double Rh = s3 - dh + lh - C_MS;
            sU += U2; sS3sq += S3sq; sW += W2; sL += lh;
            if (h % 6U == 2U) { sU2 += U2; sW2 += W2; sR2 += Rh; c2++; }
            else if (h % 6U == 4U) { sU4 += U2; sW4 += W2; sR4 += Rh; c4++; }
        }
        double L = sL / block_len;
        double mU = sU / block_len, mS = sS3sq / block_len, mW = sW / block_len;
        double oddU = 0.5 * (sU2 / c2 - sU4 / c4);
        double oddW = 0.5 * (sW2 / c2 - sW4 / c4);
        double del = 0.5 * (sR2 / c2 - sR4 / c4);
        printf("[%5u..] | %6.3f | %9.3f %9.3f %+9.4f | %9.4f %+9.4f | %+9.4f %+9.4f\n",
               starts[s], L, mU, mS, mW, mU / (L * L), mW / L, oddU / (del * L), oddW / (del * L));
    }

    free(g_primes);
    return 0;
}
