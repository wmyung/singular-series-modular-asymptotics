#!/usr/bin/env python3
"""
verify_effective_length_primes.py

Reproducible verifier for:
1. Exact 6-case 3D joint additive DFT of g_p(x1, x2, x3), Universal Factorization Identity,
   all-order Dirichlet-character expansion, and 15-term Pi_4 Mobius expansion (p = 3, 5, 7, 11).
2. Exact 3D inclusion-exclusion kernel identity for E_2(2m) (truncated odd-prime product p <= 500).
3. Truncated-Euler (p <= 10,000) m=3 factorial cumulant kappa_(3)^cond(h) - kappa_(3)^uncond(h)
   vs symmetric finite-difference Effective-Length prediction (h <= 84).
4. Empirical real-prime verification at 10^10 and 10^11 (W2_1e10_cond_interior.csv,
   W3_1e11_cond_interior.csv): sign reversal of the h = 6k+2 vs h = 6k+4 modular shift
   from conditional mean (descriptive paired t = +15.1) to conditional variance excess
   (descriptive paired t = -11.2 at 10^10, t = -7.9 at 10^11) and pointwise Pearson correlation
   with the Effective-Length Law. Pass --skip-primes to run items 1-3 without local CSV files.
"""

import cmath
import csv
import math
import os
import sys
from fractions import Fraction


def nu_p(elems, p):
    return len({x % p for x in elems})


def g4_p(x1, x2, x3, p):
    j1 = x1 % p
    j2 = (x1 + x2) % p
    h = (x1 + x2 + x3) % p
    return Fraction(p * p * (p - nu_p([0, j1, j2, h], p)), (p - 1) ** 2 * (p - nu_p([0, h], p)))


def g4_hat(a, b, c, p):
    a %= p
    b %= p
    c %= p
    if a == 0 and b == 0 and c == 0:
        return Fraction(1)
    if a == c and a != 0:
        return Fraction(0)
    if (b == 0 and c == 0) or (a == 0 and c == 0) or (a == 0 and b == 0) or (a == b and c == 0) or (a == 0 and b == c):
        return Fraction(1, (p - 1) ** 2)
    if c == 0 or a == 0:
        return Fraction(-1, (p - 1) ** 3)
    if b == a or b == c:
        return Fraction(-1, (p - 1) ** 2 * (p - 2))
    return Fraction(1, (p - 1) ** 3 * (p - 2))


def f3_hat(a, c, p):
    a %= p
    c %= p
    if a == 0 and c == 0:
        return Fraction(1)
    if a == 0 or c == 0:
        return Fraction(1, (p - 1) ** 2)
    if a == c:
        return Fraction(0)
    return Fraction(-1, (p - 1) ** 2 * (p - 2))


def verify_exact_algebra():
    print("=== [1] Exact 6-case 3D DFT, Universal Factorization & Pi_4 Mobius Check ===")
    for p in [3, 5, 7]:
        w = lambda k: cmath.exp(-2j * math.pi * k / p)
        max_dft_err = 0.0
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    s = 0j
                    for x1 in range(p):
                        for x2 in range(p):
                            for x3 in range(p):
                                s += float(g4_p(x1, x2, x3, p)) * w(a * x1 + b * x2 + c * x3)
                    val = s / (p ** 3)
                    err = abs(val - float(g4_hat(a, b, c, p)))
                    if err > max_dft_err:
                        max_dft_err = err
        assert max_dft_err < 1e-13, f"DFT mismatch at p={p}: {max_dft_err}"
        # Universal Factorization: sum_b g4_hat(a, b, c) == (p/(p-1)) * f3_hat(a, c)
        for a in range(p):
            for c in range(p):
                lhs = sum((g4_hat(a, b, c, p) for b in range(p)), Fraction(0))
                rhs = Fraction(p, p - 1) * f3_hat(a, c, p)
                assert lhs == rhs, f"Factorization mismatch p={p}, a={a}, c={c}"
        print(f"  p={p}: 3D DFT max_err={max_dft_err:.2e}, Universal Factorization=EXACT")

    # Pi_4 Mobius check for p = 5, 7, 11
    for p in [5, 7, 11]:
        pref = Fraction(p * p * (p - 4), (p - 1) ** 2 * (p - 2))
        for x1 in range(p):
            for x2 in range(p):
                for x3 in range(p):
                    j1 = x1 % p
                    j2 = (x1 + x2) % p
                    h = (x1 + x2 + x3) % p
                    rhs = pref * (
                        Fraction(1)
                        + Fraction(1, p - 4) * ((j1 == 0) + (j2 == j1) + (h == j2) + (j2 == 0) + (h == j1))
                        + Fraction(2, (p - 1) * (p - 4)) * (h == 0)
                        - Fraction(1, (p - 1) * (p - 4)) * (h == 0 and j2 == j1)
                        - Fraction(1, p - 4) * ((j1 == 0 and j2 == 0) + (j2 == j1 and h == j1))
                        - Fraction(p, (p - 1) * (p - 4)) * ((j1 == 0 and h == 0) + (j2 == 0 and h == 0))
                        + Fraction(p, (p - 1) * (p - 4)) * (j1 == 0 and j2 == 0 and h == 0)
                    )
                    assert rhs == g4_p(x1, x2, x3, p)
        print(f"  p={p:2d}: 15-term Pi_4 Mobius expansion = EXACT (all {p**3} triples)")

    # All-order Dirichlet-character expansion check (Theorem 7.1(1)) for m = 1, 2, 3 and p = 3, 5, 7
    for p in [3, 5, 7]:
        # Find primitive root g mod p to enumerate all p-1 Dirichlet characters
        g = next(
            r for r in range(1, p) if len({pow(r, k, p) for k in range(p - 1)}) == p - 1
        )
        dlog = {pow(g, k, p): k for k in range(p - 1)}
        max_dir_err = 0.0
        for m_ord in [1, 2, 3]:
            from itertools import product

            for js in product(range(p), repeat=m_ord):
                S_nz = {j for j in js if j != 0}
                nu_base = 1 + len(S_nz)
                S_tilde = (p ** m_ord * (p - nu_base)) / ((p - 1) ** (m_ord + 1))
                pref = (p ** m_ord) / (((p - 1) ** (m_ord + 1)) * (p - 2))
                for h in range(1, p):
                    nu_full = nu_base + (0 if h in S_nz else 1)
                    lhs = (p ** m_ord * (p - nu_full)) / (((p - 1) ** m_ord) * (p - 2))
                    char_sum = 0j
                    for a_idx in range(1, p - 1):  # non-principal characters mod p
                        chi_h_conj = cmath.exp(-2j * math.pi * a_idx * dlog[h] / (p - 1))
                        inner = sum(
                            cmath.exp(2j * math.pi * a_idx * dlog[u] / (p - 1)) for u in S_nz
                        )
                        char_sum += chi_h_conj * inner
                    rhs = S_tilde + pref * char_sum
                    err = abs(lhs - rhs)
                    if err > max_dir_err:
                        max_dir_err = err
        assert max_dir_err < 1e-12, f"Dirichlet expansion mismatch at p={p}: {max_dir_err}"
        print(f"  p={p:2d}: all-order Dirichlet-character expansion (m=1,2,3) max_err={max_dir_err:.2e}")


def verify_kernel_and_third_cumulant():
    print("\n=== [2] Exact 3D Inclusion-Exclusion Kernel Identity & m=3 Cumulant Check ===")
    # Use truncated odd-prime Euler product (p <= 500) to verify the exact finite algebraic
    # 3D inclusion-exclusion identity for E_2(2m) to machine precision (< 1e-12), and then
    # evaluate R_3^{cond}(h) - R_3(h) on h <= 84 using p <= 5000.
    def make_primes(lim):
        sieve = bytearray(lim + 1)
        ps = []
        for i in range(2, lim + 1):
            if not sieve[i]:
                ps.append(i)
                if i * i <= lim:
                    sieve[i * i :: i] = b"\x01" * ((lim - i * i) // i + 1)
        return ps

    ps_ie = [p for p in make_primes(500) if p >= 3]
    for m in [3, 5, 7, 10, 15]:
        h = 2 * m
        S2_odd = {}
        for y in range(1, m):
            v = 1.0
            for p in ps_ie:
                v *= (p * (p - (1 if y % p == 0 else 2))) / ((p - 1.0) ** 2)
            S2_odd[y] = v
        F3_odd = {}
        for y1 in range(1, m):
            y2 = m - y1
            v = 1.0
            for p in ps_ie:
                nu3 = len({0, y1 % p, m % p})
                nu2 = 1 if m % p == 0 else 2
                v *= (p * (p - nu3)) / ((p - 1.0) * (p - nu2))
            F3_odd[(y1, y2)] = v
        two_S4 = 0.0
        K_sum = 0.0
        for y1 in range(1, m - 1):
            for y2 in range(1, m - y1):
                y3 = m - y1 - y2
                v = 1.0
                for p in ps_ie:
                    nu4 = len({0, y1 % p, (y1 + y2) % p, m % p})
                    nu2 = 1 if m % p == 0 else 2
                    v *= (p * p * (p - nu4)) / (((p - 1.0) ** 2) * (p - nu2))
                two_S4 += 8.0 * v
                K_sum += 8.0 * (v - F3_odd[(y1, y2 + y3)] - F3_odd[(y1 + y2, y3)] - S2_odd[y2] + 2.0)
        S3 = 2.0 * sum(F3_odd[(y, m - y)] for y in range(1, m))
        R2 = 8.0 * sum((m - y) * S2_odd[y] for y in range(1, m)) - float(h * h)
        sum_S2 = 2.0 * sum(S2_odd[y] for y in range(1, m))
        E2 = two_S4 - 2.0 * h * S3 + float(h * h) - R2
        rhs = E2 + 8.0 * (S3 - h) + 4.0 * (sum_S2 - h) + 16.0
        err = abs(K_sum - rhs)
        assert err < 1e-10, f"IE identity mismatch at h={h}: {err}"
        print(f"  h={h:2d}: 8*sum(K_odd) = {K_sum:+12.6f}, RHS = {rhs:+12.6f}, err = {err:.2e}")

    # Third conditional cumulant R_3^{cond}(h) - R_3(h) vs Effective-Length prediction
    ps3 = make_primes(10000)
    odd_ps3 = [p for p in ps3 if p >= 3]
    C2 = 1.0
    C3 = 1.0
    K3_5 = 1.0
    K4_5 = 1.0
    K5_5 = 1.0
    for p in odd_ps3:
        C2 *= 1.0 - 1.0 / ((p - 1.0) ** 2)
        if p >= 5:
            C3 *= (p * p * (p - 3.0)) / ((p - 1.0) ** 3)
            K3_5 *= (p * (p - 3.0)) / ((p - 1.0) * (p - 2.0))
            K4_5 *= (p * p * (p - 4.0)) / (((p - 1.0) ** 2) * (p - 2.0))
        if p >= 7:
            K5_5 *= ((p ** 3) * (p - 5.0)) / (((p - 1.0) ** 3) * (p - 2.0))

    MAXH3 = 84
    pf3 = [[] for _ in range(MAXH3 + 1)]
    for p in odd_ps3:
        if p > MAXH3:
            break
        for mult in range(p, MAXH3 + 1, p):
            pf3[mult].append(p)

    def s2_val(d):
        if d & 1:
            return 0.0
        v = 2.0 * C2
        for p in pf3[d]:
            v *= (p - 1.0) / (p - 2.0)
        return v

    def s3_uncond(a, b):
        # S_3({0, a, b}) with 0 < a < b, all even
        if (a & 1) or (b & 1):
            return 0.0
        if (a % 3 != 0) and (b % 3 != 0) and ((b - a) % 3 != 0):
            return 0.0
        v = 4.0 * (9.0 / 8.0) * C3  # p=2: 4, p=3: 27/8*(3-nu3)/3 -> nu3=2 gives 9/8, nu3=1 gives 9/4
        if a % 3 == 0 and b % 3 == 0:
            v *= 2.0
        ps_set = set(pf3[a]) | set(pf3[b]) | set(pf3[b - a])
        for p in ps_set:
            if p >= 5:
                nu = len({0, a % p, b % p})
                v *= (p - nu) / (p - 3.0)
        return v

    def kappa3_uncond_val(h_val):
        R2_v = 2.0 * sum((h_val - d) * s2_val(d) for d in range(2, h_val, 2)) - float(h_val * h_val)
        sum_s3_u = 0.0
        for a in range(2, h_val - 2, 2):
            for b in range(a + 2, h_val, 2):
                sum_s3_u += (h_val - b) * s3_uncond(a, b)
        return 6.0 * sum_s3_u - 3.0 * h_val * R2_v - float(h_val ** 3)

    # Extend pf3 to MAXH3 + 6 for symmetric finite-difference slope (h+6) - (h-6)
    MAXH3_EXT = MAXH3 + 6
    pf3 = [[] for _ in range(MAXH3_EXT + 1)]
    for p in odd_ps3:
        if p > MAXH3_EXT:
            break
        for mult in range(p, MAXH3_EXT + 1, p):
            pf3[mult].append(p)

    print("  m=3 factorial cumulant check kappa_(3)^cond(h) - kappa_(3)^uncond(h):")
    for h in [42, 60, 62, 64, 80, 82, 84]:
        k3_u = kappa3_uncond_val(h)
        dk3_dh = (kappa3_uncond_val(h + 6) - kappa3_uncond_val(h - 6)) / 12.0

        # Sigma_3(h), 2*Sigma_4(h), 6*Sigma_5(h)
        s3_tot = 0.0
        s4_tot = 0.0
        s5_tot = 0.0
        hp = set(pf3[h])
        K3_7 = K3_5 / ((5.0 * 2.0) / (4.0 * 3.0))
        K4_7 = K4_5 / ((25.0 * 1.0) / (16.0 * 3.0))
        K5_7 = K5_5

        def cond_prod(js, m_ord):
            base = (2.0 ** m_ord) * (K3_7 if m_ord == 1 else (K4_7 if m_ord == 2 else K5_7))
            for p in (3, 5):
                nu_all = len({0, h % p} | {j % p for j in js})
                nu_h = 1 if h % p == 0 else 2
                if p <= nu_all:
                    return 0.0
                base *= ((p ** m_ord) * (p - nu_all)) / (((p - 1.0) ** m_ord) * (p - nu_h))
            active = set(hp)
            for j in js:
                active |= set(pf3[j]) | set(pf3[h - j])
            for idx_a in range(len(js)):
                for idx_b in range(idx_a + 1, len(js)):
                    active |= set(pf3[js[idx_b] - js[idx_a]])
            for p in active:
                if p < 7:
                    continue
                nu_all = len({0, h % p} | {j % p for j in js})
                nu_h = 1 if h % p == 0 else 2
                default_num = (p ** m_ord) * (p - (m_ord + 2))
                default_den = ((p - 1.0) ** m_ord) * (p - 2.0)
                actual_num = (p ** m_ord) * (p - nu_all)
                actual_den = ((p - 1.0) ** m_ord) * (p - nu_h)
                base *= (actual_num / actual_den) / (default_num / default_den)
            return base

        for j1 in range(2, h, 2):
            s3_tot += cond_prod((j1,), 1)
            for j2 in range(j1 + 2, h, 2):
                s4_tot += 2.0 * cond_prod((j1, j2), 2)
                for j3 in range(j2 + 2, h, 2):
                    s5_tot += 6.0 * cond_prod((j1, j2, j3), 3)

        k3_cond = s5_tot - 3.0 * s3_tot * s4_tot + 2.0 * (s3_tot ** 3)
        diff3 = k3_cond - k3_u
        pred3 = dk3_dh * (s3_tot - h)
        print(
            f"    h={h:2d} (mod 6={h%6}): S3-h={s3_tot-h:+7.3f}, "
            f"dk3/dh={dk3_dh:6.2f}, diff3={diff3:+8.2f}, eff_len={pred3:+8.2f}, ratio={diff3/pred3:.3f}"
        )


def verify_real_primes(results_dir):
    print("\n=== [3] Real-Prime Effective-Length Sign Reversal Check (10^10 and 10^11) ===")
    N_P = 30000
    sieve = bytearray(N_P + 1)
    primes = []
    for i in range(2, N_P + 1):
        if not sieve[i]:
            primes.append(i)
            if i * i <= N_P:
                sieve[i * i :: i] = b"\x01" * ((N_P - i * i) // i + 1)

    C2 = 1.0
    K3_5 = 1.0
    for p in primes:
        if p == 2:
            continue
        C2 *= 1.0 - 1.0 / ((p - 1.0) ** 2)
        if p >= 5:
            K3_5 *= (p * (p - 3.0)) / ((p - 1.0) * (p - 2.0))

    MAXH = 1050
    pf3 = [[] for _ in range(MAXH + 1)]
    pf5 = [[] for _ in range(MAXH + 1)]
    for p in primes:
        if p > MAXH:
            break
        if p >= 3:
            for m in range(p, MAXH + 1, p):
                pf3[m].append(p)
                if p >= 5:
                    pf5[m].append(p)

    s2 = [0.0] * (MAXH + 1)
    for d in range(2, MAXH + 1, 2):
        v = 2.0 * C2
        for p in pf3[d]:
            v *= (p - 1.0) / (p - 2.0)
        s2[d] = v

    R2_map = {h: 2.0 * sum((h - d) * s2[d] for d in range(2, h, 2)) - h * h for h in range(2, MAXH + 1, 2)}
    S3_map = {}
    for h in range(2, MAXH + 1, 2):
        hm3 = h % 3
        base = 2.0 * K3_5
        for p in pf5[h]:
            base *= ((p - 2.0) ** 2) / ((p - 1.0) * (p - 3.0))
        tot = 0.0
        for j in range(2, h, 2):
            if hm3 == 0:
                f3 = 1.5 if (j % 3 == 0) else 0.75
            else:
                jm3 = j % 3
                if jm3 == 0 or jm3 == hm3:
                    f3 = 1.5
                else:
                    continue
            prod = f3
            for p in pf5[j]:
                prod *= ((p - 1.0) / (p - 2.0)) if (h % p == 0) else ((p - 2.0) / (p - 3.0))
            hj = h - j
            for p in pf5[hj]:
                if h % p != 0:
                    prod *= (p - 2.0) / (p - 3.0)
            tot += prod
        S3_map[h] = base * tot

    C_MS = -0.5772156649015328606 - math.log(2.0 * math.pi)
    for fname in ["W2_1e10_cond_interior.csv", "W3_1e11_cond_interior.csv"]:
        path = os.path.join(results_dir, fname)
        if not os.path.exists(path):
            raise FileNotFoundError(
                f"Required empirical prime-gap CSV not found: {path}. "
                "Pass --skip-primes to run algebraic and m=3 checks only."
            )
        data = {}
        with open(path) as f:
            for r in csv.DictReader(f):
                data[int(r["h"])] = (int(r["pair_cnt"]), float(r["mean_nin"]), float(r["var_nin"]))
        ratios = [S3_map[h] / data[h][1] for h in range(400, 1051, 2)]
        L_eff = sum(ratios) / len(ratios)
        diffs_emp, diffs_pred, diffs_mean = [], [], []
        for base_h in range(120, 1045, 6):
            h1, h2 = base_h + 2, base_h + 4
            u1 = (L_eff ** 2) * (data[h1][2] - data[h1][1]) - R2_map[h1]
            u2 = (L_eff ** 2) * (data[h2][2] - data[h2][1]) - R2_map[h2]
            p1 = (S3_map[h1] - h1) * (-math.log(h1) + C_MS)
            p2 = (S3_map[h2] - h2) * (-math.log(h2) + C_MS)
            m1 = L_eff * data[h1][1] - h1 + math.log(h1) - C_MS
            m2 = L_eff * data[h2][1] - h2 + math.log(h2) - C_MS
            diffs_emp.append(u1 - u2)
            diffs_pred.append(p1 - p2)
            diffs_mean.append(m1 - m2)
        n = len(diffs_emp)
        me = sum(diffs_emp) / n
        se = math.sqrt(sum((x - me) ** 2 for x in diffs_emp) / (n * (n - 1)))
        mp = sum(diffs_pred) / n
        mm = sum(diffs_mean) / n
        sm = math.sqrt(sum((x - mm) ** 2 for x in diffs_mean) / (n * (n - 1)))
        xs = [(S3_map[h] - h) * (-math.log(h) + C_MS) for h in range(120, 1051, 2)]
        ys = [(L_eff ** 2) * (data[h][2] - data[h][1]) - R2_map[h] for h in range(120, 1051, 2)]
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        corr = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / math.sqrt(
            sum((x - mx) ** 2 for x in xs) * sum((y - my) ** 2 for y in ys)
        )
        print(f"  {fname} (L_eff={L_eff:.4f}, n_pairs={n}):")
        print(f"    Mean excess (6k+2 - 6k+4): {mm:+.3f} +/- {sm:.3f} (t={mm/sm:+.1f}, theory=+1.252)")
        print(f"    Var  excess (6k+2 - 6k+4): {me:+.3f} +/- {se:.3f} (t={me/se:+.1f}, theory={mp:+.3f})")
        print(f"    Pointwise Pearson r(U2_emp, U2_pred) over h in [120, 1050]: r = {corr:.4f}")


def main():
    args = sys.argv[1:]
    skip_primes = "--skip-primes" in args
    pos_args = [a for a in args if a != "--skip-primes"]
    results_dir = pos_args[0] if pos_args else os.path.join(os.path.dirname(__file__), "results_scale")
    verify_exact_algebra()
    verify_kernel_and_third_cumulant()
    if skip_primes:
        print("\n=== [3] Real-Prime CSV Check skipped (--skip-primes) ===")
    else:
        verify_real_primes(results_dir)


if __name__ == "__main__":
    main()
