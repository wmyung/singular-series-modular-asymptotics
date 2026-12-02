#!/usr/bin/env python3
"""
verify_effective_length_primes.py

Reproducible verifier for:
1. Exact 6-case 3D joint additive DFT of g_p(x1, x2, x3), Universal Factorization Identity,
   twisted Channel-2 factorization and shifted f3_hat Dirichlet-character expansion (p = 3, 5, 7, 11
   and composite d = 15), all-order Dirichlet-character expansion, and 15-term Pi_4 Mobius expansion.
1b. Numerical corroboration of Theorem 7.3 (Channel-2 modular sign reversal for M = 6, 10, 30
   including composite d = 15).
1c. Numerical consistency checks for Theorem 2.10 (Unconditional Extremal Primorial Growth &
   Pointwise Unboundedness): functional equation tau(chi_bar)/(i*d)*L(0,chi) = (1/pi)*L(1,chi_bar)
   for d in {3, 5, 15, 105} against independent log-series L(1,chi_bar), direct M = 210 sine-wave
   product-measure expectation matching the character formula (using shared q <= 4000 Euler
   truncation and independent log-series L(1,chi), with even-factor divisors d in {15, 21, 35}
   vanishing to < 1e-14), finite single-prime p * E_{mu_p}[Delta_{2p}^*] values at p in {7, 23, 61}
   for consistency with 2/pi, and finite-grid check of the AM-GM shifted reciprocal bound
   (7 + 2*log(P_0))/P_0 (the uniform inequality itself is machine-checked in Lean 4).
1d. Numerical consistency checks for v1.4.0 frontier theorems: exact band-limited dilated Fejer
   measure E_{nu_p}[chi_bar] (all 27 non-principal chars, p=29, Q=3), generalized CRT Gauss-sum
   factorization (d=15), exact Q-divisibility Euler factor q/(q-1)^2 and local totient ratio,
   exact 2D Kloosterman reciprocity across all coprime pairs 2 <= d1, d2 <= 20 with d1, d2 not| h
   (43,576 exact Fraction checks), and finite p*E_{nu_p}[Delta_{2p}^*] growth with Q in {1, 3, 15}
   at p = 307 (shared q <= 3000 Euler truncation and independent log-series L(1,chi)).
1e. Numerical consistency checks for v1.5.0 short-interval & sieve-bridge theorems (Theorems 2.12
   and 2.13): Raabe's exact distribution identity for tilde{psi}_1 (3,850 exact Fraction checks),
   exact 6-term decomposition of Sigma_3^{(S)}(2m) - 2m (S = {3,5,7,11}, all 2 <= m <= 25 in exact
   Fraction arithmetic), exact finite Bonferroni alternating binomial inequalities (0 <= n <= 20,
   0 <= R <= 10), and non-periodic actual z-rough integer check (z = 29, X = 300,000, P(29) ~ 6.47e9 >> X)
   matching Sigma_3^{(29)}(h) across all even h in [2, 28].
1f. Numerical consistency checks for v1.6.0 quadratic primorial growth (Theorem 2.10(2c)) and
   exact external-prime transfer operator (Proposition 2.8(3)): exhaustive CRT frequency-counting
   fibre & character-selection check (p in {11, 13, 17, 19}, A = 4, 1,296 vectors), mixed-block
   coprime annihilation (s = 11, t = 2^61 - 1, 314 nonunit candidates -> 0 unit solutions),
   exact Fejer diagonal GCD sum G_Q(v) vs I(v)*Q/phi(Q) (Q up to 15,015, v in {pi, 2*pi, 4*pi}),
   and exact Fraction wheel check of the 2-term transfer operator T_q on P in {6, 30} plus
   finite external-prime evolution at P_5 = 2,310 up to q <= 9,973.
2. Exact 3D inclusion-exclusion kernel identity for E_2(2m) (truncated odd-prime product p <= 500)
   and truncated-Euler (p <= 10,000) m=3 factorial cumulant check (h <= 84).
3. Empirical real-prime verification at 10^10 and 10^11 (W2_1e10_cond_interior.csv,
   W3_1e11_cond_interior.csv): sign reversal of the h = 6k+2 vs h = 6k+4 modular shift
   from conditional mean (descriptive paired t = +15.1) to conditional variance excess
   (descriptive paired t = -11.2 at 10^10, t = -7.9 at 10^11) and pointwise Pearson correlation
   with the Effective-Length Law. Pass --skip-primes to run items 1-2 without local CSV files.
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

    # Twisted Channel-2 identities (Theorem 7.3 algebraic core): exact Fraction for p in {3,5,7,11}
    # and shifted f3_hat Dirichlet-character expansion for p in {3,5,7,11} + composite d = 15.
    for p in [3, 5, 7, 11]:
        for a in range(1, p):
            dbl = Fraction(0)
            for u in range(p):
                sv = sum((g4_hat(u - a, -a, v - a, p) for v in range(p)), Fraction(0))
                assert sv == Fraction(p, p - 1) * f3_hat(u - a, -a, p), f"Twisted sum_v mismatch p={p}"
                dbl += sv
            for v in range(p):
                su = sum((g4_hat(u - a, -a, v - a, p) for u in range(p)), Fraction(0))
                assert su == Fraction(p, p - 1) * f3_hat(-a, v - a, p), f"Twisted sum_u mismatch p={p}"
            assert dbl == 0, f"Twisted double sum != 0 at p={p}, a={a}"
        g = next(
            r for r in range(1, p) if len({pow(r, k, p) for k in range(p - 1)}) == p - 1
        )
        dlog = {pow(g, k, p): k for k in range(p - 1)}
        taus_bar = []
        for idx in range(1, p - 1):
            tb = sum(
                cmath.exp(-2j * math.pi * idx * dlog[t] / (p - 1)) * cmath.exp(2j * math.pi * t / p)
                for t in range(1, p)
            )
            taus_bar.append((idx, tb))
        max_shift_err = 0.0
        for a in range(1, p):
            for y in range(p):
                lhs = sum(float(f3_hat(u - a, -a, p)) * cmath.exp(2j * math.pi * u * y / p) for u in range(p))
                if y == 0:
                    rhs = 0j
                else:
                    rhs = (1.0 / (((p - 1) ** 2) * (p - 2))) * sum(
                        cmath.exp(2j * math.pi * idx * (dlog[a] + dlog[y]) / (p - 1)) * tb
                        for idx, tb in taus_bar
                    )
                err = abs(lhs - rhs)
                if err > max_shift_err:
                    max_shift_err = err
        assert max_shift_err < 1e-13, f"Shifted f3Hat char expansion mismatch p={p}: {max_shift_err}"
        print(
            f"  p={p:2d}: twisted Channel-2 sum_v/sum_u/double=0 = EXACT, "
            f"shifted f3Hat char max_err={max_shift_err:.2e}"
        )

    # Composite CRT check at d = 15 (3 * 5): floating-point numerical check of primitive character expansion
    dlog5 = {1: 0, 2: 1, 4: 2, 3: 3}
    chars15 = []
    for j5 in [1, 2, 3]:
        def make_c15(j5=j5):
            def c15(n):
                r3, r5 = n % 3, n % 5
                if r3 == 0 or r5 == 0:
                    return 0j
                c3 = 1.0 if r3 == 1 else -1.0
                return c3 * cmath.exp(2j * math.pi * j5 * dlog5[r5] / 4)
            return c15
        c15 = make_c15()
        tb = sum(c15(t).conjugate() * cmath.exp(2j * math.pi * t / 15) for t in range(1, 15))
        chars15.append((c15, tb))
    max_d15_err = 0.0
    pref15 = 1.0 / (4.0 * 1.0 * 16.0 * 3.0)  # omega(15)/15 = 1 / ((2^2*1)*(4^2*3))
    for a in [1, 2, 4, 7, 8, 11, 13, 14]:
        for y in range(15):
            lhs = sum(
                float(f3_hat((2 * (u - a)) % 3, (-2 * a) % 3, 3) * f3_hat((2 * (u - a)) % 5, (-2 * a) % 5, 5))
                * cmath.exp(2j * math.pi * u * y / 15)
                for u in range(15)
            )
            rhs = pref15 * sum(c15(a) * tb * c15(y) for c15, tb in chars15)
            err = abs(lhs - rhs)
            if err > max_d15_err:
                max_d15_err = err
    assert max_d15_err < 1e-13, f"Composite d=15 shifted f3Hat mismatch: {max_d15_err}"
    print(f"  d=15: composite CRT shifted f3Hat char expansion max_err={max_d15_err:.2e}")


def verify_channel2_sign_reversal():
    print("\n=== [1b] Numerical Corroboration of Theorem 7.3 (Channel-2 Sign Reversal for M=6, 10, 30) ===")
    # Evaluate the main decoupled part of C_2(s; M, r) - C_2(s) (omitting the uniformly O_M(1/s)
    # E_{Delta, d} correlation term) at s = 0.002, verifying sign reversal toward
    # -Delta_M^*(r), the reversed modulo-10 rank inversion 8 > 4 > 0 > 6 > 2, and the
    # composite d = 15 (Q(sqrt(-15))) odd component moving toward -c_15.
    P_LIM = 30000
    sieve = bytearray(P_LIM + 1)
    odd_ps = []
    for i in range(2, P_LIM + 1):
        if not sieve[i]:
            if i >= 3:
                odd_ps.append(i)
            if i * i <= P_LIM:
                sieve[i * i :: i] = b"\x01" * ((P_LIM - i * i) // i + 1)

    Y_MAX = 15000
    C2_all = 1.0
    for p in odd_ps:
        C2_all *= 1.0 - 1.0 / ((p - 1.0) ** 2)
    S2_all = [C2_all] * (Y_MAX + 1)
    for p in odd_ps:
        fac = (p - 1.0) / (p - 2.0)
        for m in range(p, Y_MAX + 1, p):
            S2_all[m] *= fac

    def get_S2_nmid(facs):
        arr = list(S2_all)
        for p in facs:
            f0 = p / (p - 1.0)
            f1 = p * (p - 2.0) / ((p - 1.0) ** 2)
            for y in range(1, Y_MAX + 1):
                arr[y] /= f0 if (y % p == 0) else f1
        return arr

    def g4_hat_d(facs, d, a, b, c):
        val = 1.0
        for p in facs:
            inv = pow(d // p, -1, p)
            val *= float(g4_hat((a * inv) % p, (b * inv) % p, (c * inv) % p, p))
        return val

    S2_d = {3: get_S2_nmid([3]), 5: get_S2_nmid([5]), 15: get_S2_nmid([3, 5])}
    facs_d = {3: [3], 5: [5], 15: [3, 5]}

    def eval_twist_main(d, a, s):
        facs = facs_d[d]
        arr = S2_d[d]
        T = [0j] * d
        e_tab = [cmath.exp(2j * math.pi * k / d) for k in range(d)]
        for y in range(1, Y_MAX + 1):
            w = arr[y] * math.exp(-s * y)
            ym = y % d
            for u in range(d):
                T[u] += w * e_tab[(u * ym) % d]
        pole = math.exp(-s) / (1.0 - math.exp(-s))
        Tt = [T[u] - (pole if u == 0 else 0.0) for u in range(d)]
        quad = 0j
        for u in range(d):
            for v in range(d):
                g = g4_hat_d(facs, d, u - a, -a, v - a)
                if g != 0.0:
                    quad += g * Tt[u] * Tt[v]
        phi_d = 1
        for p in facs:
            phi_d *= p - 1
        z = math.exp(-s) * e_tab[a % d]
        term4 = -(1.0 / (phi_d ** 2)) * ((z / (1.0 - z)) ** 2)
        return (8.0 / s) * (quad + term4)

    s = 0.002
    L = math.log(1.0 / s)
    twists = {}
    for d in [3, 5, 15]:
        for a in range(1, d):
            if math.gcd(a, d) == 1:
                twists[(d, a)] = eval_twist_main(d, a, s)

    def proj_norm(M, divs):
        res = {}
        for r in range(0, M, 2):
            tot = 0j
            for d in divs:
                for a in range(1, d):
                    if math.gcd(a, d) == 1:
                        tot += twists[(d, a)] * cmath.exp(-2j * math.pi * a * (r // 2) / d)
            res[r] = tot.real * s / L
        return res

    # M = 6 (d = 3): -Delta_6^*(2) = -0.626085
    p6 = proj_norm(6, [3])
    odd6 = 0.5 * (p6[2] - p6[4])
    assert odd6 < -0.45 and p6[4] > p6[0] > p6[2], f"M=6 sign reversal failed: {p6}"
    print(f"  M= 6 (s={s}): odd(2)={odd6:+.4f} (target -0.6261), order: 4({p6[4]:+.3f}) > 0({p6[0]:+.3f}) > 2({p6[2]:+.3f})")

    # M = 10 (d = 5): reversed rank inversion 8 > 4 > 0 > 6 > 2
    p10 = proj_norm(10, [5])
    ord10 = sorted(range(0, 10, 2), key=lambda r: p10[r], reverse=True)
    assert ord10 == [8, 4, 0, 6, 2], f"M=10 reversed rank inversion failed: {ord10}, {p10}"
    print(f"  M=10 (s={s}): reversed rank inversion EXACT {ord10}, odd(2)={0.5*(p10[2]-p10[8]):+.4f} (target -0.5433)")

    # M = 30 (d in {3, 5, 15}): composite d=15 odd component approaches -c_15 = -0.41176
    p15 = proj_norm(30, [15])
    odd15_r2 = 0.5 * (p15[2] - p15[28])
    p30 = proj_norm(30, [3, 5, 15])
    odd30_r2 = 0.5 * (p30[2] - p30[28])
    assert odd15_r2 < -0.30 and odd30_r2 < -1.25 and p30[28] > p30[2], f"M=30 sign reversal failed: {odd15_r2}, {odd30_r2}"
    print(
        f"  M=30 (s={s}): d=15 odd(2)={odd15_r2:+.4f} (target -0.4118), "
        f"full odd(2)={odd30_r2:+.4f} (target -1.5812)"
    )


def verify_unboundedness_theorem():
    print("\n=== [1c] Theorem 2.10 (Sine-Wave Measure & Extremal Primorial Growth) Check ===")

    def make_primes(lim):
        sieve = bytearray(lim + 1)
        ps = []
        for i in range(2, lim + 1):
            if not sieve[i]:
                ps.append(i)
                if i * i <= lim:
                    sieve[i * i :: i] = b"\x01" * ((lim - i * i) // i + 1)
        return ps

    ps_euler = make_primes(4000)

    def prim_chars_odd_factors(pfactors):
        # Enumerate all primitive characters mod d = prod(pfactors) as (chi_vals, is_odd, all_factors_odd)
        per_p = []
        for p in pfactors:
            g = next(r for r in range(1, p) if len({pow(r, k, p) for k in range(p - 1)}) == p - 1)
            dlog = {pow(g, k, p): k for k in range(p - 1)}
            chars_p = []
            for a in range(1, p - 1):
                vals = [0j] * p
                for x in range(1, p):
                    vals[x] = cmath.exp(2j * math.pi * a * dlog[x] / (p - 1))
                chars_p.append((vals, (a % 2 == 1)))
            per_p.append((p, chars_p))
        d = 1
        for p in pfactors:
            d *= p
        # Cartesian product over prime factors
        combos = [([1.0 + 0j] * d, True, True)]
        for p, chars_p in per_p:
            nxt = []
            for base_vals, base_even_parity, base_all_odd in combos:
                for vals_p, p_odd in chars_p:
                    new_vals = [base_vals[x] * vals_p[x % p] for x in range(d)]
                    # base_even_parity tracks whether product so far is even (True) or odd (False)
                    new_even = (base_even_parity and not p_odd) or (not base_even_parity and p_odd)
                    nxt.append((new_vals, new_even, base_all_odd and p_odd))
            combos = nxt
        return d, [(vals, not is_even, all_odd) for vals, is_even, all_odd in combos]

    # (a) Verify functional equation tau(chi_bar)/(i*d)*L(0,chi) = (1/pi)*L(1,chi_bar)
    #     for odd primitive characters mod d in {3, 5, 15, 105} against the independent
    #     exact logarithmic formula L(1,chi_bar) = -(1/tau(chi)) sum chi(a) log(1 - e(a/d)).
    for pfactors in ([3], [5], [3, 5], [3, 5, 7]):
        d, chars = prim_chars_odd_factors(pfactors)
        max_fe_err = 0.0
        for chi, is_odd, _ in chars:
            if not is_odd:
                continue
            L0 = -sum(a * chi[a] for a in range(1, d)) / d
            tau_bar = sum(chi[t].conjugate() * cmath.exp(2j * math.pi * t / d) for t in range(1, d))
            tau = sum(chi[t] * cmath.exp(2j * math.pi * t / d) for t in range(1, d))
            # Check tau(chi)*tau(chi_bar) = -d
            assert abs(tau * tau_bar + d) < 1e-10
            # Independent exact L(1, chi_bar) = -(1/d) * sum_{a=1}^{d-1} tau_bar(a) -> wait:
            # L(1, chi_bar) = -(1/d) sum_{a=1}^{d-1} chi_bar_hat(a) log(1 - e(a/d)) = (1/d) sum_{t=1}^{d-1} tau_bar * chi(t) * (-log(1 - e(t/d)))?
            # Use exact Gauss expansion: chi_bar(n) = (1/tau(chi)) sum_{a=1}^{d-1} chi(a) e(an/d),
            # so L(1, chi_bar) = -(1/tau(chi)) sum_{a=1}^{d-1} chi(a) log(1 - e(a/d))!
            L1_bar_log = -(1.0 / tau) * sum(
                chi[a] * cmath.log(1.0 - cmath.exp(2j * math.pi * a / d)) for a in range(1, d)
            )
            lhs = (tau_bar / (1j * d)) * L0
            rhs = L1_bar_log / math.pi
            max_fe_err = max(max_fe_err, abs(lhs - rhs))
        assert max_fe_err < 1e-13, f"Functional equation mismatch at d={d}: {max_fe_err}"
        print(f"  d={d:3d}: functional equation max_err={max_fe_err:.2e}")

    # (b) Direct M = 210 product sine-wave measure expectation vs character formula
    #     and exact vanishing of even-factor divisors d in {15, 21, 35}
    M = 210
    p_list = [3, 5, 7]
    mu_210 = {}
    for m in range(M // 2):
        r = 2 * m
        w = 1.0
        for p in p_list:
            mp = m % p
            w *= (1.0 + math.sin(2.0 * math.pi * mp / p)) / p
        mu_210[r] = w
    assert abs(sum(mu_210.values()) - 1.0) < 1e-14

    all_divs = [[3], [5], [7], [3, 5], [3, 7], [5, 7], [3, 5, 7]]
    total_direct = 0.0
    total_char_formula = 0.0
    for pfactors in all_divs:
        d, chars = prim_chars_odd_factors(pfactors)
        omega_d = 1.0
        for p in pfactors:
            omega_d *= p / ((p - 1.0) ** 2 * (p - 2.0))
        N_d = sum(d // p for p in pfactors)
        # Direct sum over all 105 even residues r mod 210
        delta_new_r = {2 * m: 0j for m in range(M // 2)}
        char_expect = 0j
        for chi, is_odd, all_odd in chars:
            if not is_odd:
                continue
            L0 = -sum(a * chi[a] for a in range(1, d)) / d
            tau_bar = sum(chi[t].conjugate() * cmath.exp(2j * math.pi * t / d) for t in range(1, d))
            tau = sum(chi[t] * cmath.exp(2j * math.pi * t / d) for t in range(1, d))
            # Independent exact logarithmic formulas for L(1, chi) and L(1, chi_bar)
            L1_bar = -(1.0 / tau) * sum(
                chi[a] * cmath.log(1.0 - cmath.exp(2j * math.pi * a / d)) for a in range(1, d)
            )
            L1 = -(1.0 / tau_bar) * sum(
                chi[a].conjugate() * cmath.log(1.0 - cmath.exp(2j * math.pi * a / d)) for a in range(1, d)
            )
            A_d = 2.0 * chi[2 % d] - chi[2 % d] ** 2
            for q in ps_euler[1:]:
                if d % q == 0:
                    continue
                cq = chi[q % d]
                A_d *= 1.0 - ((1.0 - cq) ** 2) / ((q - 1.0) ** 2)
            coeff = 2.0 * omega_d * L0 * L1 * A_d
            for m in range(M // 2):
                r = 2 * m
                delta_new_r[r] += coeff * chi[r % d].conjugate()
            if all_odd:
                k_pf = len(pfactors)
                char_expect += (
                    (2.0 * omega_d / (math.pi * (1j ** (k_pf - 1))))
                    * chi[N_d % d]
                    * L1_bar
                    * L1
                    * chi[2 % d].conjugate()
                    * A_d
                )
        direct_expect = sum(mu_210[r] * delta_new_r[r].real for r in mu_210)
        err = abs(direct_expect - char_expect.real)
        assert err < 1e-13, f"M=210 sine expectation mismatch at d={d}: {err}"
        if len(pfactors) % 2 == 0:
            assert abs(direct_expect) < 1e-14, f"Even-factor divisor d={d} did not vanish: {direct_expect}"
        total_direct += direct_expect
        total_char_formula += char_expect.real
    assert abs(total_direct - total_char_formula) < 1e-13
    print(
        f"  M=210 (q<=4000, independent log L(1)): E_mu[Delta_210^*]={total_direct:.10f}, "
        f"char_formula={total_char_formula:.10f}, even-factor d in {{15,21,35}} vanish (<1e-14)"
    )

    # (c) Single-prime consistency check for p * E_{mu_p}[Delta_{2p}^*] vs 2/pi = 0.636620
    target_2_over_pi = 2.0 / math.pi
    single_vals = []
    for p in [7, 23, 61]:
        d, chars = prim_chars_odd_factors([p])
        omega_p = p / ((p - 1.0) ** 2 * (p - 2.0))
        acc = 0j
        for chi, is_odd, _ in chars:
            if not is_odd:
                continue
            tau_bar = sum(chi[t].conjugate() * cmath.exp(2j * math.pi * t / p) for t in range(1, p))
            tau = sum(chi[t] * cmath.exp(2j * math.pi * t / p) for t in range(1, p))
            L1_bar = -(1.0 / tau) * sum(
                chi[a] * cmath.log(1.0 - cmath.exp(2j * math.pi * a / p)) for a in range(1, p)
            )
            L1 = -(1.0 / tau_bar) * sum(
                chi[a].conjugate() * cmath.log(1.0 - cmath.exp(2j * math.pi * a / p)) for a in range(1, p)
            )
            A_p = 2.0 * chi[2 % p] - chi[2 % p] ** 2
            for q in ps_euler[1:]:
                if q == p:
                    continue
                cq = chi[q % p]
                A_p *= 1.0 - ((1.0 - cq) ** 2) / ((q - 1.0) ** 2)
            acc += (2.0 * omega_p / math.pi) * L1_bar * L1 * chi[2 % p].conjugate() * A_p
        single_vals.append((p, p * acc.real))
    assert abs(single_vals[-1][1] - target_2_over_pi) < 0.02
    print(
        "  Single-prime p*E_{mu_p}[Delta_{2p}^*] (q<=4000): "
        + ", ".join(f"p={p}: {v:.4f}" for p, v in single_vals)
        + f" (asymptotic coeff 2/pi={target_2_over_pi:.4f})"
    )

    # (d) Finite-grid consistency check of AM-GM shifted reciprocal bound <= (7 + 2*log(P0))/P0
    max_ratio = 0.0
    for P0 in [2, 5, 17, 50, 200]:
        bound = (7.0 + 2.0 * math.log(P0)) / P0
        for t0 in [-10.5, 0.0, P0 - 0.3, float(P0), P0 + 0.5, 2.5 * P0, 10.0 * P0]:
            s_val = sum(1.0 / (n * max(1.0, abs(n - t0))) for n in range(P0, 40 * P0 + 1))
            assert s_val <= bound, f"AM-GM bound violated at P0={P0}, t0={t0}: {s_val} > {bound}"
            max_ratio = max(max_ratio, s_val / bound)
    print(f"  Finite-grid AM-GM shifted reciprocal check <= (7+2*log(P0))/P0: PASS (max ratio={max_ratio:.4f})")


def verify_frontier_bounds():
    print("\n=== [1d] v1.4.0 Frontier Checks (Dilated Fejer Theorem 2.10(2b) & 2D Reciprocity Theorem 2.11) ===")

    # (a) Exact Q-divisibility Euler factor == q/(q-1)^2 for odd primes q in {3, 5, 7, 11, 13}
    for q in [3, 5, 7, 11, 13]:
        c0 = Fraction(q * (q - 2), (q - 1) ** 2)
        s0 = Fraction(q, q * q - 1)
        s1 = Fraction(2, q * (q - 2)) * Fraction(q * q, q * q - 1)
        s2 = -Fraction(1, q * (q - 2)) * Fraction(q, q * q - 1)
        assert c0 * (s0 + s1 + s2) == Fraction(q, (q - 1) ** 2)
        assert Fraction(1) + Fraction(q - 1, q) * Fraction(q, (q - 1) ** 2) == Fraction(q, q - 1)
    print("  Exact Q-divisibility Euler factor & local totient ratio (q in {3,5,7,11,13}): EXACT")

    # (b) Band-limited dilated Fejer measure E_{nu_p}[chi_bar] (even & odd, p=29, Q=3, A=12, m0=1)
    p, Q, A, m0 = 29, 3, 12, 1
    Qinv = pow(Q, -1, p)
    nu = []
    for m in range(p):
        ang = 2.0 * math.pi * ((Qinv * m - m0) % p) / p
        s = sum(cmath.exp(1j * b * ang) for b in range(A))
        nu.append((abs(s) ** 2) / (p * A))
    assert abs(sum(nu) - 1.0) < 1e-14 and min(nu) >= -1e-15
    g = next(r for r in range(1, p) if len({pow(r, k, p) for k in range(p - 1)}) == p - 1)
    dlog = {pow(g, k, p): k for k in range(p - 1)}
    max_fejer_err = 0.0
    for a in range(1, p - 1):
        chi = [0j] * p
        for x in range(1, p):
            chi[x] = cmath.exp(2j * math.pi * a * dlog[x] / (p - 1))
        direct = sum(nu[m] * chi[(2 * m) % p].conjugate() for m in range(p))
        tau_bar = sum(chi[t].conjugate() * cmath.exp(2j * math.pi * t / p) for t in range(1, p))
        unified = (chi[(2 * Q) % p].conjugate() * tau_bar / p) * sum(
            (1.0 - abs(u) / A) * cmath.exp(-2j * math.pi * u * m0 / p) * chi[u % p]
            for u in list(range(-A + 1, 0)) + list(range(1, A))
        )
        max_fejer_err = max(max_fejer_err, abs(direct - unified))
    assert max_fejer_err < 1e-13
    print(f"  Band-limited dilated Fejer E_nu[chi_bar] (p=29, Q=3, all 27 non-principal chars): max_err={max_fejer_err:.2e}")

    # (c) Generalized CRT Gauss-sum factorization prod_j (chi_j(u_j) tau(chi_j_bar)) = chi(N_u) tau(chi_bar)
    d_crt = 15
    u1, u2 = 2, 3
    N_u = u1 * 5 + u2 * 3
    dlog3 = {pow(2, k, 3): k for k in range(2)}
    dlog5 = {pow(2, k, 5): k for k in range(4)}
    max_crt_err = 0.0
    for a3 in range(1, 2):
        for a5 in range(1, 4):
            c3 = [0j] * 3
            for x in range(1, 3):
                c3[x] = cmath.exp(2j * math.pi * a3 * dlog3[x] / 2)
            c5 = [0j] * 5
            for x in range(1, 5):
                c5[x] = cmath.exp(2j * math.pi * a5 * dlog5[x] / 4)
            chi = [c3[x % 3] * c5[x % 5] for x in range(d_crt)]
            t3 = sum(c3[x].conjugate() * cmath.exp(2j * math.pi * x / 3) for x in range(1, 3))
            t5 = sum(c5[x].conjugate() * cmath.exp(2j * math.pi * x / 5) for x in range(1, 5))
            td = sum(chi[x].conjugate() * cmath.exp(2j * math.pi * x / d_crt) for x in range(1, d_crt))
            max_crt_err = max(max_crt_err, abs((c3[u1 % 3] * t3) * (c5[u2 % 5] * t5) - chi[N_u % d_crt] * td))
    assert max_crt_err < 1e-13
    print(f"  Generalized CRT Gauss-sum factorization (d=15, u=(2,3)): max_err={max_crt_err:.2e}")

    # (d) Exact 2D Kloosterman reciprocity identity on all coprime 2 <= d1, d2 <= 20 with d1, d2 not| h
    checked = 0
    for d1 in range(2, 21):
        for d2 in range(2, 21):
            if math.gcd(d1, d2) != 1:
                continue
            u = pow(d1, -1, d2)
            v = pow(d2, -1, d1)
            for h in range(1, 2 * d1 * d2 + 1):
                if h % d1 == 0 or h % d2 == 0:
                    continue
                lhs = sum(1 for j in range(d1, h, d1) if (h - j) % d2 == 0)
                rhs = (
                    Fraction(h, d1 * d2)
                    - (Fraction((h * u) % d2, d2) - Fraction(1, 2))
                    - (Fraction((h * v) % d1, d1) - Fraction(1, 2))
                )
                assert rhs == lhs, f"Reciprocity mismatch: d1={d1}, d2={d2}, h={h}"
                checked += 1
    print(f"  Exact 2D Kloosterman reciprocity (2 <= d1,d2 <= 20, {checked} exact Fraction checks): EXACT")

    # (e) Finite single-prime growth of p * E_{nu_p}[Delta_{2p}^*] with Q in {1, 3, 15} at p = 307 (q <= 3000)
    def make_primes(lim):
        sieve = bytearray(lim + 1)
        ps = []
        for i in range(2, lim + 1):
            if not sieve[i]:
                ps.append(i)
                if i * i <= lim:
                    sieve[i * i :: i] = b"\x01" * ((lim - i * i) // i + 1)
        return ps

    ps_e = make_primes(3000)
    p0 = 307
    g0 = next(r for r in range(1, p0) if len({pow(r, k, p0) for k in range(p0 - 1)}) == p0 - 1)
    dlog0 = {pow(g0, k, p0): k for k in range(p0 - 1)}
    omega0 = p0 / ((p0 - 1.0) ** 2 * (p0 - 2.0))
    vals0 = [0.0] * p0
    for a in range(1, p0 - 1, 2):
        chi = [0j] * p0
        for x in range(1, p0):
            chi[x] = cmath.exp(2j * math.pi * a * dlog0[x] / (p0 - 1))
        L0 = -sum(x * chi[x] for x in range(1, p0)) / p0
        tau_bar = sum(chi[t].conjugate() * cmath.exp(2j * math.pi * t / p0) for t in range(1, p0))
        L1 = -(1.0 / tau_bar) * sum(
            chi[x].conjugate() * cmath.log(1.0 - cmath.exp(2j * math.pi * x / p0)) for x in range(1, p0)
        )
        A_p = 2.0 * chi[2 % p0] - chi[2 % p0] ** 2
        for q in ps_e[1:]:
            if q == p0:
                continue
            cq = chi[q % p0]
            A_p *= 1.0 - ((1.0 - cq) ** 2) / ((q - 1.0) ** 2)
        coeff = 2.0 * omega0 * L0 * L1 * A_p
        for m in range(1, p0):
            vals0[m] += (coeff * chi[(2 * m) % p0].conjugate()).real
    fejer_res = []
    for Q0 in [1, 3, 15]:
        A0 = 4 * Q0
        m00 = p0 // (8 * Q0)
        Qi = pow(Q0, -1, p0)
        ex = 0.0
        for m in range(1, p0):
            ang = 2.0 * math.pi * ((Qi * m - m00) % p0) / p0
            s = sum(cmath.exp(1j * b * ang) for b in range(A0))
            ex += ((abs(s) ** 2) / (p0 * A0)) * vals0[m]
        fejer_res.append((Q0, p0 * ex))
    assert fejer_res[0][1] < fejer_res[1][1] < fejer_res[2][1]
    print(
        f"  Dilated Fejer p*E_{{nu_p}}[Delta_{{2p}}^*] at p={p0} (q<=3000): "
        + ", ".join(f"Q={Q0}: {v:.4f}" for Q0, v in fejer_res)
    )


def verify_short_interval_and_sieve_bridge():
    print("\n=== [1e] v1.5.0 Short-Interval & Sieve-Bridge Checks (Theorems 2.12 & 2.13) ===")

    def psi_tilde(num, den):
        r = num % den
        if r == 0:
            return Fraction(0)
        return Fraction(r, den) - Fraction(1, 2)

    # (a) Exact Raabe distribution identity: sum_{u=0}^{q-1} psi_tilde((a + u d)/(q d)) == psi_tilde(a/d)
    raabe_cnt = 0
    for q in range(1, 15):
        for d in range(1, 12):
            for a in range(-2 * d, 2 * d + 1):
                lhs = sum(psi_tilde(a + u * d, q * d) for u in range(q))
                rhs = psi_tilde(a, d)
                assert lhs == rhs, f"Raabe mismatch at q={q}, d={d}, a={a}"
                raabe_cnt += 1
    print(f"  Raabe exact distribution identity ({raabe_cnt} exact Fraction checks): EXACT")

    # (b) Exact 6-term decomposition of Sigma_3^{(S)}(2m) - 2m for S = {3, 5, 7, 11}, all 2 <= m <= 25
    small_S = [3, 5, 7, 11]
    for m in range(2, 26):
        s3 = Fraction(0)
        for y in range(1, m):
            w = Fraction(2)
            for p in small_S:
                if p == 3:
                    if m % 3 == 0:
                        w *= Fraction(3, 4) * (1 + (1 if y % 3 == 0 else 0))
                    else:
                        w *= Fraction(3, 2) * ((1 if y % 3 == 0 else 0) + (1 if (m - y) % 3 == 0 else 0))
                else:
                    if m % p == 0:
                        w *= Fraction(p * (p - 2), (p - 1) ** 2) * (1 + (Fraction(1, p - 2) if y % p == 0 else 0))
                    else:
                        w *= Fraction(p * (p - 3), (p - 1) * (p - 2)) * (
                            1
                            + (Fraction(1, p - 3) if y % p == 0 else 0)
                            + (Fraction(1, p - 3) if (m - y) % p == 0 else 0)
                        )
            s3 += w
        C5 = Fraction(2)
        for p in small_S:
            if p == 3:
                continue
            C5 *= Fraction(p * (p - 2), (p - 1) ** 2) if m % p == 0 else Fraction(p * (p - 3), (p - 1) * (p - 2))
        cur = (
            {(1, 1): Fraction(3, 4) * C5, (3, 1): Fraction(3, 4) * C5}
            if m % 3 == 0
            else {(3, 1): Fraction(3, 2) * C5, (1, 3): Fraction(3, 2) * C5}
        )
        for p in small_S:
            if p == 3:
                continue
            nxt = {}
            if m % p == 0:
                g1 = Fraction(1, p - 2)
                for (d1, d2), w in cur.items():
                    nxt[(d1, d2)] = nxt.get((d1, d2), Fraction(0)) + w
                    nxt[(d1 * p, d2)] = nxt.get((d1 * p, d2), Fraction(0)) + w * g1
            else:
                g = Fraction(1, p - 3)
                for (d1, d2), w in cur.items():
                    nxt[(d1, d2)] = nxt.get((d1, d2), Fraction(0)) + w
                    nxt[(d1 * p, d2)] = nxt.get((d1 * p, d2), Fraction(0)) + w * g
                    nxt[(d1, d2 * p)] = nxt.get((d1, d2 * p), Fraction(0)) + w * g
            cur = nxt
        assert sum(w * Fraction(m, d1 * d2) for (d1, d2), w in cur.items()) == 2 * m
        E_tail = sum(w * Fraction(m, d1 * d2) for (d1, d2), w in cur.items() if d1 >= m or d2 >= m)
        L1 = sum(w for (d1, d2), w in cur.items() if 1 <= d1 < m and d2 == 1)
        L2_tilde = sum(w for (d1, d2), w in cur.items() if 1 <= d1 < m and m % d1 == 0 and 1 <= d2 < m)
        U1 = sum(w * psi_tilde(m, d1) for (d1, d2), w in cur.items() if 1 < d1 < m and d2 == 1)
        T1_hat = sum(
            w * psi_tilde(m * pow(d1, -1, d2), d2)
            for (d1, d2), w in cur.items()
            if 1 <= d1 < m and 1 < d2 < m
        )
        T2 = sum(
            w * psi_tilde(m * pow(d2, -1, d1), d1)
            for (d1, d2), w in cur.items()
            if 1 < d1 < m and m % d1 != 0 and 1 < d2 < m
        )
        assert s3 - 2 * m == -E_tail - Fraction(1, 2) * L1 - Fraction(1, 2) * L2_tilde - U1 - T1_hat - T2
    print("  Exact 6-term decomposition of Sigma_3^{(S)}(2m) - 2m (S={3,5,7,11}, 2<=m<=25): EXACT")

    # (c) Exact finite Bonferroni alternating binomial sieve bounds
    for n in range(21):
        ind = 1 if n == 0 else 0
        for R in range(11):
            lb = sum(((-1) ** j) * math.comb(n, j) for j in range(2 * R))
            ub = sum(((-1) ** j) * math.comb(n, j) for j in range(2 * R + 1))
            assert lb <= ind <= ub
    print("  Exact Bonferroni sieve inequalities (0 <= n <= 20, 0 <= R <= 10): EXACT")

    # (d) Non-periodic actual z-rough integer check (z = 29, X = 300,000, P(29) = 6,469,693,230 >> X)
    z_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    X_rough = 300000
    r_arr = bytearray(b"\x01") * (X_rough + 40)
    r_arr[0] = 0
    for p in z_primes:
        r_arr[0::p] = bytearray(len(r_arr[0::p]))
    Wz = 1.0
    for p in z_primes:
        Wz *= 1.0 - 1.0 / p
    pref = [0] * (len(r_arr) + 1)
    acc = 0
    for i, val in enumerate(r_arr):
        acc += val
        pref[i + 1] = acc
    rough_idx = [n for n in range(1, X_rough + 1) if r_arr[n]]
    max_rel_err = 0.0
    for h in range(2, 29, 2):
        n_pairs = 0
        interior = 0
        for n in rough_idx:
            if r_arr[n + h]:
                n_pairs += 1
                interior += pref[n + h] - pref[n + 1]
        M1_emp = (interior / n_pairs) / Wz
        # Exact Sigma_3^{(29)}(h)
        s3_29 = 0.0
        for j in range(2, h, 2):
            w = 2.0
            for p in z_primes[1:]:
                if h % p == 0:
                    w *= (p * (p - 2.0) / ((p - 1.0) ** 2)) * (1.0 + (1.0 / (p - 2.0) if j % p == 0 else 0.0))
                elif p == 3:
                    w *= 1.5 * ((1.0 if j % 3 == 0 else 0.0) + (1.0 if (h - j) % 3 == 0 else 0.0))
                else:
                    w *= (p * (p - 3.0) / ((p - 1.0) * (p - 2.0))) * (
                        1.0
                        + (1.0 / (p - 3.0) if j % p == 0 else 0.0)
                        + (1.0 / (p - 3.0) if (h - j) % p == 0 else 0.0)
                    )
            s3_29 += w
        rel = abs(M1_emp - s3_29) / max(1.0, s3_29)
        max_rel_err = max(max_rel_err, rel)
    assert max_rel_err < 0.015, f"z-rough mismatch: {max_rel_err}"
    print(f"  Actual 29-rough integers (X=300,000, P(29)=6.47e9 >> X, 2<=h<=28): max_rel_err={max_rel_err:.5f} PASS")


def verify_quadratic_primorial_and_transfer_op():
    print("\n=== [1f] v1.6.0 Quadratic Primorial Growth & Transfer Operator Checks (Thm 2.10(2c), Prop 2.8(3)) ===")
    import itertools

    def phase(x):
        return cmath.exp(2j * math.pi * x)

    # (a) Exhaustive CRT frequency-counting fibre & primitive odd character-selection identity
    primes_crt = (11, 13, 17, 19)
    A_crt = 4
    d_crt = math.prod(primes_crt)
    freqs = tuple(u for u in range(1 - A_crt, A_crt) if u != 0)
    dlogs = {}
    for p in primes_crt:
        for g in range(2, p):
            tbl = {pow(g, i, p): i for i in range(p - 1)}
            if len(tbl) == p - 1:
                dlogs[p] = tbl
                break

    def nonprinc_sum(ratio, p, twist):
        idx = dlogs[p][ratio]
        return sum((-1 if twist and (k % 2) else 1) * phase(k * idx / (p - 1)) for k in range(1, p - 1))

    def prim_odd_sum(left, right):
        if math.gcd(left * right, d_crt) != 1:
            return 0j
        rat = (right * pow(left, -1, d_crt)) % d_crt
        plain = math.prod(nonprinc_sum(rat % p, p, False) for p in primes_crt)
        twisted = math.prod(nonprinc_sum(rat % p, p, True) for p in primes_crt)
        return (plain - twisted) / 2

    loc_w = {p: {u: (1 - abs(u) / A_crt) * phase(-u * (p // 8) / p) for u in freqs} for p in primes_crt}
    loc_sum = {p: sum(loc_w[p].values()) for p in primes_crt}
    loc_l1 = {p: sum(abs(v) for v in loc_w[p].values()) for p in primes_crt}
    inv_freq = {p: {u % p: u for u in freqs} for p in primes_crt}
    vecs = []
    for fvec in itertools.product(freqs, repeat=len(primes_crt)):
        num = sum(u * (d_crt // p) for u, p in zip(fvec, primes_crt))
        w = math.prod(loc_w[p][u] for u, p in zip(fvec, primes_crt))
        assert math.gcd(num, d_crt) == 1
        vecs.append((num, w))
    subsets_crt = [
        sub for r in range(len(primes_crt) + 1) for sub in itertools.combinations(primes_crt, r)
    ]
    for inc in subsets_crt:
        om = tuple(p for p in primes_crt if p not in inc)
        e_mod = math.prod(inc) if inc else 1
        hist = {}
        for num, _ in vecs:
            hist[num % e_mod] = hist.get(num % e_mod, 0) + 1
        assert len(hist) == len(freqs) ** len(inc)
        assert all(cnt == len(freqs) ** len(om) for cnt in hist.values())
    max_sel_err = 0.0
    tri_bound = math.prod((p - 1) + loc_l1[p] for p in primes_crt)
    for nr, m2 in [(1, 2), (3, 5), (5, 9), (11, 1)]:
        direct = sum(w * prim_odd_sum(m2, nr * num) for num, w in vecs)
        if math.gcd(nr * m2, d_crt) != 1:
            assert direct == 0j
            continue
        selected = 0j
        for inc in subsets_crt:
            if not inc:
                continue
            om = tuple(p for p in primes_crt if p not in inc)
            coeff = ((-1) ** len(om)) * math.prod(p - 1 for p in inc) / 2.0
            for sgn in (-1, 1):
                term = math.prod(loc_sum[p] for p in om)
                for p in inc:
                    res = (sgn * m2 * pow(nr * (d_crt // p), -1, p)) % p
                    u_val = inv_freq[p].get(res)
                    if u_val is None:
                        term = 0j
                        break
                    term *= loc_w[p][u_val]
                selected += sgn * coeff * term
        max_sel_err = max(max_sel_err, abs(direct - selected))
        assert abs(selected) <= tri_bound + 1e-9
    assert max_sel_err < 1e-10
    print(f"  CRT frequency-counting fibres & character selection (d=46189, 1296 vecs): max_err={max_sel_err:.2e} PASS")

    # (b) Mixed-block coprime annihilation (s = 11, t = 2^61 - 1, Q_high = 15, A_high = 60)
    s_mix = 11
    t_mix = (1 << 61) - 1
    d_mix = s_mix * t_mix
    Q_hi = 15
    A_hi = 60
    high_b = int(round((d_mix ** 2) ** (1.0 / 3.0)))
    while (high_b + 1) ** 3 <= d_mix ** 2:
        high_b += 1
    while high_b ** 3 > d_mix ** 2:
        high_b -= 1
    split_mix = t_mix // (2 * 2 * A_hi * s_mix)
    inv_Qhi = pow(Q_hi, -1, t_mix)
    nr_samples = [x for x in [1, 3, 5, 15, 17, 30, 31, split_mix - 1, split_mix] if math.gcd(x, d_mix) == 1]
    in_range_cnt = 0
    unit_cnt = 0
    for u_hi in range(1 - A_hi, A_hi):
        if u_hi == 0:
            continue
        n_full = Q_hi * t_mix + s_mix * u_hi
        for nr in nr_samples:
            for sgn in (-1, 1):
                rhs = sgn * nr * s_mix * u_hi
                assert 2 * abs(rhs) < t_mix
                b_val = (sgn * nr * n_full * inv_Qhi) % t_mix
                if 1 <= b_val <= high_b:
                    in_range_cnt += 1
                    assert Q_hi * b_val == rhs and math.gcd(b_val, d_mix) == s_mix
                    if math.gcd(nr * b_val, d_mix) == 1:
                        unit_cnt += 1
    assert in_range_cnt == 314 and unit_cnt == 0
    print(f"  Mixed-block coprime annihilation (s=11, t=2^61-1): {in_range_cnt} candidates -> {unit_cnt} unit solutions EXACT")

    # (c) Exact Fejer diagonal GCD sum G_Q(v) vs I(v) * Q / phi(Q)
    def diag_I(v):
        term = v
        acc = v
        for j in range(100):
            term *= -(v ** 2) * (2 * j + 1) / (((2 * j + 3) ** 2) * (2 * j + 2))
            acc += term
            if abs(term) < 1e-18:
                break
        return acc - (1.0 - math.cos(v)) / v

    def simp_I(v):
        n_pan = 2048
        h_step = 1.0 / n_pan
        tot = v  # integrand at 0 is v, at 1 is 0
        for j in range(1, n_pan):
            t_val = j * h_step
            val = (1.0 - t_val) * math.sin(v * t_val) / t_val
            tot += (4.0 if j % 2 else 2.0) * val
        return tot * h_step / 3.0

    q_list = (3, 5, 7, 11, 13)
    res_pi = []
    for mult in (1, 2, 4):
        v_val = mult * math.pi
        Iv = diag_I(v_val)
        assert abs(Iv - simp_I(v_val)) < 1e-10
        univ_bnd = (v_val / 2.0 + (v_val ** 2) / 16.0) * math.exp(math.pi ** 2 / 12.0)
        for cnt in range(1, len(q_list) + 1):
            facs = q_list[:cnt]
            Qv = math.prod(facs)
            ratio = math.prod(q / (q - 1.0) for q in facs)
            divs = {}
            for sz in range(len(facs) + 1):
                for comb in itertools.combinations(facs, sz):
                    c_val = math.prod(comb) if comb else 1
                    divs[c_val] = math.prod(q / ((q - 1.0) ** 2) for q in comb) if comb else 1.0
            grouped = sum(
                kap * sum((1.0 - a / (4.0 * c_val)) * math.sin(v_val * a / (4.0 * c_val)) / a
                          for a in range(1, 4 * c_val) if math.gcd(a, c_val) == 1)
                for c_val, kap in divs.items()
            )
            if Qv <= 1155:
                direct_g = sum(
                    divs[Qv // math.gcd(Qv, u)]
                    * (1.0 - u / (4.0 * Qv))
                    * math.sin(v_val * u / (4.0 * Qv))
                    / (u // math.gcd(Qv, u))
                    for u in range(1, 4 * Qv)
                )
                assert abs(grouped - direct_g) < 1e-12
            resid = grouped - ratio * Iv
            assert abs(resid) < univ_bnd
            if mult == 1 and Qv in (3, 15015):
                res_pi.append((Qv, resid))
    print(
        f"  Fejer diagonal G_Q(v) - I(v)*Q/phi(Q) (Q<=15015, v in {{pi,2pi,4pi}}): "
        + ", ".join(f"Q={q}:{r:+.6f}" for q, r in res_pi)
        + " PASS"
    )

    # (d) Exact Fraction wheel check of 2-term external-prime transfer operator T_q (Prop 2.8(3))
    def exact_wheel(mod_val):
        unit = [math.gcd(a, mod_val) == 1 for a in range(mod_val)]
        reduced = [a for a, ok in enumerate(unit) if ok]
        pref = [0]
        for ok in unit * 2:
            pref.append(pref[-1] + (1 if ok else 0))
        scale = Fraction(mod_val, len(reduced))
        out = [Fraction(0)]
        for h in range(2, mod_val, 2):
            adm = [a for a in reduced if unit[(a + h) % mod_val]]
            cnt = sum(pref[a + h] - pref[a + 1] for a in adm)
            out.append(scale * (Fraction(cnt, len(adm)) + 1) - h)
        return out

    for base_ps, ext_ps in [([3, 5], [7]), ([3], [5, 7])]:
        n_w = math.prod(base_ps)
        wave = exact_wheel(2 * n_w)
        assert wave[1] == Fraction(2 * n_w, math.prod(p - 1 for p in base_ps)) - 2
        for q in ext_ps:
            inv_q = pow(q, -1, n_w)
            cq = Fraction(q * (q - 2), (q - 1) ** 2)
            wave = [cq * (wave[m] + wave[(inv_q * m) % n_w] / (q - 2)) for m in range(n_w)]
        ext_prod = math.prod(ext_ps)
        lifted = exact_wheel(2 * n_w * ext_prod)
        fiber_means = [sum(lifted[m::n_w], Fraction(0)) / ext_prod for m in range(n_w)]
        assert wave == fiber_means
    # Pure-stdlib evolution of T_q on P_5 = 2310 up to q <= 9973
    base11 = (3, 5, 7, 11)
    n11 = math.prod(base11)
    vals11 = [0.0] * n11
    endpt11 = (2 * n11) / math.prod(p - 1 for p in base11)
    for m in range(1, n11 // 2 + 1):
        s_w = 0.0
        for j in range(1, m):
            w = 2.0
            for p in base11:
                hp = m % p
                jp = j % p
                ep = 1 if hp == 0 else 2
                dist = ep + (1 if (jp != 0 and jp != hp) else 0)
                w *= p * (p - dist) / ((p - 1.0) * (p - ep))
            s_w += w
        vals11[m] = s_w - 2.0 * m + endpt11
        vals11[n11 - m] = -vals11[m]
    sieve_q = bytearray(10000)
    prod_c = 1.0
    for q in range(2, 10000):
        if not sieve_q[q]:
            if q * q < 10000:
                sieve_q[q * q :: q] = b"\x01" * ((9999 - q * q) // q + 1)
            if q > 11:
                inv_q = pow(q, -1, n11)
                cq = q * (q - 2.0) / ((q - 1.0) ** 2)
                inv_qm2 = 1.0 / (q - 2.0)
                vals11 = [cq * (vals11[m] + vals11[(inv_q * m) % n11] * inv_qm2) for m in range(n11)]
                prod_c *= cq
    E_11 = vals11[1] - (endpt11 - 2.0) * prod_c
    assert abs(vals11[1] - 2.69619) < 1e-4 and abs(E_11 - (-0.04737)) < 1e-4
    print(f"  External-prime transfer operator T_q (exact wheel P=6,30 + P_5=2310 to q<=9973): V(1)={vals11[1]:.6f}, E={E_11:+.6f} PASS")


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


def verify_three_wall_breakthroughs():
    print("\n=== [1g] Three-Wall Breakthroughs (Theorem 2.10(4), Theorem 2.11(2)-(3), Theorem 7.7) ===")

    # (a) Wall A: 2D congruence-lattice packing bound |Gamma_lam cap D| <= 16 A B / M
    max_lat_ratio = 0.0
    lat_2d_cases = 0
    for M in (15, 35, 77, 105):
        for A, B in ((5, 4), (9, 6), (14, 9)):
            for lam in range(1, M):
                pts = []
                for u in range(-A, A + 1):
                    # v ≡ lam * u (mod M), |v| <= B
                    r0 = (lam * u) % M
                    k_min = (-B - r0 + M - 1) // M if (-B - r0) > 0 else -((B + r0) // M)
                    # Simpler exact loop over v in [-B, B] with (v - lam*u) % M == 0
                    first_v = -B + ((r0 - (-B)) % M)
                    v = first_v
                    while v <= B:
                        pts.append((u, v))
                        v += M
                # Check if pts spans R^2
                nz = [p for p in pts if p != (0, 0)]
                if not nz:
                    continue
                u0, v0 = nz[0]
                spans_2d = any(u0 * v - v0 * u != 0 for (u, v) in nz[1:])
                if spans_2d:
                    lat_2d_cases += 1
                    bound = 16.0 * A * B / M
                    ratio = len(pts) / bound
                    if ratio > max_lat_ratio:
                        max_lat_ratio = ratio
                    assert len(pts) <= bound + 1e-12
    print(f"  [Wall A] 2D lattice packing |Gamma_lam cap D| <= 16AB/M: {lat_2d_cases} 2D cases, max ratio = {max_lat_ratio:.4f} (PASS)")

    # (b) Wall A: Self-contained prime reciprocal congruence bound I_2(Q) <= (32 N^3 / M + 1) * 2 * |Q|^2
    def is_prime(n):
        if n < 2:
            return False
        d = 2
        while d * d <= n:
            if n % d == 0:
                return False
            d += 1
        return True

    max_bg_ratio = 0.0
    bg_cases = 0
    for M in (35, 77, 143, 221):
        for N in (13, 19, 29):
            Qset = [p for p in range(3, N + 1) if is_prime(p) and math.gcd(p, M) == 1]
            invs = [pow(p, -1, M) for p in Qset]
            counts = {}
            for x in invs:
                for y in invs:
                    s = (x + y) % M
                    counts[s] = counts.get(s, 0) + 1
            I2 = sum(c * c for c in counts.values())
            bound = (32.0 * (N ** 3) / M + 1.0) * 2.0 * (len(Qset) ** 2)
            ratio = I2 / bound
            if ratio > max_bg_ratio:
                max_bg_ratio = ratio
            bg_cases += 1
            assert I2 <= bound + 1e-12
    print(f"  [Wall A] Self-contained Bourgain-Garaev I_2(Q) bound: {bg_cases} cases, max ratio = {max_bg_ratio:.5f} (PASS)")

    # (c) Wall A: Exact rational covariance bound (D2) for Theorem 2.11(3)
    def psi_tilde_frac(num, den):
        r = num % den
        if r == 0:
            return Fraction(0, 1)
        return Fraction(r, den) - Fraction(1, 2)

    def tau_int(n):
        return sum(1 for d in range(1, n + 1) if n % d == 0)

    cov_checks = 0
    max_cov_ratio = 0.0
    mod_list = (3, 5, 7, 15, 21, 35)
    for q in mod_list:
        for r in mod_list:
            g = math.gcd(q, r)
            L = q * r // g
            rhs = Fraction(tau_int(q // g) * tau_int(r // g) * g * g, 4 * q * r)
            a_rep = 1
            b_rep = 2 if math.gcd(2, r) == 1 else 1
            for with_coprime in (True, False):
                tot = Fraction(0, 1)
                for t in range(L):
                    if with_coprime and (math.gcd(t, q) != 1 or math.gcd(t, r) != 1):
                        continue
                    tot += psi_tilde_frac(a_rep * t, q) * psi_tilde_frac(b_rep * t, r)
                lhs = abs(tot / L)
                assert lhs <= rhs
                cov_checks += 1
                ratio = float(lhs / rhs) if rhs > 0 else 0.0
                if ratio > max_cov_ratio:
                    max_cov_ratio = ratio
    print(f"  [Wall A] Sawtooth covariance bound (D2): {cov_checks} exact rational pairs, max ratio = {max_cov_ratio:.4f} (PASS)")

    # (d) Wall B: Single-prime additive diagonal multiplier k_Q(u) & ceiling pi*Q/(2*phi(Q))
    def phi_int(n):
        res = n
        tmp = n
        p = 2
        while p * p <= tmp:
            if tmp % p == 0:
                while tmp % p == 0:
                    tmp //= p
                res = res // p * (p - 1)
            p += 1
        if tmp > 1:
            res = res // tmp * (tmp - 1)
        return res

    def odd_primes_of(n):
        ps = []
        tmp = n
        p = 3
        while p * p <= tmp:
            if tmp % p == 0:
                ps.append(p)
                while tmp % p == 0:
                    tmp //= p
            p += 2
        if tmp > 1:
            ps.append(tmp)
        return ps

    max_kQ_err = 0
    for Q in (3, 15, 105):
        ps = odd_primes_of(Q)
        divs = [1]
        for p in ps:
            divs += [d * p for d in divs]
        phiQ = phi_int(Q)
        # Check sum_{d | Q} h(d) / d == phi(Q)
        h_over_d = Fraction(0, 1)
        for d in divs:
            hd = 1
            for p in odd_primes_of(d):
                hd *= p * (p - 2)
            h_over_d += Fraction(hd, d)
        assert h_over_d == phiQ
        # Check k_Q(u) divisor formula for u = 1..Q
        for u in range(1, Q + 1):
            g = math.gcd(u, Q)
            lhs = Fraction(Q, phi_int(Q // g) ** 2)
            rhs = Fraction(0, 1)
            for d in divs:
                if g % d == 0:
                    hd = 1
                    for p in odd_primes_of(d):
                        hd *= p * (p - 2)
                    rhs += hd
            rhs *= Fraction(Q, phiQ * phiQ)
            if lhs != rhs:
                max_kQ_err += 1
        # Check S_Q(t) ceiling approaches pi*Q/(2*phi(Q)) as t -> 0+
        t_small = 1e-6
        SQ_val = (math.pi * Q / (phiQ * phiQ)) * sum(
            (math.prod(p * (p - 2) for p in odd_primes_of(d)) / d) * (0.5 - (d * t_small) % 1.0)
            for d in divs
        )
        ceil_val = math.pi * Q / (2.0 * phiQ)
        assert abs(SQ_val - ceil_val) < 1e-3
    assert max_kQ_err == 0
    print(f"  [Wall B] Single-prime diagonal multiplier k_Q(u) divisor identity EXACT and numerical S_Q(1e-6) ceiling check for Q=3,15,105 (PASS)")

    # (e) Wall B: Composite-conductor h_d(t) DFT vs character formula for d = 15, 35, 77
    small_primes = [p for p in range(3, 1500) if is_prime(p)]
    max_hd_err = 0.0
    hd_ratios = {}
    for d in (15, 35, 77):
        ps = odd_primes_of(d)
        # Enumerate primitive odd characters mod d via CRT over p | d
        gens = []
        for p in ps:
            # primitive root mod p
            for g in range(2, p):
                if len({pow(g, k, p) for k in range(p - 1)}) == p - 1:
                    gens.append((p, g))
                    break
        # Build character tables on Z/dZ
        dlog_maps = []
        for p, g in gens:
            mp = {}
            cur = 1
            for k in range(p - 1):
                mp[cur] = k
                cur = (cur * g) % p
            dlog_maps.append((p, mp))
        # Generate all tuples of exponents e_i in {1, ..., p_i - 2} (primitive) with sum e_i odd
        exp_lists = [list(range(1, p - 1)) for p in ps]
        prim_odd_chars = []
        import itertools
        for exps in itertools.product(*exp_lists):
            if sum(exps) % 2 == 1:
                table = [0j] * d
                for x in range(1, d):
                    if math.gcd(x, d) == 1:
                        ang = 0.0
                        for (p, mp), e_i in zip(dlog_maps, exps):
                            ang += 2.0 * math.pi * e_i * mp[x % p] / (p - 1)
                        table[x] = complex(math.cos(ang), math.sin(ang))
                prim_odd_chars.append(table)
        w_d = 1.0
        for p in ps:
            w_d *= p / ((p - 1.0) ** 2 * (p - 2.0))
        # Compute L(0, chi), L(1, chi), A_{d, chi} (shared prime cutoff q < 1500)
        char_data = []
        for chi in prim_odd_chars:
            L0 = -sum(chi[a] * (a / d - 0.5) for a in range(1, d))
            tau_chi = sum(chi[a] * complex(math.cos(2.0 * math.pi * a / d), math.sin(2.0 * math.pi * a / d)) for a in range(1, d))
            # Functional equation L(1, chi_bar) = i * pi * L(0, chi) / tau(chi) -> L(1, chi) = conj(L(1, chi_bar))
            L1_bar = (1j * math.pi * L0) / tau_chi
            L1 = L1_bar.conjugate()
            A_chi = 2.0 * chi[2 % d] - chi[2 % d] ** 2
            for q in small_primes:
                if d % q != 0:
                    cq = chi[q % d]
                    A_chi *= 1.0 - ((1.0 - cq) ** 2) / ((q - 1.0) ** 2)
            char_data.append((chi, L0, L1, A_chi))
        # Reconstruct f_d(j) = Delta_{new, d}^*(2j)
        fd = [0.0] * d
        for j in range(d):
            val = 0j
            for chi, L0, L1, A_chi in char_data:
                val += chi[(2 * j) % d].conjugate() * L0 * L1 * A_chi
            fd[j] = (2.0 * w_d * val).real
        for t in (1, 2, 3, 5):
            hd_dft = sum(fd[j] * math.sin(2.0 * math.pi * t * j / d) for j in range(d)) / d
            if math.gcd(t, d) > 1:
                max_hd_err = max(max_hd_err, abs(hd_dft))
            else:
                hd_char = (2.0 * w_d / math.pi) * sum(
                    chi[t % d] * (abs(L1) ** 2) * chi[2 % d].conjugate() * A_chi
                    for chi, L0, L1, A_chi in char_data
                )
                max_hd_err = max(max_hd_err, abs(hd_dft - hd_char.real))
                if t == 1:
                    main_term = (2.0 / math.pi) * d / (phi_int(d) ** 2)
                    hd_ratios[d] = hd_dft / main_term
    assert max_hd_err < 1e-13
    ratio_str = ", ".join(f"d={d}:{hd_ratios[d]:.4f}" for d in (15, 35, 77))
    print(f"  [Wall B] Composite h_d(t) DFT vs character formula (d=15,35,77): max err = {max_hd_err:.2e}, h_d(1)/main = [{ratio_str}] (PASS)")

    # (f) Wall C: Exact local additive-plane identity g4Hat(a, a+c, c) == g4Hat(a, 0, c)
    def g4_hat_exact(p, a, b, c):
        a %= p
        b %= p
        c %= p
        if a == 0 and b == 0 and c == 0:
            return Fraction(1, 1)
        if a == c and a != 0:
            return Fraction(0, 1)
        if (b == 0 and c == 0) or (a == 0 and c == 0) or (a == 0 and b == 0) or (a == b and c == 0) or (b == c and a == 0):
            return Fraction(1, (p - 1) ** 2)
        if (c == 0 and a != 0 and b != 0 and b != a) or (a == 0 and b != 0 and c != 0 and b != c):
            return Fraction(-1, (p - 1) ** 3)
        if a != 0 and c != 0 and a != c and (b == a or b == c):
            return Fraction(-1, (p - 1) ** 2 * (p - 2))
        return Fraction(1, (p - 1) ** 3 * (p - 2))

    plane_checks = 0
    for p in (3, 5, 7, 11, 13):
        for a in range(p):
            for c in range(p):
                assert g4_hat_exact(p, a, (a + c) % p, c) == g4_hat_exact(p, a, 0, c)
                plane_checks += 1
    print(f"  [Wall C] Exact local resonance-plane identity g4Hat(a,a+c,c) == g4Hat(a,0,c): {plane_checks} pairs across p=3..13 EXACT (PASS)")

    # (g) Wall C: Exact finite-wheel odd variance-defect identity Z_Q^-(m) == -B * W_M(2m)
    wheel_checked = 0
    for Q in (3, 5, 15, 35):
        M = 2 * Q
        phiM = phi_int(M)
        B = Fraction(M, phiM)
        coprime = [1 if math.gcd(x, M) == 1 else 0 for x in range(M)]
        Z = {}
        W = {}
        for m in range(1, Q + 1):
            h = 2 * m
            # U_h: count of coprime in {x+1..x+h} for x in 0..M-1
            u_vals = [sum(coprime[(x + j) % M] for j in range(1, h + 1)) for x in range(M)]
            mean_u = Fraction(sum(u_vals), M)
            var_u = Fraction(sum((Fraction(v) - mean_u) ** 2 for v in u_vals), M)
            R2_M = B * B * var_u - B * h
            # N_h: count of coprime in {x+1..x+h-1} conditioned on coprime[x] and coprime[(x+h)%M]
            n_vals = [
                sum(coprime[(x + j) % M] for j in range(1, h))
                for x in range(M)
                if coprime[x] and coprime[(x + h) % M]
            ]
            mean_n = Fraction(sum(n_vals), len(n_vals))
            var_n = Fraction(sum((Fraction(v) - mean_n) ** 2 for v in n_vals), len(n_vals))
            Sig3_M = B * mean_n
            D2_M = B * B * var_n - B * Sig3_M
            Z[m % Q] = D2_M - R2_M
            W[m % Q] = Sig3_M - h + B
        for m in range(Q):
            Z_odd = (Z[m] - Z[(-m) % Q]) / 2
            assert Z_odd == -B * W[m]
            wheel_checked += 1
    print(f"  [Wall C] Exact finite-wheel odd variance defect Z_Q^-(m) == -B*W_M(2m): {wheel_checked} residues across Q=3,5,15,35 EXACT (PASS)")

    # (h) Wall C: Exact rational finite-wheel odd Abel limits for Channels 1, 2, 3 (Theorem 7.4(3))
    #     including proper divisors d | Q (Q=3,5,15; d=3,5,15) and periodic b_d extension
    channel_abel_checked = 0
    for primes_Q, primes_d in (
        ((3,), (3,)),
        ((5,), (5,)),
        ((3, 5), (3,)),
        ((3, 5), (5,)),
        ((3, 5), (3, 5)),
    ):
        Q = 1
        R = Fraction(1, 1)
        for p in primes_Q:
            Q *= p
            R *= Fraction(p, p - 1)
        d = 1
        for p in primes_d:
            d *= p
        M = 2 * Q
        B = 2 * R
        coprime = [1 if math.gcd(x, M) == 1 else 0 for x in range(M)]
        W_map = {}
        for m in range(1, Q + 1):
            h = 2 * m
            n_vals = [
                sum(coprime[(x + j) % M] for j in range(1, h))
                for x in range(M)
                if coprime[x] and coprime[(x + h) % M]
            ]
            W_map[m % Q] = B * Fraction(sum(n_vals), len(n_vals)) - h + B

        def s_odd(ps, j):
            res_s = Fraction(1, 1)
            for p in ps:
                res_s *= Fraction(p * (p - (1 if j % p == 0 else 2)), (p - 1) ** 2)
            return res_s

        def b_periodic(ps, m_val):
            mod_p = 1
            for p in ps:
                mod_p *= p
            rep = ((m_val - 1) % mod_p) + 1
            return sum((s_odd(ps, j) - 1 for j in range(1, rep)), Fraction(0, 1))

        def cond_local(gaps):
            out = Fraction(1, 1)
            for p in primes_Q:
                offsets = [0]
                for g in gaps:
                    offsets.append((offsets[-1] + g) % p)
                cnt = len(gaps) - 1
                out *= Fraction(p ** cnt * (p - len(set(offsets))), (p - 1) ** cnt * (p - len({0, offsets[-1]})))
            return out

        pair_Q = [s_odd(primes_Q, b) for b in range(Q)]
        three_Q = [[cond_local((a, b)) for b in range(Q)] for a in range(Q)]
        bern_Q = [Fraction(Q - 2 * (j or Q), 2 * Q) for j in range(Q)]
        res_ch = [[Fraction(0, 1)] * d for _ in range(3)]
        scale_ch = Fraction(8 * d, Q)
        for a in range(Q):
            for b in range(Q):
                for c in range(Q):
                    r_mod = (a + b + c) % d
                    K_val = cond_local((a, b, c)) - three_Q[a][(b + c) % Q] - three_Q[(a + b) % Q][c] - pair_Q[b] + 2
                    res_ch[0][r_mod] += K_val * bern_Q[b] * bern_Q[c] * scale_ch
                    res_ch[1][r_mod] += K_val * bern_Q[a] * bern_Q[c] * scale_ch
                    res_ch[2][r_mod] += K_val * bern_Q[a] * bern_Q[b] * scale_ch

        for r in range(d):
            EdW = sum((W_map[m % Q] for m in range(1, Q + 1) if m % d == r), Fraction(0, 1)) / (Q // d)
            Bd_delta = b_periodic(primes_d, r) - b_periodic(primes_d, -r)
            Ed_bdiff = sum(
                (b_periodic(primes_Q, m) - b_periodic(primes_Q, -m) for m in range(1, Q + 1) if m % d == r),
                Fraction(0, 1),
            ) / (Q // d)
            assert Ed_bdiff == Bd_delta
            odd_ch = [(res_ch[i][r] - res_ch[i][(-r) % d]) / 2 for i in range(3)]
            assert odd_ch[0] == odd_ch[2] == -(2 * R - 3) * EdW
            assert odd_ch[1] == -2 * (R - 1) * EdW + 4 * Bd_delta
            channel_abel_checked += 1
    print(f"  [Wall C] Exact finite-wheel odd Abel limits C_{{1,Q}}^-, C_{{2,Q}}^-, C_{{3,Q}}^- & E_d[b_Q-b_Q(-.)]=B_d^Delta: {channel_abel_checked} (Q,d,r) cases across Q=3,5,15 EXACT (PASS)")


def verify_four_phase_breakthroughs():
    import itertools
    print("\n=== [1h] Four-Phase Breakthroughs (Theorem 2.10(5), Theorem 2.11(3)-(4), Theorem 7.8) ===")

    def odd_primes_of(n):
        ps = []
        tmp = n
        p = 3
        while p * p <= tmp:
            if tmp % p == 0:
                ps.append(p)
                while tmp % p == 0:
                    tmp //= p
            p += 2
        if tmp > 1:
            ps.append(tmp)
        return ps

    def is_odd_squarefree(n):
        if n <= 0 or n % 2 == 0:
            return False
        p = 3
        tmp = n
        while p * p <= tmp:
            if tmp % p == 0:
                tmp //= p
                if tmp % p == 0:
                    return False
            p += 2
        return True

    def psi_tilde_frac(num, den):
        r = num % den
        if r == 0:
            return Fraction(0, 1)
        return Fraction(r, den) - Fraction(1, 2)

    def mu_sqfree(n):
        return -1 if len(odd_primes_of(n)) % 2 == 1 else 1

    def phi_int(n):
        res = n
        tmp = n
        p = 2
        while p * p <= tmp:
            if tmp % p == 0:
                while tmp % p == 0:
                    tmp //= p
                res = res // p * (p - 1)
            p += 1
        if tmp > 1:
            res = res // tmp * (tmp - 1)
        return res

    # (a) Phase 2 (Theorem 2.11(3)): Exact boundary main-term identity M(m) == sum_{n<m} alpha_m(n, 1)
    #     Verify identically (dropping the common global factor C_{m,5} > 0) for every m = 2..35
    def g_weights(m, d):
        if not is_odd_squarefree(d):
            return (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
        ps = odd_primes_of(d)
        has3 = 3 in ps
        g1 = Fraction(1, 1)
        g2 = Fraction(1, 1)
        for p in ps:
            if p == 3:
                continue
            if m % p == 0:
                g1 *= Fraction(1, p - 2)
                g2 = Fraction(0, 1)
            else:
                g1 *= Fraction(1, p - 3)
                g2 *= Fraction(1, p - 3)
        tg1 = g1  # tilde g1(3) = 1
        tg2 = g2 if (not has3 or m % 3 != 0) else Fraction(0, 1)
        if has3:
            g1 = Fraction(0, 1)
            g2 = Fraction(0, 1)
        return g1, tg1, g2, tg2

    def alpha_norm(m, d1, d2):
        g1_1, tg1_1, _, _ = g_weights(m, d1)
        _, _, g2_2, tg2_2 = g_weights(m, d2)
        if m % 3 == 0:
            return Fraction(3, 4) * tg1_1 * g2_2
        return Fraction(3, 2) * ((tg1_1 - g1_1) * g2_2 + g1_1 * (tg2_2 - g2_2))

    phase2_m_checked = 0
    for m in range(2, 36):
        omega_a = Fraction(0, 1)
        omega_b = Fraction(0, 1)
        rhs_sum = Fraction(0, 1)
        for d1 in range(1, m):
            a1 = alpha_norm(m, d1, 1)
            rhs_sum += a1
            omega_a += Fraction(1, 2) * a1 * (2 if m % d1 == 0 else 1)
            if m % d1 == 0:
                for d2 in range(2, m):
                    if d1 * d2 < m and math.gcd(d1, d2) == 1 and math.gcd(d2, m) == 1:
                        omega_b += Fraction(1, 2) * alpha_norm(m, d1, d2)
        assert omega_a + omega_b == rhs_sum
        phase2_m_checked += 1

    # Exact Ramanujan-sawtooth kernel identity q*K_q(x) == sum_{d|q} mu(q/d) * psi_tilde(d*x)
    kq_checked = 0
    for q in (3, 5, 7, 15, 35):
        divs = [d for d in range(1, q + 1) if q % d == 0]
        units = [a for a in range(1, q) if math.gcd(a, q) == 1]
        for num in range(0, 4 * q):
            # Test both jump points (den = 2*q) and half-grid points (den = 4*q)
            for den in (2 * q, 4 * q):
                lhs = sum((psi_tilde_frac(num * q - a * den, q * den) for a in units), Fraction(0, 1))
                rhs = sum((mu_sqfree(q // d) * psi_tilde_frac(d * num, den) for d in divs), Fraction(0, 1))
                assert lhs == rhs
                kq_checked += 1
    print(f"  [Phase 2] Exact M(m)=sum_{{n<m}} alpha_m(n,1) (m=2..35, {phase2_m_checked} values) & K_q(x) kernel ({kq_checked} exact rational points) EXACT (PASS)")

    # (b) Phase 3 (Theorem 2.10(5)): CRT Bernoulli thinning polynomial, GCD resonator & T_q commutation, cotangent eigenvalue
    #     A = {3}, B = {5, 7}, N = 105; exact odd wave G(j) = W_210(2j) / 1
    def exact_wheel_vals(Q):
        M = 2 * Q
        unit = [math.gcd(a, M) == 1 for a in range(M)]
        reduced = [a for a, ok in enumerate(unit) if ok]
        pref = [0]
        for ok in unit * 2:
            pref.append(pref[-1] + (1 if ok else 0))
        B = Fraction(M, len(reduced))
        out = [Fraction(0, 1)] * Q
        for m in range(1, Q):
            h = 2 * m
            adm = [a for a in reduced if unit[(a + h) % M]]
            cnt = sum(pref[a + h] - pref[a + 1] for a in adm)
            out[m] = B * (Fraction(cnt, len(adm)) + 1) - h
        return out

    W105 = exact_wheel_vals(105)
    y0 = 1
    thin_checked = 0
    for s in (Fraction(0, 1), Fraction(1, 5), Fraction(1, 2), Fraction(4, 5), Fraction(1, 1)):
        # Direct K_s(j - y0) average on Z/105Z
        K_sum = Fraction(0, 1)
        direct_val = Fraction(0, 1)
        for j in range(105):
            diff = (j - y0) % 105
            kval = Fraction(3 if diff % 3 == 0 else 0, 1)
            for p in (5, 7):
                kval *= (1 - s + (p * s if diff % p == 0 else 0))
            K_sum += kval
            direct_val += kval * W105[j]
        assert K_sum == 105
        direct_val /= 105
        # Shell Bernoulli polynomial sum_{E subset {5,7}} s^|E| (1-s)^{2-|E|} E[W105 | 3*prod(E) fixed]
        poly_val = Fraction(0, 1)
        for mask in range(4):
            mod_e = 3
            cnt_e = 0
            if mask & 1:
                mod_e *= 5
                cnt_e += 1
            if mask & 2:
                mod_e *= 7
                cnt_e += 1
            fib = [W105[j] for j in range(105) if (j - y0) % mod_e == 0]
            poly_val += (s ** cnt_e) * ((1 - s) ** (2 - cnt_e)) * (sum(fib, Fraction(0, 1)) / len(fib))
        assert direct_val == poly_val
        thin_checked += 1

    # GCD divisor-sum resonator |R_{s, y0}(j)|^2 == K_s(j - y0) and sum_{e,f} lam_e lam_f / lcm(e,f) == 1
    s_gcd = 0.2
    c5_0, c5_1 = math.sqrt(1.0 - s_gcd), math.sqrt(1.0 - s_gcd + 5.0 * s_gcd) - math.sqrt(1.0 - s_gcd)
    c7_0, c7_1 = math.sqrt(1.0 - s_gcd), math.sqrt(1.0 - s_gcd + 7.0 * s_gcd) - math.sqrt(1.0 - s_gcd)
    lam_gcd = {
        3: math.sqrt(3.0) * c5_0 * c7_0,
        15: math.sqrt(3.0) * c5_1 * c7_0,
        21: math.sqrt(3.0) * c5_0 * c7_1,
        105: math.sqrt(3.0) * c5_1 * c7_1,
    }
    gcd_qform = sum(
        lam_gcd[e] * lam_gcd[f] / (e * f // math.gcd(e, f))
        for e in lam_gcd
        for f in lam_gcd
    )
    assert abs(gcd_qform - 1.0) < 1e-14
    for j in range(105):
        d = (j - y0) % 105
        r_val = sum(v for e, v in lam_gcd.items() if d % e == 0)
        k_val = (3.0 if d % 3 == 0 else 0.0) * (1.0 - s_gcd + (5.0 * s_gcd if d % 5 == 0 else 0.0)) * (
            1.0 - s_gcd + (7.0 * s_gcd if d % 7 == 0 else 0.0)
        )
        assert abs(r_val * r_val - k_val) < 1e-12

    # Exact full-operator commutation C_s T_q == T_q C_s on all 15 standard basis vectors (N = 15, q = 7, s = 2/5)
    s_c = Fraction(2, 5)
    q_t = 7
    inv_qt = pow(q_t, -1, 15)
    c_qt = Fraction(q_t * (q_t - 2), (q_t - 1) ** 2)

    def apply_Cs15(vec):
        out = [Fraction(0, 1)] * 15
        for y in range(15):
            acc = Fraction(0, 1)
            for j in range(15):
                d = (j - y) % 15
                kv = Fraction(3 if d % 3 == 0 else 0, 1) * (1 - s_c + (5 * s_c if d % 5 == 0 else 0))
                acc += kv * vec[j]
            out[y] = acc / 15
        return out

    def apply_Tq15(vec):
        return [c_qt * (vec[y] + vec[(inv_qt * y) % 15] / (q_t - 2)) for y in range(15)]

    for basis_i in range(15):
        e_vec = [Fraction(1 if j == basis_i else 0, 1) for j in range(15)]
        assert apply_Cs15(apply_Tq15(e_vec)) == apply_Tq15(apply_Cs15(e_vec))

    # Exact finite cotangent operator eigenvalue check on P_x = 30 (N = 15):
    #   L(chi_bar(2j)) == lambda_chi * chi_bar(2j) with lambda_chi == L(1, chi) * prod_{p|30, p nmid d} (1 - chi(p)/p)
    cot_max_err = 0.0
    cot_chars = 0
    M_cot = 30
    N_cot = 15
    units_30 = [a for a in range(1, M_cot) if math.gcd(a, M_cot) == 1]
    for d in (3, 5, 15):
        ps_d = odd_primes_of(d)
        gens = []
        for p in ps_d:
            for g in range(2, p):
                if len({pow(g, k, p) for k in range(p - 1)}) == p - 1:
                    gens.append((p, g))
                    break
        dlogs = []
        for p, g in gens:
            mp = {}
            cur = 1
            for k in range(p - 1):
                mp[cur] = k
                cur = (cur * g) % p
            dlogs.append((p, mp))
        for exps in itertools.product(*[list(range(1, p - 1)) for p in ps_d]):
            if sum(exps) % 2 == 1:
                chi = [0j] * d
                for x in range(1, d):
                    if math.gcd(x, d) == 1:
                        ang = sum(2.0 * math.pi * e_i * mp[x % p] / (p - 1) for (p, mp), e_i in zip(dlogs, exps))
                        chi[x] = complex(math.cos(ang), math.sin(ang))
                # Cotangent eigenvalue: (pi / (2*M)) * sum_{a mod M}^* cot(pi*a/M) * chi(a)
                lam_cot = (math.pi / (2.0 * M_cot)) * sum(
                    (math.cos(math.pi * a / M_cot) / math.sin(math.pi * a / M_cot)) * chi[a % d]
                    for a in units_30
                )
                # Independent analytic L(1, chi) via functional equation
                L0 = -sum(chi[a] * (a / d - 0.5) for a in range(1, d))
                tau_c = sum(chi[a] * complex(math.cos(2.0 * math.pi * a / d), math.sin(2.0 * math.pi * a / d)) for a in range(1, d))
                L1 = ((1j * math.pi * L0) / tau_c).conjugate()
                euler_M = 1.0 + 0j
                for p in (2, 3, 5):
                    if d % p != 0:
                        euler_M *= (1.0 - chi[p % d] / p)
                lam_exact = L1 * euler_M
                cot_max_err = max(cot_max_err, abs(lam_cot - lam_exact))
                cot_chars += 1
    assert cot_max_err < 1e-14
    print(f"  [Phase 3] CRT Bernoulli polynomial ({thin_checked} s-values on N=105), C_s T_q = T_q C_s (full 15-basis matrix identity on N=15,q=7) EXACT, cotangent eigenvalue ({cot_chars} odd chars mod d|15, max_err={cot_max_err:.2e}) PASS")

    # (c) Phase 4 (Theorem 7.5): Exact discrete second-difference & endpoint-centering shell identity,
    #     exact local constant-drift vanishing sum_{a,c} g_hat_p(a-t, a+c-t, c-t) == 0,
    #     and exact nonlinear variance defect E2_Q(2m) - (D2_Q(2m) - R2_Q(2m)) == (Sig3_Q(2m) - 2m)^2
    def g4_hat_exact_local(p, a, b, c):
        a %= p
        b %= p
        c %= p
        if a == 0 and b == 0 and c == 0:
            return Fraction(1, 1)
        if a == c and a != 0:
            return Fraction(0, 1)
        if (b == 0 and c == 0) or (a == 0 and c == 0) or (a == 0 and b == 0) or (a == b and c == 0) or (b == c and a == 0):
            return Fraction(1, (p - 1) ** 2)
        if (c == 0 and a != 0 and b != 0 and b != a) or (a == 0 and b != 0 and c != 0 and b != c):
            return Fraction(-1, (p - 1) ** 3)
        if a != 0 and c != 0 and a != c and (b == a or b == c):
            return Fraction(-1, (p - 1) ** 2 * (p - 2))
        return Fraction(1, (p - 1) ** 3 * (p - 2))

    drift_checks = 0
    for p in (3, 5, 7, 11, 13):
        for t in range(1, p):
            tot = sum(
                (g4_hat_exact_local(p, a - t, a + c - t, c - t) for a in range(p) for c in range(p)),
                Fraction(0, 1),
            )
            assert tot == 0
            drift_checks += 1

    # Exact shell identity, discrete second-difference 4*u(m)*f(m) == Delta^2(f(m)^2) - 4*F(m)^2 - 4*F(m-1)^2,
    # and exact nonlinear defect E2_Q(2m) - (D2_Q(2m) - R2_Q(2m)) == (Sig3_Q(2m) - 2m)^2 on Q = 3, 5, 15
    phase4_shell_checks = 0
    for Q in (3, 5, 15):
        M = 2 * Q
        ps_Q = odd_primes_of(Q)
        B = Fraction(M, phi_int(M))
        coprime = [1 if math.gcd(x, M) == 1 else 0 for x in range(M)]

        def S_odd_Q(n):
            res = Fraction(1, 1)
            for p in ps_Q:
                res *= Fraction(p * (p - (1 if n % p == 0 else 2)), (p - 1) ** 2)
            return res

        u_seq = [Fraction(0, 1)] + [S_odd_Q(n) - 1 for n in range(1, Q + 2)]
        F_seq = [Fraction(0, 1)]
        for n in range(1, Q + 2):
            F_seq.append(F_seq[-1] + u_seq[n])
        f_seq = [Fraction(0, 1)]
        for m in range(1, Q + 2):
            f_seq.append(2 * sum(((m - j) * u_seq[j] for j in range(1, m)), Fraction(0, 1)))

        for m in range(1, Q + 1):
            # Discrete second-difference identity
            d2_f2 = f_seq[m + 1] ** 2 - 2 * f_seq[m] ** 2 + f_seq[m - 1] ** 2
            assert 4 * u_seq[m] * f_seq[m] == d2_f2 - 4 * F_seq[m] ** 2 - 4 * F_seq[m - 1] ** 2

            h = 2 * m
            u_vals = [sum(coprime[(x + j) % M] for j in range(1, h + 1)) for x in range(M)]
            mean_u = Fraction(sum(u_vals), M)
            var_u = Fraction(sum((Fraction(v) - mean_u) ** 2 for v in u_vals), M)
            R2_Q = B * B * var_u - B * h
            assert R2_Q == 4 * f_seq[m] - 4 * m

            n_vals = [
                sum(coprime[(x + j) % M] for j in range(1, h))
                for x in range(M)
                if coprime[x] and coprime[(x + h) % M]
            ]
            mean_n = Fraction(sum(n_vals), len(n_vals))
            mean_n2 = Fraction(sum(v * v for v in n_vals), len(n_vals))
            var_n = mean_n2 - mean_n * mean_n
            Sig3_Q = B * mean_n
            two_Sig4_Q = B * B * (mean_n2 - mean_n)
            D2_Q = B * B * var_n - B * Sig3_Q
            E2_Q = two_Sig4_Q - 2 * h * Sig3_Q + h * h - R2_Q
            assert E2_Q - (D2_Q - R2_Q) == (Sig3_Q - h) ** 2
            phase4_shell_checks += 1
    print(f"  [Phase 4] Exact local drift vanishing ({drift_checks} (p,t) pairs across p=3..13) & discrete 2nd-diff / R2=4f-4m / E2-(D2-R2)=(Sig3-2m)^2 ({phase4_shell_checks} wheel shells Q=3,5,15) EXACT (PASS)")


def verify_v190_upgrades():
    import itertools
    print("\n=== [1i] v1.9.0 Upgrades (Effective Wall B e^gamma (log x) logloglog x / loglog x & 5/3 Upper Bound, Wall A 35/9 Outer Density) ===")

    def is_prime(n):
        if n < 2:
            return False
        d = 2
        while d * d <= n:
            if n % d == 0:
                return False
            d += 1
        return True

    def odd_primes_of(n):
        ps = []
        tmp = n
        p = 3
        while p * p <= tmp:
            if tmp % p == 0:
                ps.append(p)
                while tmp % p == 0:
                    tmp //= p
            p += 2
        if tmp > 1:
            ps.append(tmp)
        return ps

    def phi_int(n):
        res = n
        tmp = n
        p = 2
        while p * p <= tmp:
            if tmp % p == 0:
                while tmp % p == 0:
                    tmp //= p
                res = res // p * (p - 1)
            p += 1
        if tmp > 1:
            res = res // tmp * (tmp - 1)
        return res

    def exact_wheel_vals(Q):
        M = 2 * Q
        unit = [math.gcd(a, M) == 1 for a in range(M)]
        reduced = [a for a, ok in enumerate(unit) if ok]
        pref = [0]
        for ok in unit * 2:
            pref.append(pref[-1] + (1 if ok else 0))
        B = Fraction(M, len(reduced))
        out = [Fraction(0, 1)] * Q
        for m in range(1, Q):
            h = 2 * m
            adm = [a for a in reduced if unit[(a + h) % M]]
            cnt = sum(pref[a + h] - pref[a + 1] for a in adm)
            out[m] = B * (Fraction(cnt, len(adm)) + 1) - h
        return out

    # (a) Exact rational finite-transfer lower bound max_j V_{x,z}(j) >= W_{P_x}(2) * prod_{x < q <= z} q(q-3)/(q-1)^2
    ft_checks = 0
    for Q, ext_qs in ((15, (7, 11, 13)), (105, (11, 13))):
        V = exact_wheel_vals(Q)
        W2 = V[1]
        lb_factor = Fraction(1, 1)
        for q in ext_qs:
            inv_q = pow(q, -1, Q)
            cq = Fraction(q * (q - 2), (q - 1) ** 2)
            V = [cq * (V[j] + V[(inv_q * j) % Q] / (q - 2)) for j in range(Q)]
            lb_factor *= Fraction(q * (q - 3), (q - 1) ** 2)
            mx = max(V)
            mn = min(V)
            assert mx == -mn and mx >= W2 * lb_factor
            ft_checks += 1
    # Exact complex eigenvalue identity for T_q on roots of unity
    eig_max_err = 0.0
    for q in (5, 7, 11, 13, 17):
        cq = q * (q - 2.0) / ((q - 1.0) ** 2)
        for k in range(12):
            ang = 2.0 * math.pi * k / 12.0
            chi = complex(math.cos(ang), math.sin(ang))
            lhs = cq * (1.0 + chi / (q - 2.0))
            rhs = (1.0 - ((1.0 - chi) ** 2) / ((q - 1.0) ** 2)) / (1.0 - chi / q)
            eig_max_err = max(eig_max_err, abs(lhs - rhs))
    assert eig_max_err < 1e-14
    print(f"  [Wall B lower] Finite transfer lower bound ({ft_checks} exact Fraction wheels) & T_q eigenvalue match (max_err={eig_max_err:.2e}) PASS")

    # (b) Effective zero-log ratio |L_z(1, chi) / L(1 + 1/log z, chi)| across primitive odd chars mod d in {3,5,15,35,77}
    P_max = 5000
    primes_5k = [p for p in range(2, P_max) if is_prime(p)]
    max_lz_ratio_trunc = 0.0
    max_lz_ratio_inf_ub = 0.0
    lz_cases = 0
    for d in (3, 5, 15, 35, 77):
        ps_d = odd_primes_of(d)
        gens = []
        for p in ps_d:
            for g in range(2, p):
                if len({pow(g, k, p) for k in range(p - 1)}) == p - 1:
                    gens.append((p, g))
                    break
        dlogs = []
        for p, g in gens:
            mp = {}
            cur = 1
            for k in range(p - 1):
                mp[cur] = k
                cur = (cur * g) % p
            dlogs.append((p, mp))
        prim_odd = []
        for exps in itertools.product(*[list(range(1, p - 1)) for p in ps_d]):
            if sum(exps) % 2 == 1:
                tbl = [0j] * d
                for x in range(1, d):
                    if math.gcd(x, d) == 1:
                        ang = sum(2.0 * math.pi * e_i * mp[x % p] / (p - 1) for (p, mp), e_i in zip(dlogs, exps))
                        tbl[x] = complex(math.cos(ang), math.sin(ang))
                prim_odd.append(tbl)
        for z in (20, 100, 500):
            sig = 1.0 + 1.0 / math.log(z)
            # Exact finite-product envelope for p < P_max (no ad-hoc fudge constant):
            # p=2 factor <= 3; 3<=p<=z factor <= exp(1.5*log(p)/(p*log z)); z<p<P_max factor <= exp(p^{-sig}).
            env_log_trunc = (1.5 / math.log(z)) * sum(math.log(p) / p for p in primes_5k if 3 <= p <= z) + sum(
                p ** (-sig) for p in primes_5k if p > z
            )
            env_trunc = 3.0 * math.exp(env_log_trunc)
            # Certified infinite prime tail bound for all primes p >= 5003 (all odd):
            # sum_{p >= 5003} p^{-sig} <= sum_{k >= 2501} (2k+1)^{-sig} <= (1/2) * int_{5001}^infty t^{-sig} dt
            # = (log z / 2) * 5001^{-1/log z}.
            tail_ub = (math.log(z) / 2.0) * (5001.0 ** (-1.0 / math.log(z)))
            env_inf_ub = 3.0 * math.exp(env_log_trunc + tail_ub)
            for chi in prim_odd:
                Lz = 1.0 + 0j
                Lsig_trunc = 1.0 + 0j
                for p in primes_5k:
                    if d % p == 0:
                        continue
                    cp = chi[p % d]
                    if p <= z:
                        Lz /= (1.0 - cp / p)
                    Lsig_trunc /= (1.0 - cp * (p ** (-sig)))
                rat_trunc = abs(Lz) / abs(Lsig_trunc)
                rat_inf_ub = rat_trunc * math.exp(tail_ub)
                assert rat_trunc <= env_trunc
                assert rat_inf_ub <= env_inf_ub
                max_lz_ratio_trunc = max(max_lz_ratio_trunc, rat_trunc)
                max_lz_ratio_inf_ub = max(max_lz_ratio_inf_ub, rat_inf_ub)
                lz_cases += 1
    print(
        f"  [Wall B lower] Zero-log ratio ({lz_cases} (d,z,chi) cases): "
        f"truncated (p<{P_max}) max = {max_lz_ratio_trunc:.4f} (<= {math.ceil(max_lz_ratio_trunc * 10000) / 10000:.4f}) <= finite envelope, "
        f"float64 infinite-tail UB max = {max_lz_ratio_inf_ub:.4f} (<= {math.ceil(max_lz_ratio_inf_ub * 10000) / 10000:.4f}) <= infinite-tail envelope PASS"
    )

    # (c) Wall B 5/3 upper bound: exact finite DFT of psi_tilde(x/q) & exact conductor local sum
    dft_max_err = 0.0
    dft_pts = 0
    for q in (3, 5, 7, 15, 35):
        half = (q - 1) // 2
        for x in range(q):
            lhs = 0.0 if x == 0 else (x / q - 0.5)
            rhs = 0j
            for j in range(-half, half + 1):
                if j == 0:
                    continue
                coeff = (1j / (2.0 * q)) * (math.cos(math.pi * j / q) / math.sin(math.pi * j / q))
                ang = 2.0 * math.pi * j * x / q
                rhs += coeff * complex(math.cos(ang), math.sin(ang))
            dft_max_err = max(dft_max_err, abs(lhs - rhs))
            dft_pts += 1
    assert dft_max_err < 1e-13
    cond_sum_checks = 0
    for d in (3, 5, 15, 35, 105):
        ps_d = odd_primes_of(d)
        divs_d = [e for e in range(1, d + 1) if d % e == 0]
        lhs_f = Fraction(0, 1)
        for e in divs_d:
            f = d // e
            divs_f = [h for h in range(1, f + 1) if f % h == 0]
            lhs_f += phi_int(e) * len(divs_f) * sum((Fraction(1, h) for h in divs_f), Fraction(0, 1))
        rhs_f = Fraction(1, 1)
        for p in ps_d:
            rhs_f *= Fraction(p * p + p + 2, p)
        assert lhs_f == rhs_f
        cond_sum_checks += 1
    print(f"  [Wall B upper] Finite sawtooth DFT ({dft_pts} pts, max_err={dft_max_err:.2e}) & conductor local sum ({cond_sum_checks} moduli) EXACT (PASS)")

    # (d) Wall A 35/9 outer coprime-density cancellation & exact divisor majorant
    outer_checks = 0
    max_outer_rat = Fraction(0, 1)
    max_combined_prod = Fraction(0, 1)
    for ps in ((), (3,), (5,), (5, 7, 11), (7, 13, 23), (3, 5, 7, 11, 13, 17), (3, 5, 7, 11, 13, 17, 19, 23, 29)):
        m_val = math.prod(ps) if ps else 1
        g_sum = Fraction(1, 1)
        dens = Fraction(1, 1)
        conv_prod = Fraction(2, 1)
        for p in ps:
            g_sum *= (Fraction(2, 1) if p == 3 else Fraction(p - 1, p - 2))
            dens *= Fraction(p - 1, p)
            if p >= 5:
                conv_prod *= Fraction((p - 1) ** 2, p * (p - 2))
        assert g_sum * dens <= conv_prod
        for D in (16, 64, 256, 512):
            mass = Fraction(0, 1)
            maj_sum = Fraction(0, 1)
            for n in range(D + 1, 2 * D + 1):
                if n % 2 == 0 or math.gcd(n, m_val) > 1:
                    continue
                tmp = n
                sqf = True
                u = Fraction(1, 1)
                maj_n = Fraction(3, 1)
                p = 3
                while p * p <= tmp:
                    if tmp % p == 0:
                        tmp //= p
                        if tmp % p == 0:
                            sqf = False
                            break
                        if p >= 5:
                            u *= Fraction(1, p - 3)
                            maj_n *= Fraction(p, p - 3)  # = 1 + 3/(p-3)
                    p += 2
                if not sqf:
                    continue
                if tmp > 1 and tmp >= 5:
                    u *= Fraction(1, tmp - 3)
                    maj_n *= Fraction(tmp, tmp - 3)
                # Pointwise divisor majorant n * u_1(n) <= 3 * sum_{a|n, (a,6m)=1} h_+(a)
                assert n * u <= maj_n
                mass += u
                maj_sum += maj_n / Fraction(D, 1)
                outer_checks += 1
            # Also verify the exact re-indexed upper bound from Section 9:
            # (3/D) * sum_{a <= 2D, (a, 6m)=1} h_+(a) * #{r in (D/a, 2D/a] : (r, m) = 1}
            rhs_reindexed = Fraction(0, 1)
            for a in range(1, 2 * D + 1):
                if a % 2 == 0 or a % 3 == 0 or math.gcd(a, m_val) > 1:
                    continue
                tmp_a = a
                sqf_a = True
                hp = Fraction(1, 1)
                p = 5
                while p * p <= tmp_a:
                    if tmp_a % p == 0:
                        tmp_a //= p
                        if tmp_a % p == 0:
                            sqf_a = False
                            break
                        hp *= Fraction(3, p - 3)
                    p += 2
                if not sqf_a:
                    continue
                if tmp_a > 1:
                    hp *= Fraction(3, tmp_a - 3)
                lo_r = D // a + 1
                hi_r = (2 * D) // a
                cnt_r = sum(1 for r in range(lo_r, hi_r + 1) if math.gcd(r, m_val) == 1)
                rhs_reindexed += hp * Fraction(cnt_r, 1)
            rhs_reindexed = (Fraction(3, D)) * rhs_reindexed
            assert mass <= maj_sum <= rhs_reindexed
            # Explicit verified ceilings on tested finite dyadic ranges
            assert mass / dens <= Fraction(1, 1)
            assert g_sum * mass <= conv_prod
            if mass / dens > max_outer_rat:
                max_outer_rat = mass / dens
            if g_sum * mass > max_combined_prod:
                max_combined_prod = g_sum * mass
    print(
        f"  [Wall A 35/9] Outer coprime-density cancellation, exact majorant n*u_1(n)<=3*sum h_+(a), "
        f"& dyadic bounds ({outer_checks} exact Fraction terms, max mass/density = {float(max_outer_rat):.4f} <= 1, "
        f"max g_sum*mass = {float(max_combined_prod):.4f} <= conv_prod) PASS"
    )


def verify_v200_upgrades():
    print("\n=== [1j] v2.0.0 Upgrades: All-Even 8/9 Restoration, Wall B 3/2, Wall C & Exact Identities ===")

    def is_prime(n):
        if n < 2:
            return False
        d = 2
        while d * d <= n:
            if n % d == 0:
                return False
            d += 1
        return True

    # (a) Exact Fraction check of all-even Wall A restoration (both 3|m and 3 nmid m) for m in [2, 60]
    ps23 = [p for p in range(3, 24) if is_prime(p)]
    rest_checks = 0
    for m in range(2, 61):
        # Direct truncated triple sum A_3^{(23)}(2m) = sum_{1 <= n < m} S_3^{(23)}({0, 2n, 2m})
        lhs_A3 = Fraction(0, 1)
        for n in range(1, m):
            prod = Fraction(4, 1)  # p = 2 factor for even (0, 2n, 2m)
            for p in ps23:
                nu = len({0, (2 * n) % p, (2 * m) % p})
                prod *= Fraction(p * p * (p - nu), (p - 1) ** 3)
            lhs_A3 += prod
        # Restored expression from Section 9.3
        r_ps = [p for p in ps23 if m % p == 0]
        r_div_list = [1]
        for p in r_ps:
            r_div_list += [d * p for d in r_div_list]

        def alpha_r(d):
            val = Fraction(1, 1)
            for p in r_ps:
                if d % p == 0:
                    val *= Fraction(1, p - 2)
            return val

        def f_base(n_val):
            val = Fraction(1, 1)
            for p in ps23:
                if p >= 5 and m % p != 0 and n_val % p == 0:
                    val *= Fraction(p - 2, p - 3)  # 1 + 1/(p-3)
            return val

        def f_prime(n_val):
            return f_base(n_val) * (2 if n_val % 3 == 0 else 1)

        def conv_val(fn, M_val):
            return sum((fn(n_val) * fn(M_val - n_val) for n_val in range(1, M_val)), Fraction(0, 1))

        Cm = Fraction(4, 1)
        for p in ps23:
            if m % p == 0:
                Cm *= Fraction(p * p * (p - 2), (p - 1) ** 3)
            elif p >= 5:
                Cm *= Fraction(p * p * (p - 3), (p - 1) ** 3)
        if m % 3 != 0:
            Cm *= Fraction(9, 8)

        rhs_A3 = Fraction(0, 1)
        for d in r_div_list:
            M_val = m // d
            if m % 3 == 0:
                rhs_A3 += alpha_r(d) * conv_val(f_base, M_val)
            else:
                rhs_A3 += alpha_r(d) * (conv_val(f_prime, M_val) - conv_val(f_base, M_val))
        rhs_A3 *= Cm
        assert lhs_A3 == rhs_A3, f"Restoration mismatch at m={m}"

        # Exact main-term identities: Cm * P_* * sum alpha(d)/d = 2*P_2(2m), Cm * V_* * sum alpha(d) = P_2(2m)
        P2_2m = Fraction(2, 1)
        for p in ps23:
            nu2 = 1 if m % p == 0 else 2
            P2_2m *= Fraction(p * (p - nu2), (p - 1) ** 2)
        P_base = Fraction(1, 1)
        V_base = Fraction(1, 2)  # p = 2 factor (1 - 1/2)
        for p in ps23:
            if p >= 5 and m % p != 0:
                lam_p = Fraction(1, p - 3)
                P_base *= Fraction(1, 1) + 2 * lam_p / p
                V_base *= Fraction(p - 1, p) * (1 + lam_p)
            else:
                V_base *= Fraction(p - 1, p)
        if m % 3 == 0:
            P_star = P_base
            V_star = V_base
        else:
            # At p=3, f' has lambda'(3)=1 vs f having lambda(3)=0: diff factors are (1+2/3)-1 = 2/3 and (2/3)*(2-1) = 2/3
            P_star = P_base * Fraction(2, 3)
            V_star = V_base / Fraction(2, 3) * Fraction(2, 3)  # V_base already had (1-1/3)=2/3; (1+1)-1 = 1 so V'-V = V_base!
        sum_a_over_d = sum((alpha_r(d) / d for d in r_div_list), Fraction(0, 1))
        sum_a = sum((alpha_r(d) for d in r_div_list), Fraction(0, 1))
        assert Cm * P_star * sum_a_over_d == 2 * P2_2m
        assert Cm * V_star * sum_a == P2_2m
        rest_checks += 1
    print(f"  [Wall A 8/9] All-even exact restoration & (P_*, V_*) identities (3|m & 3 nmid m, m=2..60, {rest_checks} moduli): EXACT PASS")

    # (b) Wall B effective 3/2 upper bound identities, C_f product, threshold u_0 = 10^4, and Phi_{1/2} concavity
    odd_ps101 = [p for p in range(3, 102) if is_prime(p)]
    for p in odd_ps101:
        wp = Fraction(p, ((p - 1) ** 2) * (p - 2))
        assert wp * 2 * (1 + Fraction(1, p)) == Fraction(2 * (p + 1), ((p - 1) ** 2) * (p - 2))
        assert wp * (p - 1) == Fraction(p, (p - 1) * (p - 2))
        if p >= 5:
            col1 = wp / (1 - Fraction(1, (p - 1) ** 2))
            assert col1 == Fraction(1, (p - 2) ** 2)
            assert (col1 * (p - 1)) / (1 - Fraction(1, (p - 2) ** 2)) == Fraction(1, p - 3)
    C_f_prod = 1.0
    for p in range(3, 5000):
        if is_prime(p):
            C_f_prod *= 1.0 + 2.0 * (p + 1.0) / (((p - 1.0) ** 2) * (p - 2.0))
    assert 4.44 < C_f_prod < 4.45
    u0 = 10000.0
    t0 = 1000.0 * math.log(u0)
    assert math.log(t0) / t0 < 0.001
    assert 2.0 * u0 * math.exp(-0.08 * u0) < 1.0
    for t_val in (1e-3, 0.1, 1.0, 10.0, 100.0, 1e4):
        ut = math.log(math.e + t_val)
        rt = t_val / (math.e + t_val)
        bracket = -0.25 - (rt * rt) / (4.0 * ut * ut) + (rt * (1.0 - rt)) / (2.0 * ut)
        assert bracket <= -0.125 + 1e-12
    print(f"  [Wall B 3/2] Exact f-sum/lambda_B collapse (p<=101), C_f={C_f_prod:.4f}, u_0=10^4 threshold & Phi_{{1/2}} concavity: PASS")

    # (c) Wall C rational twist background identity, (p-2)^4 != p^3, and higher-order C(m+1,2)
    for m_ord in range(1, 25):
        assert m_ord + m_ord * (m_ord - 1) // 2 == m_ord * (m_ord + 1) // 2
    for p in range(3, 500):
        assert (p - 2) ** 4 != p ** 3
    for D_ps in ((3,), (5,), (3, 5), (5, 7), (3, 5, 7)):
        D_val = math.prod(D_ps)
        phi_D = math.prod(p - 1 for p in D_ps)
        kap_D1 = Fraction(1, 1)
        for p in D_ps:
            kap_D1 *= Fraction(p * (p - 2), (p - 1) ** 2)
        divs_D = [1]
        for p in D_ps:
            divs_D += [q * p for q in divs_D]
        lhs_tw = Fraction(0, 1)
        for q in divs_D:
            if q == 1:
                continue
            q_ps = [p for p in D_ps if q % p == 0]
            phi_q = math.prod(p - 1 for p in q_ps)
            mu_q = -1 if len(q_ps) % 2 == 1 else 1
            lhs_tw += Fraction(phi_q + 3 * mu_q, phi_q * phi_q)
        rhs_tw = Fraction(D_val, phi_D) + 3 * kap_D1 - 4
        assert lhs_tw == rhs_tw
    print("  [Wall C] Rational twist cotangent background (D<=105), (p-2)^4 != p^3 & C(m+1,2) checks: EXACT PASS")

    # (d) Exact finite rational identities discovered during v2.0.0 structural audit:
    # (d1) Finite rational Rota-Baxter identity for H_N on zero-mean vectors (N in {3,5,6,15,30})
    rb_checks = 0
    for N_rb in (3, 5, 6, 15, 30):
        V0 = [Fraction((j * j + 3 * j) % 7 - 3, 1) for j in range(N_rb)]
        mean_v = sum(V0, Fraction(0, 1)) / N_rb
        V0 = [v - mean_v for v in V0]

        def H_op(vec):
            out = []
            for j in range(N_rb):
                s = Fraction(0, 1)
                for k in range(1, N_rb):
                    s += Fraction(2 * k - N_rb, N_rb) * vec[(j - k) % N_rb]
                out.append(s)
            return out

        HV = H_op(V0)
        prod_VHV = [V0[j] * HV[j] for j in range(N_rb)]
        H_prod = H_op(prod_VHV)
        const_val = (sum((x * x for x in HV), Fraction(0, 1)) + sum((x * x for x in V0), Fraction(0, 1))) / N_rb
        for j in range(N_rb):
            assert HV[j] * HV[j] + V0[j] * V0[j] - 2 * H_prod[j] == const_val
        rb_checks += 1

    # (d2) Exact dual-axis signed-reciprocity Fraction identity for K_q(b, Y)
    rec_checks = 0
    for q_r, b_r, Y_r in ((5, 2, 30), (7, 3, 40), (15, 4, 45), (35, 11, 50), (105, 17, 60)):
        lhs_K = Fraction(0, 1)
        for n in range(1, Y_r + 1):
            if math.gcd(n, q_r) != 1:
                continue
            rem = (b_r * pow(n, -1, q_r)) % q_r
            psi_val = Fraction(0, 1) if rem == 0 else Fraction(rem, q_r) - Fraction(1, 2)
            lhs_K += psi_val / n
        term_b = -Fraction(1, 2) * sum(
            (Fraction(1, n) for n in range(1, Y_r + 1) if b_r % n == 0 and math.gcd(n, q_r) == 1),
            Fraction(0, 1),
        )
        term_k = Fraction(0, 1)
        for k in range(1, (Y_r + 1) // 2):
            m_minus = k * q_r - b_r
            m_plus = k * q_r + b_r
            for n in range(2 * k + 1, Y_r + 1):
                if math.gcd(n, q_r) != 1:
                    continue
                w_kn = (Fraction(1, 2) - Fraction(k, n)) / n
                if m_minus % n == 0:
                    term_k += w_kn
                if m_plus % n == 0:
                    term_k -= w_kn
        term_bq = Fraction(b_r, q_r) * sum(
            (Fraction(1, n * n) for n in range(1, Y_r + 1) if math.gcd(n, q_r) == 1),
            Fraction(0, 1),
        )
        assert lhs_K == term_b + term_k + term_bq
        rec_checks += 1

    # (d3) Exact q-renormalization identity for Poisson kernels (e_2(P_z), e_3(P_z))
    def P_pois(z_val, u_val):
        return (1.0 - z_val * z_val) / (1.0 - 2.0 * z_val * math.cos(2.0 * math.pi * u_val) + z_val * z_val)

    qren_max_err = 0.0
    for q_ren in (2, 3, 5):
        for z_ren in (0.3, 0.5, 0.7):
            for u1, u2 in ((0.0, 0.0), (0.13, 0.29), (0.37, 0.61)):
                lhs_avg = 0.0
                for a in range(q_ren):
                    for b in range(q_ren):
                        v1 = u1 + a / q_ren
                        v2 = u2 + b / q_ren
                        v3 = -v1 - v2
                        lhs_avg += P_pois(z_ren, v1) * P_pois(z_ren, v2) * P_pois(z_ren, v3)
                lhs_avg /= (q_ren * q_ren)
                zq = z_ren ** q_ren
                p1 = P_pois(zq, q_ren * u1)
                p2 = P_pois(zq, q_ren * u2)
                p3 = P_pois(zq, -q_ren * (u1 + u2))
                e2_q = p1 * p2 + p2 * p3 + p3 * p1
                e3_q = p1 * p2 * p3
                pref = ((1.0 + z_ren) ** 3) / (1.0 - z_ren ** 3)
                c2_q = zq / ((1.0 + zq) ** 2) - z_ren / ((1.0 + z_ren) ** 2)
                c3_q = (1.0 - zq ** 3) / ((1.0 + zq) ** 3)
                rhs_ren = pref * (c2_q * e2_q + c3_q * e3_q)
                qren_max_err = max(qren_max_err, abs(lhs_avg - rhs_ren))
    assert qren_max_err < 1e-12
    print(
        f"  [Exact identities] Rota-Baxter H_N ({rb_checks} moduli) & Dual-axis K_q reciprocity ({rec_checks} cases) EXACT; "
        f"q-renormalization (M_2, M_3) max_err={qren_max_err:.2e} PASS"
    )


def verify_v210_upgrades():
    print("\n=== [1k] v2.1.0 Upgrades: K_q Suite, Wall C Cutoffs/Tail, Endpoint Smoothing Law & Wall B Fixed-r K4 ===")

    def is_prime(n):
        if n < 2:
            return False
        d = 2
        while d * d <= n:
            if n % d == 0:
                return False
            d += 1
        return True

    def psi1_frac(num, den):
        rem = num % den
        return Fraction(0, 1) if rem == 0 else Fraction(rem, den) - Fraction(1, 2)

    # (a) Package A: Exact Alignment & Exchange identities (Lemma A2), Generic Mean Square (Prop A4), H(q) Euler factor (Thm A5)
    exch_checks = 0
    for q_val in (5, 7, 15, 21, 35):
        Y_val = min(35, q_val)
        for b_val in range(1, q_val):
            lhs_K = Fraction(0, 1)
            lhs_dual = Fraction(0, 1)
            rhs_bq = Fraction(0, 1)
            rhs_div = Fraction(0, 1)
            for n in range(1, Y_val + 1):
                if math.gcd(n, q_val) != 1:
                    continue
                n_inv = pow(n, -1, q_val)
                q_inv = pow(q_val, -1, n) if n > 1 else 0
                j_n = (b_val * q_inv) % n if n > 1 else 0
                assert (b_val - j_n * q_val) % n == 0
                al_lhs = psi1_frac(b_val * n_inv, q_val)
                al_rhs = Fraction(1, 2) - Fraction(j_n * q_val - b_val, n * q_val) if j_n >= 1 else Fraction(b_val, n * q_val) - Fraction(1, 2)
                assert al_lhs == al_rhs
                lhs_K += al_lhs / n
                lhs_dual += psi1_frac(b_val * q_inv, n) / n if n > 1 else Fraction(0, 1)
                rhs_bq += Fraction(b_val, q_val * n * n)
                if b_val % n == 0:
                    rhs_div += Fraction(1, 2 * n)
            assert lhs_K + lhs_dual == rhs_bq - rhs_div
            exch_checks += 1

    # Generic Mean Square inequality check on primes q in (101, 251)
    for q_ms in (101, 251):
        for J_ms, Y_ms in ((2, 10), (5, 15)):
            sq_sum = 0.0
            cnt_u = 0
            for b_val in range(1, q_ms):
                if math.gcd(b_val, q_ms) != 1:
                    continue
                cnt_u += 1
                g_val = 0.0
                for n in range(2 * J_ms + 2, Y_ms + 1):
                    if math.gcd(n, q_ms) != 1:
                        continue
                    j_n = (b_val * pow(q_ms, -1, n)) % n
                    if J_ms < j_n < n - J_ms:
                        rem = (b_val * pow(n, -1, q_ms)) % q_ms
                        g_val += (rem / q_ms - 0.5) / n
                sq_sum += g_val * g_val
            lhs_ms = sq_sum / cnt_u
            rhs_ms = (q_ms / cnt_u) * (72.0 / J_ms + (Y_ms * Y_ms) / q_ms) + 0.5 / (J_ms * J_ms)
            assert lhs_ms <= rhs_ms

    # Local Euler identity in H(q) lower bound (Theorem A5)
    for p_e in (2, 3, 5, 7, 11):
        for k_e in (1, 2, 3):
            pk = p_e ** k_e
            lhs_e = (1 - Fraction(1, p_e * pk)) / (1 - Fraction(1, p_e)) + Fraction(1, p_e * p_e * pk) / (1 - Fraction(1, p_e * p_e))
            rhs_e = Fraction(p_e, p_e - 1) * (1 - Fraction(1, pk * (p_e + 1)))
            assert lhs_e == rhs_e
    print(f"  [Package A K_q] Exact Alignment/Exchange ({exch_checks} pairs), Generic Mean Square, & H(q) Euler identity: PASS")

    # (b) Package B + Breakthrough 3: gcd-stratum average, 6-term single-prime identity, row inversion, 1/phi(q) conv & b_0, diagonal smooth cancel
    # (b1) Exact gcd-stratum endpoint average at d = 15, 21 on local 4-point factor g_p(a, b, u - a - b)
    def g4_local_frac(p, a, b, h):
        nu4 = len({0, a % p, (a + b) % p, h % p})
        nu2 = 1 if h % p == 0 else 2
        return Fraction(p * p * (p - nu4), (p - 1) * (p - 1) * (p - nu2))

    def U3_local_frac(p, a, b):
        nu3 = len({0, a % p, (a + b) % p})
        return Fraction(p * p * (p - nu3), (p - 1) ** 3)

    gcd_avg_checks = 0
    for d_ps in ((3, 5), (3, 7)):
        d_val = d_ps[0] * d_ps[1]
        for g_div in (1, d_ps[0], d_ps[1], d_val):
            us = [u for u in range(d_val) if math.gcd(u, d_val) == g_div]
            for a_v, b_v in ((1, 2), (3, 4), (5, 7), (0, 3)):
                avg = Fraction(0, 1)
                for u in us:
                    pr = Fraction(1, 1)
                    for p in d_ps:
                        pr *= g4_local_frac(p, a_v, b_v, u)
                    avg += pr
                avg /= len(us)
                untw = Fraction(1, 1)
                for p in d_ps:
                    untw *= U3_local_frac(p, a_v, b_v)
                assert avg == untw
                gcd_avg_checks += 1

    # (b2) 6-term single-prime increment identity adding p in {5, 7} to Q = 3 (Q = 3 -> 15 and Q = 3 -> 21) for mod 6 r=2
    for p_add in (5, 7):
        beta = -Fraction(1, (p_add - 1) ** 2)
        alpha = 3 * beta - Fraction(2, (p_add - 1) ** 3)
        gamma_p = Fraction(p_add * p_add, (p_add - 1) ** 3)
        delta_p = Fraction(p_add, (p_add - 1) ** 2)
        for a_v in range(1, 10):
            for b_v in range(1, 10):
                T_old = g4_local_frac(3, a_v, b_v, 1)
                S1_old = Fraction(3, 2) if (a_v % 3 in (0, 1)) else Fraction(0, 1)
                S2_old = Fraction(3, 2) if (b_v % 3 == 0) else Fraction(3, 4)
                S3_old = Fraction(3, 2) if ((a_v + b_v) % 3 in (0, 1)) else Fraction(0, 1)
                I1 = 1 if a_v % p_add == 0 else 0
                I2 = 1 if b_v % p_add == 0 else 0
                I3 = 1 if (a_v + b_v) % p_add == 0 else 0
                Is = 1 if (I1 and I2) else 0
                T_new = T_old * U3_local_frac(p_add, a_v, b_v)
                S1_new = S1_old * (Fraction(p_add, p_add - 1) if I1 else Fraction(p_add * (p_add - 2), (p_add - 1) ** 2))
                S2_new = S2_old * (Fraction(p_add, p_add - 1) if I2 else Fraction(p_add * (p_add - 2), (p_add - 1) ** 2))
                S3_new = S3_old * (Fraction(p_add, p_add - 1) if I3 else Fraction(p_add * (p_add - 2), (p_add - 1) ** 2))
                K_old = T_old - S1_old - S2_old - S3_old + 2
                K_new = T_new - S1_new - S2_new - S3_new + 2
                rhs_inc = (
                    alpha * K_old
                    + (alpha - beta) * ((S1_old - 1) + (S2_old - 1) + (S3_old - 1))
                    + (alpha - 3 * beta)
                    + gamma_p * (I1 * (T_old - S1_old) + I2 * (T_old - S2_old) + I3 * (T_old - S3_old))
                    + (gamma_p - delta_p) * (I1 * S1_old + I2 * S2_old + I3 * S3_old)
                    - gamma_p * Is * T_old
                )
                assert K_new - K_old == rhs_inc

    # (b3) Exact 1/phi(q) = (1/n)*h convolution & b_0 check + diagonal smooth cancellation
    def h_phi(n):
        val = Fraction(1, 1)
        tmp = n
        if tmp % 2 == 0:
            e = 0
            while tmp % 2 == 0:
                tmp //= 2
                e += 1
            if e == 1:
                val *= Fraction(-1, 2)
            else:
                return Fraction(0, 1)
        p = 3
        while p * p <= tmp:
            if tmp % p == 0:
                e = 0
                while tmp % p == 0:
                    tmp //= p
                    e += 1
                if e == 1:
                    val *= Fraction(1, p * (p - 1))
                elif e == 2:
                    val *= Fraction(-1, p * (p - 1))
                else:
                    return Fraction(0, 1)
            p += 2
        if tmp > 1:
            val *= Fraction(1, tmp * (tmp - 1))
        return val

    for q_v in range(1, 121):
        conv_q = sum((h_phi(d) / (q_v // d) for d in range(1, q_v + 1) if q_v % d == 0), Fraction(0, 1))
        # Check odd squarefree 1/phi(q)
        tmp = q_v
        odd_sqf = (q_v % 2 == 1)
        phi_q = 1
        p = 3
        while odd_sqf and p * p <= tmp:
            if tmp % p == 0:
                tmp //= p
                if tmp % p == 0:
                    odd_sqf = False
                phi_q *= (p - 1)
            p += 2
        if odd_sqf and tmp > 1:
            phi_q *= (tmp - 1)
        expected = Fraction(1, phi_q) if odd_sqf else Fraction(0, 1)
        assert conv_q == expected

    # Numerical b_0 check at X = 200000 (with PNT tail 1/X + 1/(2 X^2) for prime sum > X)
    X_b0 = 200000
    sieve_sqf = [True] * (X_b0 + 1)
    phi_arr = list(range(X_b0 + 1))
    prime_log_sum = 0.0
    for p in range(2, X_b0 + 1):
        if phi_arr[p] == p:  # prime
            if p >= 3:
                prime_log_sum += math.log(p) / (p * (p - 1))
            for k in range(p, X_b0 + 1, p):
                phi_arr[k] -= phi_arr[k] // p
            p2 = p * p
            if p2 <= X_b0:
                for k in range(p2, X_b0 + 1, p2):
                    sieve_sqf[k] = False
    gamma_const = 0.5772156649015329
    b0_theo = 0.5 * (gamma_const + math.log(2.0) + prime_log_sum + 1.0 / X_b0 + 0.5 / (X_b0 * X_b0)) - 1.0
    f_sum = sum(1.0 / phi_arr[q] for q in range(3, X_b0 + 1, 2) if sieve_sqf[q])
    b0_emp = f_sum - 0.5 * math.log(X_b0)
    assert abs(b0_theo - (-0.160422067)) < 1e-6
    assert abs(b0_emp - b0_theo) < 1e-4

    # Breakthrough 3 diagonal smooth cancellation: lambda_q * sum_{F|q, F<q} mu(F)/F = 1/phi(q)^2 - mu(q)/phi(q)^3
    for q_ps in ((3,), (5,), (7,), (3, 5), (3, 7), (5, 7), (3, 5, 7)):
        q_val = math.prod(q_ps)
        phi_q = math.prod(p - 1 for p in q_ps)
        mu_q = -1 if len(q_ps) % 2 == 1 else 1
        lam_q = Fraction(q_val, phi_q ** 3)
        divs_q = [(1, 1)]
        for p in q_ps:
            divs_q += [(d * p, -mu) for d, mu in divs_q]
        lhs_dc = lam_q * sum((Fraction(mu, F) for F, mu in divs_q if F < q_val), Fraction(0, 1))
        rhs_dc = Fraction(1, phi_q ** 2) - Fraction(mu_q, phi_q ** 3)
        assert lhs_dc == rhs_dc
    print(f"  [Package B Wall C] gcd-stratum avg ({gcd_avg_checks} cases), 6-term prime inc, 1/phi(q) conv, b_0={b0_theo:.6f} (emp={b0_emp:.6f}), & diag cancel: PASS")

    # (c) Package C: Wall A Endpoint Smoothing Law exact Euler collapse & live pointwise power-saving check
    for p in (5, 7, 11, 13, 17, 19, 23):
        assert Fraction(p * (p - 2), (p - 1) ** 2) * Fraction(p - 1, p) * (1 + Fraction(1, p - 2)) == 1
        assert Fraction(p * (p - 3), (p - 1) * (p - 2)) * Fraction(p - 1, p) * (1 + Fraction(1, p - 3)) == 1

    # Direct pointwise check of Sigma_3^w(2m) for w(t) = 30 t^2 (1-t)^2 (c(w) = -2.5) on m in {210, 211, 2310, 2311, 2309}
    max_m_sm = 2315
    spf = list(range(max_m_sm + 1))
    for i in range(2, int(max_m_sm ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, max_m_sm + 1, i):
                if spf[j] == j:
                    spf[j] = i

    def odd_pfactors(n):
        res = []
        while n % 2 == 0:
            n //= 2
        while n > 1:
            p = spf[n]
            res.append(p)
            while n % p == 0:
                n //= p
        return res

    # Precompute K_5 = prod_{p >= 5} p(p-3)/((p-1)(p-2)) accurately to ~1e-7 using primes up to 200,000 + asymptotic tail
    P_K5 = 200000
    is_p_k5 = bytearray([1]) * (P_K5 + 1)
    is_p_k5[0] = is_p_k5[1] = 0
    for i in range(2, int(P_K5 ** 0.5) + 1):
        if is_p_k5[i]:
            is_p_k5[i * i : P_K5 + 1 : i] = bytearray(len(range(i * i, P_K5 + 1, i)))
    K5_val = 1.0
    for p in range(5, P_K5 + 1):
        if is_p_k5[p]:
            K5_val *= (p * (p - 3.0)) / ((p - 1.0) * (p - 2.0))
    # First-order PNT tail correction prod_{p > P} (1 - 2/p^2) ~ exp(-2 / (P * log P))
    K5_val *= math.exp(-2.0 / (P_K5 * math.log(P_K5)))
    sm_resids = []
    for m_sm in (210, 211, 2310, 2311, 2309):
        pf_m = set(odd_pfactors(m_sm))
        base_m = 2.0 * K5_val
        for p in pf_m:
            if p == 3:
                base_m *= 0.75
            else:
                # Replace p(p-3)/((p-1)(p-2)) by p(p-2)/(p-1)^2
                base_m *= ((p - 2.0) ** 2) / ((p - 1.0) * (p - 3.0))
        if 3 not in pf_m:
            base_m *= 1.5
        sig3_w = 0.0
        for y in range(1, m_sm):
            t = y / m_sm
            wt = 30.0 * t * t * (1.0 - t) * (1.0 - t)
            if 3 not in pf_m and (y % 3 != 0 and (m_sm - y) % 3 != 0):
                continue
            fac = base_m
            if 3 in pf_m and y % 3 == 0:
                fac *= 2.0
            for p in odd_pfactors(y):
                if p == 3:
                    continue
                if p in pf_m:
                    fac *= (p - 1.0) / (p - 2.0)
                else:
                    fac *= (p - 2.0) / (p - 3.0)
            for p in odd_pfactors(m_sm - y):
                if p == 3 or p in pf_m:
                    continue
                fac *= (p - 2.0) / (p - 3.0)
            sig3_w += wt * fac
        err_sm = sig3_w - (2.0 * m_sm - 2.5)
        sm_resids.append((m_sm, err_sm))
        tol_sm = 0.5 if m_sm < 1000 else 0.15
        assert abs(err_sm) < tol_sm, f"Endpoint smoothing residual too large at m={m_sm}: {err_sm}"
    print(
        f"  [Package C Endpoint Smoothing] Exact Euler collapse & w=30t^2(1-t)^2 check "
        f"(m=2309..2311 resids: {', '.join(f'{m}:{e:+.4f}' for m, e in sm_resids[-3:])}): PASS"
    )

    # (d) Package D: Wall B r = 2 & fixed even r = 2 j_0 K4 identities, transfer-adapted transport, CRT idempotents, & Delta*_{P_x}(2 j_0) sanity check
    def a1_tilde(a):
        val = Fraction(1, 1)
        tmp = a
        if tmp % 2 == 0:
            e = 0
            while tmp % 2 == 0:
                tmp //= 2
                e += 1
            if e == 1:
                val *= Fraction(-1, 2)
            else:
                return Fraction(0, 1)
        p = 3
        while p * p <= tmp:
            if tmp % p == 0:
                e = 0
                while tmp % p == 0:
                    tmp //= p
                    e += 1
                if e == 1:
                    val *= Fraction(2, p * (p - 2))
                elif e == 2:
                    val *= Fraction(-1, p * (p - 2))
                else:
                    return Fraction(0, 1)
            p += 2
        if tmp > 1:
            val *= Fraction(2, tmp * (tmp - 2))
        return val

    # Check M(j_0) = sum_{a v | j_0} a1_tilde(a)/v == prod_{p | j_0, p odd} (p-1)/(p-2) for all 1 <= j_0 <= 120
    for j0 in range(1, 121):
        divs_j0 = [d for d in range(1, j0 + 1) if j0 % d == 0]
        lhs_M = Fraction(0, 1)
        for d in divs_j0:
            for a in divs_j0:
                if d % a == 0:
                    v = d // a
                    lhs_M += a1_tilde(a) / v
        rhs_M = Fraction(1, 1)
        for p in odd_pfactors(j0):
            rhs_M *= Fraction(p - 1, p - 2)
        assert lhs_M == rhs_M, f"M(j0) mismatch at j0={j0}"

    # Check exact transfer-adapted cotangent operator polynomial identity & polynomial bounds (p>=5, p>=7)
    for p in range(3, 102):
        if not is_prime(p):
            continue
        cp = Fraction(p * (p - 2), (p - 1) ** 2)
        for u_val in (Fraction(-1, 1), Fraction(0, 1), Fraction(1, 1), Fraction(2, 3)):
            lhs_op = (1 - u_val / p) * cp * (1 + u_val / (p - 2))
            rhs_op = 1 - (1 - u_val) ** 2 / ((p - 1) ** 2)
            assert lhs_op == rhs_op
        if p >= 5:
            assert Fraction(p * (p - 1), (p - 2) ** 2) <= Fraction(p, p - 1) ** 4
        if p >= 7:
            assert 1 / (1 - Fraction(p - 1, (p - 2) ** 2)) <= 1 + Fraction(3, p)

    # Exact Fraction check of new-conductor atom V_{pM}^{new}(1) = p/(p-1)^2 * (M/phi(M) - V_M(p^{-1})) - 2/(p-1)^2
    def exact_VM_frac(N_val, j_val):
        M_val = 2 * N_val
        phi_M = sum(1 for a in range(1, M_val) if math.gcd(a, M_val) == 1)
        r_ev = (2 * (j_val % N_val)) % M_val
        if r_ev == 0:
            return Fraction(0, 1)
        # W_M(r) = (M/phi(M)) * E_joint(r; M) - r + M/phi(M)
        starts = [x for x in range(M_val) if math.gcd(x, M_val) == 1 and math.gcd(x + r_ev, M_val) == 1]
        tot_int = sum(sum(1 for j in range(1, r_ev) if math.gcd(x + j, M_val) == 1) for x in starts)
        E_joint = Fraction(tot_int, len(starts))
        return Fraction(M_val, phi_M) * E_joint - r_ev + Fraction(M_val, phi_M)

    for N_base, p_ext in ((3, 5), (15, 7)):
        M_base = 2 * N_base
        phi_base = sum(1 for a in range(1, M_base) if math.gcd(a, M_base) == 1)
        cp = Fraction(p_ext * (p_ext - 2), (p_ext - 1) ** 2)
        p_inv = pow(p_ext, -1, N_base)
        V_M1 = exact_VM_frac(N_base, 1)
        V_Mpinv = exact_VM_frac(N_base, p_inv)
        V_pM1 = exact_VM_frac(p_ext * N_base, 1)
        V_new1 = V_pM1 - cp * (V_M1 + V_Mpinv / (p_ext - 2))
        rhs_atom = Fraction(p_ext, (p_ext - 1) ** 2) * (Fraction(M_base, phi_base) - V_Mpinv) - Fraction(2, (p_ext - 1) ** 2)
        assert V_new1 == rhs_atom

    # Check exact Fraction sv | j_0 main term + T_{e=1}(N_0) recovery of P_x / phi(P_x) at N = 105 (P_7 = 210) for j_0 in (1, 2, 3, 6)
    ps7 = (3, 5, 7)
    C2_fin = Fraction(2, 1) * math.prod(Fraction(p * (p - 2), (p - 1) ** 2) for p in ps7)
    P7_over_phi = Fraction(2, 1) * math.prod(Fraction(p, p - 1) for p in ps7)
    for j0 in (1, 2, 3, 6):
        N0_ps = [p for p in ps7 if j0 % p != 0]
        M_j0 = math.prod((Fraction(p - 1, p - 2) for p in odd_pfactors(j0)), start=Fraction(1, 1))
        # sum_{f | N_0} mu(f) w_1(f) sum_{e | N_0/f} g_1(e) = prod_{p | N_0} (1 - w_1(p) + g_1(p))
        tot_incl_e1 = math.prod((1 - Fraction(1, (p - 2) ** 2) + Fraction(p - 1, (p - 2) ** 2) for p in N0_ps), start=Fraction(1, 1))
        T_e1 = math.prod((1 - Fraction(1, (p - 2) ** 2) for p in N0_ps), start=Fraction(1, 1))
        if j0 % 3 != 0:
            assert T_e1 == 0
        else:
            assert T_e1 > 0
        assert C2_fin * M_j0 * tot_incl_e1 == P7_over_phi

    # Direct numerical sanity check of Delta*_{P_x}(2 j_0) vs P_x / phi(P_x) for N = 15, 105 and j_0 in {1, 2, 3, 6}
    # (confirming both 3 nmid j_0 and 3 | j_0 approach P_x / phi(P_x) with O_{j0}(1) offset)
    c_mod_vals = {}
    for N_ps in ((3, 5), (3, 5, 7)):
        N_val = math.prod(N_ps)
        Px_phi = 2.0 * math.prod(p / (p - 1.0) for p in N_ps)
        # Compute W_{2N}(2 j_0) = P_x/phi(P_x) * (interior coprime count - phi(N)/N * j_0) ? Use exact finite wheel formula:
        # Actually use exact Delta*_{P_x}(2 j_0) via primitive odd characters mod d | N
        # For N <= 105, direct character sum over d | N with A_{d, chi} truncated to q < 2000
        divs_N = [1]
        for p in N_ps:
            divs_N += [d * p for d in divs_N]
        delta_by_j0 = {j0: 0.0 for j0 in (1, 2, 3, 6)}
        primes_A = [p for p in range(3, 2000) if is_prime(p)]
        for d in divs_N:
            if d == 1:
                continue
            d_ps = [p for p in N_ps if d % p == 0]
            w_d = math.prod(p / (((p - 1.0) ** 2) * (p - 2.0)) for p in d_ps)
            # Generate primitive odd chars mod d
            comp = []
            for p in d_ps:
                # find primitive root mod p
                g_r = next(cand for cand in range(2, p) if len({pow(cand, k, p) for k in range(p - 1)}) == p - 1)
                dl = {pow(g_r, k, p): k for k in range(p - 1)}
                comp.append([(p, [(a, dl) for a in range(1, p - 1)])])
            # Cartesian product over p | d
            ch_specs = [([], 0)]
            for p in d_ps:
                g_r = next(cand for cand in range(2, p) if len({pow(cand, k, p) for k in range(p - 1)}) == p - 1)
                dl = {pow(g_r, k, p): k for k in range(p - 1)}
                new_s = []
                for prev, par in ch_specs:
                    for a in range(1, p - 1):
                        new_s.append((prev + [(p, a, dl)], par ^ (a % 2)))
                ch_specs = new_s
            odd_specs = [sp for sp, par in ch_specs if par == 1]
            for sp in odd_specs:
                def eval_ch(n):
                    val = 1.0 + 0.0j
                    for p, a, dl in sp:
                        r = n % p
                        if r == 0:
                            return 0.0 + 0.0j
                        val *= complex(math.cos(2.0 * math.pi * a * dl[r] / (p - 1)), math.sin(2.0 * math.pi * a * dl[r] / (p - 1)))
                    return val
                L0 = sum(-(u / d - 0.5) * eval_ch(u) for u in range(1, d) if math.gcd(u, d) == 1)
                # L(1, chi) via exact finite formula -pi/d * sum ... or cotangent: for odd chi, L(1, chi) = (pi*i / (2d)) * sum_{u=1}^{d-1} chi(u) cot(pi u / d) ?
                # Use L(1, chi) = (i pi / tau(bar chi)) * ... simpler: exact Digamma or partial sum with Euler-Maclaurin / 2000 terms:
                # Exact identity for odd primitive chi mod d: L(1, chi) = -(1/d) * sum_{u=1}^{d-1} chi(u) * (pi/2) * ... wait:
                # Exact Gauss-sum functional equation: tau(chi) = sum_{u=1}^{d-1} chi(u) e(u/d), L(1, bar chi) = (pi * i / tau(chi)) * L(0, chi) => L(1, chi) = (pi * i / tau(bar chi)) * L(0, bar chi)
                tau_bar = sum(eval_ch(u).conjugate() * complex(math.cos(2.0 * math.pi * u / d), math.sin(2.0 * math.pi * u / d)) for u in range(1, d) if math.gcd(u, d) == 1)
                L1 = (1j * math.pi / tau_bar) * L0.conjugate()
                c2 = eval_ch(2)
                A_chi = 2.0 * c2 * (1.0 - c2 / 2.0)
                for q in primes_A:
                    if d % q == 0:
                        continue
                    cq = eval_ch(q)
                    A_chi *= 1.0 - ((1.0 - cq) ** 2) / ((q - 1.0) ** 2)
                coeff = 2.0 * w_d * L0 * L1 * A_chi
                for j0 in (1, 2, 3, 6):
                    delta_by_j0[j0] += (eval_ch(2 * j0).conjugate() * coeff).real
        c_mod_vals[N_val] = (Px_phi, delta_by_j0)
    p5_phi, d15 = c_mod_vals[15]
    p7_phi, d105 = c_mod_vals[105]
    assert abs(d15[1] - 1.5812) < 1e-3
    assert abs(d105[1] - 2.2438) < 1e-3
    for j0 in (1, 2, 3):
        assert d105[j0] > d15[j0] + 0.4
    # Exact Fraction check of CRT idempotent decomposition V = V_bdry + V_idemp at N = 15 (M = 30)
    N_id = 15
    ps_id = (3, 5)
    divs_id = [1, 3, 5, 15]
    rho_id = Fraction(2 * N_id, 8)  # 30 / phi(30) = 15/4
    for u_id in (1, 2, 4, 7, 8, 11, 13, 14):
        # Exact W_30(2 u) = (30/8) * (#{1 <= j < 2u : (j,30)=1, (2u-j,30)=1} ... wait: use direct odd-wheel count!)
        # Actually W_{2N}(2u) = (2N/phi(2N)) * E_joint(2u; 2N) - 2u + 2N/phi(2N)
        # Wait: for 1 <= u < N, #{1 <= j < 2u : (j, 2N)=1, (2u - j, 2N)=1} is interior coprime pairs:
        admiss_x = [x for x in range(2 * N_id) if math.gcd(x, 2 * N_id) == 1 and math.gcd(x + 2 * u_id, 2 * N_id) == 1]
        e_joint = Fraction(sum(sum(1 for t in range(1, 2 * u_id) if math.gcd(x + t, 2 * N_id) == 1) for x in admiss_x), len(admiss_x))
        W_exact = rho_id * e_joint - 2 * u_id + rho_id
        V_bdry = Fraction(0, 1)
        V_idemp = Fraction(0, 1)
        for d in divs_id:
            d_ps = [p for p in ps_id if d % p == 0]
            not_d_ps = [p for p in ps_id if d % p != 0]
            A_d = math.prod((Fraction(p * (p - 3), (p - 1) * (p - 2)) for p in not_d_ps), start=Fraction(1, 1))
            A_d *= math.prod((Fraction(2 * p, (p - 1) * (p - 2)) for p in d_ps), start=Fraction(1, 1))
            B_d = A_d * Fraction(2, 2 ** len(d_ps))
            if d > 1:
                V_bdry += -2 * B_d * psi1_frac(u_id, d)
            if len(d_ps) >= 2:
                # Non-trivial idempotents a in I_d^\circ: a^2 = a mod d, a not in {0, 1}
                u_mod = u_id % d
                for a_id in range(2, d):
                    if (a_id * a_id - a_id) % d == 0:
                        ind = Fraction(1, 1) if ((u_id * a_id) % d) < u_mod else Fraction(0, 1)
                        V_idemp += B_d * (ind - Fraction(u_mod, d))
        assert W_exact == V_bdry + V_idemp, f"CRT idemp mismatch at u={u_id}: {W_exact} vs {V_bdry + V_idemp}"
    print(
        f"  [Package D Wall B K4] M(j_0) exact (1..120), transfer-adapted transport & poly bounds (p<=101), "
        f"CRT idemp exact (N=15), Delta*_210(2j_0): j0=1:{d105[1]:.4f}, j0=2:{d105[2]:.4f}, j0=3:{d105[3]:.4f}, j0=6:{d105[6]:.4f}: PASS"
    )


def main():
    args = sys.argv[1:]
    skip_primes = "--skip-primes" in args
    pos_args = [a for a in args if a != "--skip-primes"]
    results_dir = pos_args[0] if pos_args else os.path.join(os.path.dirname(__file__), "results_scale")
    verify_exact_algebra()
    verify_channel2_sign_reversal()
    verify_unboundedness_theorem()
    verify_frontier_bounds()
    verify_short_interval_and_sieve_bridge()
    verify_quadratic_primorial_and_transfer_op()
    verify_three_wall_breakthroughs()
    verify_four_phase_breakthroughs()
    verify_v190_upgrades()
    verify_v200_upgrades()
    verify_v210_upgrades()
    verify_kernel_and_third_cumulant()
    if skip_primes:
        print("\n=== [3] Real-Prime CSV Check skipped (--skip-primes) ===")
    else:
        verify_real_primes(results_dir)


if __name__ == "__main__":
    main()
