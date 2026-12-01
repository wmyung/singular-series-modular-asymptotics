# Lean 4 Formalization of `SingularSeries`

Machine-checked Lean 4 (`v4.20.0`, Mathlib `v4.20.0`) formalization of key finite algebraic,
Fourier-analytic, harmonic-analysis, and conditional assembly components of:

> *Dirichlet $L$-Function Asymptotics for Conditional Higher-Order Singular Series, Pointwise Cumulant Cancellation, and Certified Cross-Prime Modular Inversions* (`../paper/sigma3_dirichlet_asymptotics.tex`).

All **59 exported `theorem` declarations** across the six modules compile cleanly with **`lake build`**
(zero errors, zero warnings) and are verified via `lake env lean AxiomCheck.lean` to depend **only**
on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) — **zero `sorry`, zero `admit`,
zero custom axioms**.

## Quick Verification

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean AxiomCheck.lean
```

## Module & Theorem Map (with Exact Scope Status)

### A. Directly & Unconditionally Formalized Theorems

| Lean Module | Theorems | Exact Paper Correspondence |
|---|---|---|
| `SingularSeries/HigherDFT.lean` | `fLocal_marginal_projection`, `fLocal_marginal_projection_two`, `fLocal_endpoint_average`, `fLocal_mD_dft` | **Proposition 2.9(1)–(3)**: Exact marginal projection (all odd primes $p \ge 3$ and $p = 2, h \equiv 0 \pmod 2$), endpoint average, and closed-form $m$-dimensional DFT of $f_{m+2,p}(j_1,\dots,j_m; h)$ for all $m \ge 1$ and all odd primes $p \ge 3$ |
| `SingularSeries/LocalFactors.lean` | `f3Local_at_two`, `f3Local_eq_S2Local_of_zero`, `f3Local_eq_ramanujan_of_ne_zero`, `f3Local_eq_dirichlet_chars`, `f3Local_2d_ramanujan`, `f3Local_2d_dft`, `interiorCoprimeCount_mirror_add`, `EJoint_mirror_add`, `W_primorial_mirror_antisymmetry`, `WJoint_mirror_antisymmetry` | **Theorem 2.1(1)–(2)** ($p=2$ even $h$ and all odd primes $p \ge 3$: Ramanujan & Dirichlet-character forms of $f_p(j; h)$, 2D Ramanujan expansion, and exact 4-case 2D joint Fourier coefficients $\widehat{f}_p(a, b)$ of $f_p(j; j+k)$); **Theorem 2.1(3)** mirror identity $E_{\mathrm{joint}}(h; P) + E_{\mathrm{joint}}(P - h; P) = \varphi(P) - 2$ and mirror antisymmetry $W_{\mathrm{joint}}(h; P) + W_{\mathrm{joint}}(P - h; P) = 0$ under the explicit hypothesis `(admissibleStarts P h).Nonempty` (the CRT nonemptiness proof for even squarefree $P$ and even $h$, and the link $\Sigma_{3,P}(h) = \frac{P}{\varphi(P)} E_{\mathrm{joint}}(h; P)$, remain in the LaTeX proof) |
| `SingularSeries/AnalyticLemmas.lean` | `truncated_harmonic_bound`, `sum_inv_sq_tail_le`, `sum_min_sq_le`, `mv_freq_inequality`, `montgomery_vaughan_inequality`, `linear_cancellation_all_m`, `choose_two_add_eq`, `partition_block_half_bound`, `bernoulli_local_dvd`, `bernoulli_local_ndvd`, `prop28_euler_factor_two`, `prop28_euler_factor_odd`, `prop28_dilation_euler_factor`, `divisor_euler_factor_dvd`, `divisor_euler_factor_ndvd` | **Lemma 4.2(2)** (truncated harmonic bound), **eq. (6.4)** (Region II-b tail bounds), **Lemma 6.1** (complete self-contained proof of the Montgomery–Vaughan orthogonality inequality by prime-factor induction + generalized Hölder + finite Parseval), local Euler identities of **Proposition 2.8(2)** and Section 7.4, **Theorem 2.3(1)** divisor-sum local factor identities, and Bernoulli/combinatorial bounds |
| `SingularSeries/SymmetryAndCert.lean` (analytic tail bounds) | `A7_legendre_factor_at_3_eq_zero`, `complex_exp_sub_one_norm_le`, `real_exp_neg_lower_taylor` | **Corollary 2.6** analytic ingredients: exact vanishing at $q=3$ for $\chi(3)=-1$, $\|e^w - 1\| \le e^{\|w\|} - 1$, and $e^{-\delta} \ge 1 - \delta + \delta^2/2 - \delta^3/6$ ($\delta \ge 0$) |
| `SingularSeries/FourPointDFT.lean` | `fLocal_eq_dirichlet_chars`, `fLocal_avg_nonzero_eq_SLocalTilde`, `g4Local_3d_ramanujan`, `g4Local_eq_inv_3d_dft`, `g4Local_3d_dft`, `g4Local_dft_endpoint_zero`, `g4Local_dft_planar_ab`, `g4Local_dft_planar_bc`, `g4Local_dft_axis_0b0`, `g4Local_universal_factorization`, `g4Local_universal_factorization_ne`, `g4Local_marginal_x3`, `g4Local_marginal_x1`, `g4Local_marginal_x2`, `g4Local_mobius_pi4`, `inclusion_exclusion_kernel_identity` | **Theorem 7.1(1)–(5)** (all-order Dirichlet-character expansion, exact 6-case 3D joint additive DFT & 3D Ramanujan polynomial of $g_p$, endpoint vanishing, planar reductions, Universal Factorization Identity, exact closed-form marginals $M_{1,p}, M_{2,p}, M_{3,p}$, and 15-term $\Pi_4$ Möbius expansion for $p \ge 5$) and the finite 3D inclusion–exclusion kernel identity of **Theorem 7.2(1)** (under the explicit symmetry hypothesis on $F_{3,\mathrm{odd}}$; the global $Q$-truncated planar vanishing of $\widehat{K}_Q$ remains in the LaTeX proof) |

### B. Abstract / Conditional Structural Lemmas

| Lean Module | Theorems | Exact Scope & Hypotheses |
|---|---|---|
| `SingularSeries/SymmetryAndCert.lean` | `oddSum_neg`, `oddSum_zero`, `martingale_consistency`, `parseval_orthogonality_abstract` | Abstract finite-sum templates for **Corollary 2.5(1), (3)** and **Proposition 2.7** (assuming oddness, zero fiber sums of new modes, or orthogonality; the concrete construction of $\Delta_M^*$ and verification of character orthogonality/fiber vanishing on $\Delta_M^*$ remain in the LaTeX proof) |
| `SingularSeries/SymmetryAndCert.lean` | `certified_mod10_rank_inversion`, `certified_mod14_rank_inversion`, `certified_mod30_positive_half_ranking` | **Conditional** strict ordering inequalities for **Corollary 2.6(2)–(4)** (mod 30 proves the positive-half ordering $2 > 20 > 12 > 8 > 26 > 6 > 14 > 0$), taking the externally certified 60-digit interval enclosures (and the mod-30 additive decomposition) from `certify_corollary23.py` as hypotheses |
| `SingularSeries/Theorem23Assembly.lean` | `theorem23_part3_pointwise_identity`, `theorem23_part3_limit_coeff`, `theorem23_part3_average_assembly`, `cumulant_binomial_remainder` | **Conditional** algebraic identities, finite-average error propagation, and binomial remainder bound for **Theorem 2.3(2)–(3)** ($m \ge 2$), taking the analytic reduction `hred`, Goldston's `R_2` expansion `hR2`, and Theorem 2.2's average bound as explicit hypotheses |

## Honest Scope Boundary

This formalization is a **partial** Lean 4 formalization covering the 59 theorems listed above. The following parts of the manuscript are **not** formalized in Lean 4 and remain proved by classical analytic and computational arguments in `../paper/sigma3_dirichlet_asymptotics.tex`:
- Infinite Euler-product convergence of $A_{d,\chi}$, Mellin–Perron contour integration for Dirichlet $L$-functions, and the full proof of Theorem 2.2;
- The concrete definition of $\Delta_M^*(r)$ and the instantiation of Corollary 2.5 / Proposition 2.7 on $\Delta_M^*$;
- The CRT nonemptiness of `admissibleStarts P h` for even squarefree $P$ and even $h$, and the CRT identity $\Sigma_{3,P}(h) = \frac{P}{\varphi(P)} E_{\mathrm{joint}}(h; P)$ in Theorem 2.1(3);
- End-to-end interval-arithmetic enclosure verification of the numerical bounds in Corollary 2.6 (performed externally in 60-digit directed-rounding arithmetic by `certify_corollary23.py`);
- The analytic pointwise bounds and Fourier-mode estimates (`Theorem 2.3(1)`, the $O_{m,\varepsilon}(h^{m-3/2+\varepsilon})$ active-mode reduction of `Theorem 2.3(2)`, and Goldston's `R_2(h)` asymptotic);
- The global $Q$-truncated planar vanishing of $\widehat{K}_Q$ in Theorem 7.2(1), the 3-channel Laplace singularity of Theorem 7.2(2), and the large-sieve $L^2$ pair-sum bound of Theorem 7.2(3).
