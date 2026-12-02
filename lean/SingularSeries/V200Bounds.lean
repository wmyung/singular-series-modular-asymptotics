import Mathlib.Tactic

/-!
# V200Bounds

Exact algebraic, concavity, exponent, and nonvanishing certificates supporting the `v2.0.0` upgrades:
1. Wall B effective `3/2` uniform upper bound (`Theorem 2.10(5)(a)`):
   - `wallB_3over2_f_local_factor`: exact `f`-sum local factor `w(p)*2*(1+1/p) = 2(p+1)/((p-1)^2*(p-2))` and `w(p)*(p-1) = p/((p-1)*(p-2))`.
   - `wallB_universal_collapse_lambdaB`: exact universal collapse `w(p)/(1 - 1/(p-1)^2) = 1/(p-2)^2` and `(p-1)/(p-2)^2 / (1 - 1/(p-2)^2) = 1/(p-3)`.
   - `wallB_phi_half_concavity_neg`: strict concavity certificate for `Phi_{1/2}(t) = t^(1/2) * (log(e + t))^(1/2)` (`u >= 1`, `r in [0, 1]`).
   - `wallB_lemma41_exponent_arith`: exact Markov / exceptional-set exponent arithmetic (`-1 + 3/400 + 96/100 = -13/400`, `-13/400 + 1/50 = -1/80`).
2. Wall A all-even `8/9` pointwise `-log h` isolation & higher-order corollary (`Theorem 2.11(2)`, `Theorem 2.3(1)`):
   - `wallA_all_even_8_over_9_arith`: exact `8/9 < 1` balance (`2/3 + (4/9)/2 = 8/9` and `2*(2/3) - 4/9 = 8/9`).
   - `wallA_local_3_difference_factors`: exact `p = 3` restoration differences `(1 + 2/3) - 1 = 2/3`, `(2/3)*2 - 2/3 = 2/3`, and `(9/8)*(2/3) = 3/4`.
   - `wallA_local_restoration_identities`: exact endpoint-prime restoration factors at `p | r` and `p >= 5, p nmid m`.
   - `higher_order_log_coeff_identity`: exact higher-order log coefficient `m + m*(m-1)/2 = m*(m+1)/2`.
3. Wall C ordinary endpoint equivalence & zeta-zero nonvanishing (`Theorem 7.9`):
   - `wallC_mellin_residue_shift`: exact quadratic/linear cancellation `1 + 2*(-1/2) = 0` and `1/4 + 1/8 = 3/8`.
   - `wallC_no_prime_zero_in_G`: exact nonvanishing `(p - 2)^4 ≠ p^3` for every integer `p >= 3` (ruling out Euler-factor zeros of `G(w)` at `w_0 = rho_1/2 - 1`).
-/

namespace SingularSeries.V200Bounds

/-- Exact `f`-sum local factor and `g_0(p) = w(p) * (p - 1)` identity for the `3/2` Wall B bound (`p >= 3`). -/
theorem wallB_3over2_f_local_factor (p : ℝ) (hp : 3 ≤ p) :
    (p / ((p - 1) ^ 2 * (p - 2))) * 2 * (1 + 1 / p) = 2 * (p + 1) / ((p - 1) ^ 2 * (p - 2)) ∧
    (p / ((p - 1) ^ 2 * (p - 2))) * (p - 1) = p / ((p - 1) * (p - 2)) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  constructor
  · field_simp [hp0, hp1, hp2]
    ring
  · field_simp [hp1, hp2]
    ring

/-- Exact universal `A_all(chi)` collapse showing Wall B carries the exact Wall A local weight `1/(p - 3)` (`p >= 5`). -/
theorem wallB_universal_collapse_lambdaB (p : ℝ) (hp : 5 ≤ p) :
    (p / ((p - 1) ^ 2 * (p - 2))) / (1 - 1 / (p - 1) ^ 2) = 1 / (p - 2) ^ 2 ∧
    ((p - 1) / (p - 2) ^ 2) / (1 - 1 / (p - 2) ^ 2) = 1 / (p - 3) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  have hp3 : p - 3 ≠ 0 := by linarith
  have hc1 : (1 : ℝ) - 1 / (p - 1) ^ 2 = p * (p - 2) / (p - 1) ^ 2 := by
    field_simp [hp1]
    ring
  have hc2 : (1 : ℝ) - 1 / (p - 2) ^ 2 = (p - 1) * (p - 3) / (p - 2) ^ 2 := by
    field_simp [hp2]
    ring
  constructor
  · rw [hc1]
    field_simp [hp0, hp1, hp2]
    ring
  · rw [hc2]
    field_simp [hp1, hp2, hp3]

/-- Strict concavity certificate for `Phi_{1/2}(t) = t^(1/2) * (log(e + t))^(1/2)` (`u >= 1`, all `r : ℝ`, in particular `r in [0, 1]`). -/
theorem wallB_phi_half_concavity_neg (u r : ℝ) (hu : 1 ≤ u) :
    -(1 / 4 : ℝ) - r ^ 2 / (4 * u ^ 2) + r * (1 - r) / (2 * u) < 0 := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hrr : r * (1 - r) ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
  have hterm1 : r * (1 - r) / (2 * u) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * u)]
    nlinarith
  have hterm2 : (0 : ℝ) ≤ r ^ 2 / (4 * u ^ 2) := by positivity
  linarith

/-- Exact Markov / exceptional-set exponent arithmetic in Lemma 4.1 (`epsilon = 1/400`). -/
theorem wallB_lemma41_exponent_arith :
    (-1 : ℚ) + 3 / 400 + 96 / 100 = -13 / 400 ∧
    (-13 : ℚ) / 400 + 1 / 50 = -1 / 80 := by
  norm_num

/-- Exact `8/9 < 1` scale balance between product-grouping (`U * sqrt(V_0)`) and two-prime energy (`U^2 / V_0`). -/
theorem wallA_all_even_8_over_9_arith :
    (2 : ℚ) / 3 + (4 / 9) / 2 = 8 / 9 ∧
    2 * ((2 : ℚ) / 3) - 4 / 9 = 8 / 9 ∧
    (8 : ℚ) / 9 < 1 := by
  norm_num

/-- Exact `p = 3` difference factors for `3 nmid m` restoration (`C_{f'} - C_f`). -/
theorem wallA_local_3_difference_factors :
    ((1 : ℚ) + 2 / 3) - 1 = 2 / 3 ∧
    (2 / 3 : ℚ) * 2 - 2 / 3 = 2 / 3 ∧
    (9 / 8 : ℚ) * (2 / 3) = 3 / 4 := by
  norm_num

/-- Exact endpoint-prime restoration identities at `p | r` and `p >= 5, p nmid m`. -/
theorem wallA_local_restoration_identities (p : ℝ) (hp : 5 ≤ p) :
    (p ^ 2 * (p - 2) / (p - 1) ^ 3) * (1 + 1 / (p * (p - 2))) = p / (p - 1) ∧
    (p ^ 2 * (p - 2) / (p - 1) ^ 3) * (1 - 1 / p) * (1 + 1 / (p - 2)) = p / (p - 1) ∧
    (p ^ 2 * (p - 3) / (p - 1) ^ 3) * (1 + 2 / (p * (p - 3))) = p * (p - 2) / (p - 1) ^ 2 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  have hp3 : p - 3 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hp0, hp1, hp2]
    ring
  · field_simp [hp0, hp1, hp2]
    ring
  · field_simp [hp0, hp1, hp3]
    ring

/-- Exact higher-order logarithmic coefficient identity `m + m(m-1)/2 = m(m+1)/2`. -/
theorem higher_order_log_coeff_identity (m : ℚ) :
    m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
  ring

/-- Exact quadratic/linear matching constants in the ordinary endpoint reduction (`I(t)` vs `V(t)`). -/
theorem wallC_mellin_residue_shift :
    (1 : ℚ) + 2 * (-(1 / 2)) = 0 ∧
    (1 : ℚ) / 4 + 1 / 8 = 3 / 8 := by
  norm_num

/-- Exact nonvanishing `(p - 2)^4 ≠ p^3` for every integer `p >= 3` (ruling out Euler-factor zeros of `G(w)` at `w_0 = rho_1/2 - 1`). -/
theorem wallC_no_prime_zero_in_G (p : ℤ) (hp : 3 ≤ p) :
    (p - 2) ^ 4 ≠ p ^ 3 := by
  have hcases : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ 7 ≤ p := by omega
  rcases hcases with rfl | rfl | rfl | rfl | h7
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have hpos : (p - 2) ^ 4 - p ^ 3 > 0 := by
      have h1 : (p - 2) ^ 4 - p ^ 3 = (p - 7) * (p ^ 3 - 2 * p ^ 2 + 10 * p + 38) + 282 := by ring
      have h2 : p ^ 3 - 2 * p ^ 2 + 10 * p + 38 > 0 := by nlinarith
      nlinarith
    omega

end SingularSeries.V200Bounds
