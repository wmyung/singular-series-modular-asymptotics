import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# V190Bounds

Exact algebraic, spectral, concavity, and exponent identities supporting the `v1.9.0` upgrades:
1. Wall B effective lower bound (`Theorem 2.10(5)(a)`):
   - `transfer_inverse_norm_bound`: Neumann-series inverse norm `c_q^{-1} * (1 - (q-2)^{-1})^{-1} = (q-1)^2 / (q*(q-3))`.
   - `transfer_mertens_factor_ratio`: exact Mertens comparison `(q*(q-3)/(q-1)^2) / (1 - 1/q) = 1 - (3*q - 1)/(q - 1)^3`.
   - `transfer_eigenvalue_match`: exact complex eigenvalue identity for `T_q` on primitive odd characters.
2. Wall B self-contained sub-quadratic upper bound (`Theorem 2.10(5)(a)`):
   - `upper_conductor_local_sum`: exact local divisor-sum factor `(p - 1) + 2*(1 + 1/p) = p + 1 + 2/p` and `V(p) - 1/p` remainder.
   - `upper_concavity_bracket_neg`: strict concavity certificate for `t ↦ t^(2/3) * (log(e^100 + t))^(10/3)` (`t > 0`).
3. Wall A outer coprime-density cancellation (`Theorem 2.11(2)`):
   - `outer_density_local_cancellation`: exact local cancellation `(1 + 1/(p-2))*(1 - 1/p) = 1 + 1/(p*(p-2))`.
   - `corner_exponent_35_over_9_arith`: exact `10/9` and `35/9` exponent bookkeeping matching `T_1^{ext}` and `T_2`.
-/

namespace SingularSeries.V190Bounds

/-- Exact Neumann-series inverse norm bound for the external-prime transfer operator `T_q` (`q >= 5`). -/
theorem transfer_inverse_norm_bound (q : ℝ) (hq : 5 ≤ q) :
    ((q - 1) ^ 2 / (q * (q - 2))) * (1 / (1 - 1 / (q - 2))) = (q - 1) ^ 2 / (q * (q - 3)) := by
  have hq0 : q ≠ 0 := by linarith
  have hq2 : q - 2 ≠ 0 := by linarith
  have hq3 : q - 3 ≠ 0 := by linarith
  have hden : (1 : ℝ) - 1 / (q - 2) = (q - 3) / (q - 2) := by
    field_simp [hq2]
    ring
  rw [hden]
  field_simp [hq0, hq2, hq3]
  ring

/-- Exact Mertens comparison ratio for the finite transfer lower-bound factor (`q >= 5`). -/
theorem transfer_mertens_factor_ratio (q : ℝ) (hq : 5 ≤ q) :
    (q * (q - 3) / (q - 1) ^ 2) / (1 - 1 / q) = 1 - (3 * q - 1) / (q - 1) ^ 3 := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have h1 : (1 : ℝ) - 1 / q = (q - 1) / q := by
    field_simp [hq0]
  rw [h1]
  field_simp [hq0, hq1]
  ring

/-- Exact complex eigenvalue identity matching `T_q = c_q (I + U_q/(q-2))` to the Euler factor at `q`. -/
theorem transfer_eigenvalue_match (q : ℂ) (χ : ℂ)
    (hq0 : q ≠ 0) (hq1 : q - 1 ≠ 0) (hq2 : q - 2 ≠ 0) (hqc : q - χ ≠ 0) :
    (q * (q - 2) / (q - 1) ^ 2) * (1 + χ / (q - 2))
      = (1 - (1 - χ) ^ 2 / (q - 1) ^ 2) / (1 - χ / q) := by
  have h1 : (1 : ℂ) - χ / q = (q - χ) / q := by
    field_simp [hq0]
  rw [h1]
  field_simp [hq0, hq1, hq2, hqc]
  ring

/-- Exact local divisor-sum factor `(p-1) + 2*(1 + 1/p)` and `V(p) - 1/p` algebraic identity (`p >= 5`). -/
theorem upper_conductor_local_sum (p : ℝ) (hp : 5 ≤ p) :
    (p - 1) + 2 * (1 + 1 / p) = p + 1 + 2 / p ∧
    p * (p + 1) / ((p - 1) ^ 2 * (p - 2)) - 1 / p =
      (5 * p ^ 2 - 5 * p + 2) / (p * (p - 1) ^ 2 * (p - 2)) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  constructor
  · ring
  · field_simp [hp0, hp1, hp2]
    ring

/-- Strict concavity certificate for `t ↦ t^(2/3) * (log(e^100 + t))^(10/3)` (`u >= 100`, `r in [0, 1]`). -/
theorem upper_concavity_bracket_neg (u r : ℝ) (hu : 100 ≤ u) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 / 3 : ℝ) * (2 / 3 - 1) +
      (2 * (2 / 3) - 1) * (10 / 3) * r / u +
      (10 / 3) * (10 / 3 - 1) * r ^ 2 / u ^ 2 +
      (10 / 3) * r * (1 - r) / u < 0 := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hu2 : (10000 : ℝ) ≤ u ^ 2 := by nlinarith
  have h1 : (1 / 3 : ℝ) * (10 / 3) * r / u ≤ (10 / 9 : ℝ) / 100 := by
    rw [div_le_div_iff₀ hu0 (by norm_num : (0 : ℝ) < 100)]
    nlinarith
  have h2 : (10 / 3 : ℝ) * (7 / 3) * r ^ 2 / u ^ 2 ≤ (70 / 9 : ℝ) / 10000 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < u ^ 2) (by norm_num : (0 : ℝ) < 10000)]
    nlinarith
  have h3 : (10 / 3 : ℝ) * r * (1 - r) / u ≤ (10 / 12 : ℝ) / 100 := by
    have hrr : r * (1 - r) ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
    rw [div_le_div_iff₀ hu0 (by norm_num : (0 : ℝ) < 100)]
    nlinarith
  norm_num at h1 h2 h3 ⊢
  linarith

/-- Exact local cancellation `(1 + 1/(p-2)) * (1 - 1/p) = 1 + 1/(p*(p-2))` eliminating the extra `log log m` in `T_2`. -/
theorem outer_density_local_cancellation (p : ℝ) (hp : 5 ≤ p) :
    (1 + 1 / (p - 2)) * (1 - 1 / p) = 1 + 1 / (p * (p - 2)) := by
  have hp0 : p ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  field_simp [hp0, hp2]
  ring

/-- Exact `10/9` and `35/9` corner exponent bookkeeping for `Theorem 2.11(2)` after outer-density cancellation. -/
theorem corner_exponent_35_over_9_arith :
    ((2 : ℚ) / 3) * (5 / 3) = 10 / 9 ∧
    ((1 : ℚ) / 3) * (5 / 3) + 7 / 3 + 1 = 35 / 9 := by
  norm_num

end SingularSeries.V190Bounds
