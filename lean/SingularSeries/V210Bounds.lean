import Mathlib.Tactic

/-!
# V210Bounds

Exact algebraic, polynomial, and local Euler-product certificates supporting the `v2.1.0` upgrades across all three walls:
1. Package A (`K_q` structural suite, corner synergy, and unconditional `H(q)` lower bound):
   - `wallA_corner_synergy_arith`: exact `O((log h)(loglog h))` corner-synergy and conditional `2/3` exponent arithmetic.
   - `wallA_Hq_lower_local_euler`: exact local Euler identity `(1 - 1/(p*x))/(1 - 1/p) + (1/(p^2*x))/(1 - 1/p^2) = (1 - 1/p)⁻¹ * (1 - 1/(x*(p+1)))`.
   - `wallA_primorial_two_factor`: exact `p = 2` primorial factor `(1/2)*(1 - 1/2)⁻¹ = 1`.
2. Package B (Wall C endpoint prime-cutoff lowering, large-denominator tail, low-denominator sectors, & Breakthrough ③ diagonal cancellation):
   - `wallC_single_prime_increment_identity`: exact 6-term single-prime increment identity.
   - `wallC_local_prime_params`: exact rational values of `1+α, 1+α+γ, 1+α+2γ, 1+β, 1+β+δ, α-β, γ-δ`.
   - `wallC_row_inversion_local`: exact local Fourier row inversion `(1/(p-1)^2)*(1+e) - (1/(p-1)^3)*(p*I - 1 - e) = (p/(p-1)^3)*(1 + e - I)`.
   - `wallC_phi_inv_convolution_local`: exact local Dirichlet convolution `(1 - t/p)*(1 + t/(p-1)) = 1 + t/(p*(p-1)) - t^2/(p*(p-1))`.
   - `wallC_odd_cotangent_euler_match`: exact odd-character Euler matching `1 + (p*χ - 1)/(p-1)^2 = (1 - 1/(p-1)^2)*(1 + χ/(p-2))`.
   - `wallC_leading_cutoff_coeffs`: exact leading cutoff correction coefficients `8` and `-4`.
   - `wallC_diagonal_smooth_cancel_local`: exact local identities behind the diagonal smooth cancellation.
3. Package C (Wall A unconditional pointwise Endpoint Smoothing Law):
   - `wallA_smooth_euler_collapse_p`: exact local Euler collapse `K_A = K_B = 1` at `p = 3` and every `p >= 5`.
   - `wallA_smooth_exponent_balance`: exact `1/8` and `1/12` power-saving exponent balance.
4. Package D (Wall B unconditional effective resolution for `r = 2` and arbitrary fixed even `r = 2 j_0`, plus transfer-adapted cotangent transport):
   - `wallB_k4_main_term_local_collapse`: exact `w_1(3) = 1`, `1 - w_1(p) + g_1(p) = (p-1)/(p-2)`, and `C_2` Euler collapse to `p/(p-1)`.
   - `wallB_k4_j0_restoration_factor`: exact prime-power restoration `M(p) = (p-1)/(p-2)` and vanishing higher-power increments `k >= 2`.
   - `wallB_k4_g1_totient_bound`: exact polynomial inequality proving `p*(p-1)/(p-2)^2 <= (p/(p-1))^4` for all `p >= 5`.
   - `wallB_k4_p7_inverse_bound`: exact polynomial inequality proving `(1 - g_1(p))⁻¹ <= 1 + 3/p` for all `p >= 7`.
   - `wallB_k4_exponent_balance`: exact Range I / Range II balance `7/2 + 2 = 11/2 = 9 - 7/2`.
   - `wallB_transfer_cotangent_collapse`: exact operator identity `(1 - u/p) * (p*(p-2)/(p-1)^2) * (1 + u/(p-2)) = 1 - (1 - u)^2/(p-1)^2`.
-/

namespace SingularSeries.V210Bounds

/-- Package A: exact corner-synergy `(log h)(loglog h)` and conditional `2/3` exponent arithmetic. -/
theorem wallA_corner_synergy_arith :
    ((2 : ℚ) / 3) * (3 / 2) = 1 ∧
    ((1 : ℚ) / 3) * (3 / 2) + 1 / 2 = 1 ∧
    ((2 : ℚ) / 3) * (1 + 1 / 2) = 1 ∧
    ((2 : ℚ) / 3) * (1 + 1 / 3) = 8 / 9 ∧
    ((1 : ℚ) + 0) / 3 + 1 + 1 = 7 / 3 := by
  norm_num

/-- Package A: exact local Euler factor identity in the unconditional `H(q)` lower bound (`x = p^k`). -/
theorem wallA_Hq_lower_local_euler (p x : ℝ) (hp : 2 ≤ p) (hx : 1 ≤ x) :
    (1 - 1 / (p * x)) / (1 - 1 / p) + (1 / (p ^ 2 * x)) / (1 - 1 / p ^ 2) =
      (1 - 1 / p)⁻¹ * (1 - 1 / (x * (p + 1))) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hpp1 : p + 1 ≠ 0 := by linarith
  have hx0 : x ≠ 0 := by linarith
  have h1p_eq : (1 : ℝ) - 1 / p = (p - 1) / p := by field_simp [hp0]
  have h1p2_eq : (1 : ℝ) - 1 / p ^ 2 = (p - 1) * (p + 1) / p ^ 2 := by
    field_simp [hp0]; ring
  rw [h1p_eq, h1p2_eq]
  field_simp [hp0, hp1, hpp1, hx0]
  ring

/-- Package A: exact `p = 2` primorial constant `(1/2)*(1 - 1/2)⁻¹ = 1`. -/
theorem wallA_primorial_two_factor :
    (1 / 2 : ℚ) * (1 - 1 / 2)⁻¹ = 1 := by
  norm_num

/-- Package B: exact 6-term single-prime increment identity for Wall C prime-cutoff lowering. -/
theorem wallC_single_prime_increment_identity
    (α β γ δ T S1 S2 S3 I1 I2 I3 Is : ℝ) :
    (α + γ * (I1 + I2 + I3 - Is)) * T - (β + δ * I1) * S1 - (β + δ * I2) * S2 - (β + δ * I3) * S3 =
      α * (T - S1 - S2 - S3 + 2) + (α - β) * ((S1 - 1) + (S2 - 1) + (S3 - 1)) + (α - 3 * β) +
      γ * (I1 * (T - S1) + I2 * (T - S2) + I3 * (T - S3)) +
      (γ - δ) * (I1 * S1 + I2 * S2 + I3 * S3) - γ * (Is * T) := by
  ring

/-- Package B: exact rational local parameters `β, α, γ, δ` at every odd prime `p >= 3`. -/
theorem wallC_local_prime_params (p : ℝ) (hp : 3 ≤ p) :
    let β := -(1 / (p - 1) ^ 2)
    let α := 3 * β - 2 / (p - 1) ^ 3
    let γ := p ^ 2 / (p - 1) ^ 3
    let δ := p / (p - 1) ^ 2
    1 + α = p ^ 2 * (p - 3) / (p - 1) ^ 3 ∧
    1 + α + γ = p ^ 2 * (p - 2) / (p - 1) ^ 3 ∧
    1 + α + 2 * γ = p ^ 2 / (p - 1) ^ 2 ∧
    1 + β = p * (p - 2) / (p - 1) ^ 2 ∧
    1 + β + δ = p / (p - 1) ∧
    α - β = -(2 * p / (p - 1) ^ 3) ∧
    γ - δ = p / (p - 1) ^ 3 := by
  have hp1 : p - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hp1]; ring)

/-- Package B: exact local Fourier row-inversion identity at `p | q`. -/
theorem wallC_row_inversion_local (p e I : ℝ) (hp : 3 ≤ p) :
    (1 / (p - 1) ^ 2) * (1 + e) - (1 / (p - 1) ^ 3) * (p * I - 1 - e) =
      (p / (p - 1) ^ 3) * (1 + e - I) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp [hp1]
  ring

/-- Package B: exact local Dirichlet convolution factoring `1/φ(q) = (1/n) * h` at odd `p >= 3`. -/
theorem wallC_phi_inv_convolution_local (p t : ℝ) (hp : 3 ≤ p) :
    (1 - t / p) * (1 + t / (p - 1)) = 1 + t / (p * (p - 1)) - t ^ 2 / (p * (p - 1)) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]
  ring

/-- Package B: exact odd-character Euler matching for fixed-class low-denominator coefficient. -/
theorem wallC_odd_cotangent_euler_match (p χ : ℝ) (hp : 3 ≤ p) :
    1 + (p * χ - 1) / (p - 1) ^ 2 = (1 - 1 / (p - 1) ^ 2) * (1 + χ / (p - 2)) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  field_simp [hp1, hp2]
  ring

/-- Package B: exact leading cutoff correction coefficients `8` and `-4`. -/
theorem wallC_leading_cutoff_coeffs :
    (8 : ℚ) * (-2) * (-(1 / 2)) = 8 ∧
    (8 : ℚ) * (-2) * (1 / 4) = -4 := by
  norm_num

/-- Package B & Breakthrough 3: exact local identities behind the `D = 1` diagonal smooth cancellation. -/
theorem wallC_diagonal_smooth_cancel_local (p : ℝ) (hp : 3 ≤ p) :
    (1 - 1 / (p - 1) ^ 2) * (1 + 1 / (p * (p - 2))) = 1 ∧
    (p / (p - 1) ^ 3) * (1 - 1 / p) = 1 / (p - 1) ^ 2 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  constructor <;> (field_simp [hp0, hp1, hp2]; ring)

/-- Package C (Endpoint Smoothing Law): exact local Euler collapse `K_A = K_B = 1` at `p = 3` and every `p >= 5`. -/
theorem wallA_smooth_euler_collapse_p (p : ℝ) (hp : 5 ≤ p) :
    (3 / 4 : ℚ) * (2 / 3) * 2 = 1 ∧
    (3 / 2 : ℚ) * (2 / 3) * (2 + 1 - 2) = 1 ∧
    (p * (p - 2) / (p - 1) ^ 2) * (1 - 1 / p) * (1 + 1 / (p - 2)) = 1 ∧
    (p * (p - 3) / ((p - 1) * (p - 2))) * (1 - 1 / p) * (1 + 1 / (p - 3)) = 1 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  have hp3 : p - 3 ≠ 0 := by linarith
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · field_simp [hp0, hp1, hp2]; ring
  · field_simp [hp0, hp1, hp2, hp3]; ring

/-- Package C (Endpoint Smoothing Law): exact `1/8` (`C^3` double-vanishing) and `1/12` (piecewise-`C^2`) exponent balance. -/
theorem wallA_smooth_exponent_balance :
    (1 / 4 : ℚ) - (1 / 4) / 2 = 1 / 8 ∧
    (1 / 4 : ℚ) / 2 = 1 / 8 ∧
    (1 / 4 : ℚ) - (1 / 12) - (1 / 6) / 2 = 1 / 12 ∧
    (1 / 6 : ℚ) / 2 = 1 / 12 := by
  norm_num

/-- Package D (Wall B `r = 2` K4): exact main-term local collapse `w_1(3) = 1`, `1 - w_1(p) + g_1(p) = (p-1)/(p-2)`, and `C_2` Euler collapse. -/
theorem wallB_k4_main_term_local_collapse (p : ℝ) (hp : 3 ≤ p) :
    (1 : ℝ) / (3 - 2) ^ 2 = 1 ∧
    1 - 1 / (p - 2) ^ 2 + (p - 1) / (p - 2) ^ 2 = (p - 1) / (p - 2) ∧
    (p * (p - 2) / (p - 1) ^ 2) * ((p - 1) / (p - 2)) = p / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  refine ⟨by norm_num, ?_, ?_⟩
  · field_simp [hp2]; ring
  · field_simp [hp1, hp2]; ring

/-- Package D (Wall B fixed even `r = 2 j_0` K4): exact `M(p) = (p-1)/(p-2)` and vanishing higher prime-power increment for `k >= 2`. -/
theorem wallB_k4_j0_restoration_factor (p : ℝ) (hp : 3 ≤ p) :
    1 + 1 / p + 2 / (p * (p - 2)) = (p - 1) / (p - 2) ∧
    1 + (2 - p) / (p - 2) = 0 := by
  have hp0 : p ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  constructor
  · field_simp [hp0, hp2]; ring
  · field_simp [hp2]

/-- Package D (Wall B K4): exact polynomial inequality proving `p*(p-1)/(p-2)^2 <= (p/(p-1))^4` for all `p >= 5`. -/
theorem wallB_k4_g1_totient_bound (p : ℝ) (hp : 5 ≤ p) :
    p * (p - 1) / (p - 2) ^ 2 ≤ (p / (p - 1)) ^ 4 := by
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hp2 : (0 : ℝ) < p - 2 := by linarith
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : p ^ 4 * (p - 2) ^ 2 - p * (p - 1) * (p - 1) ^ 4 =
      p * (p ^ 2 * (p - 5) * (p - 1) + 5 * p * (p - 1) + 1) := by ring
  have hpos : 0 ≤ p * (p ^ 2 * (p - 5) * (p - 1) + 5 * p * (p - 1) + 1) := by
    have h1 : 0 ≤ p - 5 := by linarith
    have h2 : 0 ≤ p - 1 := by linarith
    have h3 : 0 ≤ p := by linarith
    positivity
  linarith

/-- Package D (Wall B K4): exact polynomial inequality proving `(1 - (p-1)/(p-2)^2)⁻¹ <= 1 + 3/p` for all `p >= 7`. -/
theorem wallB_k4_p7_inverse_bound (p : ℝ) (hp : 7 ≤ p) :
    (1 - (p - 1) / (p - 2) ^ 2)⁻¹ ≤ 1 + 3 / p := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp2 : (0 : ℝ) < p - 2 := by linarith
  have hden_eq : 1 - (p - 1) / (p - 2) ^ 2 = (p ^ 2 - 5 * p + 5) / (p - 2) ^ 2 := by
    field_simp [hp2.ne']; ring
  have hq_pos : (0 : ℝ) < p ^ 2 - 5 * p + 5 := by nlinarith
  have hden_pos : (0 : ℝ) < 1 - (p - 1) / (p - 2) ^ 2 := by
    rw [hden_eq]; positivity
  rw [inv_le_iff_one_le_mul₀ hden_pos]
  rw [hden_eq]
  have hrhs : (1 + 3 / p) * ((p ^ 2 - 5 * p + 5) / (p - 2) ^ 2) =
      ((p + 3) * (p ^ 2 - 5 * p + 5)) / (p * (p - 2) ^ 2) := by
    field_simp [hp0.ne', hp2.ne']
  rw [hrhs, le_div_iff₀ (by positivity)]
  have hpoly : (p + 3) * (p ^ 2 - 5 * p + 5) - p * (p - 2) ^ 2 = 2 * p * (p - 7) + 15 := by ring
  nlinarith

/-- Package D (Wall B K4): exact Range I / Range II exponent balance (`V_0 = (log x)(loglog 3x)^7`). -/
theorem wallB_k4_exponent_balance :
    (7 / 2 : ℚ) + 2 = 11 / 2 ∧
    (9 : ℚ) - 7 / 2 = 11 / 2 := by
  norm_num

/-- Package D (Transfer-adapted cotangent transport): exact operator polynomial identity `(1 - u/p) * T_p(u) = 1 - (1 - u)^2/(p - 1)^2`. -/
theorem wallB_transfer_cotangent_collapse (p u : ℝ) (hp : 3 ≤ p) :
    (1 - u / p) * (p * (p - 2) / (p - 1) ^ 2) * (1 + u / (p - 2)) =
      1 - (1 - u) ^ 2 / (p - 1) ^ 2 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  field_simp [hp0, hp1, hp2]
  ring

end SingularSeries.V210Bounds
