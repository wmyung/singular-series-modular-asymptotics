import Mathlib

namespace SingularSeries.WallCChannels

/-- The two extreme geometric masses of a residue have spread at most one.
Here x is the first weight z, and y is the last weight z^q. -/
theorem geometric_spread (x y : ℝ) (hx : x ≤ 1) (hy : y < 1) :
    (x-y)/(1-y) ≤ 1 := by
  apply (div_le_iff₀ (by linarith : 0 < 1-y)).2
  linarith

/-- Every member of a finite population differs by at most its range from
any convex average of the same population. -/
theorem progression_deviation (lo hi value avg : ℝ)
    (h : hi-lo ≤ 1) (hv1 : lo ≤ value) (hv2 : value ≤ hi)
    (ha1 : lo ≤ avg) (ha2 : avg ≤ hi) : |value-avg| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

/-- CRT progression error bound for a polynomial in residue indicators. -/
theorem crt_error {ι : Type*} (F : Finset ι) (c actual mean : ι → ℝ)
    (h : ∀ j ∈ F, |actual j - mean j| ≤ 1) :
    |∑ j ∈ F, c j * (actual j - mean j)| ≤ ∑ j ∈ F, |c j| := by
  calc
    _ ≤ ∑ j ∈ F, |c j * (actual j - mean j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg (c j))

/-- Change from a single-pole coefficient to the exact geometric mass. -/
theorem pole_normalization (H Z M : ℝ) (hH : H ≠ 0) :
    (Z/H) * (8*H*M) = 8*Z*M := by field_simp; ring

/-- Coefficient of the log term after subtracting the ordinary three-point
transform from the endpoint-pair-weighted four-point average. -/
theorem isotropic_log_coefficient (c : ℝ) :
    c + 4 * 4 * (-(1:ℝ)/4) - 8 * (-1) - 8 * (-(1:ℝ)/4) = c + 6 := by ring

end SingularSeries.WallCChannels

namespace SingularSeries.WallCChannels

/-- The slanted quotient along (1,1,0) retains three active frequencies. -/
theorem quotient_left_active {G : Type*} [AddCommGroup G] (a b c : G)
    (hab : b ≠ a) (hc : c ≠ 0) (hoff : b ≠ a + c) :
    b-a ≠ 0 ∧ c ≠ 0 ∧ b-a ≠ c := by
  refine ⟨sub_ne_zero.mpr hab, hc, ?_⟩
  intro h
  apply hoff
  calc
    b = (b - a) + a := by abel
    _ = a + c := by rw [h]; abel

/-- The slanted quotient along (0,1,1) retains three active frequencies. -/
theorem quotient_right_active {G : Type*} [AddCommGroup G] (a b c : G)
    (ha : a ≠ 0) (hbc : b ≠ c) (hoff : b ≠ a + c) :
    a ≠ 0 ∧ b-c ≠ 0 ∧ a ≠ b-c := by
  refine ⟨ha, sub_ne_zero.mpr hbc, ?_⟩
  intro h
  apply hoff
  rw [h]
  abel

/-- Orthogonality eliminates the entire constant local drift of a nontrivial twist. -/
theorem constant_drift_cancels {ι : Type*} (s : Finset ι) (χ : ι → ℂ)
    (c : ℂ) (hχ : ∑ i ∈ s, χ i = 0) : ∑ i ∈ s, c * χ i = 0 := by
  rw [← Finset.mul_sum, hχ, mul_zero]

/-- Slanted quotient and its narrowest coordinate recover original volume. -/
theorem quotient_volume (x y u : ℝ) : max x y * u * min x y = x*y*u := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring

/-- Relative CRT fibre bound propagated through a three-resolvent box. -/
theorem fibre_box_loss (volume r q H : ℝ) (hv : 0 < volume) (hr : 0 < r)
    (hq : 0 < q) (hH : 1 / r ≤ H) :
    (volume/r) * (r+1/q) / volume ≤ 1+H/q := by
  calc
    _ = 1 + (1/r)/q := by field_simp; ring
    _ ≤ _ := by gcongr
end SingularSeries.WallCChannels
