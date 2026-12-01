import Mathlib

/-! Exact algebraic steps in the endpoint reduction for the three-frequency remainder.
The inputs to the first identity are the ordinary two-, three- and four-point moments.
The discrete identities below apply to every real sequence. -/
namespace SingularSeries.WallC

/-- Subset centering of a three-point singular series with all singleton moments one. -/
def centeredTriple (triple ab ac bc : ℝ) : ℝ := triple - ab - ac - bc + 2

/-- Subset centering of a four-point singular series with all singleton moments one. -/
def centeredFour (quad abc abd acd bcd ab ac ad bc bd cd : ℝ) : ℝ :=
  quad - abc - abd - acd - bcd + ab + ac + ad + bc + bd + cd - 3

/-- Inclusion-exclusion after removing the two endpoint marginals and middle marginal. -/
theorem endpoint_centering (quad abc abd acd bcd ab ac ad bc bd cd middle : ℝ)
    (had : ad ≠ 0) :
    (quad - abd - acd) / ad - bc + 2 - centeredTriple abc ab ac bc -
        centeredTriple bcd bc bd cd - middle =
      centeredFour quad abc abd acd bcd ab ac ad bc bd cd - middle +
        (1 / ad - 1) * (quad - abd - acd + ad) := by
  unfold centeredTriple centeredFour
  field_simp [had]
  ring

/-- F(m) sums u(1), ..., u(m); u(0) plays no role. -/
def partialSum (u : ℕ → ℝ) (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, u (j+1)

/-- The odd-prime pair defect, expressed as the integral of the prefix. -/
def pairDefect (u : ℕ → ℝ) (m : ℕ) : ℝ := 2 * ∑ j ∈ Finset.range m, partialSum u j

theorem partialSum_succ (u : ℕ → ℝ) (m : ℕ) :
    partialSum u (m+1) = partialSum u m + u (m+1) := by
  simp [partialSum, Finset.sum_range_succ]

theorem pairDefect_succ (u : ℕ → ℝ) (m : ℕ) :
    pairDefect u (m+1) = pairDefect u m + 2 * partialSum u m := by
  simp [pairDefect, Finset.sum_range_succ, mul_add]

/-- The summatory definition equals the triangularly weighted two-point sum. -/
theorem pairDefect_triangular (u : ℕ → ℝ) (m : ℕ) :
    pairDefect u m = 2 * ∑ j ∈ Finset.range m, ((m : ℝ) - (j+1 : ℕ)) * u (j+1) := by
  induction m with
  | zero => simp [pairDefect]
  | succ m ih =>
    rw [pairDefect_succ, ih, Finset.sum_range_succ]
    simp only [sub_self, zero_mul, add_zero]
    have hstep (j : ℕ) : ((m+1 : ℕ) : ℝ) - (j+1 : ℕ) =
        ((m : ℝ) - (j+1 : ℕ)) + 1 := by push_cast; ring
    simp only [hstep, add_mul, one_mul, Finset.sum_add_distrib, partialSum]
    ring

/-- The second difference recovers the weighted covariance term exactly. -/
theorem pairDefect_square_secondDifference (u : ℕ → ℝ) (m : ℕ) :
    (pairDefect u (m+2))^2 - 2 * (pairDefect u (m+1))^2 + (pairDefect u m)^2 =
    4 * u (m+1) * pairDefect u (m+1) + 4 * (partialSum u (m+1))^2 + 4 * (partialSum u m)^2 := by
  rw [pairDefect_succ u (m+1), pairDefect_succ u m, partialSum_succ u m]
  ring

/-- The normalization of E₂ on a shell h=2m, where the full pair defect equals
four times the odd pair defect minus 4m. -/
theorem shell_E2 (m sigma3 sigma4 pairOdd : ℝ) :
    2 * sigma4 - 4 * (m-2) * sigma3 + 4 * (m-1) * (m-2) =
    (2 * sigma4 - 4 * m * sigma3 + (2*m)^2 - (4 * pairOdd - 4*m)) +
      4 * pairOdd + 8 * (sigma3 - 2*m) + 8 := by
  ring

/-- The exact finite variance identity for any normalized weights, including
truncations of the geometric distribution after renormalization. -/
theorem normalized_variance {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (h : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * (f i - ∑ j ∈ s, w j * f j)^2 =
      (∑ i ∈ s, w i * (f i)^2) - (∑ j ∈ s, w j * f j)^2 := by
  let M := ∑ j ∈ s, w j * f j
  change ∑ i ∈ s, w i * (f i - M)^2 = (∑ i ∈ s, w i * (f i)^2) - M^2
  calc
    _ = ∑ i ∈ s, (w i * (f i)^2 - (w i * f i) * (2*M) + w i * M^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i ∈ s, w i * (f i)^2) - (∑ i ∈ s, w i * f i) * (2*M) +
          (∑ i ∈ s, w i) * M^2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = _ := by rw [h]; change _ - M * (2*M) + 1 * M^2 = _; ring

/-- The nondivisibility case of the absolute endpoint majorant after the signed
middle-frequency sum. Here x=p-1 and the doubleton count x² includes the diagonal. -/
theorem middleMass_nondividing (x : ℝ) (hx : 2 ≤ x) :
    (1 - 1/x^2) + (2*x)*(2*(x+1)/x^3) + x^2*(2*(x+1)/(x^3*(x-1))) ≤
      1 + 6/x + 11/x^2 := by
  have hp : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  have hratio : x/(x-1) ≤ 2 := (div_le_iff₀ hm).2 (by linarith)
  calc
    _ = 1 + 6/x + (3+4*(x/(x-1)))/x^2 := by
      field_simp [ne_of_gt hp, ne_of_gt hm]
      ring
    _ ≤ _ := add_le_add_left ((div_le_div_iff_of_pos_right (sq_pos_of_pos hp)).2 (by linarith)) _

/-- The same local majorant at primes dividing the middle gap. -/
theorem middleMass_dividing (x : ℝ) (hx : 2 ≤ x) :
    (1 + 1/x) + (2*x)*((x+1)/x^3) + x^2*((x+1)/(x^3*(x-1))) ≤
      1 + 4/x + 6/x^2 := by
  have hp : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  have hratio : x/(x-1) ≤ 2 := (div_le_iff₀ hm).2 (by linarith)
  calc
    _ = 1 + 4/x + (2+2*(x/(x-1)))/x^2 := by
      field_simp [ne_of_gt hp, ne_of_gt hm]
      ring
    _ ≤ _ := add_le_add_left ((div_le_div_iff_of_pos_right (sq_pos_of_pos hp)).2 (by linarith)) _


end SingularSeries.WallC
