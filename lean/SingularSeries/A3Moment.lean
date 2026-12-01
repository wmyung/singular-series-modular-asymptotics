import SingularSeries.WallAFinite

/-! Finite cutoff and divisor-mixture inequalities for Idea A3. -/
open scoped BigOperators
namespace SingularSeries.A3Moment

/-- If the short part is bounded by B, a high excursion costs at least V^r
from the r-th moment of the long part. -/
theorem cutoff {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ) (B V : ℝ)
    (hV : 0 ≤ V) (hlo : ∀ i ∈ s, |lo i| ≤ B) (r : ℕ) :
    ((s.filter fun i => B + V < |lo i + hi i|).card : ℝ) * V^r ≤
      ∑ i ∈ s, |hi i|^r := by
  classical
  let t := s.filter fun i => B + V < |lo i + hi i|
  change (t.card : ℝ) * V^r ≤ _
  calc
    _ = ∑ _i ∈ t, V^r := by simp
    _ ≤ ∑ i ∈ t, |hi i|^r := by
      apply Finset.sum_le_sum
      intro i hit
      obtain ⟨his, hex⟩ := Finset.mem_filter.mp hit
      have up := abs_add_le (lo i) (hi i)
      apply pow_le_pow_left₀ hV
      linarith [hlo i his]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => pow_nonneg (abs_nonneg _) _)

/-- Cauchy--Schwarz for finite non-normalised weights (zero weights allowed). -/
theorem weighted_cauchy {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i * b i)^2 ≤
      (∑ i ∈ s, w i * (a i)^2) * ∑ i ∈ s, w i * (b i)^2 := by
  let h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)*a i)
    (fun i => Real.sqrt (w i)*b i)
  have h₁ : (∑ i ∈ s, Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i)) =
      ∑ i ∈ s, w i * a i * b i := by
    apply Finset.sum_congr rfl
    intro i hi
    calc _ = (Real.sqrt (w i))^2 * a i * b i := by ring
         _ = _ := by rw [Real.sq_sqrt (hw i hi)]
  have h₂ (f : ι → ℝ) : (∑ i ∈ s, (Real.sqrt (w i) * f i)^2) =
      ∑ i ∈ s, w i * (f i)^2 := by
    exact Finset.sum_congr rfl (fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)])
  rwa [h₁, h₂ a, h₂ b] at h

/-- Joint Cauchy--Schwarz over (m,g), after rowwise weighted Jensen.  The
row weights can vanish off g|m; the values are nonnegative majorants. -/
theorem annealed_moment {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w v : ι → κ → ℝ) (hw : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ w i j)
    (hv : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ v i j) (q : ℕ) :
    (∑ i ∈ s, (∑ j ∈ t, w i j * v i j)^(q+1))^2 ≤
      (∑ i ∈ s, (∑ j ∈ t, w i j)^(2*q+1)) *
        ∑ i ∈ s, ∑ j ∈ t, w i j * (v i j)^(2*(q+1)) := by
  classical
  let mass i := ∑ j ∈ t, w i j
  have hrow := Finset.sum_le_sum (fun i hi => SingularSeries.WallAFinite.weighted_power t (w i) (v i) (hw i hi) (hv i hi) q)
  have hp := pow_le_pow_left₀ (Finset.sum_nonneg (s := s) (fun i hi =>
    pow_nonneg (Finset.sum_nonneg (fun j hj => mul_nonneg (hw i hi j hj) (hv i hi j hj))) (q+1))) hrow 2
  have hj := weighted_cauchy (s ×ˢ t) (fun ij => w ij.1 ij.2)
    (fun ij => (mass ij.1)^q) (fun ij => (v ij.1 ij.2)^(q+1))
    (fun ij h => hw ij.1 (Finset.mem_product.mp h).1 ij.2 (Finset.mem_product.mp h).2)
  simp only [Finset.sum_product, ← pow_mul] at hj
  have hleft : (∑ i ∈ s, ∑ j ∈ t, w i j * mass i^q * v i j^(q+1)) =
      ∑ i ∈ s, (∑ j ∈ t, w i j)^q * ∑ j ∈ t, w i j * v i j^(q+1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by change _ = mass i ^q * _; ring)
  have hright : (∑ i ∈ s, ∑ j ∈ t, w i j * mass i ^ (q*2)) =
      ∑ i ∈ s, (∑ j ∈ t, w i j)^(2*q+1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, pow_succ, Nat.mul_comm q 2]
    exact mul_comm _ _
  rw [hleft, hright, Nat.mul_comm (q+1) 2] at hj
  exact hp.trans hj

end SingularSeries.A3Moment
