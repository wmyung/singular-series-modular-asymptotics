import Mathlib

/-! Finite moment inequalities for the bilinear lemma in the proposed 10/9 bound. -/

open scoped BigOperators

namespace SingularSeries.WallAFinite

/-- Jensen's power inequality with unnormalised finite weights, including zero total mass. -/
theorem weighted_power {ι : Type*} (s : Finset ι) (J T : ι → ℝ)
    (hJ : ∀ i ∈ s, 0 ≤ J i) (hT : ∀ i ∈ s, 0 ≤ T i) (k : ℕ) :
    (∑ i ∈ s, J i * T i) ^ (k + 1) ≤
      (∑ i ∈ s, J i) ^ k * ∑ i ∈ s, J i * T i ^ (k + 1) := by
  let m := ∑ i ∈ s, J i
  have hm : 0 ≤ m := Finset.sum_nonneg hJ
  by_cases hzero : m = 0
  · have hpoint : ∀ i ∈ s, J i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hJ).1 hzero
    simp [Finset.sum_congr rfl (fun i hi => show J i * T i = 0 by rw [hpoint i hi, zero_mul]),
      Finset.sum_congr rfl (fun i hi => show J i * T i ^ (k + 1) = 0 by rw [hpoint i hi, zero_mul])]
  have hpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hzero)
  have hmass : ∑ i ∈ s, J i / m = 1 := by rw [← Finset.sum_div]; exact div_self hzero
  have hjensen := (convexOn_pow (𝕜 := ℝ) (k+1)).map_sum_le
    (fun i hi => div_nonneg (hJ i hi) hm) hmass
    (fun i hi => show T i ∈ Set.Ici (0:ℝ) from hT i hi)
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div, div_pow] at hjensen
  change (∑ i ∈ s, J i * T i) ^ (k + 1) ≤ m ^ k * _
  have hclear := (div_le_div_iff₀ (pow_pos hpos (k+1)) hpos).1 hjensen
  rw [pow_succ m k, ← mul_assoc] at hclear
  apply (le_of_mul_le_mul_right hclear hpos).trans_eq
  ring

/-- The two successive Hölder steps in Lemma 2.2, without real roots or positive-mass exclusions. -/
theorem double_holder {ι : Type*} (s : Finset ι) (J T : ι → ℝ)
    (hJ : ∀ i ∈ s, 0 ≤ J i) (hT : ∀ i ∈ s, 0 ≤ T i) (k : ℕ) :
    (∑ i ∈ s, J i * T i) ^ (2 * (k+1)) ≤
      (∑ i ∈ s, J i) ^ (2*k) * (∑ i ∈ s, J i ^ 2) *
        ∑ i ∈ s, T i ^ (2*(k+1)) := by
  have h := weighted_power s J T hJ hT k
  have hsq := pow_le_pow_left₀ (pow_nonneg (Finset.sum_nonneg (fun i hi =>
    mul_nonneg (hJ i hi) (hT i hi))) (k+1)) h 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s J (fun i => T i ^ (k+1))
  simp only [mul_pow, ← pow_mul] at hsq hcs
  rw [Nat.mul_comm (k+1) 2, Nat.mul_comm k 2] at hsq
  rw [Nat.mul_comm (k+1) 2] at hcs
  calc
    _ ≤ _ := hsq
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs (pow_nonneg (Finset.sum_nonneg hJ) _)
    _ = _ := by ring

/-- The difference histogram is largest at zero for every finite additive group.
Here H is the sum histogram of the first j inverses. Its translates give J(λ). -/
theorem autocorrelation_le_zero {G : Type*} [AddGroup G] [Fintype G]
    (H : G → ℝ) (a : G) :
    ∑ x : G, H x * H (x+a) ≤ ∑ x : G, H x ^ 2 := by
  have hshift : ∑ x : G, H (x+a) ^ 2 = ∑ x : G, H x ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => rfl)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset G))
    (f := fun x => 2 * (H x * H (x+a))) (g := fun x => H x ^ 2 + H (x+a) ^ 2)
    (fun x _ => by
      change 2 * (H x * H (x+a)) ≤ H x ^ 2 + H (x+a) ^ 2
      nlinarith only [sq_nonneg (H x - H (x+a))])
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift] at hsum
  linarith

/-- The finite moment estimate after applying J(λ) ≤ I and the Parseval moment
identity for T. Taking k=j'-1 recovers the intermediate bilinear inequality. -/
theorem energy_moment {ι : Type*} (s : Finset ι) (J T : ι → ℝ)
    (hJ : ∀ i ∈ s, 0 ≤ J i) (hT : ∀ i ∈ s, 0 ≤ T i) (k : ℕ)
    (peak moment : ℝ) (hp : ∀ i ∈ s, J i ≤ peak)
    (hm : ∑ i ∈ s, T i ^ (2*(k+1)) = moment) :
    (∑ i ∈ s, J i * T i) ^ (2*(k+1)) ≤
      (∑ i ∈ s, J i) ^ (2*k+1) * peak * moment := by
  have hsum : ∑ i ∈ s, J i ^ 2 ≤ peak * ∑ i ∈ s, J i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hp i hi) (hJ i hi)
  have hm0 : 0 ≤ moment := hm ▸ Finset.sum_nonneg (fun i hi => pow_nonneg (hT i hi) _)
  have h := double_holder s J T hJ hT k
  rw [hm] at h
  calc
    _ ≤ _ := h
    _ ≤ ((∑ i ∈ s, J i)^(2*k) * (peak * ∑ i ∈ s, J i)) * moment :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (pow_nonneg (Finset.sum_nonneg hJ) _)) hm0
    _ = _ := by rw [pow_succ]; ring

/-- Assembly in the bilinear Kloosterman lemma. The first Hölder/Fourier
expansion and the two finite counting identities are explicit hypotheses.
The displayed exponents are the manuscript's 4jj', 4jj'-2j and 4jj'-2j'
with positive indices j = a+1, j' = k+1. -/
theorem bilinear_from_moments {ι : Type*} (s : Finset ι) (J T : ι → ℝ)
    (hJ : ∀ i ∈ s, 0 ≤ J i) (hT : ∀ i ∈ s, 0 ≤ T i) (a k : ℕ)
    (w n₁ n₂ q e₁ e₂ : ℝ) (hw : 0 ≤ w) (hn₂ : 0 ≤ n₂)
    (hfirst : w ^ (2*(a+1)) ≤ n₂ ^ (2*a+1) * ∑ i ∈ s, J i * T i)
    (hmass : ∑ i ∈ s, J i = n₁ ^ (2*(a+1)))
    (hpeak : ∀ i ∈ s, J i ≤ e₁)
    (hmoment : ∑ i ∈ s, T i ^ (2*(k+1)) = q * e₂) :
    w ^ ((2*(a+1))*(2*(k+1))) ≤
      n₁ ^ ((2*(a+1))*(2*k+1)) * n₂ ^ ((2*a+1)*(2*(k+1))) * q * e₁ * e₂ := by
  have first := pow_le_pow_left₀ (pow_nonneg hw _) hfirst (2*(k+1))
  rw [mul_pow, ← pow_mul, ← pow_mul] at first
  have second := energy_moment s J T hJ hT k e₁ (q*e₂) hpeak hmoment
  rw [hmass, ← pow_mul] at second
  calc
    _ ≤ _ := first
    _ ≤ _ := mul_le_mul_of_nonneg_left second (pow_nonneg hn₂ _)
    _ = _ := by ring

end SingularSeries.WallAFinite
