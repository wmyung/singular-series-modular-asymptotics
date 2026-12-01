import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/- Finite algebra used in the physical law / CRT noise argument. -/
namespace SingularSeries.PrimorialNoise

open scoped BigOperators
open Finset Polynomial

/-- Enumerate all masks that keep the required coordinates. A mask consists
of those required coordinates plus an arbitrary subset of the remaining
coordinates. The identity is polynomial in the retention probability. -/
theorem required_coordinates_survive {α : Type*} [DecidableEq α]
    (required free : Finset α) (s : ℝ) :
    (∑ t ∈ free.powerset, s ^ (required.card + t.card) *
      (1 - s) ^ (free \ t).card) = s ^ required.card := by
  classical
  have hsum : (∑ t ∈ free.powerset,
      s ^ t.card * (1 - s) ^ (free \ t).card) = 1 := by
    simpa using (Finset.prod_add (fun _ : α => s) (fun _ => 1 - s) free).symm
  simp_rw [pow_add, mul_assoc]
  rw [← Finset.mul_sum, hsum, mul_one]

/-- Full Bernoulli-mask sum on an ambient block. Masks missing a required
coordinate contribute zero. This is the CRT thinning multiplier itself. -/
theorem full_mask_survival {α : Type*} [DecidableEq α] (block required : Finset α)
    (inside : required ⊆ block) (s : ℝ) :
    (∑ t ∈ block.powerset, if required ⊆ t then
        s ^ t.card * (1 - s) ^ (block \ t).card else 0) = s ^ required.card := by
  classical
  let miss : α → ℝ := fun i => if i ∈ required then 0 else 1 - s
  have lhs : (∏ i ∈ block, (s + miss i)) = s ^ required.card := by
    have h : (∏ i ∈ block, (s + miss i)) =
        ∏ i ∈ block, (if i ∈ required then s else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ required <;> simp [miss, hi]
    rw [h, ← Finset.prod_filter]
    have hset : block.filter (· ∈ required) = required := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hi => ⟨inside hi, hi⟩⟩
    rw [hset, Finset.prod_const]
  rw [← lhs, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hreq : required ⊆ t
  · rw [if_pos hreq]
    have hprod : (∏ i ∈ block \ t, miss i) = (1 - s) ^ (block \ t).card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      exact if_neg (fun hr => (Finset.mem_sdiff.mp hi).2 (hreq hr))
    simp [hprod]
  · rw [if_neg hreq]
    obtain ⟨i, hireq, hit⟩ := Finset.not_subset.mp hreq
    have hzero : ∏ k ∈ block \ t, miss k = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨inside hireq, hit⟩)
      simp [miss, hireq]
    simp [hzero]

/-- Write the finite noise polynomial using coefficients of the primitive
supports. Its linear coefficient is exactly the total on degree-one supports. -/
theorem first_noise_coefficient {ι : Type*} [DecidableEq ι]
    (components : Finset ι) (degree : ι → ℕ) (weight : ι → ℝ) :
    (∑ i ∈ components, C (weight i) * X ^ degree i : ℝ[X]).coeff 1 =
      ∑ i ∈ components with degree i = 1, weight i := by
  classical
  simp [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Finset.sum_filter, eq_comm]

/-- The shell endpoint exponents at epsilon=1/1000, after summing
the two Fourier-error terms over the conductors, both save at least 1/50. -/
theorem summed_shell_exponents :
    (103 / 100 : ℚ) * (11 / 12 + 1 / 1000) - 1 < -(1 / 50) ∧
    (103 / 100 : ℚ) * (23 / 12 + 1 / 1000) - 2 < -(1 / 50) := by norm_num

end SingularSeries.PrimorialNoise
