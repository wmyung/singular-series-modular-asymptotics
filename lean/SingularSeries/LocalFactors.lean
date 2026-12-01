import SingularSeries.HigherDFT
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# Local Euler Factors, 2D Additive Fourier Expansion, and Primorial Mirror Antisymmetry

This module formalizes **Theorem 2.1 (1)–(3)** of the paper unconditionally
and without `sorry`:

1. `f3Local_at_two`, `f3Local_eq_S2Local_of_zero`, `f3Local_eq_ramanujan_of_ne_zero`,
   `f3Local_eq_dirichlet_chars`: Local Euler factor `f_p(j; h)` at `p = 2` (even `h`)
   and for all odd primes `p ≥ 3` in both Ramanujan and Dirichlet-character form (including `p ∣ j`).
2. `f3Local_2d_ramanujan` and `f3Local_2d_dft`: Exact 2D Ramanujan expansion
   of `f_p(j; j + k)` and its exact 4-case 2D joint additive Fourier coefficients `\widehat{f}_p(a, b)`.
3. `interiorCoprimeCount_mirror_add`, `EJoint_mirror_add`, `W_primorial_mirror_antisymmetry`,
   and `WJoint_mirror_antisymmetry`: Exact mirror partition for `E_joint(h; P)` averaged over
   all admissible starts and mirror antisymmetry `W_joint(h; P) + W_joint(P - h; P) = 0`
   (under the explicit hypothesis `(admissibleStarts P h).Nonempty`).
-/

namespace SingularSeries

open scoped BigOperators
open Finset

section LocalThreePoint

/-- Prime Ramanujan sum `c_p(n) = p · 1_{n = 0} - 1` on `ZMod p`. -/
noncomputable def ramanujanPrime (p : ℕ) (n : ZMod p) : ℂ :=
  if n = 0 then (p : ℂ) - 1 else -1

/-- `c_p(n) = ∑_{a ≠ 0} e(a n / p)` on `ZMod p`. -/
lemma ramanujanPrime_eq_sum {p : ℕ} [NeZero p] (n : ZMod p) :
    ramanujanPrime p n = ∑ a ∈ Finset.univ.erase (0 : ZMod p), eZMod p (a * n) := by
  have hfull : ∑ a : ZMod p, eZMod p (a * n) =
      eZMod p (0 * n) + ∑ a ∈ Finset.univ.erase (0 : ZMod p), eZMod p (a * n) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))).symm
  have hcomm : ∑ a : ZMod p, eZMod p (a * n) = if n = 0 then (p : ℂ) else 0 := by
    have : ∀ a : ZMod p, eZMod p (a * n) = eZMod p (n * a) := fun a => by rw [mul_comm]
    simp_rw [this]
    exact sum_eZMod_mul n
  rw [zero_mul, eZMod_zero] at hfull
  rw [hcomm] at hfull
  unfold ramanujanPrime
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte] at hfull ⊢
    linear_combination hfull
  · simp only [hn, ↓reduceIte] at hfull ⊢
    linear_combination hfull

/-- Local two-point singular series factor `\mathfrak{S}_{2, p}(j) = 1 + c_p(j) / (p - 1)^2`. -/
noncomputable def S2Local (p : ℕ) (j : ZMod p) : ℂ :=
  1 + ramanujanPrime p j / ((p : ℂ) - 1) ^ 2

/-- Local conditional three-point factor `f_p(j; h) = f_{3, p}(j; h)`. -/
noncomputable def f3Local (p : ℕ) (j h : ZMod p) : ℂ :=
  fLocal 1 p (fun _ => j) h

lemma f3Local_eval {p : ℕ} (j h : ZMod p) :
    f3Local p j h =
      ((p : ℂ) * ((p : ℂ) - (({0, j, h} : Finset (ZMod p)).card : ℂ))) /
        (((p : ℂ) - 1) * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ))) := by
  unfold f3Local fLocal
  have hset : tupleSet0h (fun _ : Fin 1 => j) h = ({0, j, h} : Finset (ZMod p)) := by
    ext x
    simp [tupleSet0h, tupleSet0]
    tauto
  rw [hset, pow_one, pow_one]

/-- **Theorem 2.1(1a), case `p = 2` (even `h`, i.e., `h = 0 : ZMod 2`)**:
    `f_2(j; 0) = 2 · 1_{j = 0}` (= `1 + c_2(j)`). -/
theorem f3Local_at_two (j : ZMod 2) :
    f3Local 2 j 0 = if j = 0 then (2 : ℂ) else 0 := by
  rw [f3Local_eval]
  have h00 : ({0, (0 : ZMod 2)} : Finset (ZMod 2)).card = 1 := by simp
  rw [h00]
  by_cases hj : j = 0
  · subst hj
    have h000 : ({0, 0, (0 : ZMod 2)} : Finset (ZMod 2)).card = 1 := by simp
    rw [h000]; norm_num
  · have h0j0 : ({0, j, (0 : ZMod 2)} : Finset (ZMod 2)).card = 2 := by
      have : ({0, j, (0 : ZMod 2)} : Finset (ZMod 2)) = {0, j} := by ext x; simp; tauto
      rw [this, Finset.card_pair (Ne.symm hj)]
    rw [h0j0, if_neg hj]; norm_num

/-- **Theorem 2.1(1a), case `p ∣ h`**: `f_p(j; 0) = \mathfrak{S}_{2,p}(j)`. -/
theorem f3Local_eq_S2Local_of_zero {p : ℕ} (_hp : p.Prime) (hp3 : 3 ≤ p) (j : ZMod p) :
    f3Local p j 0 = S2Local p j := by
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  rw [f3Local_eval]
  unfold S2Local ramanujanPrime
  have h00 : ({0, (0 : ZMod p)} : Finset (ZMod p)).card = 1 := by simp
  rw [h00]
  by_cases hj : j = 0
  · subst hj
    have h000 : ({0, 0, (0 : ZMod p)} : Finset (ZMod p)).card = 1 := by simp
    rw [h000]
    simp only [↓reduceIte, Nat.cast_one]
    field_simp [hpm1]
    ring
  · have h0j0 : ({0, j, (0 : ZMod p)} : Finset (ZMod p)).card = 2 := by
      have : ({0, j, (0 : ZMod p)} : Finset (ZMod p)) = {0, j} := by ext x; simp; tauto
      rw [this, Finset.card_pair (Ne.symm hj)]
    rw [h0j0]
    simp only [hj, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
    field_simp [hpm1]
    ring

/-- **Theorem 2.1(1a), case `p ∤ h`**: `f_p(j; h) = 1 + (c_p(j) + c_p(h - j)) / ((p - 1)(p - 2))`. -/
theorem f3Local_eq_ramanujan_of_ne_zero {p : ℕ} (_hp : p.Prime) (hp3 : 3 ≤ p)
    (j h : ZMod p) (hh : h ≠ 0) :
    f3Local p j h =
      1 + (ramanujanPrime p j + ramanujanPrime p (h - j)) / (((p : ℂ) - 1) * ((p : ℂ) - 2)) := by
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  rw [f3Local_eval]
  unfold ramanujanPrime
  have h0h : ({0, h} : Finset (ZMod p)).card = 2 := Finset.card_pair (Ne.symm hh)
  rw [h0h]
  by_cases hj0 : j = 0
  · subst hj0
    have hhj : h - 0 ≠ 0 := by simpa using hh
    have hcard : ({0, 0, h} : Finset (ZMod p)).card = 2 := by
      have : ({0, 0, h} : Finset (ZMod p)) = {0, h} := by ext x; simp
      rw [this, h0h]
    rw [hcard]
    simp only [↓reduceIte, hhj, Nat.cast_ofNat]
    field_simp [hpm1, hpm2]
    ring
  · by_cases hjh : j = h
    · subst hjh
      have hcard : ({0, j, j} : Finset (ZMod p)).card = 2 := by
        have : ({0, j, j} : Finset (ZMod p)) = {0, j} := by ext x; simp
        rw [this, h0h]
      rw [hcard]
      simp only [hj0, sub_self, ↓reduceIte, Nat.cast_ofNat]
      field_simp [hpm1, hpm2]
      ring
    · have hhj : h - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjh)
      have hcard : ({0, j, h} : Finset (ZMod p)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hjh]
        simp [Ne.symm hj0, Ne.symm hh]
      rw [hcard]
      simp only [hj0, hhj, ↓reduceIte, Nat.cast_ofNat]
      field_simp [hpm1, hpm2]
      ring

/-- **Theorem 2.1(1b) (Dirichlet character identity)** for `p ∤ h`, valid for ALL `j` (including `p ∣ j`). -/
theorem f3Local_eq_dirichlet_chars {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (j h : ZMod p) (hh : h ≠ 0) :
    haveI := Classical.decEq (DirichletCharacter ℂ p)
    f3Local p j h =
      S2Local p j +
        ((p : ℂ) / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
            star (χ h) * χ j := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hunit_h : IsUnit h := isUnit_iff_ne_zero.mpr hh
  -- Show `star (χ h) = χ h⁻¹` for every Dirichlet character `χ mod p`
  have hstar_eq_inv : ∀ χ : DirichletCharacter ℂ p, star (χ h) = χ h⁻¹ := by
    intro χ
    rcases hunit_h with ⟨uh, ruh⟩
    have hpow : (χ (uh : ZMod p)) ^ (Fintype.card (ZMod p)ˣ) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ (uh : ZMod p)‖ = 1 := by
      have h1 : ‖χ (uh : ZMod p)‖ ^ (Fintype.card (ZMod p)ˣ) = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hpos : 0 < Fintype.card (ZMod p)ˣ := Fintype.card_pos
      have hnn : 0 ≤ ‖χ (uh : ZMod p)‖ := norm_nonneg _
      exact (pow_left_inj₀ hnn zero_le_one hpos.ne').mp (by simpa using h1)
    have hinv_star : star (χ (uh : ZMod p)) = (χ (uh : ZMod p))⁻¹ := by
      rw [Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
      simp
    have hmap_inv : χ ((uh : ZMod p)⁻¹) = (χ (uh : ZMod p))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, inv_mul_cancel₀ (by simpa [ruh] using hh), map_one]
    rw [← ruh, hinv_star, hmap_inv]
  have hchar_sum :
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), star (χ h) * χ j =
        if j = 0 then 0 else if j = h then (p : ℂ) - 2 else -1 := by
    simp_rw [hstar_eq_inv]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [χ.map_nonunit not_isUnit_zero, mul_zero]
    · simp only [hj0, ↓reduceIte]
      have hfull := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hunit_h j
      have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ p))
        (fun χ => χ h⁻¹ * χ j) (Finset.mem_univ (1 : DirichletCharacter ℂ p))).symm
      rw [hfull] at hsplit
      have hunit_j : IsUnit j := isUnit_iff_ne_zero.mpr hj0
      have hunit_hinv : IsUnit h⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero hh)
      have htriv : (1 : DirichletCharacter ℂ p) h⁻¹ * (1 : DirichletCharacter ℂ p) j = 1 := by
        rw [MulChar.one_apply hunit_hinv, MulChar.one_apply hunit_j, one_mul]
      rw [htriv] at hsplit
      have htot : (p.totient : ℂ) = (p : ℂ) - 1 := by
        rw [Nat.totient_prime hp, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      by_cases hjh : j = h
      · simp only [hjh, ↓reduceIte, htot] at hsplit ⊢
        linear_combination -hsplit
      · have hne : h ≠ j := Ne.symm hjh
        simp only [hjh, hne, ↓reduceIte] at hsplit ⊢
        linear_combination -hsplit
  rw [hchar_sum, f3Local_eq_ramanujan_of_ne_zero hp hp3 j h hh]
  unfold S2Local ramanujanPrime
  by_cases hj0 : j = 0
  · subst hj0
    have hhj : h - 0 ≠ 0 := by simpa using hh
    simp only [↓reduceIte, hhj]
    field_simp [hpm1, hpm2]
    ring
  · by_cases hjh : j = h
    · subst hjh
      simp only [hj0, sub_self, ↓reduceIte]
      field_simp [hpm1, hpm2]
      ring
    · have hhj : h - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjh)
      simp only [hj0, hjh, hhj, ↓reduceIte]
      field_simp [hpm1, hpm2]
      ring

/-- **Theorem 2.1(2) (2D additive Ramanujan identity)**:
    `f_p(j; j + k) = 1 + (c_p(j) + c_p(k)) / (p-1)^2 - (c_p(j) c_p(k) - c_p(j+k)) / ((p-1)^2 (p-2))`. -/
theorem f3Local_2d_ramanujan {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (j k : ZMod p) :
    f3Local p j (j + k) =
      1 + (ramanujanPrime p j + ramanujanPrime p k) / ((p : ℂ) - 1) ^ 2
        - (ramanujanPrime p j * ramanujanPrime p k - ramanujanPrime p (j + k)) /
            (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2)) := by
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  by_cases hjk : j + k = 0
  · rw [hjk, f3Local_eq_S2Local_of_zero hp hp3 j]
    unfold S2Local ramanujanPrime
    have hk_iff : k = 0 ↔ j = 0 := by
      constructor <;> intro h0
      · subst h0; simpa using hjk
      · subst h0; simpa using hjk
    by_cases hj : j = 0
    · have hk : k = 0 := hk_iff.mpr hj
      simp only [hj, hk, ↓reduceIte]
      field_simp [hpm1, hpm2]
      ring
    · have hk : k ≠ 0 := mt hk_iff.mp hj
      simp only [hj, hk, ↓reduceIte]
      field_simp [hpm1, hpm2]
      ring
  · rw [f3Local_eq_ramanujan_of_ne_zero hp hp3 j (j + k) hjk]
    have hsub : j + k - j = k := by ring
    rw [hsub]
    unfold ramanujanPrime
    by_cases hj : j = 0 <;> by_cases hk : k = 0
    · exfalso; apply hjk; simp [hj, hk]
    · simp only [hj, hk, hjk, zero_add, ↓reduceIte]
      field_simp [hpm1, hpm2]
      ring
    · simp only [hj, hk, hjk, add_zero, ↓reduceIte]
      field_simp [hpm1, hpm2]
      ring
    · simp only [hj, hk, hjk, ↓reduceIte]
      field_simp [hpm1, hpm2]
      ring

/-- **Theorem 2.1(2) (Exact 2D joint Fourier coefficients of `f_p(j; j + k)`)**:
    For every odd prime `p ≥ 3` and all `a, b : ZMod p`,
    `p⁻² ∑_{j, k : ZMod p} f_p(j; j + k) e(-(a j + b k)/p)` equals the exact 4-case formula (2.6). -/
theorem f3Local_2d_dft {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) (a b : ZMod p) :
    ((p : ℂ) ^ 2)⁻¹ * ∑ j : ZMod p, ∑ k : ZMod p,
        f3Local p j (j + k) * eZMod p (-(a * j + b * k)) =
      if a = 0 ∧ b = 0 then (1 : ℂ)
      else if a = 0 ∨ b = 0 then 1 / ((p : ℂ) - 1) ^ 2
      else if a = b then 0
      else -(1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have h1d_one : ∀ u : ZMod p, ∑ x : ZMod p, eZMod p (-(u * x)) = if u = 0 then (p : ℂ) else 0 := by
    intro u
    have hrew : ∀ x : ZMod p, eZMod p (-(u * x)) = eZMod p ((-u) * x) := fun x => by congr 1; ring
    simp_rw [hrew, sum_eZMod_mul]
    by_cases hu : u = 0 <;> simp [hu]
  have h1d_cp : ∀ u : ZMod p,
      ∑ x : ZMod p, ramanujanPrime p x * eZMod p (-(u * x)) = if u = 0 then 0 else (p : ℂ) := by
    intro u
    simp_rw [ramanujanPrime_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ t : ZMod p,
        ∑ x : ZMod p, eZMod p (t * x) * eZMod p (-(u * x)) = if t = u then (p : ℂ) else 0 := by
      intro t
      have hrew : ∀ x : ZMod p, eZMod p (t * x) * eZMod p (-(u * x)) = eZMod p ((t - u) * x) := by
        intro x; rw [← eZMod_add]; congr 1; ring
      simp_rw [hrew, sum_eZMod_mul]
      by_cases htu : t = u
      · subst htu; simp
      · have hne : t - u ≠ 0 := sub_ne_zero.mpr htu
        simp [htu, hne]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq']
    by_cases hu : u = 0 <;> simp [hu]
  have hS1 : ∑ j : ZMod p, ∑ k : ZMod p, eZMod p (-(a * j + b * k)) =
      (if a = 0 then (p : ℂ) else 0) * (if b = 0 then (p : ℂ) else 0) := by
    have hfac : ∀ j k : ZMod p, eZMod p (-(a * j + b * k)) = eZMod p (-(a * j)) * eZMod p (-(b * k)) := by
      intro j k; rw [← eZMod_add]; congr 1; ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, h1d_one]
  have hSj : ∑ j : ZMod p, ∑ k : ZMod p, ramanujanPrime p j * eZMod p (-(a * j + b * k)) =
      (if a = 0 then 0 else (p : ℂ)) * (if b = 0 then (p : ℂ) else 0) := by
    have hfac : ∀ j k : ZMod p,
        ramanujanPrime p j * eZMod p (-(a * j + b * k)) =
          (ramanujanPrime p j * eZMod p (-(a * j))) * eZMod p (-(b * k)) := by
      intro j k
      have : eZMod p (-(a * j + b * k)) = eZMod p (-(a * j)) * eZMod p (-(b * k)) := by
        rw [← eZMod_add]; congr 1; ring
      rw [this]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, h1d_one, h1d_cp]
  have hSk : ∑ j : ZMod p, ∑ k : ZMod p, ramanujanPrime p k * eZMod p (-(a * j + b * k)) =
      (if a = 0 then (p : ℂ) else 0) * (if b = 0 then 0 else (p : ℂ)) := by
    have hfac : ∀ j k : ZMod p,
        ramanujanPrime p k * eZMod p (-(a * j + b * k)) =
          eZMod p (-(a * j)) * (ramanujanPrime p k * eZMod p (-(b * k))) := by
      intro j k
      have : eZMod p (-(a * j + b * k)) = eZMod p (-(a * j)) * eZMod p (-(b * k)) := by
        rw [← eZMod_add]; congr 1; ring
      rw [this]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, h1d_one, h1d_cp]
  have hSjk : ∑ j : ZMod p, ∑ k : ZMod p,
      ramanujanPrime p j * ramanujanPrime p k * eZMod p (-(a * j + b * k)) =
      (if a = 0 then 0 else (p : ℂ)) * (if b = 0 then 0 else (p : ℂ)) := by
    have hfac : ∀ j k : ZMod p,
        ramanujanPrime p j * ramanujanPrime p k * eZMod p (-(a * j + b * k)) =
          (ramanujanPrime p j * eZMod p (-(a * j))) * (ramanujanPrime p k * eZMod p (-(b * k))) := by
      intro j k
      have : eZMod p (-(a * j + b * k)) = eZMod p (-(a * j)) * eZMod p (-(b * k)) := by
        rw [← eZMod_add]; congr 1; ring
      rw [this]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, h1d_cp]
  have hSsum : ∑ j : ZMod p, ∑ k : ZMod p,
      ramanujanPrime p (j + k) * eZMod p (-(a * j + b * k)) =
      if a ≠ 0 ∧ a = b then (p : ℂ) ^ 2 else 0 := by
    have hrew : ∀ j k : ZMod p,
        ramanujanPrime p (j + k) * eZMod p (-(a * j + b * k)) =
          ∑ t ∈ Finset.univ.erase (0 : ZMod p),
            eZMod p ((t - a) * j) * eZMod p ((t - b) * k) := by
      intro j k
      rw [ramanujanPrime_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← eZMod_add, ← eZMod_add]; congr 1; ring
    simp_rw [hrew]
    have hswap : ∀ j : ZMod p,
        ∑ k : ZMod p, ∑ t ∈ Finset.univ.erase (0 : ZMod p),
            eZMod p ((t - a) * j) * eZMod p ((t - b) * k) =
          ∑ t ∈ Finset.univ.erase (0 : ZMod p), ∑ k : ZMod p,
            eZMod p ((t - a) * j) * eZMod p ((t - b) * k) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    have hsep : ∀ t : ZMod p,
        ∑ j : ZMod p, ∑ k : ZMod p, eZMod p ((t - a) * j) * eZMod p ((t - b) * k) =
          (∑ j : ZMod p, eZMod p ((t - a) * j)) * (∑ k : ZMod p, eZMod p ((t - b) * k)) := by
      intro t
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hsep, sum_eZMod_mul]
    have hterm : ∀ t : ZMod p,
        (if t - a = 0 then (p : ℂ) else 0) * (if t - b = 0 then (p : ℂ) else 0) =
          if t = a then (if a = b then (p : ℂ) ^ 2 else 0) else 0 := by
      intro t
      by_cases hta : t = a
      · subst hta
        by_cases hab : t = b
        · subst hab; simp [sq]
        · have hne : t - b ≠ 0 := sub_ne_zero.mpr hab
          simp [hab, hne]
      · have hne : t - a ≠ 0 := sub_ne_zero.mpr hta
        simp [hta, hne]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    by_cases ha : a = 0 <;> by_cases hab : a = b <;> simp [ha, hab]
  have hexpand : ∀ j k : ZMod p,
      f3Local p j (j + k) * eZMod p (-(a * j + b * k)) =
        eZMod p (-(a * j + b * k))
        + (((p : ℂ) - 1) ^ 2)⁻¹ * (ramanujanPrime p j * eZMod p (-(a * j + b * k)))
        + (((p : ℂ) - 1) ^ 2)⁻¹ * (ramanujanPrime p k * eZMod p (-(a * j + b * k)))
        - ((((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2)))⁻¹ *
            (ramanujanPrime p j * ramanujanPrime p k * eZMod p (-(a * j + b * k)))
        + ((((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2)))⁻¹ *
            (ramanujanPrime p (j + k) * eZMod p (-(a * j + b * k))) := by
    intro j k
    rw [f3Local_2d_ramanujan hp hp3 j k]
    field_simp [hpm1, hpm2]
    ring
  have hpullc : ∀ (c : ℂ) (f : ZMod p → ZMod p → ℂ),
      ∑ j : ZMod p, ∑ k : ZMod p, c * f j k = c * ∑ j : ZMod p, ∑ k : ZMod p, f j k := by
    intro c f; simp_rw [← Finset.mul_sum]
  simp_rw [hexpand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hpullc]
  rw [hS1, hSj, hSk, hSjk, hSsum]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp only [ha, hb, and_self, ↓reduceIte]
    field_simp [hpC, hpm1, hpm2]
    ring
  · simp only [ha, hb, true_or, false_and, and_false, not_true_eq_false, ↓reduceIte]
    field_simp [hpC, hpm1, hpm2]
    ring
  · simp only [ha, hb, or_true, false_and, and_false, ↓reduceIte]
    field_simp [hpC, hpm1, hpm2]
    ring
  · by_cases hab : a = b
    · simp only [ha, hb, hab, or_self, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
      field_simp [hpC, hpm1, hpm2]
      ring
    · simp only [ha, hb, hab, or_self, and_false, ne_eq, not_false_eq_true, ↓reduceIte]
      field_simp [hpC, hpm1, hpm2]
      ring

end LocalThreePoint

section PrimorialMirror

/-- Number of reduced residues modulo `P` strictly inside `(a, a + h)` for `a : ℕ`, `h : ℕ`. -/
def interiorCoprimeCount (P a h : ℕ) : ℕ :=
  ((Finset.Ioo a (a + h)).filter (fun x => Nat.Coprime x P)).card

/-- Admissible starting residues `a ∈ {0, ..., P - 1}` with `gcd(a, P) = 1` and `gcd(a + h, P) = 1`. -/
def admissibleStarts (P h : ℕ) : Finset ℕ :=
  (Finset.range P).filter (fun a => Nat.Coprime a P ∧ Nat.Coprime (a + h) P)

/-- **Theorem 2.1(3) (Finite-primorial mirror partition)**:
    For every `P ≥ 2`, `1 ≤ h ≤ P - 1`, and admissible `a` (`gcd(a(a+h), P) = 1`),
    the reduced residues in `(a, a + P)` split disjointly into `(a, a + h)`, `{a + h}`,
    and `(a + h, a + P)`, giving `interior(a, h) + interior(a + h, P - h) = φ(P) - 2`. -/
theorem interiorCoprimeCount_mirror_add {P a h : ℕ} (hP : 2 ≤ P)
    (hh1 : 1 ≤ h) (hh2 : h < P)
    (ha : Nat.Coprime a P) (hah : Nat.Coprime (a + h) P) :
    interiorCoprimeCount P a h + interiorCoprimeCount P (a + h) (P - h) + 2 = Nat.totient P := by
  unfold interiorCoprimeCount
  have hsum_eq : a + h + (P - h) = a + P := by omega
  rw [hsum_eq]
  -- Partition `Ico a (a + P)` into `{a}`, `Ioo a (a + h)`, `{a + h}`, `Ioo (a + h) (a + P)`
  have hpart :
      (Finset.Ico a (a + P)).filter (fun x => Nat.Coprime x P) =
        insert a (insert (a + h)
          (((Finset.Ioo a (a + h)).filter (fun x => Nat.Coprime x P)) ∪
           ((Finset.Ioo (a + h) (a + P)).filter (fun x => Nat.Coprime x P)))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_union,
      Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨hle, hlt⟩, hcop⟩
      rcases eq_or_lt_of_le hle with rfl | hgt
      · left; rfl
      · rcases lt_trichotomy x (a + h) with hlt' | rfl | hgt'
        · right; right; left; exact ⟨⟨hgt, hlt'⟩, hcop⟩
        · right; left; rfl
        · right; right; right; exact ⟨⟨hgt', hlt⟩, hcop⟩
    · rintro (rfl | rfl | ⟨⟨h1, h2⟩, hcop⟩ | ⟨⟨h1, h2⟩, hcop⟩)
      · exact ⟨⟨le_rfl, by omega⟩, ha⟩
      · exact ⟨⟨by omega, by omega⟩, hah⟩
      · exact ⟨⟨by omega, by omega⟩, hcop⟩
      · exact ⟨⟨by omega, by omega⟩, hcop⟩
  have hdisj : Disjoint ((Finset.Ioo a (a + h)).filter (fun x => Nat.Coprime x P))
      ((Finset.Ioo (a + h) (a + P)).filter (fun x => Nat.Coprime x P)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hx1 hx2
    omega
  have ha_not : a ∉ insert (a + h)
      (((Finset.Ioo a (a + h)).filter (fun x => Nat.Coprime x P)) ∪
       ((Finset.Ioo (a + h) (a + P)).filter (fun x => Nat.Coprime x P))) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
    omega
  have hah_not : a + h ∉
      (((Finset.Ioo a (a + h)).filter (fun x => Nat.Coprime x P)) ∪
       ((Finset.Ioo (a + h) (a + P)).filter (fun x => Nat.Coprime x P))) := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
    omega
  -- Card of `Ico a (a + P)` coprime to `P` equals `φ(P)`
  have hcop_mod : ∀ x : ℕ, Nat.Coprime (x % P) P ↔ Nat.Coprime x P := by
    intro x
    have hdiv : P * (x / P) + x % P = x := Nat.div_add_mod x P
    simp only [Nat.coprime_iff_gcd_eq_one]
    conv_rhs => rw [← hdiv]
    rw [Nat.gcd_comm (P * (x / P) + x % P) P, Nat.gcd_mul_left_add_right, Nat.gcd_comm]
  have htot : ((Finset.Ico a (a + P)).filter (fun x => Nat.Coprime x P)).card = Nat.totient P := by
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun x _ => x % P) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      exact ⟨Nat.mod_lt x (by omega), ((hcop_mod x).mpr hx.2).symm⟩
    · intro x hx y hy hmod
      dsimp only at hmod
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx hy
      have hdiv_x := Nat.div_add_mod x P
      have hdiv_y := Nat.div_add_mod y P
      have hq : x / P = y / P := by
        by_cases hltq : x / P < y / P
        · exfalso
          have hmul : P * (x / P) + P ≤ P * (y / P) := by
            simpa [mul_add, mul_one] using Nat.mul_le_mul_left P hltq
          omega
        · by_cases hgtq : y / P < x / P
          · exfalso
            have hmul : P * (y / P) + P ≤ P * (x / P) := by
              simpa [mul_add, mul_one] using Nat.mul_le_mul_left P hgtq
            omega
          · omega
      rw [← hdiv_x, ← hdiv_y, hq, hmod]
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      let x := a + ((r + P - a % P) % P)
      have hxmod : x % P = r := by
        have ha_lt : a % P < P := Nat.mod_lt a (by omega)
        have h1 : x % P = (a % P + (r + P - a % P) % P) % P := by
          dsimp only [x]
          rw [Nat.add_mod, Nat.mod_mod]
        rw [h1, Nat.add_mod_mod]
        have h2 : a % P + (r + P - a % P) = r + P := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]
      refine ⟨x, ?_, hxmod⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hxlt : (r + P - a % P) % P < P := Nat.mod_lt _ (by omega)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [← hcop_mod x, hxmod]
      exact hr.2.symm
  rw [← htot, hpart, Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hah_not,
    Finset.card_union_of_disjoint hdisj]

/-- Mirror antisymmetry of `W_P(h)` in exact algebraic form:
    if `E(h) + E(P - h) = φ(P) - 2` and `W_P(h) = (P / φ(P)) · E(h) - h + P / φ(P)`,
    then `W_P(h) + W_P(P - h) = 0`. -/
theorem W_primorial_mirror_antisymmetry {P h : ℕ} {Eh EPh : ℝ} (hP : (Nat.totient P : ℝ) ≠ 0)
    (hh : h ≤ P)
    (hmirror : Eh + EPh = (Nat.totient P : ℝ) - 2) :
    ((P : ℝ) / (Nat.totient P : ℝ) * Eh - (h : ℝ) + (P : ℝ) / (Nat.totient P : ℝ)) +
    ((P : ℝ) / (Nat.totient P : ℝ) * EPh - ((P - h : ℕ) : ℝ) + (P : ℝ) / (Nat.totient P : ℝ)) = 0 := by
  rw [Nat.cast_sub hh]
  have h1 : (P : ℝ) / (Nat.totient P : ℝ) * Eh + (P : ℝ) / (Nat.totient P : ℝ) * EPh =
      (P : ℝ) / (Nat.totient P : ℝ) * (Eh + EPh) := by ring
  linarith [show (P : ℝ) / (Nat.totient P : ℝ) * (Eh + EPh) + 2 * ((P : ℝ) / (Nat.totient P : ℝ)) = (P : ℝ) by
    rw [hmirror]
    field_simp [hP]
    ring]

/-- Mean interior reduced-residue count `E_joint(h; P)` averaged over all admissible starting
    residues `a ∈ {0, ..., P - 1}` with `gcd(a, P) = gcd(a + h, P) = 1`. -/
noncomputable def EJoint (P h : ℕ) : ℝ :=
  (∑ a ∈ admissibleStarts P h, (interiorCoprimeCount P a h : ℝ)) /
    ((admissibleStarts P h).card : ℝ)

/-- Shift-invariance of `interiorCoprimeCount P a h` modulo `P`:
    `interiorCoprimeCount P (a % P) h = interiorCoprimeCount P a h`. -/
lemma interiorCoprimeCount_mod {P a h : ℕ} (_hP : 0 < P) :
    interiorCoprimeCount P (a % P) h = interiorCoprimeCount P a h := by
  unfold interiorCoprimeCount
  have hdiv : P * (a / P) + a % P = a := Nat.div_add_mod a P
  set q : ℕ := a / P
  refine Finset.card_bij (fun x _ => x + P * q) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hx ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hcop : Nat.Coprime (x + P * q) P ↔ Nat.Coprime x P := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
        Nat.gcd_comm (x + P * q) P, Nat.gcd_comm x P, add_comm,
        Nat.gcd_mul_left_add_right]
    exact hcop.mpr hx.2
  · intro x _ y _ hxy; dsimp only at hxy; omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hy
    refine ⟨y - P * q, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hcop : Nat.Coprime (y - P * q + P * q) P ↔ Nat.Coprime (y - P * q) P := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
        Nat.gcd_comm (y - P * q + P * q) P, Nat.gcd_comm (y - P * q) P, add_comm,
        Nat.gcd_mul_left_add_right]
    have heq : y - P * q + P * q = y := by omega
    rw [heq] at hcop
    exact hcop.mp hy.2

/-- **Theorem 2.1(3) (Concrete mirror identity for `E_joint(h; P)`)**:
    For every `P ≥ 2` and `1 ≤ h ≤ P - 1` with `admissibleStarts P h` nonempty,
    `EJoint P h + EJoint P (P - h) = φ(P) - 2`. -/
theorem EJoint_mirror_add {P h : ℕ} (hP : 2 ≤ P) (hh1 : 1 ≤ h) (hhP : h ≤ P - 1)
    (hne : (admissibleStarts P h).Nonempty) :
    EJoint P h + EJoint P (P - h) = (Nat.totient P : ℝ) - 2 := by
  have hPpos : 0 < P := by omega
  have hcop_mod' : ∀ x : ℕ, Nat.Coprime (x % P) P ↔ Nat.Coprime x P := by
    intro x
    have hdiv := Nat.div_add_mod x P
    have hgcd : Nat.gcd x P = Nat.gcd (x % P) P := by
      rw [Nat.gcd_comm x P, Nat.gcd_comm (x % P) P]
      conv_lhs => rw [← hdiv]
      exact Nat.gcd_mul_left_add_right P (x % P) (x / P)
    simp only [Nat.coprime_iff_gcd_eq_one, hgcd]
  have hbij_card : (admissibleStarts P h).card = (admissibleStarts P (P - h)).card := by
    refine Finset.card_bij (fun a _ => (a + h) % P) ?_ ?_ ?_
    · intro a ha
      simp only [admissibleStarts, Finset.mem_filter, Finset.mem_range] at ha ⊢
      refine ⟨Nat.mod_lt _ hPpos, (hcop_mod' (a + h)).mpr ha.2.2, ?_⟩
      have hmod_eq : ((a + h) % P + (P - h)) % P = a % P := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : a + h + (P - h) = a + P := by omega
        rw [heq, Nat.add_mod_right]
      rw [← hcop_mod', hmod_eq, hcop_mod']
      exact ha.2.1
    · intro a ha b hb hab
      dsimp only at hab
      simp only [admissibleStarts, Finset.mem_filter, Finset.mem_range] at ha hb
      have h1 : ((a + h) % P + (P - h)) % P = a := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : a + h + (P - h) = a + P := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ha.1]
      have h2 : ((b + h) % P + (P - h)) % P = b := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : b + h + (P - h) = b + P := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hb.1]
      rw [← h1, ← h2, hab]
    · intro b hb
      simp only [admissibleStarts, Finset.mem_filter, Finset.mem_range] at hb
      refine ⟨(b + (P - h)) % P, ?_, ?_⟩
      · simp only [admissibleStarts, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ hPpos, (hcop_mod' _).mpr hb.2.2, ?_⟩
        have hmod_eq : ((b + (P - h)) % P + h) % P = b % P := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have heq : b + (P - h) + h = b + P := by omega
          rw [heq, Nat.add_mod_right]
        rw [← hcop_mod', hmod_eq, hcop_mod']
        exact hb.2.1
      · dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : b + (P - h) + h = b + P := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hb.1]
  have hbij_sum :
      ∑ b ∈ admissibleStarts P (P - h), (interiorCoprimeCount P b (P - h) : ℝ) =
        ∑ a ∈ admissibleStarts P h, (interiorCoprimeCount P (a + h) (P - h) : ℝ) := by
    symm
    refine Finset.sum_bij (fun a _ => (a + h) % P) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [admissibleStarts, Finset.mem_filter, Finset.mem_range] at ha ⊢
      refine ⟨Nat.mod_lt _ hPpos, (hcop_mod' (a + h)).mpr ha.2.2, ?_⟩
      have hmod_eq : ((a + h) % P + (P - h)) % P = a % P := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : a + h + (P - h) = a + P := by omega
        rw [heq, Nat.add_mod_right]
      rw [← hcop_mod', hmod_eq, hcop_mod']
      exact ha.2.1
    · intro a ha b hb hab
      dsimp only at hab
      simp only [admissibleStarts, Finset.mem_filter, Finset.mem_range] at ha hb
      have h1 : ((a + h) % P + (P - h)) % P = a := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : a + h + (P - h) = a + P := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ha.1]
      have h2 : ((b + h) % P + (P - h)) % P = b := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : b + h + (P - h) = b + P := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hb.1]
      rw [← h1, ← h2, hab]
    · intro b hb
      simp only [admissibleStarts, Finset.mem_filter, Finset.mem_range] at hb
      refine ⟨(b + (P - h)) % P, ?_, ?_⟩
      · simp only [admissibleStarts, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ hPpos, (hcop_mod' _).mpr hb.2.2, ?_⟩
        have hmod_eq : ((b + (P - h)) % P + h) % P = b % P := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have heq : b + (P - h) + h = b + P := by omega
          rw [heq, Nat.add_mod_right]
        rw [← hcop_mod', hmod_eq, hcop_mod']
        exact hb.2.1
      · dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : b + (P - h) + h = b + P := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hb.1]
    · intro a _
      rw [interiorCoprimeCount_mod hPpos]
  unfold EJoint
  rw [← hbij_card, hbij_sum, ← add_div, ← Finset.sum_add_distrib]
  have hpoint : ∀ a ∈ admissibleStarts P h,
      (interiorCoprimeCount P a h : ℝ) + (interiorCoprimeCount P (a + h) (P - h) : ℝ) =
        (Nat.totient P : ℝ) - 2 := by
    intro a ha
    simp only [admissibleStarts, Finset.mem_filter, Finset.mem_range] at ha
    have hnat := interiorCoprimeCount_mirror_add hP hh1 (by omega) ha.2.1 ha.2.2
    have hcast : ((interiorCoprimeCount P a h + interiorCoprimeCount P (a + h) (P - h) + 2 : ℕ) : ℝ) =
        (Nat.totient P : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  rw [Finset.sum_congr rfl hpoint, Finset.sum_const, nsmul_eq_mul]
  have hcard_ne : ((admissibleStarts P h).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  field_simp [hcard_ne]

/-- **Theorem 2.1(3) (Concrete mirror antisymmetry for `W_joint(h; P)`)**:
    Setting `W_joint(h; P) := (P / φ(P)) EJoint(P, h) - h + P / φ(P)`,
    one has `W_joint(h; P) + W_joint(P - h; P) = 0` for all `P ≥ 2`, `1 ≤ h ≤ P - 1`
    with `admissibleStarts P h` nonempty. -/
theorem WJoint_mirror_antisymmetry {P h : ℕ} (hP : 2 ≤ P) (hh1 : 1 ≤ h) (hhP : h ≤ P - 1)
    (hne : (admissibleStarts P h).Nonempty) :
    ((P : ℝ) / (Nat.totient P : ℝ) * EJoint P h - (h : ℝ) + (P : ℝ) / (Nat.totient P : ℝ)) +
    ((P : ℝ) / (Nat.totient P : ℝ) * EJoint P (P - h) - ((P - h : ℕ) : ℝ) +
      (P : ℝ) / (Nat.totient P : ℝ)) = 0 := by
  have htot_ne : (Nat.totient P : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  exact W_primorial_mirror_antisymmetry htot_ne (by omega)
    (EJoint_mirror_add hP hh1 hhP hne)

end PrimorialMirror

end SingularSeries
