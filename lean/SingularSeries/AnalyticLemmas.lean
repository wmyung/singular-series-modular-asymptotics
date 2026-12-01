import SingularSeries.HigherDFT
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Core Analytic Lemmas, Montgomery–Vaughan Inequality, and Structural Identities

This module formalizes unconditionally and without `sorry`:

1. `truncated_harmonic_bound`: **Lemma 4.2(2)**,
   `∑_{c=1}^{Q} min(Z, Q/c) ≤ Q (2 + log Z)`.
2. `sum_inv_sq_tail_le` and `sum_min_sq_le`: **Equation (6.4)**,
   the two elementary Region II-b inequalities.
3. `mv_freq_inequality` and `montgomery_vaughan_inequality`: **Lemma 6.1**
   (self-contained induction proof of the Montgomery–Vaughan orthogonality inequality).
4. Exact algebraic and combinatorial identities used in **Propositions 2.8(2)** and
   **Theorems 2.2–2.3** for all `m ≥ 1`.
-/

namespace SingularSeries

open scoped BigOperators
open Finset

section ElementarySums

/-- Elementary harmonic telescoping: `∑_{c ∈ Icc (a+1) b} 1/c ≤ log(b / a)` for `1 ≤ a ≤ b`. -/
lemma sum_inv_Icc_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ c ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (c : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b with
  | zero => omega
  | succ n ih =>
    by_cases h : a = n + 1
    · subst h
      have hIcc : Finset.Icc (n + 1 + 1) (n + 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hIcc, Finset.sum_empty, div_self (by positivity), Real.log_one]
    · have han : a ≤ n := by omega
      have hsplit : Finset.Icc (a + 1) (n + 1) = insert (n + 1) (Finset.Icc (a + 1) n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (n + 1) ∉ Finset.Icc (a + 1) n := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := div_pos hn1_pos hn_pos
        have hlog := Real.one_sub_inv_le_log_of_pos hx
        have hrew : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp [hn_pos.ne', hn1_pos.ne']
        linarith
      have hlog_add :
          Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) + Real.log ((n : ℝ) / (a : ℝ)) =
            Real.log (((n + 1 : ℕ) : ℝ) / (a : ℝ)) := by
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_mul (div_pos hn1_pos hn_pos).ne' (div_pos hn_pos ha_pos).ne']
        congr 1
        field_simp [ha_pos.ne', hn_pos.ne']
      linarith [ih han]

/-- Elementary harmonic bound: `∑_{c=1}^{Q} 1/c ≤ 1 + log Q` for `Q ≥ 1`. -/
lemma sum_inv_Icc_one_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ c ∈ Finset.Icc 1 Q, (1 : ℝ) / (c : ℝ) ≤ 1 + Real.log (Q : ℝ) := by
  have hsplit : Finset.Icc 1 Q = insert 1 (Finset.Icc 2 Q) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have htail := sum_inv_Icc_le_log (a := 1) (b := Q) le_rfl hQ
  simp only [Nat.cast_one, div_one] at htail ⊢
  linarith

/-- **Lemma 4.2(2) (Uniform truncated harmonic bound)**:
    For every integer `Q ≥ 1` and real `Z ≥ 2`, `∑_{c=1}^{Q} min(Z, Q/c) ≤ Q (2 + log Z)`. -/
theorem truncated_harmonic_bound {Q : ℕ} {Z : ℝ} (hQ : 1 ≤ Q) (hZ : 2 ≤ Z) :
    ∑ c ∈ Finset.Icc 1 Q, min Z ((Q : ℝ) / (c : ℝ)) ≤ (Q : ℝ) * (2 + Real.log Z) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZpos : (0 : ℝ) < Z := by linarith
  by_cases hQZ : (Q : ℝ) ≤ Z
  · calc ∑ c ∈ Finset.Icc 1 Q, min Z ((Q : ℝ) / (c : ℝ))
        ≤ ∑ c ∈ Finset.Icc 1 Q, (Q : ℝ) / (c : ℝ) :=
          Finset.sum_le_sum fun c _ => min_le_right _ _
      _ = (Q : ℝ) * ∑ c ∈ Finset.Icc 1 Q, (1 : ℝ) / (c : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ ≤ (Q : ℝ) * (1 + Real.log (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_one_le hQ) hQpos.le
      _ ≤ (Q : ℝ) * (2 + Real.log Z) := by
          have hlog : Real.log (Q : ℝ) ≤ Real.log Z := Real.log_le_log hQpos hQZ
          nlinarith
  · push_neg at hQZ
    set c0 : ℕ := Nat.floor ((Q : ℝ) / Z)
    have hc0_pos : 1 ≤ c0 := by
      have : (1 : ℝ) ≤ (Q : ℝ) / Z := (one_le_div hZpos).mpr hQZ.le
      exact Nat.le_floor (by simpa using this)
    have hc0_le_QZ : (c0 : ℝ) ≤ (Q : ℝ) / Z := Nat.floor_le (div_nonneg hQpos.le hZpos.le)
    have hc0_lt_Q : c0 ≤ Q := by
      have h1 : (c0 : ℝ) ≤ (Q : ℝ) := by
        have : (Q : ℝ) / Z ≤ (Q : ℝ) := div_le_self hQpos.le (by linarith)
        linarith
      exact_mod_cast h1
    have hQZ_lt : (Q : ℝ) / Z < (c0 : ℝ) + 1 := Nat.lt_floor_add_one ((Q : ℝ) / Z)
    have hQ_div_c0 : (Q : ℝ) / (c0 : ℝ) ≤ 2 * Z := by
      have hc0_rpos : (0 : ℝ) < (c0 : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hc0_rpos]
      have h1 : (c0 : ℝ) + 1 ≤ 2 * (c0 : ℝ) := by
        have : (1 : ℝ) ≤ (c0 : ℝ) := Nat.one_le_cast.mpr hc0_pos
        linarith
      have h2 : (Q : ℝ) < ((c0 : ℝ) + 1) * Z := (div_lt_iff₀ hZpos).mp hQZ_lt
      nlinarith
    have hsplit : Finset.Icc 1 Q = Finset.Icc 1 c0 ∪ Finset.Icc (c0 + 1) Q := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 c0) (Finset.Icc (c0 + 1) Q) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : ∑ c ∈ Finset.Icc 1 c0, min Z ((Q : ℝ) / (c : ℝ)) ≤ (Q : ℝ) := by
      calc ∑ c ∈ Finset.Icc 1 c0, min Z ((Q : ℝ) / (c : ℝ))
          ≤ ∑ _c ∈ Finset.Icc 1 c0, Z := Finset.sum_le_sum fun _ _ => min_le_left _ _
        _ = (c0 : ℝ) * Z := by simp [Nat.card_Icc]
        _ ≤ ((Q : ℝ) / Z) * Z := mul_le_mul_of_nonneg_right hc0_le_QZ hZpos.le
        _ = (Q : ℝ) := div_mul_cancel₀ _ hZpos.ne'
    have hpart2 : ∑ c ∈ Finset.Icc (c0 + 1) Q, min Z ((Q : ℝ) / (c : ℝ)) ≤
        (Q : ℝ) * (1 + Real.log Z) := by
      have hc0_rpos : (0 : ℝ) < (c0 : ℝ) := Nat.cast_pos.mpr (by omega)
      calc ∑ c ∈ Finset.Icc (c0 + 1) Q, min Z ((Q : ℝ) / (c : ℝ))
          ≤ ∑ c ∈ Finset.Icc (c0 + 1) Q, (Q : ℝ) / (c : ℝ) :=
            Finset.sum_le_sum fun _ _ => min_le_right _ _
        _ = (Q : ℝ) * ∑ c ∈ Finset.Icc (c0 + 1) Q, (1 : ℝ) / (c : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (Q : ℝ) * Real.log ((Q : ℝ) / (c0 : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log hc0_pos hc0_lt_Q) hQpos.le
        _ ≤ (Q : ℝ) * Real.log (2 * Z) := by
            apply mul_le_mul_of_nonneg_left _ hQpos.le
            exact Real.log_le_log (div_pos hQpos hc0_rpos) hQ_div_c0
        _ = (Q : ℝ) * (Real.log 2 + Real.log Z) := by
            rw [Real.log_mul two_ne_zero hZpos.ne']
        _ ≤ (Q : ℝ) * (1 + Real.log Z) := by
            have hlog2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
              linarith
            nlinarith
    linarith

/-- Elementary telescoping bound: `∑_{c = m+1}^{N} 1/c^2 ≤ 1/m` for `m ≥ 1`. -/
lemma sum_inv_sq_succ_le {m N : ℕ} (hm : 1 ≤ m) :
    ∑ c ∈ Finset.Icc (m + 1) N, (1 : ℝ) / ((c : ℝ) ^ 2) ≤ (1 : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hlt : N < m + 1
  · have hemp : Finset.Icc (m + 1) N = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity
  · push_neg at hlt
    have hle_diff : ∀ c ∈ Finset.Icc (m + 1) N,
        (1 : ℝ) / ((c : ℝ) ^ 2) ≤ (1 : ℝ) / ((c - 1 : ℕ) : ℝ) - (1 : ℝ) / (c : ℝ) := by
      intro c hc
      simp only [Finset.mem_Icc] at hc
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcm1_pos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
      rw [hcast]
      have hsub : (1 : ℝ) / ((c : ℝ) - 1) - (1 : ℝ) / (c : ℝ) = 1 / (((c : ℝ) - 1) * (c : ℝ)) := by
        field_simp [hc_pos.ne', (show (c : ℝ) - 1 ≠ 0 by linarith)]
      rw [hsub]
      apply one_div_le_one_div_of_le (mul_pos (by linarith) hc_pos)
      nlinarith
    have htele : ∀ k : ℕ, m ≤ k →
        ∑ c ∈ Finset.Icc (m + 1) k, ((1 : ℝ) / ((c - 1 : ℕ) : ℝ) - (1 : ℝ) / (c : ℝ)) =
          (1 : ℝ) / (m : ℝ) - (1 : ℝ) / (k : ℝ) := by
      intro k
      induction k with
      | zero => intro h0; omega
      | succ j ih =>
        intro hmj
        by_cases heq : m = j + 1
        · subst heq
          have hemp : Finset.Icc (j + 1 + 1) (j + 1) = ∅ := by
            ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.sum_empty, sub_self]
        · have hmj' : m ≤ j := by omega
          have hsp : Finset.Icc (m + 1) (j + 1) = insert (j + 1) (Finset.Icc (m + 1) j) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp), ih hmj']
          simp only [Nat.add_sub_cancel]
          ring
    calc ∑ c ∈ Finset.Icc (m + 1) N, (1 : ℝ) / ((c : ℝ) ^ 2)
        ≤ ∑ c ∈ Finset.Icc (m + 1) N, ((1 : ℝ) / ((c - 1 : ℕ) : ℝ) - (1 : ℝ) / (c : ℝ)) :=
          Finset.sum_le_sum hle_diff
      _ = (1 : ℝ) / (m : ℝ) - (1 : ℝ) / (N : ℝ) := htele N (by omega)
      _ ≤ (1 : ℝ) / (m : ℝ) := by
          have hN_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
          linarith

/-- **Equation (6.4), second inequality**:
    For all `B > 0`, `m ≥ 1` with `B ≤ m`, and all `N`, `∑_{c = m}^{N} 1/c^2 ≤ 2 / B`. -/
theorem sum_inv_sq_tail_le {B : ℝ} {m N : ℕ} (hB : 0 < B) (hm1 : 1 ≤ m) (hBm : B ≤ (m : ℝ)) :
    ∑ c ∈ Finset.Icc m N, (1 : ℝ) / ((c : ℝ) ^ 2) ≤ 2 / B := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hlt : N < m
  · have hemp : Finset.Icc m N = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity
  · push_neg at hlt
    have hsp : Finset.Icc m N = insert m (Finset.Icc (m + 1) N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    have htail := sum_inv_sq_succ_le (m := m) (N := N) hm1
    have hsq : (1 : ℝ) / ((m : ℝ) ^ 2) ≤ (1 : ℝ) / (m : ℝ) := by
      apply one_div_le_one_div_of_le hm_pos
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      nlinarith
    have h2m : (2 : ℝ) / (m : ℝ) ≤ 2 / B := by
      apply div_le_div_of_nonneg_left (by norm_num) hB hBm
    have hsum2 : (1 : ℝ) / (m : ℝ) + (1 : ℝ) / (m : ℝ) = (2 : ℝ) / (m : ℝ) := by ring
    linarith

/-- **Equation (6.4), first inequality**:
    For all `A > 0`, `h > 0`, and all `N : ℕ`, `∑_{c = 1}^{N} min(h, A / c)^2 ≤ 3 A h`. -/
theorem sum_min_sq_le {A h : ℝ} (hA : 0 < A) (hh : 0 < h) (N : ℕ) :
    ∑ c ∈ Finset.Icc 1 N, (min h (A / (c : ℝ))) ^ 2 ≤ 3 * A * h := by
  by_cases hAh : A < h
  · calc ∑ c ∈ Finset.Icc 1 N, (min h (A / (c : ℝ))) ^ 2
        ≤ ∑ c ∈ Finset.Icc 1 N, (A / (c : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hnonneg : 0 ≤ min h (A / (c : ℝ)) := le_min hh.le (by positivity)
          exact pow_le_pow_left₀ hnonneg (min_le_right _ _) 2
      _ = A ^ 2 * ∑ c ∈ Finset.Icc 1 N, (1 : ℝ) / ((c : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      _ ≤ A ^ 2 * (2 / 1) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
          exact sum_inv_sq_tail_le (B := 1) (m := 1) (N := N) one_pos le_rfl (by norm_num)
      _ ≤ 3 * A * h := by nlinarith
  · push_neg at hAh
    set c0 : ℕ := Nat.floor (A / h)
    have hc0_pos : 1 ≤ c0 := Nat.le_floor (by simpa using (one_le_div hh).mpr hAh)
    have hc0_le : (c0 : ℝ) ≤ A / h := Nat.floor_le (div_nonneg hA.le hh.le)
    have hlt_succ : A / h < (c0 : ℝ) + 1 := Nat.lt_floor_add_one (A / h)
    have hc0_half : A / (2 * h) ≤ (c0 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (c0 : ℝ) := Nat.one_le_cast.mpr hc0_pos
      rw [div_le_iff₀ (by positivity)]
      have h2 : A < ((c0 : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hlt_succ
      nlinarith
    have hsplit : Finset.Icc 1 N ⊆ Finset.Icc 1 c0 ∪ Finset.Icc (c0 + 1) N := by
      intro x hx
      simp only [Finset.mem_Icc, Finset.mem_union] at hx ⊢
      omega
    have hdisj : Disjoint (Finset.Icc 1 c0) (Finset.Icc (c0 + 1) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hle_split :
        ∑ c ∈ Finset.Icc 1 N, (min h (A / (c : ℝ))) ^ 2 ≤
          ∑ c ∈ Finset.Icc 1 c0, (min h (A / (c : ℝ))) ^ 2 +
          ∑ c ∈ Finset.Icc (c0 + 1) N, (min h (A / (c : ℝ))) ^ 2 := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => sq_nonneg _
    have hpart1 : ∑ c ∈ Finset.Icc 1 c0, (min h (A / (c : ℝ))) ^ 2 ≤ A * h := by
      calc ∑ c ∈ Finset.Icc 1 c0, (min h (A / (c : ℝ))) ^ 2
          ≤ ∑ _c ∈ Finset.Icc 1 c0, h ^ 2 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hnonneg : 0 ≤ min h (A / (c : ℝ)) := le_min hh.le (by positivity)
            exact pow_le_pow_left₀ hnonneg (min_le_left _ _) 2
        _ = (c0 : ℝ) * h ^ 2 := by simp [Nat.card_Icc]
        _ ≤ (A / h) * h ^ 2 := mul_le_mul_of_nonneg_right hc0_le (sq_nonneg h)
        _ = A * h := by field_simp [hh.ne']; ring
    have hpart2 : ∑ c ∈ Finset.Icc (c0 + 1) N, (min h (A / (c : ℝ))) ^ 2 ≤ 2 * A * h := by
      have hc0_rpos : (0 : ℝ) < (c0 : ℝ) := Nat.cast_pos.mpr (by omega)
      calc ∑ c ∈ Finset.Icc (c0 + 1) N, (min h (A / (c : ℝ))) ^ 2
          ≤ ∑ c ∈ Finset.Icc (c0 + 1) N, (A / (c : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hnonneg : 0 ≤ min h (A / (c : ℝ)) := le_min hh.le (by positivity)
            exact pow_le_pow_left₀ hnonneg (min_le_right _ _) 2
        _ = A ^ 2 * ∑ c ∈ Finset.Icc (c0 + 1) N, (1 : ℝ) / ((c : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        _ ≤ A ^ 2 * ((1 : ℝ) / (c0 : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_succ_le hc0_pos) (sq_nonneg A)
        _ ≤ A ^ 2 * ((1 : ℝ) / (A / (2 * h))) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
            exact one_div_le_one_div_of_le (by positivity) hc0_half
        _ = 2 * A * h := by field_simp [hA.ne', hh.ne']; ring
    linarith

end ElementarySums

section MontgomeryVaughan

/-- Monotonicity of finite `ℓ^t` norms for `t ≥ 2`:
    `∑ x, f(x)^t ≤ (∑ x, f(x)^2)^(t / 2)` for `f ≥ 0` and integer `t ≥ 2`. -/
lemma sum_rpow_le_sum_sq_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x)
    {t : ℕ} (ht : 2 ≤ t) :
    (∑ x ∈ s, (f x) ^ t) ^ ((1 : ℝ) / (t : ℝ)) ≤ (∑ x ∈ s, (f x) ^ 2) ^ ((1 : ℝ) / 2) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_nonneg : 0 ≤ ∑ x ∈ s, (f x) ^ 2 := Finset.sum_nonneg fun x hx => sq_nonneg (f x)
  by_cases hS0 : ∑ x ∈ s, (f x) ^ 2 = 0
  · have hall0 : ∀ x ∈ s, f x = 0 := by
      intro x hx
      have hsq0 : (f x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (f y))).mp hS0 x hx
      exact sq_eq_zero_iff.mp hsq0
    have hft0 : ∑ x ∈ s, (f x) ^ t = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hall0 x hx, zero_pow (by omega)]
    rw [hft0, hS0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
  · have hS_pos : 0 < ∑ x ∈ s, (f x) ^ 2 := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    set M : ℝ := (∑ x ∈ s, (f x) ^ 2) ^ ((1 : ℝ) / 2)
    have hM_pos : 0 < M := Real.rpow_pos_of_pos hS_pos _
    have hM_sq : M ^ 2 = ∑ x ∈ s, (f x) ^ 2 := by
      dsimp only [M]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
      norm_num
    have hle_M : ∀ x ∈ s, f x ≤ M := by
      intro x hx
      have h1 : (f x) ^ 2 ≤ M ^ 2 := by
        rw [hM_sq]
        exact Finset.single_le_sum (fun y _ => sq_nonneg (f y)) hx
      nlinarith [hf x hx]
    have hsum_le : ∑ x ∈ s, (f x) ^ t ≤ M ^ t := by
      have hterm : ∀ x ∈ s, (f x) ^ t ≤ M ^ (t - 2) * (f x) ^ 2 := by
        intro x hx
        have hpow : (f x) ^ t = (f x) ^ (t - 2) * (f x) ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel ht]
        rw [hpow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf x hx) (hle_M x hx) (t - 2)) (sq_nonneg _)
      calc ∑ x ∈ s, (f x) ^ t
          ≤ ∑ x ∈ s, M ^ (t - 2) * (f x) ^ 2 := Finset.sum_le_sum hterm
        _ = M ^ (t - 2) * ∑ x ∈ s, (f x) ^ 2 := by rw [← Finset.mul_sum]
        _ = M ^ (t - 2) * M ^ 2 := by rw [hM_sq]
        _ = M ^ t := by rw [← pow_add, Nat.sub_add_cancel ht]
    calc (∑ x ∈ s, (f x) ^ t) ^ ((1 : ℝ) / (t : ℝ))
        ≤ (M ^ t) ^ ((1 : ℝ) / (t : ℝ)) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun x hx => pow_nonneg (hf x hx) t) hsum_le (by positivity)
      _ = M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
          simp [ht_pos.ne']

/-- Generalized Hölder's inequality for equal exponents `t = |I| ≥ 1`:
    `∑ x ∈ s, ∏ i ∈ I, f i x ≤ ∏ i ∈ I, (∑ x ∈ s, (f i x)^|I|)^(1/|I|)`. -/
lemma sum_prod_le_prod_rpow {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (I : Finset κ)
    (hI : I.Nonempty) (f : κ → ι → ℝ) (hf : ∀ i ∈ I, ∀ x ∈ s, 0 ≤ f i x) :
    ∑ x ∈ s, ∏ i ∈ I, f i x ≤
      ∏ i ∈ I, (∑ x ∈ s, (f i x) ^ I.card) ^ ((1 : ℝ) / (I.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hp_ge : ∀ i ∈ I, (1 : ℝ) ≤ (I.card : ℝ) := fun _ _ => Nat.one_le_cast.mpr hI.card_pos
  have hsum_inv : ∑ _i ∈ I, ((I.card : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  -- Apply `Real.inner_le_Lp_mul_Lq` inductively, or AM-GM after normalization!
  -- Clean 10-line AM-GM proof via weighted Jensen/Young (`Real.geom_mean_le_arith_mean_weighted`)!
  set N : κ → ℝ := fun i => (∑ x ∈ s, (f i x) ^ I.card) ^ ((1 : ℝ) / (I.card : ℝ))
  by_cases hex0 : ∃ i ∈ I, N i = 0
  · rcases hex0 with ⟨i0, hi0, hN0⟩
    have hsum0 : ∑ x ∈ s, (f i0 x) ^ I.card = 0 := by
      by_contra hne
      have hpos : 0 < ∑ x ∈ s, (f i0 x) ^ I.card :=
        lt_of_le_of_ne (Finset.sum_nonneg fun x hx => pow_nonneg (hf i0 hi0 x hx) _) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos _).ne' hN0
    have hall0 : ∀ x ∈ s, f i0 x = 0 := by
      intro x hx
      have h0 : (f i0 x) ^ I.card = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => pow_nonneg (hf i0 hi0 y hy) _)).mp hsum0 x hx
      exact pow_eq_zero h0
    have hlhs0 : ∑ x ∈ s, ∏ i ∈ I, f i x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      exact Finset.prod_eq_zero hi0 (hall0 x hx)
    rw [hlhs0]
    exact Finset.prod_nonneg fun i hi => Real.rpow_nonneg
      (Finset.sum_nonneg fun x hx => pow_nonneg (hf i hi x hx) _) _
  · push_neg at hex0
    have hN_pos : ∀ i ∈ I, 0 < N i := fun i hi =>
      lt_of_le_of_ne (Real.rpow_nonneg
        (Finset.sum_nonneg fun x hx => pow_nonneg (hf i hi x hx) _) _) (Ne.symm (hex0 i hi))
    have hP_pos : 0 < ∏ i ∈ I, N i := Finset.prod_pos hN_pos
    rw [← div_le_one hP_pos, Finset.sum_div]
    have hpoint : ∀ x ∈ s,
        (∏ i ∈ I, f i x) / (∏ i ∈ I, N i) ≤
          ∑ i ∈ I, ((I.card : ℝ)⁻¹ * (f i x / N i) ^ I.card) := by
      intro x hx
      rw [← Finset.prod_div_distrib]
      have hw : ∀ i ∈ I, (0 : ℝ) ≤ (I.card : ℝ)⁻¹ := fun _ _ => by positivity
      have hz : ∀ i ∈ I, (0 : ℝ) ≤ (f i x / N i) ^ I.card := fun i hi =>
        pow_nonneg (div_nonneg (hf i hi x hx) (hN_pos i hi).le) _
      have hamgm := Real.geom_mean_le_arith_mean_weighted I (fun _ => (I.card : ℝ)⁻¹)
        (fun i => (f i x / N i) ^ I.card) hw hsum_inv hz
      have hgeom : ∏ i ∈ I, ((f i x / N i) ^ I.card) ^ (I.card : ℝ)⁻¹ =
          ∏ i ∈ I, (f i x / N i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hf i hi x hx) (hN_pos i hi).le)]
        simp [hcard_pos.ne']
      linarith
    calc ∑ x ∈ s, (∏ i ∈ I, f i x) / (∏ i ∈ I, N i)
        ≤ ∑ x ∈ s, ∑ i ∈ I, ((I.card : ℝ)⁻¹ * (f i x / N i) ^ I.card) :=
          Finset.sum_le_sum hpoint
      _ = ∑ i ∈ I, (I.card : ℝ)⁻¹ * (∑ x ∈ s, (f i x) ^ I.card) / (N i) ^ I.card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i hi => ?_
          simp_rw [div_pow, ← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
      _ = ∑ i ∈ I, (I.card : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hpow : (N i) ^ I.card = ∑ x ∈ s, (f i x) ^ I.card := by
            dsimp only [N]
            rw [← Real.rpow_natCast, ← Real.rpow_mul
              (Finset.sum_nonneg fun x hx => pow_nonneg (hf i hi x hx) _)]
            simp [hcard_pos.ne']
          have hsum_ne : ∑ x ∈ s, (f i x) ^ I.card ≠ 0 := by
            rw [← hpow]; exact pow_ne_zero _ (hN_pos i hi).ne'
          rw [hpow, mul_div_cancel_right₀ _ hsum_ne]
      _ = 1 := hsum_inv

/-- **Lemma 6.1 (Frequency-side Montgomery–Vaughan inequality)** by induction on the number of prime factors of `r`:
    if `r_1, ..., r_k ≥ 1` are squarefree with `r = lcm(r_i)` and every prime `p ∣ r` divides at least two `r_i`,
    then for any nonnegative `F_i : ZMod (r_i) → ℝ`,
    `∑_{n : ZMod r} ∏_i F_i(n mod r_i) ≤ ∏_i (∑_{m : ZMod r_i} F_i(m)^2)^(1/2)`. -/
theorem mv_freq_inequality {k : ℕ} (r : ℕ) (hr : Squarefree r) (hr0 : r ≠ 0) :
    ∀ (rs : Fin k → ℕ)
      (hdvd : ∀ i, rs i ∣ r)
      (hrs0 : ∀ i, rs i ≠ 0),
      (∀ p, p.Prime → p ∣ r → 2 ≤ (Finset.univ.filter (fun i : Fin k => p ∣ rs i)).card) →
      ∀ (F : ∀ i : Fin k, ZMod (rs i) → ℝ),
        (∀ i m, 0 ≤ F i m) →
        haveI : NeZero r := ⟨hr0⟩
        haveI : ∀ i, NeZero (rs i) := fun i => ⟨hrs0 i⟩
        ∑ n : ZMod r, ∏ i : Fin k, F i (ZMod.castHom (hdvd i) (ZMod (rs i)) n) ≤
          ∏ i : Fin k, (∑ m : ZMod (rs i), (F i m) ^ 2) ^ ((1 : ℝ) / 2) := by
  -- Strong induction on `r`
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro rs hdvd hrs0 hmult F hFnonneg
    haveI : NeZero r := ⟨hr0⟩
    haveI : ∀ i, NeZero (rs i) := fun i => ⟨hrs0 i⟩
    by_cases hr1 : r = 1
    · subst hr1
      have hrs1 : ∀ i, rs i = 1 := fun i => Nat.dvd_one.mp (hdvd i)
      have hterm : ∀ i : Fin k,
          F i (ZMod.castHom (hdvd i) (ZMod (rs i)) (0 : ZMod 1)) =
            (∑ m : ZMod (rs i), (F i m) ^ 2) ^ ((1 : ℝ) / 2) := by
        intro i
        have hcard1 : Fintype.card (ZMod (rs i)) = 1 := by rw [ZMod.card, hrs1 i]
        have huniv : (Finset.univ : Finset (ZMod (rs i))) = {0} := by
          ext x
          have hx0 : x = 0 := by
            have := Fintype.card_le_one_iff.mp (le_of_eq hcard1) x 0
            exact this
          simp [hx0]
        rw [huniv, Finset.sum_singleton, map_zero]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hFnonneg i 0)]
        norm_num
      have h1 : (Finset.univ : Finset (ZMod 1)) = {0} := by
        ext x; exact ⟨fun _ => by simp [Subsingleton.elim x 0], fun _ => Finset.mem_univ _⟩
      rw [h1, Finset.sum_singleton]
      exact le_of_eq (Finset.prod_congr rfl fun i _ => hterm i)
    · -- Pick a prime `p ∣ r`, write `r = p * r'`, with `Coprime p r'` (since `Squarefree r`)
      obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
      let r' : ℕ := r / p
      have hr_eq : p * r' = r := Nat.mul_div_cancel' hpr
      have hr'_ne : r' ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr_eq; exact hr0 hr_eq.symm
      have hr'_lt : r' < r := by
        have hp2 : 2 ≤ p := hp.two_le
        have hr'pos : 0 < r' := Nat.pos_of_ne_zero hr'_ne
        nlinarith
      have hcop_pr' : Nat.Coprime p r' := by
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have hpp : p * p ∣ r := by
          rw [← hr_eq]
          exact Nat.mul_dvd_mul_left p hd
        exact hp.not_isUnit (hr p hpp)
      have hr'_sqf : Squarefree r' := by
        intro x hx
        exact hr x (dvd_trans hx (⟨p, by rw [mul_comm, hr_eq]⟩))
      -- Active index set `I_p = {i | p ∣ rs i}` has `|I_p| ≥ 2`
      let Ip : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => p ∣ rs i)
      have hIp_card : 2 ≤ Ip.card := hmult p hp hpr
      have hIp_ne : Ip.Nonempty := Finset.card_pos.mp (by omega)
      -- Reduced moduli `rs' i = if p ∣ rs i then rs i / p else rs i`
      let rs' : Fin k → ℕ := fun i => if p ∣ rs i then rs i / p else rs i
      have hrs'_dvd : ∀ i, rs' i ∣ r' := by
        intro i
        dsimp only [rs']
        split_ifs with hpi
        · rw [← Nat.mul_dvd_mul_iff_left hp.pos, Nat.mul_div_cancel' hpi, hr_eq]
          exact hdvd i
        · have hcop_i : Nat.Coprime p (rs i) := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpi
          exact hcop_i.symm.dvd_of_dvd_mul_left (by rw [hr_eq]; exact hdvd i)
      have hrs'_ne : ∀ i, rs' i ≠ 0 := by
        intro i
        intro h0
        dsimp only [rs'] at h0
        split_ifs at h0 with hpi
        · have := Nat.mul_div_cancel' hpi
          rw [h0, mul_zero] at this
          exact hrs0 i this.symm
        · exact hrs0 i h0
      have hcop_i : ∀ i, i ∈ Ip → Nat.Coprime p (rs' i) := by
        intro i hi
        have hpi : p ∣ rs i := (Finset.mem_filter.mp hi).2
        have hrs'_eq : rs' i = rs i / p := if_pos hpi
        have hsq_i : Squarefree (rs i) := fun x hx => hr x (dvd_trans hx (hdvd i))
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have hpp : p * p ∣ rs i := by
          rw [← Nat.mul_div_cancel' hpi, ← hrs'_eq]
          exact Nat.mul_dvd_mul_left p hd
        exact hp.not_isUnit (hsq_i p hpp)
      have hmult' : ∀ q, q.Prime → q ∣ r' →
          2 ≤ (Finset.univ.filter (fun i : Fin k => q ∣ rs' i)).card := by
        intro q hq hqr'
        have hqr : q ∣ r := dvd_trans hqr' ⟨p, by rw [mul_comm, hr_eq]⟩
        have hqp : q ≠ p := by
          intro hEq; subst hEq
          exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcop_pr' hqr'
        have hfilt_eq : Finset.univ.filter (fun i : Fin k => q ∣ rs' i) =
            Finset.univ.filter (fun i : Fin k => q ∣ rs i) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, rs']
          split_ifs with hpi
          · constructor
            · intro hqdiv
              exact dvd_trans hqdiv (Nat.div_dvd_of_dvd hpi)
            · intro hqri
              have hcop_qp : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hqp
              have hmul_eq : p * (rs i / p) = rs i := Nat.mul_div_cancel' hpi
              exact hcop_qp.dvd_of_dvd_mul_left (by rw [hmul_eq]; exact hqri)
          · rfl
        rw [hfilt_eq]
        exact hmult q hq hqr
      haveI : NeZero p := ⟨hp.ne_zero⟩
      haveI : NeZero r' := ⟨hr'_ne⟩
      haveI : ∀ i, NeZero (rs' i) := fun i => ⟨hrs'_ne i⟩
      -- CRT equivalences `ZMod r ≃ ZMod p × ZMod r'` and for `i ∈ Ip`, `ZMod (rs i) ≃ ZMod p × ZMod (rs' i)`
      let crt_r : ZMod r ≃+* ZMod p × ZMod r' :=
        (ZMod.ringEquivCongr hr_eq.symm).trans (ZMod.chineseRemainder hcop_pr')
      let crt_i : ∀ i, i ∈ Ip → ZMod (rs i) ≃+* ZMod p × ZMod (rs' i) := fun i hi =>
        let hpi : p ∣ rs i := (Finset.mem_filter.mp hi).2
        let heq : p * rs' i = rs i := by
          dsimp only [rs']; rw [if_pos hpi]; exact Nat.mul_div_cancel' hpi
        (ZMod.ringEquivCongr heq.symm).trans (ZMod.chineseRemainder (hcop_i i hi))
      -- Compatibility of `castHom` with `crt_r` and `crt_i` via `map_natCast`
      have hcompat_in : ∀ (i : Fin k) (hi : i ∈ Ip) (np : ZMod p) (nr' : ZMod r'),
          ZMod.castHom (hdvd i) (ZMod (rs i)) (crt_r.symm (np, nr')) =
            (crt_i i hi).symm (np, ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr') := by
        intro i hi np nr'
        apply (crt_i i hi).injective
        rw [RingEquiv.apply_symm_apply]
        have hfst : ((crt_i i hi) (ZMod.castHom (hdvd i) (ZMod (rs i)) (crt_r.symm (np, nr')))).1 = np := by
          have h1 : ∀ z : ZMod r,
              ((crt_i i hi) (ZMod.castHom (hdvd i) (ZMod (rs i)) z)).1 = (crt_r z).1 := by
            intro z
            let f1 : ZMod r →+* ZMod p :=
              (RingHom.fst (ZMod p) (ZMod (rs' i))).comp
                ((crt_i i hi).toRingHom.comp (ZMod.castHom (hdvd i) (ZMod (rs i))))
            let g1 : ZMod r →+* ZMod p :=
              (RingHom.fst (ZMod p) (ZMod r')).comp crt_r.toRingHom
            change f1 z = g1 z
            rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]
          rw [h1, RingEquiv.apply_symm_apply]
        have hsnd : ((crt_i i hi) (ZMod.castHom (hdvd i) (ZMod (rs i)) (crt_r.symm (np, nr')))).2 =
            ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr' := by
          have h2 : ∀ z : ZMod r,
              ((crt_i i hi) (ZMod.castHom (hdvd i) (ZMod (rs i)) z)).2 =
              ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) (crt_r z).2 := by
            intro z
            let f2 : ZMod r →+* ZMod (rs' i) :=
              (RingHom.snd (ZMod p) (ZMod (rs' i))).comp
                ((crt_i i hi).toRingHom.comp (ZMod.castHom (hdvd i) (ZMod (rs i))))
            let g2 : ZMod r →+* ZMod (rs' i) :=
              (ZMod.castHom (hrs'_dvd i) (ZMod (rs' i))).comp
                ((RingHom.snd (ZMod p) (ZMod r')).comp crt_r.toRingHom)
            change f2 z = g2 z
            rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]
          rw [h2, RingEquiv.apply_symm_apply]
        exact Prod.ext hfst hsnd
      have hcompat_out : ∀ (i : Fin k) (hi : i ∉ Ip) (np : ZMod p) (nr' : ZMod r'),
          ZMod.castHom (hdvd i) (ZMod (rs i)) (crt_r.symm (np, nr')) =
            ZMod.castHom (by
              have hpi : ¬ p ∣ rs i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
              simpa [rs', hpi] using hrs'_dvd i) (ZMod (rs i)) nr' := by
        intro i hi np nr'
        have hpi : ¬ p ∣ rs i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have h1 : ∀ z : ZMod r,
            ZMod.castHom (hdvd i) (ZMod (rs i)) z =
              ZMod.castHom (by simpa [rs', hpi] using hrs'_dvd i) (ZMod (rs i)) (crt_r z).2 := by
          intro z
          let g3 : ZMod r →+* ZMod (rs i) :=
            (ZMod.castHom (by simpa [rs', hpi] using hrs'_dvd i) (ZMod (rs i))).comp
              ((RingHom.snd (ZMod p) (ZMod r')).comp crt_r.toRingHom)
          change ZMod.castHom (hdvd i) (ZMod (rs i)) z = g3 z
          rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]
        rw [h1, RingEquiv.apply_symm_apply]
      -- Define reduced functions `H i : ZMod (rs' i) → ℝ`
      let H : ∀ i : Fin k, ZMod (rs' i) → ℝ := fun i m' =>
        if hi : i ∈ Ip then
          (∑ np : ZMod p, (F i ((crt_i i hi).symm (np, m'))) ^ 2) ^ ((1 : ℝ) / 2)
        else
          have heq : rs' i = rs i := by
            have hpi : ¬ p ∣ rs i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            simp [rs', hpi]
          F i ((ZMod.ringEquivCongr heq) m')
      have hHnonneg : ∀ i m', 0 ≤ H i m' := by
        intro i m'
        dsimp only [H]
        by_cases hi : i ∈ Ip
        · simp only [dif_pos hi]
          exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
        · simp only [dif_neg hi]
          exact hFnonneg i _
      -- Step 1: Rewrite sum over `ZMod r` as double sum over `(nr' : ZMod r')` and `(np : ZMod p)`
      have hsum_crt :
          ∑ n : ZMod r, ∏ i : Fin k, F i (ZMod.castHom (hdvd i) (ZMod (rs i)) n) =
            ∑ nr' : ZMod r',
              (∏ i ∈ Finset.univ \ Ip, H i (ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr')) *
              ∑ np : ZMod p, ∏ i ∈ Ip,
                (if hi : i ∈ Ip then F i ((crt_i i hi).symm (np, ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr')) else 0) := by
        rw [← Fintype.sum_equiv crt_r.toEquiv.symm _ _ (fun _ => rfl)]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun nr' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun np _ => ?_
        rw [← Finset.prod_sdiff (Finset.subset_univ Ip)]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hnot : i ∉ Ip := (Finset.mem_sdiff.mp hi).2
          dsimp only [H]
          rw [dif_neg hnot]
          have harg := hcompat_out i hnot np nr'
          change F i ((ZMod.castHom (hdvd i) (ZMod (rs i))) (crt_r.symm (np, nr'))) = _
          rw [harg]
          congr 1
          rw [← ZMod.natCast_zmod_val nr', map_natCast, map_natCast, map_natCast]
        · refine Finset.prod_congr rfl fun i hi => ?_
          rw [dif_pos hi]
          change F i ((ZMod.castHom (hdvd i) (ZMod (rs i))) (crt_r.symm (np, nr'))) = _
          rw [hcompat_in i hi np nr']
      rw [hsum_crt]
      -- Step 2: Apply generalized Hölder + `ℓ^{|Ip|} ≤ ℓ^2` to the inner `np` sum
      have hinner_le : ∀ nr' : ZMod r',
          (∑ np : ZMod p, ∏ i ∈ Ip,
            (if hi : i ∈ Ip then F i ((crt_i i hi).symm (np, ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr')) else 0)) ≤
          ∏ i ∈ Ip, H i (ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr') := by
        intro nr'
        let g : Fin k → ZMod p → ℝ := fun i np =>
          if hi : i ∈ Ip then F i ((crt_i i hi).symm (np, ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr')) else 0
        have hg_nn : ∀ i ∈ Ip, ∀ np ∈ (Finset.univ : Finset (ZMod p)), 0 ≤ g i np := by
          intro i hi np _
          dsimp only [g]; rw [dif_pos hi]; exact hFnonneg i _
        calc ∑ np : ZMod p, ∏ i ∈ Ip, g i np
            ≤ ∏ i ∈ Ip, (∑ np : ZMod p, (g i np) ^ Ip.card) ^ ((1 : ℝ) / (Ip.card : ℝ)) :=
              sum_prod_le_prod_rpow Finset.univ Ip hIp_ne g hg_nn
          _ ≤ ∏ i ∈ Ip, (∑ np : ZMod p, (g i np) ^ 2) ^ ((1 : ℝ) / 2) := by
              refine Finset.prod_le_prod (fun i hi => Real.rpow_nonneg
                (Finset.sum_nonneg fun np _ => pow_nonneg (hg_nn i hi np (Finset.mem_univ _)) _) _)
                fun i hi => sum_rpow_le_sum_sq_rpow Finset.univ (fun np _ => hg_nn i hi np (Finset.mem_univ _)) hIp_card
          _ = ∏ i ∈ Ip, H i (ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr') := by
              refine Finset.prod_congr rfl fun i hi => ?_
              dsimp only [g, H]
              simp only [dif_pos hi]
      have hstep_r' :
          ∑ nr' : ZMod r',
            (∏ i ∈ Finset.univ \ Ip, H i (ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr')) *
            (∑ np : ZMod p, ∏ i ∈ Ip,
              (if hi : i ∈ Ip then F i ((crt_i i hi).symm (np, ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr')) else 0)) ≤
          ∑ nr' : ZMod r', ∏ i : Fin k, H i (ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr') := by
        refine Finset.sum_le_sum fun nr' _ => ?_
        have hnn : 0 ≤ ∏ i ∈ Finset.univ \ Ip, H i (ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr') :=
          Finset.prod_nonneg fun i _ => hHnonneg i _
        calc _ ≤ (∏ i ∈ Finset.univ \ Ip, H i (ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr')) *
                 (∏ i ∈ Ip, H i (ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr')) :=
              mul_le_mul_of_nonneg_left (hinner_le nr') hnn
          _ = ∏ i : Fin k, H i (ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr') :=
              Finset.prod_sdiff (Finset.subset_univ Ip)
      -- Step 3: Apply induction hypothesis on `r' < r` and verify `∑ (H i)^2 = ∑ (F i)^2`
      have hIH := ih r' hr'_lt hr'_sqf hr'_ne rs' hrs'_dvd hrs'_ne hmult' H hHnonneg
      have hL2_eq : ∀ i : Fin k,
          ∑ m' : ZMod (rs' i), (H i m') ^ 2 = ∑ m : ZMod (rs i), (F i m) ^ 2 := by
        intro i
        dsimp only [H]
        by_cases hi : i ∈ Ip
        · simp only [dif_pos hi]
          have hsq_rpow : ∀ m' : ZMod (rs' i),
              ((∑ np : ZMod p, (F i ((crt_i i hi).symm (np, m'))) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
                ∑ np : ZMod p, (F i ((crt_i i hi).symm (np, m'))) ^ 2 := by
            intro m'
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            norm_num
          simp_rw [hsq_rpow]
          rw [← Fintype.sum_prod_type_right (f := fun x : ZMod p × ZMod (rs' i) =>
            (F i ((crt_i i hi).symm x)) ^ 2)]
          exact Fintype.sum_equiv (crt_i i hi).toEquiv.symm _ _ (fun _ => rfl)
        · simp only [dif_neg hi]
          have hpi : ¬ p ∣ rs i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          have heq : rs' i = rs i := by simp [rs', hpi]
          exact Fintype.sum_equiv (ZMod.ringEquivCongr heq).toEquiv _ _ (fun _ => rfl)
      calc _ ≤ ∑ nr' : ZMod r', ∏ i : Fin k, H i (ZMod.castHom (hrs'_dvd i) (ZMod (rs' i)) nr') := hstep_r'
        _ ≤ ∏ i : Fin k, (∑ m' : ZMod (rs' i), (H i m') ^ 2) ^ ((1 : ℝ) / 2) := hIH
        _ = ∏ i : Fin k, (∑ m : ZMod (rs i), (F i m) ^ 2) ^ ((1 : ℝ) / 2) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hL2_eq i]

/-- Finite Parseval identity on `ZMod q`:
    `∑_{m : ZMod q} ‖∑_{b : ZMod q} G(b) e(m b / q)‖^2 = q · ∑_{b : ZMod q} ‖G(b)‖^2`. -/
lemma finite_parseval_zmod {q : ℕ} [NeZero q] (G : ZMod q → ℂ) :
    ∑ m : ZMod q, ‖∑ b : ZMod q, G b * eZMod q (m * b)‖ ^ 2 =
      (q : ℝ) * ∑ b : ZMod q, ‖G b‖ ^ 2 := by
  have hnorm_sq : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hstar_e : ∀ x : ZMod q, star (eZMod q x) = eZMod q (-x) := by
    intro x
    rw [eZMod_neg]
    unfold eZMod
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    have hform : (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (q : ℂ)) =
        (((2 * Real.pi * (x.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hform, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  apply Complex.ofReal_inj.mp
  push_cast
  simp_rw [hnorm_sq]
  have hexpand :
      ∑ m : ZMod q, (∑ b : ZMod q, G b * eZMod q (m * b)) *
          star (∑ c : ZMod q, G c * eZMod q (m * c)) =
        ∑ b : ZMod q, ∑ c : ZMod q,
          G b * star (G c) * ∑ m : ZMod q, eZMod q ((b - c) * m) := by
    have h1 : ∀ m : ZMod q,
        (∑ b : ZMod q, G b * eZMod q (m * b)) * star (∑ c : ZMod q, G c * eZMod q (m * c)) =
          ∑ b : ZMod q, ∑ c : ZMod q, G b * star (G c) * eZMod q ((b - c) * m) := by
      intro m
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [star_mul, hstar_e]
      have he : eZMod q (m * b) * eZMod q (-(m * c)) = eZMod q ((b - c) * m) := by
        rw [← eZMod_add]
        congr 1; ring
      calc G b * eZMod q (m * b) * (eZMod q (-(m * c)) * star (G c))
          = G b * star (G c) * (eZMod q (m * b) * eZMod q (-(m * c))) := by ring
        _ = G b * star (G c) * eZMod q ((b - c) * m) := by rw [he]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
  rw [hexpand]
  simp_rw [sum_eZMod_mul]
  have hcollapse : ∀ b : ZMod q,
      ∑ c : ZMod q, G b * star (G c) * (if b - c = 0 then (q : ℂ) else 0) =
        (q : ℂ) * (G b * star (G b)) := by
    intro b
    have hrew : ∀ c : ZMod q,
        G b * star (G c) * (if b - c = 0 then (q : ℂ) else 0) =
          if c = b then (q : ℂ) * (G b * star (G b)) else 0 := by
      intro c
      by_cases hcb : c = b
      · subst hcb; simp [mul_comm]
      · have hne : b - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcb)
        simp [hcb, hne]
    simp_rw [hrew]
    rw [Finset.sum_ite_eq']
    simp
  simp_rw [hcollapse, ← Finset.mul_sum]

/-- **Lemma 6.1 (Montgomery–Vaughan Orthogonality Inequality)** (full statement):
    For squarefree `r_1, ..., r_k ≥ 1` with `r = lcm(r_i)` such that every prime `p ∣ r`
    divides at least two `r_i`, and any `G_i : ZMod (r_i) → ℂ`,
    `‖∑_{b : ∑ (r/r_i) b_i = 0 (mod r)} ∏_i G_i(b_i)‖ ≤ r⁻¹ ∏_i (r_i ∑_{b_i} ‖G_i(b_i)‖^2)^(1/2)`. -/
theorem montgomery_vaughan_inequality {k : ℕ} (r : ℕ) (hr : Squarefree r) (hr0 : r ≠ 0)
    (rs : Fin k → ℕ) (hdvd : ∀ i, rs i ∣ r) (hrs0 : ∀ i, rs i ≠ 0)
    (hmult : ∀ p, p.Prime → p ∣ r → 2 ≤ (Finset.univ.filter (fun i : Fin k => p ∣ rs i)).card)
    (G : ∀ i : Fin k, ZMod (rs i) → ℂ) :
    haveI : NeZero r := ⟨hr0⟩
    haveI : ∀ i, NeZero (rs i) := fun i => ⟨hrs0 i⟩
    ‖∑ b ∈ Finset.univ.filter (fun b : ∀ i : Fin k, ZMod (rs i) =>
        (∑ i : Fin k, ((r / rs i : ℕ) : ZMod r) * ((b i).val : ZMod r)) = 0),
        ∏ i : Fin k, G i (b i)‖ ≤
      ((r : ℝ)⁻¹) * ∏ i : Fin k, ((rs i : ℝ) * ∑ x : ZMod (rs i), ‖G i x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  haveI : NeZero r := ⟨hr0⟩
  haveI : ∀ i, NeZero (rs i) := fun i => ⟨hrs0 i⟩
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
  have hrR_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  -- Express the congruence indicator via `r⁻¹ ∑_{n : ZMod r} eZMod r (n * S(b))`
  let S : (∀ i : Fin k, ZMod (rs i)) → ZMod r := fun b =>
    ∑ i : Fin k, ((r / rs i : ℕ) : ZMod r) * ((b i).val : ZMod r)
  have hind : ∀ b : ∀ i : Fin k, ZMod (rs i),
      (if S b = 0 then (1 : ℂ) else 0) =
        ((r : ℂ)⁻¹) * ∑ n : ZMod r, eZMod r (S b * n) := by
    intro b
    rw [sum_eZMod_mul (S b)]
    split_ifs with h0
    · field_simp [hrC]
    · simp
  -- Identity `eZMod r (n * (r / r_i) * b_i.val) = eZMod (r_i) ((n mod r_i) * b_i)`
  have he_scale : ∀ (i : Fin k) (n : ZMod r) (x : ZMod (rs i)),
      eZMod r ((((r / rs i : ℕ) : ZMod r) * (x.val : ZMod r)) * n) =
        eZMod (rs i) (ZMod.castHom (hdvd i) (ZMod (rs i)) n * x) := by
    intro i n x
    have hmul_eq : rs i * (r / rs i) = r := Nat.mul_div_cancel' (hdvd i)
    -- Both sides equal `exp(2πi · n.val * x.val / rs i)`
    have h1 : ∀ (q : ℕ) [NeZero q] (a : ℕ),
        eZMod q (a : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ)) := by
      intro q _ a
      unfold eZMod
      rw [ZMod.val_natCast]
      have hdiv := Nat.div_add_mod a q
      set kq : ℕ := a / q
      have ha_eq : ((a % q : ℕ) : ℂ) = (a : ℂ) - (kq : ℂ) * (q : ℂ) := by
        have hC : (q : ℂ) * (kq : ℂ) + ((a % q : ℕ) : ℂ) = (a : ℂ) := by exact_mod_cast hdiv
        linear_combination hC
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      have harg :
          2 * (Real.pi : ℂ) * Complex.I * ((a % q : ℕ) : ℂ) / (q : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (q : ℂ) +
          ((-kq : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [ha_eq]; push_cast; field_simp [hqC]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hlhs_nat : (((r / rs i : ℕ) : ZMod r) * (x.val : ZMod r)) * n =
        (((r / rs i) * x.val * n.val : ℕ) : ZMod r) := by
      push_cast; simp
    have hrhs_nat : ZMod.castHom (hdvd i) (ZMod (rs i)) n * x =
        ((n.val * x.val : ℕ) : ZMod (rs i)) := by
      have hn : ZMod.castHom (hdvd i) (ZMod (rs i)) n = (n.val : ZMod (rs i)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val n]
        rw [map_natCast]
      rw [hn]
      have hx : x = (x.val : ZMod (rs i)) := (ZMod.natCast_zmod_val x).symm
      conv_lhs => rw [hx]
      push_cast; rfl
    rw [hlhs_nat, hrhs_nat, h1 r, h1 (rs i)]
    congr 1
    have hriC : (rs i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hrs0 i)
    have hmulC : (rs i : ℂ) * ((r / rs i : ℕ) : ℂ) = (r : ℂ) := by exact_mod_cast hmul_eq
    have hdivC : ((r / rs i : ℕ) : ℂ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmulC; exact hrC hmulC.symm
    push_cast
    rw [← hmulC]
    field_simp [hriC, hdivC]
    ring
  -- Rewrite the LHS sum as `r⁻¹ ∑_{n : ZMod r} ∏_i Ghat_i(n mod r_i)`
  let Ghat : ∀ i : Fin k, ZMod (rs i) → ℂ := fun i m =>
    ∑ x : ZMod (rs i), G i x * eZMod (rs i) (m * x)
  have hfourier :
      (∑ b ∈ Finset.univ.filter (fun b : ∀ i : Fin k, ZMod (rs i) => S b = 0),
          ∏ i : Fin k, G i (b i)) =
        ((r : ℂ)⁻¹) * ∑ n : ZMod r, ∏ i : Fin k,
          Ghat i (ZMod.castHom (hdvd i) (ZMod (rs i)) n) := by
    rw [Finset.sum_filter]
    have hrew : ∀ b : ∀ i : Fin k, ZMod (rs i),
        (if S b = 0 then ∏ i : Fin k, G i (b i) else 0) =
          ((r : ℂ)⁻¹) * ∑ n : ZMod r, ∏ i : Fin k,
            (G i (b i) * eZMod (rs i) (ZMod.castHom (hdvd i) (ZMod (rs i)) n * b i)) := by
      intro b
      have hite : (if S b = 0 then ∏ i : Fin k, G i (b i) else 0) =
          (if S b = 0 then (1 : ℂ) else 0) * ∏ i : Fin k, G i (b i) := by
        split_ifs <;> simp
      rw [hite, hind b, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.prod_mul_distrib, mul_comm (eZMod r (S b * n))]
      congr 1
      dsimp only [S]
      rw [Finset.sum_mul, eZMod_sum]
      exact Finset.prod_congr rfl fun i _ => he_scale i n (b i)
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [Ghat]
    rw [Fintype.prod_sum]
  rw [hfourier, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hrR_pos.le)
  calc ‖∑ n : ZMod r, ∏ i : Fin k, Ghat i (ZMod.castHom (hdvd i) (ZMod (rs i)) n)‖
      ≤ ∑ n : ZMod r, ‖∏ i : Fin k, Ghat i (ZMod.castHom (hdvd i) (ZMod (rs i)) n)‖ :=
        norm_sum_le _ _
    _ = ∑ n : ZMod r, ∏ i : Fin k, ‖Ghat i (ZMod.castHom (hdvd i) (ZMod (rs i)) n)‖ := by
        refine Finset.sum_congr rfl fun n _ => norm_prod _ _
    _ ≤ ∏ i : Fin k, (∑ m : ZMod (rs i), ‖Ghat i m‖ ^ 2) ^ ((1 : ℝ) / 2) :=
        mv_freq_inequality r hr hr0 rs hdvd hrs0 hmult (fun i m => ‖Ghat i m‖) (fun _ _ => norm_nonneg _)
    _ = ∏ i : Fin k, ((rs i : ℝ) * ∑ x : ZMod (rs i), ‖G i x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [finite_parseval_zmod (G i)]

end MontgomeryVaughan

section AlgebraicIdentities

/-- Exact linear cancellation `-m(m+1) + 2m + m(m-1) = 0` in Theorem 2.3(2) Step C for all `m`. -/
theorem linear_cancellation_all_m (m : ℤ) :
    -(m * (m + 1)) + 2 * m + m * (m - 1) = 0 := by ring

/-- Pascal identity `C(m, 2) + m = C(m+1, 2)` in Theorem 2.3(3). -/
theorem choose_two_add_eq (m : ℕ) :
    Nat.choose m 2 + m = Nat.choose (m + 1) 2 := by
  rw [show (2 : ℕ) = Nat.succ 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
  ring

/-- Exact partition block-count inequality (eq. 6.6):
    if `2z + (s - z) ≤ r` with `z ≤ s`, then `z + (s - z)/2 ≤ r/2`. -/
theorem partition_block_half_bound {r s z : ℕ} (_hzs : z ≤ s) (hsum : 2 * z + (s - z) ≤ r) :
    (z : ℝ) + ((s - z : ℕ) : ℝ) / 2 ≤ (r : ℝ) / 2 := by
  have h1 : (z : ℝ) + ((s - z : ℕ) : ℝ) / 2 = (2 * (z : ℝ) + ((s - z : ℕ) : ℝ)) / 2 := by ring
  rw [h1]
  have h2 : (2 * (z : ℝ) + ((s - z : ℕ) : ℝ)) ≤ (r : ℝ) := by exact_mod_cast hsum
  linarith

/-- Bernoulli local upper bound for `p ∣ h`: `(1 - 1/p)^(m+1) ≥ 1 - (m+1)/p`. -/
theorem bernoulli_local_dvd {p m : ℕ} (hp : 2 ≤ p) :
    1 - ((m + 1 : ℕ) : ℝ) / (p : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ)) ^ (m + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (-2 : ℝ) ≤ -(1 / (p : ℝ)) := by
    have : (1 : ℝ) / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]; exact_mod_cast (by omega : 1 ≤ p)
    linarith
  have hb := one_add_mul_le_pow h1 (m + 1)
  have hrew : 1 + ((m + 1 : ℕ) : ℝ) * (-(1 / (p : ℝ))) = 1 - ((m + 1 : ℕ) : ℝ) / (p : ℝ) := by ring
  have hrew2 : 1 + -(1 / (p : ℝ)) = 1 - (1 : ℝ) / (p : ℝ) := by ring
  rw [hrew, hrew2] at hb
  exact hb

/-- Bernoulli local upper bound for `p ∤ h`: `(1 - 1/p)^m (1 - 2/p) ≥ 1 - (m+2)/p` for `p ≥ 3`. -/
theorem bernoulli_local_ndvd {p m : ℕ} (hp : 3 ≤ p) :
    1 - ((m + 2 : ℕ) : ℝ) / (p : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ)) ^ m * (1 - 2 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (-2 : ℝ) ≤ -(1 / (p : ℝ)) := by
    have : (1 : ℝ) / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]; exact_mod_cast (by omega : 1 ≤ p)
    linarith
  have hb := one_add_mul_le_pow h1 m
  have h2pos : (0 : ℝ) ≤ 1 - 2 / (p : ℝ) := by
    have : (2 : ℝ) / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]; exact_mod_cast (by omega : 2 ≤ p)
    linarith
  have hstep : (1 - (m : ℝ) / (p : ℝ)) * (1 - 2 / (p : ℝ)) ≤
      (1 - (1 : ℝ) / (p : ℝ)) ^ m * (1 - 2 / (p : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ h2pos
    have hrew1 : 1 + (m : ℝ) * (-(1 / (p : ℝ))) = 1 - (m : ℝ) / (p : ℝ) := by ring
    have hrew2 : 1 + -(1 / (p : ℝ)) = 1 - (1 : ℝ) / (p : ℝ) := by ring
    rw [hrew1, hrew2] at hb
    exact hb
  have hextra : (0 : ℝ) ≤ 2 * (m : ℝ) / ((p : ℝ) ^ 2) := by positivity
  have hid : (1 - (m : ℝ) / (p : ℝ)) * (1 - 2 / (p : ℝ)) =
      1 - ((m + 2 : ℕ) : ℝ) / (p : ℝ) + 2 * (m : ℝ) / ((p : ℝ) ^ 2) := by
    push_cast; field_simp [hp_pos.ne']; ring
  linarith

/-- Exact complex-character Euler identity at `p = 2` (Proposition 2.8(2)):
    `1 - (1 - z)^2 = 2z (1 - z / 2)` for ALL `z : ℂ`. -/
theorem prop28_euler_factor_two (z : ℂ) :
    1 - (1 - z) ^ 2 = 2 * z * (1 - z / 2) := by ring

/-- Exact complex-character Euler identity at odd `p ≥ 3` (Proposition 2.8(2)):
    `(1 - z / p) · (p (p - 2 + z) / (p - 1)^2) = 1 - (1 - z)^2 / (p - 1)^2` for ALL `z : ℂ`. -/
theorem prop28_euler_factor_odd {p : ℕ} (hp : 3 ≤ p) (z : ℂ) :
    (1 - z / (p : ℂ)) * ((p : ℂ) * ((p : ℂ) - 2 + z) / ((p : ℂ) - 1) ^ 2) =
      1 - (1 - z) ^ 2 / ((p : ℂ) - 1) ^ 2 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  field_simp [hp0, hpm1]
  ring

/-- Exact primorial-dilation local Euler identity at odd `q ≥ 3`:
    `(1 - 1 / (q - 1)^2) · (1 + z / (q - 2)) = q (q - 2 + z) / (q - 1)^2` for ALL `z : ℂ`. -/
theorem prop28_dilation_euler_factor {q : ℕ} (hq : 3 ≤ q) (z : ℂ) :
    (1 - 1 / ((q : ℂ) - 1) ^ 2) * (1 + z / ((q : ℂ) - 2)) =
      (q : ℂ) * ((q : ℂ) - 2 + z) / ((q : ℂ) - 1) ^ 2 := by
  have hqm1 : (q : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hqm2 : (q : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  field_simp [hqm1, hqm2]
  ring

/-- Exact local divisor-sum factor `= 1` for `p ≥ 5, p ∣ h` in Theorem 2.3(1). -/
theorem divisor_euler_factor_dvd {p : ℕ} (hp : 5 ≤ p) :
    ((p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2) * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) = 1 := by
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hpm1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hpm2 : (p : ℝ) - 2 ≠ 0 := ne_of_gt (by linarith)
  field_simp [hp0, hpm1, hpm2]
  ring

/-- Exact local divisor-sum factor `= 1` for `p ≥ 5, p ∤ h` in Theorem 2.3(1). -/
theorem divisor_euler_factor_ndvd {p : ℕ} (hp : 5 ≤ p) :
    ((p : ℝ) * ((p : ℝ) - 3) / (((p : ℝ) - 1) * ((p : ℝ) - 2))) *
      (1 + 2 / ((p : ℝ) * ((p : ℝ) - 3))) = 1 := by
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hpm1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hpm2 : (p : ℝ) - 2 ≠ 0 := ne_of_gt (by linarith)
  have hpm3 : (p : ℝ) - 3 ≠ 0 := ne_of_gt (by linarith)
  field_simp [hp0, hpm1, hpm2, hpm3]
  ring

end AlgebraicIdentities

end SingularSeries
