import SingularSeries.AnalyticLemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Self-Contained Analytic Number Theory Foundations (Zero `sorry`)

This module formalizes unconditionally and without `sorry` (using only standard Lean 4 axioms)
five foundational analytic-number-theory tools used across Sections 7 and 9 of the manuscript
(and shared with classical Walfisz / Karatsuba / van der Corput and dyadic-convolution arguments):

1. **Complex Abel summation (summation by parts):**
   - `abel_summation_complex`
   - `abel_summation_backward_diff`
2. **Weyl–van der Corput $A$-process (Weyl differencing inequality):**
   - `weyl_differencing_shift_sum`
   - `weyl_differencing_sq_sum`
   - `weyl_van_der_corput_ineq`
   - `weyl_van_der_corput_unit_bound`
3. **Kuzmin–Landau first-derivative exponential sum theorem (sharp $\cot(\pi\theta/2) \le \frac{2}{\pi\theta}$ bound):**
   - `inv_one_sub_ePhase_eq`
   - `norm_inv_one_sub_ePhase`
   - `kuzmin_landau_bound_monotone`
   - `kuzmin_landau_bound_antitone`
   - `kuzmin_landau_inv_bound_monotone`
   - `kuzmin_landau_inv_bound_antitone`
4. **Van der Corput second-derivative test ($q = 2$, monotone/antitone $\Delta^2 f \in [\lambda, \Lambda]$):**
   - `vdc_second_deriv_bound_monotone`
   - `vdc_second_deriv_bound_antitone`
5. **Centered 3-point shell and $R_3(n)$ discrete curvature identities (Theorem 2.11(5) / Section 7):**
   - `R3_discrete_second_difference`
   - `triple_shell_B_expansion`
-/

namespace SingularSeries

open scoped BigOperators ComplexConjugate
open Finset

/-! ## 1. Complex Abel Summation -/

/-- Complex Abel summation (summation by parts) for partial sums `S k = ∑ n ∈ range k, z n`. -/
theorem abel_summation_complex (N : ℕ) (hN : 1 ≤ N) (w z : ℕ → ℂ) :
    ∑ n ∈ Finset.range N, w n * z n =
      w (N - 1) * (∑ n ∈ Finset.range N, z n) -
      ∑ n ∈ Finset.range (N - 1), (w (n + 1) - w n) * (∑ k ∈ Finset.range (n + 1), z k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have h1 : k + 1 + 1 - 1 = k + 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [Finset.sum_range_succ, ih (by omega)]
    simp only [h1, h2]
    rw [Finset.sum_range_succ (fun n => (w (n + 1) - w n) * ∑ j ∈ Finset.range (n + 1), z j) k]
    rw [Finset.sum_range_succ z (k + 1)]
    ring

/-- Backward-difference Abel summation:
`∑_{n=0}^{N-1} w(n) (z(n) - z(n+1)) = w(0) z(0) - w(N-1) z(N) + ∑_{n=0}^{N-2} (w(n+1) - w(n)) z(n+1)`. -/
theorem abel_summation_backward_diff (N : ℕ) (hN : 1 ≤ N) (w z : ℕ → ℂ) :
    ∑ n ∈ Finset.range N, w n * (z n - z (n + 1)) =
      w 0 * z 0 - w (N - 1) * z N +
      ∑ n ∈ Finset.range (N - 1), (w (n + 1) - w n) * z (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m with
  | zero =>
    simp; ring
  | succ k ih =>
    have h1 : k + 1 + 1 - 1 = k + 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [Finset.sum_range_succ, ih (by omega)]
    simp only [h1, h2]
    rw [Finset.sum_range_succ (fun n => (w (n + 1) - w n) * z (n + 1)) k]
    ring

/-! ## 2. Weyl–van der Corput $A$-Process (Weyl Differencing Inequality) -/

/-- Zero-extended sequence on `ℕ`: `a` on `[0, N)`, `0` for `n ≥ N`. -/
def zeroExt (N : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n < N then a n else 0

private lemma sum_range_shift_ite (M r : ℕ) (hr : r ≤ M) (g : ℕ → ℂ) :
    (∑ m ∈ Finset.range M, if r ≤ m then g (m - r) else 0) =
    ∑ k ∈ Finset.range (M - r), g k := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun m => m - r) (fun k => k + r) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm ⊢
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
    dsimp only; omega
  · intro k hk
    dsimp only; omega
  · intro m hm
    rfl

private lemma sum_range_zeroExt_of_le (N K : ℕ) (hNK : N ≤ K) (a : ℕ → ℂ) :
    ∑ k ∈ Finset.range K, zeroExt N a k = ∑ n ∈ Finset.range N, a n := by
  rw [← Finset.sum_subset (Finset.range_mono hNK)]
  · refine Finset.sum_congr rfl ?_
    intro n hn
    rw [Finset.mem_range] at hn
    simp [zeroExt, hn]
  · intro k hk hkn
    rw [Finset.mem_range] at hk hkn
    simp [zeroExt, hkn]

/-- Shift-averaging identity:
`∑_{m=0}^{N+H-2} ∑_{r=0}^{H-1} 1_{r ≤ m} a₀(m - r) = H · ∑_{n=0}^{N-1} a(n)`. -/
theorem weyl_differencing_shift_sum (N H : ℕ) (hH : 1 ≤ H) (a : ℕ → ℂ) :
    ∑ m ∈ Finset.range (N + H - 1),
      (∑ r ∈ Finset.range H, if r ≤ m then zeroExt N a (m - r) else 0) =
    (H : ℂ) * ∑ n ∈ Finset.range N, a n := by
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range H,
      (∑ m ∈ Finset.range (N + H - 1), if r ≤ m then zeroExt N a (m - r) else 0) =
      ∑ n ∈ Finset.range N, a n := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [sum_range_shift_ite (N + H - 1) r (by omega)]
    exact sum_range_zeroExt_of_le N (N + H - 1 - r) (by omega) a
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_zeroExt_mul_conj_le (N H r₁ r₂ : ℕ) (hr₂ : r₂ < H) (h12 : r₁ ≤ r₂) (a : ℕ → ℂ) :
    ∑ m ∈ Finset.range (N + H - 1),
      (if r₁ ≤ m then zeroExt N a (m - r₁) else 0) *
      conj (if r₂ ≤ m then zeroExt N a (m - r₂) else 0) =
    ∑ n ∈ Finset.range (N - (r₂ - r₁)), a (n + (r₂ - r₁)) * conj (a n) := by
  have hrew : ∀ m ∈ Finset.range (N + H - 1),
      (if r₁ ≤ m then zeroExt N a (m - r₁) else 0) *
      conj (if r₂ ≤ m then zeroExt N a (m - r₂) else 0) =
      if r₂ ≤ m then zeroExt N a ((m - r₂) + (r₂ - r₁)) * conj (zeroExt N a (m - r₂)) else 0 := by
    intro m _
    by_cases h2 : r₂ ≤ m
    · have h1 : r₁ ≤ m := le_trans h12 h2
      have hsub : m - r₁ = (m - r₂) + (r₂ - r₁) := by omega
      simp [h1, h2, hsub]
    · simp [h2]
  rw [Finset.sum_congr rfl hrew]
  rw [sum_range_shift_ite (N + H - 1) r₂ (by omega)
    (fun k => zeroExt N a (k + (r₂ - r₁)) * conj (zeroExt N a k))]
  have hle : N - (r₂ - r₁) ≤ N + H - 1 - r₂ := by omega
  rw [← Finset.sum_subset (Finset.range_mono hle)]
  · refine Finset.sum_congr rfl ?_
    intro n hn
    rw [Finset.mem_range] at hn
    have hn1 : n + (r₂ - r₁) < N := by omega
    have hn2 : n < N := by omega
    simp [zeroExt, hn1, hn2]
  · intro k hk hkn
    rw [Finset.mem_range] at hk hkn
    have hge : ¬(k + (r₂ - r₁) < N) := by omega
    simp [zeroExt, hge]

private lemma sum_zeroExt_sq_norm (N H r : ℕ) (hr : r < H) (a : ℕ → ℂ) :
    (∑ m ∈ Finset.range (N + H - 1),
      ((if r ≤ m then zeroExt N a (m - r) else 0) *
        conj (if r ≤ m then zeroExt N a (m - r) else 0)).re) =
    ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  have h1 := congrArg Complex.re (sum_zeroExt_mul_conj_le N H r r hr le_rfl a)
  simp only [Nat.sub_self, Nat.sub_zero, add_zero, Complex.re_sum] at h1
  rw [h1]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Exact Weyl-differencing quadratic identity:
`∑_{m=0}^{N+H-2} ‖∑_{r=0}^{H-1} 1_{r ≤ m} a₀(m - r)‖²`
`= H ∑_{n=0}^{N-1} ‖a(n)‖² + 2 ∑_{h=1}^{H-1} (H - h) Re ∑_{n=0}^{N-1-h} a(n+h) conj(a(n))`. -/
theorem weyl_differencing_sq_sum (N H : ℕ) (a : ℕ → ℂ) :
    ∑ m ∈ Finset.range (N + H - 1),
      ‖∑ r ∈ Finset.range H, if r ≤ m then zeroExt N a (m - r) else 0‖ ^ 2 =
    (H : ℝ) * (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) +
    2 * ∑ h ∈ Finset.Ico 1 H,
      ((H - h : ℕ) : ℝ) * (∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)).re := by
  let f : ℕ → ℕ → ℂ := fun m r => if r ≤ m then zeroExt N a (m - r) else 0
  have hnorm_sq : ∀ m : ℕ,
      ‖∑ r ∈ Finset.range H, f m r‖ ^ 2 =
      ∑ p ∈ Finset.range H ×ˢ Finset.range H, (f m p.1 * conj (f m p.2)).re := by
    intro m
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
    rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product', Complex.re_sum]
  calc
    ∑ m ∈ Finset.range (N + H - 1), ‖∑ r ∈ Finset.range H, f m r‖ ^ 2
        = ∑ m ∈ Finset.range (N + H - 1),
            ∑ p ∈ Finset.range H ×ˢ Finset.range H, (f m p.1 * conj (f m p.2)).re :=
          Finset.sum_congr rfl (fun m _ => hnorm_sq m)
    _ = ∑ p ∈ Finset.range H ×ˢ Finset.range H,
          ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re :=
          Finset.sum_comm
    _ = (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 = p.2),
          ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) +
        (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 < p.2),
          ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) +
        (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.2 < p.1),
          ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) := by
          let S := Finset.range H ×ˢ Finset.range H
          have h1 : ∑ p ∈ S, ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re =
              (∑ p ∈ S.filter (fun p => p.1 = p.2),
                ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) +
              (∑ p ∈ S.filter (fun p => p.1 ≠ p.2),
                ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) :=
            (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 = p.2) _).symm
          have h2 : ∑ p ∈ S.filter (fun p => p.1 ≠ p.2),
                ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re =
              (∑ p ∈ S.filter (fun p => p.1 < p.2),
                ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) +
              (∑ p ∈ S.filter (fun p => p.2 < p.1),
                ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) := by
            rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun p => p.1 ≠ p.2))
              (fun p => p.1 < p.2)]
            congr 1 <;> apply Finset.sum_congr _ (fun _ _ => rfl)
            · ext p; simp only [Finset.mem_filter]; constructor
              · intro hp; exact ⟨hp.1.1, hp.2⟩
              · intro hp; exact ⟨⟨hp.1, ne_of_lt hp.2⟩, hp.2⟩
            · ext p; simp only [Finset.mem_filter]; constructor
              · intro hp; exact ⟨hp.1.1, by have h1 := hp.1.2; have h2 := hp.2; omega⟩
              · intro hp; exact ⟨⟨hp.1, ne_of_gt hp.2⟩, not_lt.mpr (le_of_lt hp.2)⟩
          linarith
    _ = (H : ℝ) * (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) +
        2 * ∑ h ∈ Finset.Ico 1 H,
          ((H - h : ℕ) : ℝ) * (∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)).re := by
          have hdiag :
              (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 = p.2),
                ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) =
              (H : ℝ) * (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) := by
            have hbij :
                (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 = p.2),
                  ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) =
                ∑ r ∈ Finset.range H,
                  ∑ m ∈ Finset.range (N + H - 1), (f m r * conj (f m r)).re := by
              refine Finset.sum_nbij' (fun p => p.1) (fun r => (r, r)) ?_ ?_ ?_ ?_ ?_
              · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range] at hp ⊢; exact hp.1.1
              · intro r hr; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range] at hr ⊢; exact ⟨⟨hr, hr⟩, trivial⟩
              · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter] at hp
                ext <;> simp [hp.2]
              · intro r _; rfl
              · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter] at hp
                simp [hp.2]
            rw [hbij]
            have hconst : ∀ r ∈ Finset.range H,
                (∑ m ∈ Finset.range (N + H - 1), (f m r * conj (f m r)).re) =
                ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 :=
              fun r hr => sum_zeroExt_sq_norm N H r (Finset.mem_range.mp hr) a
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hsymm :
              (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.2 < p.1),
                ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) =
              (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 < p.2),
                ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) := by
            refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
            · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                Finset.mem_range] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
            · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                Finset.mem_range] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
            · intro p _; rfl
            · intro p _; rfl
            · intro p _
              refine Finset.sum_congr rfl ?_
              intro m _
              have hc : (f m p.1 * conj (f m p.2)).re = (conj (f m p.1 * conj (f m p.2))).re :=
                (Complex.conj_re _).symm
              rw [hc, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
          have hupper :
              (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 < p.2),
                ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) =
              ∑ h ∈ Finset.Ico 1 H,
                ((H - h : ℕ) : ℝ) * (∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)).re := by
            have hbij :
                (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 < p.2),
                  ∑ m ∈ Finset.range (N + H - 1), (f m p.1 * conj (f m p.2)).re) =
                ∑ q ∈ (Finset.Ico 1 H).sigma (fun h => Finset.range (H - h)),
                  ∑ m ∈ Finset.range (N + H - 1), (f m q.2 * conj (f m (q.2 + q.1))).re := by
              refine Finset.sum_nbij' (fun p => ⟨p.2 - p.1, p.1⟩) (fun q => (q.2, q.2 + q.1))
                ?_ ?_ ?_ ?_ ?_
              · intro p hp
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range, Finset.mem_sigma, Finset.mem_Ico] at hp ⊢
                omega
              · intro q hq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range, Finset.mem_sigma, Finset.mem_Ico] at hq ⊢
                omega
              · intro p hp
                simp only [Finset.mem_coe, Finset.mem_filter] at hp
                ext
                · rfl
                · dsimp; omega
              · intro q _
                rcases q with ⟨q1, q2⟩
                simp only [Nat.add_sub_cancel_left]
              · intro p hp
                simp only [Finset.mem_coe, Finset.mem_filter] at hp
                have hadd : p.1 + (p.2 - p.1) = p.2 := by omega
                simp [hadd]
            rw [hbij, Finset.sum_sigma]
            refine Finset.sum_congr rfl ?_
            intro h hh
            rw [Finset.mem_Ico] at hh
            have hterm : ∀ r₁ ∈ Finset.range (H - h),
                (∑ m ∈ Finset.range (N + H - 1), (f m r₁ * conj (f m (r₁ + h))).re) =
                (∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)).re := by
              intro r₁ hr₁
              rw [Finset.mem_range] at hr₁
              have hval := congrArg Complex.re
                (sum_zeroExt_mul_conj_le N H r₁ (r₁ + h) (by omega) (by omega) a)
              simp only [Nat.add_sub_cancel_left] at hval
              rw [Complex.re_sum] at hval
              exact hval
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [hdiag, hsymm, hupper]
          ring

/-- **Weyl–van der Corput $A$-process inequality** (Iwaniec–Kowalski Lemma 8.17):
for all `N ≥ 0`, `H ≥ 1`, and any sequence `a : ℕ → ℂ`,
`‖∑_{n=0}^{N-1} a(n)‖² ≤ ((N + H - 1) / H) · (∑_{n=0}^{N-1} ‖a(n)‖² + 2 ∑_{h=1}^{H-1} (1 - h/H) Re ∑_{n=0}^{N-1-h} a(n+h) conj(a(n)))`. -/
theorem weyl_van_der_corput_ineq (N H : ℕ) (hH : 1 ≤ H) (a : ℕ → ℂ) :
    ‖∑ n ∈ Finset.range N, a n‖ ^ 2 ≤
      (((N + H - 1 : ℕ) : ℝ) / (H : ℝ)) *
        ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2) +
          2 * ∑ h ∈ Finset.Ico 1 H,
            (1 - (h : ℝ) / (H : ℝ)) *
              (∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)).re) := by
  let b : ℕ → ℂ := fun m => ∑ r ∈ Finset.range H, if r ≤ m then zeroExt N a (m - r) else 0
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hshift : (H : ℂ) * ∑ n ∈ Finset.range N, a n = ∑ m ∈ Finset.range (N + H - 1), b m :=
    (weyl_differencing_shift_sum N H hH a).symm
  have hnorm_le : (H : ℝ) * ‖∑ n ∈ Finset.range N, a n‖ ≤
      ∑ m ∈ Finset.range (N + H - 1), ‖b m‖ := by
    calc
      (H : ℝ) * ‖∑ n ∈ Finset.range N, a n‖
          = ‖(H : ℂ)‖ * ‖∑ n ∈ Finset.range N, a n‖ := by simp
      _ = ‖(H : ℂ) * ∑ n ∈ Finset.range N, a n‖ := (norm_mul _ _).symm
      _ = ‖∑ m ∈ Finset.range (N + H - 1), b m‖ := by rw [hshift]
      _ ≤ ∑ m ∈ Finset.range (N + H - 1), ‖b m‖ := norm_sum_le _ _
  have hcs : ((H : ℝ) * ‖∑ n ∈ Finset.range N, a n‖) ^ 2 ≤
      ((N + H - 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (N + H - 1), ‖b m‖ ^ 2 := by
    have h1 : ((H : ℝ) * ‖∑ n ∈ Finset.range N, a n‖) ^ 2 ≤
        (∑ m ∈ Finset.range (N + H - 1), ‖b m‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm_le 2
    have h2 : (∑ m ∈ Finset.range (N + H - 1), ‖b m‖) ^ 2 ≤
        ((Finset.range (N + H - 1)).card : ℝ) * ∑ m ∈ Finset.range (N + H - 1), ‖b m‖ ^ 2 := by
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + H - 1))
        (fun _ => (1 : ℝ)) (fun m => ‖b m‖)
      simpa [Finset.sum_const, nsmul_eq_mul] using hcs0
    simpa [Finset.card_range] using le_trans h1 h2
  rw [weyl_differencing_sq_sum N H a] at hcs
  have hrew :
      (H : ℝ) * (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) +
        2 * ∑ h ∈ Finset.Ico 1 H,
          ((H - h : ℕ) : ℝ) * (∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)).re =
      (H : ℝ) * ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2) +
        2 * ∑ h ∈ Finset.Ico 1 H,
          (1 - (h : ℝ) / (H : ℝ)) *
            (∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)).re) := by
    have hterm : ∀ h ∈ Finset.Ico 1 H,
        ((H - h : ℕ) : ℝ) * (∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)).re =
        (H : ℝ) * ((1 - (h : ℝ) / (H : ℝ)) *
          (∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)).re) := by
      intro h hh
      rw [Finset.mem_Ico] at hh
      rw [Nat.cast_sub (le_of_lt hh.2)]
      field_simp [hHpos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  rw [hrew] at hcs
  have hH2pos : (0 : ℝ) < (H : ℝ) ^ 2 := pow_pos hHpos 2
  have hmul : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.range N, a n‖ ^ 2 ≤
      (H : ℝ) ^ 2 * ((((N + H - 1 : ℕ) : ℝ) / (H : ℝ)) *
        ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2) +
          2 * ∑ h ∈ Finset.Ico 1 H,
            (1 - (h : ℝ) / (H : ℝ)) *
              (∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)).re)) := by
    calc
      (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.range N, a n‖ ^ 2
          = ((H : ℝ) * ‖∑ n ∈ Finset.range N, a n‖) ^ 2 := by ring
      _ ≤ ((N + H - 1 : ℕ) : ℝ) * ((H : ℝ) *
            ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2) +
              2 * ∑ h ∈ Finset.Ico 1 H,
                (1 - (h : ℝ) / (H : ℝ)) *
                  (∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)).re)) := hcs
      _ = _ := by field_simp [hHpos.ne']; ring
  exact le_of_mul_le_mul_left hmul hH2pos

/-- Unit-bounded corollary of the Weyl–van der Corput $A$-process:
if `‖a n‖ ≤ 1` for all `n < N`, then
`‖∑_{n=0}^{N-1} a(n)‖² ≤ ((N + H - 1) / H) · (N + 2 ∑_{h=1}^{H-1} (1 - h/H) ‖∑_{n=0}^{N-1-h} a(n+h) conj(a(n))‖)`. -/
theorem weyl_van_der_corput_unit_bound (N H : ℕ) (hH : 1 ≤ H) (a : ℕ → ℂ)
    (ha : ∀ n < N, ‖a n‖ ≤ 1) :
    ‖∑ n ∈ Finset.range N, a n‖ ^ 2 ≤
      (((N + H - 1 : ℕ) : ℝ) / (H : ℝ)) *
        ((N : ℝ) +
          2 * ∑ h ∈ Finset.Ico 1 H,
            (1 - (h : ℝ) / (H : ℝ)) *
              ‖∑ n ∈ Finset.range (N - h), a (n + h) * conj (a n)‖) := by
  have hbase := weyl_van_der_corput_ineq N H hH a
  refine le_trans hbase ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · calc
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2
          ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have h1 := ha n (Finset.mem_range.mp hn)
            nlinarith [norm_nonneg (a n)]
      _ = (N : ℝ) := by simp
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum ?_
    intro h hh
    rw [Finset.mem_Ico] at hh
    have hcoeff : 0 ≤ 1 - (h : ℝ) / (H : ℝ) := by
      have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt : (h : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (le_of_lt hh.2)
      rw [sub_nonneg, div_le_one hHpos]
      exact hlt
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hcoeff

/-! ## 3. Kuzmin–Landau First-Derivative Exponential Sum Theorem -/

/-- Additive character `e(x) = exp(2π i x)` on `ℝ`. -/
noncomputable def ePhase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma ePhase_sub (x y : ℝ) : ePhase (x - y) = ePhase x * conj (ePhase y) := by
  unfold ePhase
  have hconj : conj (Complex.exp (2 * ↑Real.pi * Complex.I * ↑y)) =
      Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑y)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

lemma ePhase_int_add (x : ℝ) (k : ℤ) : ePhase (x + (k : ℝ)) = ePhase x := by
  rw [ePhase_add]
  have hk : ePhase (k : ℝ) = 1 := by
    unfold ePhase
    have harg : (2 * ↑Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hk, mul_one]

lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  unfold ePhase
  have harg : (2 * ↑Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma ePhase_re_im (x : ℝ) :
    (ePhase x).re = Real.cos (2 * Real.pi * x) ∧
    (ePhase x).im = Real.sin (2 * Real.pi * x) := by
  unfold ePhase
  have harg : (2 * ↑Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

lemma sin_pi_pos_of_Ioo {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    0 < Real.sin (Real.pi * δ) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos Real.pi_pos h0
  · nlinarith [Real.pi_pos]

lemma one_sub_ePhase_ne_zero {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    1 - ePhase δ ≠ 0 := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, (ePhase_re_im δ).1] at hre
  have hcos : Real.cos (2 * Real.pi * δ) = 1 - 2 * Real.sin (Real.pi * δ) ^ 2 := by
    have h2 : 2 * Real.pi * δ = 2 * (Real.pi * δ) := by ring
    rw [h2, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * δ)]
  have hsin := sin_pi_pos_of_Ioo h0 h1
  nlinarith

/-- Exact cotangent identity for `(1 - e(δ))⁻¹` (`0 < δ < 1`):
`(1 - e(δ))⁻¹ = 1/2 + (i/2) · cos(πδ)/sin(πδ)`. -/
theorem inv_one_sub_ePhase_eq {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    (1 - ePhase δ)⁻¹ =
      (1 / 2 : ℂ) + (Complex.I / 2) * ((Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ) : ℝ) : ℂ) := by
  have hsin : Real.sin (Real.pi * δ) ≠ 0 := (sin_pi_pos_of_Ioo h0 h1).ne'
  have hw_re : ((1 / 2 : ℂ) + (Complex.I / 2) * ((Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ) : ℝ) : ℂ)).re = 1 / 2 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hw_im : ((1 / 2 : ℂ) + (Complex.I / 2) * ((Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ) : ℝ) : ℂ)).im =
      (Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ)) / 2 := by
    simp only [Complex.add_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcos2 : 1 - Real.cos (2 * Real.pi * δ) = 2 * Real.sin (Real.pi * δ) ^ 2 := by
    have h2 : 2 * Real.pi * δ = 2 * (Real.pi * δ) := by ring
    rw [h2, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * δ)]
  have hsin2 : Real.sin (2 * Real.pi * δ) = 2 * Real.sin (Real.pi * δ) * Real.cos (Real.pi * δ) := by
    have h2 : 2 * Real.pi * δ = 2 * (Real.pi * δ) := by ring
    rw [h2, Real.sin_two_mul]
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext
  · rw [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      (ePhase_re_im δ).1, (ePhase_re_im δ).2, hw_re, hw_im, hcos2, hsin2]
    field_simp [hsin]
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * δ)
    linear_combination 2 * Real.sin (Real.pi * δ) * hpyth
  · rw [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      (ePhase_re_im δ).1, (ePhase_re_im δ).2, hw_re, hw_im, hcos2, hsin2]
    field_simp [hsin]
    ring

/-- Exact norm `‖(1 - e(δ))⁻¹‖ = 1 / (2 sin(πδ))` for `0 < δ < 1`. -/
theorem norm_inv_one_sub_ePhase {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ‖(1 - ePhase δ)⁻¹‖ = 1 / (2 * Real.sin (Real.pi * δ)) := by
  have hsin_pos := sin_pi_pos_of_Ioo h0 h1
  have hsin := hsin_pos.ne'
  rw [inv_one_sub_ePhase_eq h0 h1]
  have hsq : ‖(1 / 2 : ℂ) + (Complex.I / 2) *
        ((Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ) : ℝ) : ℂ)‖ ^ 2 =
      (1 / (2 * Real.sin (Real.pi * δ))) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hsin]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * δ)]
  have hnonneg : 0 ≤ 1 / (2 * Real.sin (Real.pi * δ)) := by positivity
  nlinarith [norm_nonneg ((1 / 2 : ℂ) + (Complex.I / 2) *
    ((Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ) : ℝ) : ℂ))]

private lemma cot_pi_antitone {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    Real.cos (Real.pi * y) / Real.sin (Real.pi * y) ≤
    Real.cos (Real.pi * x) / Real.sin (Real.pi * x) := by
  have hsx := sin_pi_pos_of_Ioo hx0 (lt_of_le_of_lt hxy hy1)
  have hsy := sin_pi_pos_of_Ioo (lt_of_lt_of_le hx0 hxy) hy1
  rw [div_le_div_iff₀ hsy hsx]
  have hsub : Real.cos (Real.pi * x) * Real.sin (Real.pi * y) -
      Real.cos (Real.pi * y) * Real.sin (Real.pi * x) =
      Real.sin (Real.pi * (y - x)) := by
    rw [mul_sub, Real.sin_sub]
    ring
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (y - x)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le (by linarith)
    · nlinarith [Real.pi_pos]
  linarith

private lemma sin_pi_ge_of_Icc {θ δ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2)
    (hlo : θ ≤ δ) (hhi : δ ≤ 1 - θ) :
    Real.sin (Real.pi * θ) ≤ Real.sin (Real.pi * δ) := by
  by_cases hmid : δ ≤ 1 / 2
  · apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  · push_neg at hmid
    have hsym : Real.sin (Real.pi * δ) = Real.sin (Real.pi * (1 - δ)) := by
      have : Real.pi * (1 - δ) = Real.pi - Real.pi * δ := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsym]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]

private lemma abs_cot_pi_le_of_Icc {θ δ : ℝ} (hθ0 : 0 < θ) (_hθhalf : θ ≤ 1 / 2)
    (hlo : θ ≤ δ) (hhi : δ ≤ 1 - θ) :
    |Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ)| ≤
      Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) := by
  have hupper : Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ) ≤
      Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) :=
    cot_pi_antitone hθ0 hlo (by linarith)
  have hlower : -(Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ)) ≤
      Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ) := by
    have hsym : -(Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ)) =
        Real.cos (Real.pi * (1 - θ)) / Real.sin (Real.pi * (1 - θ)) := by
      have : Real.pi * (1 - θ) = Real.pi - Real.pi * θ := by ring
      rw [this, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]
    rw [hsym]
    exact cot_pi_antitone (by linarith) hhi (by linarith)
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma u_mul_cos_le_sin {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
    u * Real.cos u ≤ Real.sin u := by
  let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt g (t * Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun x => x * Real.cos x) (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      exact mul_nonneg ht'.1 (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2, Real.pi_pos]))
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hu0, hu1⟩ hu0
  dsimp [g] at h0
  simp only [Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

/-- Elementary sharp upper bound `(1 + cos(πθ)) / sin(πθ) ≤ 2 / (πθ)` for `0 < θ ≤ 1/2`. -/
theorem one_add_cos_div_sin_le {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2) :
    (1 + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ) ≤ 2 / (Real.pi * θ) := by
  set u := Real.pi * θ / 2
  have hu0 : 0 < u := by positivity
  have hu_le : u ≤ Real.pi / 2 := by
    dsimp [u]; nlinarith [Real.pi_pos]
  have hsinu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hcosu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by
    dsimp [u]; nlinarith [Real.pi_pos]⟩
  have h2u : Real.pi * θ = 2 * u := by dsimp [u]; ring
  have hlhs : (1 + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ) = Real.cos u / Real.sin u := by
    rw [h2u, Real.cos_two_mul, Real.sin_two_mul]
    field_simp [hsinu.ne', hcosu.ne']
    ring
  rw [hlhs]
  have huc : u * Real.cos u ≤ Real.sin u := u_mul_cos_le_sin hu0.le hu_le
  have hrhs : 2 / (Real.pi * θ) = 1 / u := by rw [h2u]; field_simp [hu0.ne']
  rw [hrhs, div_le_div_iff₀ hsinu hu0]
  linarith

private lemma kuzmin_landau_core (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2) (f : ℕ → ℝ)
    (hdiff : ∀ n < N, (k : ℝ) + θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ (k : ℝ) + 1 - θ)
    (hmono : (∀ i j, i ≤ j → j < N → f (i + 1) - f i ≤ f (j + 1) - f j) ∨
             (∀ i j, i ≤ j → j < N → f (j + 1) - f j ≤ f (i + 1) - f i)) :
    ‖∑ n ∈ Finset.range N, ePhase (f n)‖ ≤
      (1 + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ) := by
  let δ : ℕ → ℝ := fun n => f (n + 1) - f n - (k : ℝ)
  have hδ : ∀ n < N, θ ≤ δ n ∧ δ n ≤ 1 - θ := by
    intro n hn
    obtain ⟨h1, h2⟩ := hdiff n hn
    dsimp [δ]
    constructor <;> linarith
  have hδ01 : ∀ n < N, 0 < δ n ∧ δ n < 1 := by
    intro n hn
    obtain ⟨h1, h2⟩ := hδ n hn
    constructor <;> linarith
  let w : ℕ → ℂ := fun n => (1 - ePhase (δ n))⁻¹
  let z : ℕ → ℂ := fun n => ePhase (f n)
  have hterm : ∀ n ∈ Finset.range N, z n = w n * (z n - z (n + 1)) := by
    intro n hn
    rw [Finset.mem_range] at hn
    obtain ⟨h0, h1⟩ := hδ01 n hn
    have hne := one_sub_ePhase_ne_zero h0 h1
    have hstep : z (n + 1) = z n * ePhase (δ n) := by
      dsimp [z, δ]
      have hsplit : f (n + 1) = (f n + (f (n + 1) - f n - (k : ℝ))) + (k : ℝ) := by ring
      conv_lhs => rw [hsplit]
      rw [ePhase_int_add, ePhase_add]
    rw [hstep]
    have hfac : z n - z n * ePhase (δ n) = (1 - ePhase (δ n)) * z n := by ring
    dsimp [w]
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [Finset.sum_congr rfl hterm, abel_summation_backward_diff N hN w z]
  have htri : ‖w 0 * z 0 - w (N - 1) * z N +
      ∑ n ∈ Finset.range (N - 1), (w (n + 1) - w n) * z (n + 1)‖ ≤
      ‖w 0‖ + ‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖ := by
    calc
      ‖w 0 * z 0 - w (N - 1) * z N +
          ∑ n ∈ Finset.range (N - 1), (w (n + 1) - w n) * z (n + 1)‖
          ≤ ‖w 0 * z 0 - w (N - 1) * z N‖ +
            ‖∑ n ∈ Finset.range (N - 1), (w (n + 1) - w n) * z (n + 1)‖ := norm_add_le _ _
      _ ≤ (‖w 0 * z 0‖ + ‖w (N - 1) * z N‖) +
            ∑ n ∈ Finset.range (N - 1), ‖(w (n + 1) - w n) * z (n + 1)‖ :=
            add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
      _ = ‖w 0‖ + ‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖ := by
            simp only [norm_mul, z, norm_ePhase, mul_one]
  refine le_trans htri ?_
  have hsinθ : 0 < Real.sin (Real.pi * θ) := sin_pi_pos_of_Ioo hθ0 (by linarith)
  have hw0 : ‖w 0‖ ≤ 1 / (2 * Real.sin (Real.pi * θ)) := by
    obtain ⟨h0, h1⟩ := hδ01 0 (by omega)
    obtain ⟨hlo, hhi⟩ := hδ 0 (by omega)
    dsimp [w]
    rw [norm_inv_one_sub_ePhase h0 h1]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (sin_pi_ge_of_Icc hθ0 hθhalf hlo hhi) (by norm_num))
  have hwN : ‖w (N - 1)‖ ≤ 1 / (2 * Real.sin (Real.pi * θ)) := by
    obtain ⟨h0, h1⟩ := hδ01 (N - 1) (by omega)
    obtain ⟨hlo, hhi⟩ := hδ (N - 1) (by omega)
    dsimp [w]
    rw [norm_inv_one_sub_ePhase h0 h1]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (sin_pi_ge_of_Icc hθ0 hθhalf hlo hhi) (by norm_num))
  let c : ℕ → ℝ := fun n => Real.cos (Real.pi * δ n) / Real.sin (Real.pi * δ n)
  have hwdiff : ∀ n ∈ Finset.range (N - 1),
      ‖w (n + 1) - w n‖ = (1 / 2 : ℝ) * |c (n + 1) - c n| := by
    intro n hn
    rw [Finset.mem_range] at hn
    obtain ⟨h0a, h1a⟩ := hδ01 (n + 1) (by omega)
    obtain ⟨h0b, h1b⟩ := hδ01 n (by omega)
    dsimp [w, c]
    rw [inv_one_sub_ePhase_eq h0a h1a, inv_one_sub_ePhase_eq h0b h1b]
    have hsimp :
        ((1 / 2 : ℂ) + Complex.I / 2 * ↑(Real.cos (Real.pi * δ (n + 1)) / Real.sin (Real.pi * δ (n + 1)))) -
        ((1 / 2 : ℂ) + Complex.I / 2 * ↑(Real.cos (Real.pi * δ n) / Real.sin (Real.pi * δ n))) =
        (Complex.I / 2) * ↑(Real.cos (Real.pi * δ (n + 1)) / Real.sin (Real.pi * δ (n + 1)) -
          Real.cos (Real.pi * δ n) / Real.sin (Real.pi * δ n)) := by
      push_cast; ring
    rw [hsimp, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real]
    simp [Real.norm_eq_abs]
  have htele : ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖ ≤
      Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) := by
    rw [Finset.sum_congr rfl hwdiff, ← Finset.mul_sum]
    have habs_tele : ∑ n ∈ Finset.range (N - 1), |c (n + 1) - c n| = |c (N - 1) - c 0| := by
      rcases hmono with hm | ha
      · have hle : ∀ n ∈ Finset.range (N - 1), c (n + 1) ≤ c n := by
          intro n hn
          rw [Finset.mem_range] at hn
          obtain ⟨h0b, _⟩ := hδ01 n (by omega)
          obtain ⟨_, h1a⟩ := hδ01 (n + 1) (by omega)
          have hstep : δ n ≤ δ (n + 1) := by
            dsimp [δ]; linarith [hm n (n + 1) (by omega) (by omega)]
          exact cot_pi_antitone h0b hstep h1a
        have hstep_abs : ∀ n ∈ Finset.range (N - 1), |c (n + 1) - c n| = c n - c (n + 1) := by
          intro n hn; rw [abs_of_nonpos (sub_nonpos.mpr (hle n hn))]; ring
        rw [Finset.sum_congr rfl hstep_abs]
        have hsum : ∑ n ∈ Finset.range (N - 1), (c n - c (n + 1)) = c 0 - c (N - 1) := by
          have := Finset.sum_range_sub' c (N - 1)
          exact this
        rw [hsum]
        have h0N : c (N - 1) ≤ c 0 := by
          obtain ⟨h0b, _⟩ := hδ01 0 (by omega)
          obtain ⟨_, h1a⟩ := hδ01 (N - 1) (by omega)
          have hle0 : δ 0 ≤ δ (N - 1) := by
            dsimp [δ]; linarith [hm 0 (N - 1) (by omega) (by omega)]
          exact cot_pi_antitone h0b hle0 h1a
        rw [abs_of_nonpos (sub_nonpos.mpr h0N)]
        ring
      · have hge : ∀ n ∈ Finset.range (N - 1), c n ≤ c (n + 1) := by
          intro n hn
          rw [Finset.mem_range] at hn
          obtain ⟨h0a, _⟩ := hδ01 (n + 1) (by omega)
          obtain ⟨_, h1b⟩ := hδ01 n (by omega)
          have hstep : δ (n + 1) ≤ δ n := by
            dsimp [δ]; linarith [ha n (n + 1) (by omega) (by omega)]
          exact cot_pi_antitone h0a hstep h1b
        have hstep_abs : ∀ n ∈ Finset.range (N - 1), |c (n + 1) - c n| = c (n + 1) - c n := by
          intro n hn; exact abs_of_nonneg (sub_nonneg.mpr (hge n hn))
        rw [Finset.sum_congr rfl hstep_abs, Finset.sum_range_sub c (N - 1)]
        have h0N : c 0 ≤ c (N - 1) := by
          obtain ⟨h0a, _⟩ := hδ01 (N - 1) (by omega)
          obtain ⟨_, h1b⟩ := hδ01 0 (by omega)
          have hle0 : δ (N - 1) ≤ δ 0 := by
            dsimp [δ]; linarith [ha 0 (N - 1) (by omega) (by omega)]
          exact cot_pi_antitone h0a hle0 h1b
        exact (abs_of_nonneg (sub_nonneg.mpr h0N)).symm
    rw [habs_tele]
    have hc0 : |c 0| ≤ Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) :=
      abs_cot_pi_le_of_Icc hθ0 hθhalf (hδ 0 (by omega)).1 (hδ 0 (by omega)).2
    have hcN : |c (N - 1)| ≤ Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) :=
      abs_cot_pi_le_of_Icc hθ0 hθhalf (hδ (N - 1) (by omega)).1 (hδ (N - 1) (by omega)).2
    have hdiff_le : |c (N - 1) - c 0| ≤ |c (N - 1)| + |c 0| := abs_sub _ _
    linarith
  have hcomb :
      1 / (2 * Real.sin (Real.pi * θ)) + 1 / (2 * Real.sin (Real.pi * θ)) +
        Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) =
      (1 + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ) := by
    field_simp [hsinθ.ne']
    ring
  linarith

/-- **Kuzmin–Landau first-derivative exponential sum theorem (monotone first differences)**:
if `k + θ ≤ f(n+1) - f(n) ≤ k + 1 - θ` (`0 < θ ≤ 1/2`) and `n ↦ f(n+1) - f(n)` is non-decreasing,
then `‖∑_{n=0}^{N-1} e(f(n))‖ ≤ (1 + cos(πθ)) / sin(πθ) = cot(πθ/2)`. -/
theorem kuzmin_landau_bound_monotone (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2) (f : ℕ → ℝ)
    (hdiff : ∀ n < N, (k : ℝ) + θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ (k : ℝ) + 1 - θ)
    (hmono : ∀ i j, i ≤ j → j < N → f (i + 1) - f i ≤ f (j + 1) - f j) :
    ‖∑ n ∈ Finset.range N, ePhase (f n)‖ ≤
      (1 + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ) :=
  kuzmin_landau_core N hN k θ hθ0 hθhalf f hdiff (Or.inl hmono)

/-- **Kuzmin–Landau first-derivative exponential sum theorem (antitone first differences)**:
if `k + θ ≤ f(n+1) - f(n) ≤ k + 1 - θ` (`0 < θ ≤ 1/2`) and `n ↦ f(n+1) - f(n)` is non-increasing,
then `‖∑_{n=0}^{N-1} e(f(n))‖ ≤ (1 + cos(πθ)) / sin(πθ) = cot(πθ/2)`. -/
theorem kuzmin_landau_bound_antitone (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2) (f : ℕ → ℝ)
    (hdiff : ∀ n < N, (k : ℝ) + θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ (k : ℝ) + 1 - θ)
    (hanti : ∀ i j, i ≤ j → j < N → f (j + 1) - f j ≤ f (i + 1) - f i) :
    ‖∑ n ∈ Finset.range N, ePhase (f n)‖ ≤
      (1 + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ) :=
  kuzmin_landau_core N hN k θ hθ0 hθhalf f hdiff (Or.inr hanti)

/-- Sharp `2 / (πθ)` Kuzmin–Landau bound (monotone first differences). -/
theorem kuzmin_landau_inv_bound_monotone (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2) (f : ℕ → ℝ)
    (hdiff : ∀ n < N, (k : ℝ) + θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ (k : ℝ) + 1 - θ)
    (hmono : ∀ i j, i ≤ j → j < N → f (i + 1) - f i ≤ f (j + 1) - f j) :
    ‖∑ n ∈ Finset.range N, ePhase (f n)‖ ≤ 2 / (Real.pi * θ) :=
  le_trans (kuzmin_landau_bound_monotone N hN k θ hθ0 hθhalf f hdiff hmono)
    (one_add_cos_div_sin_le hθ0 hθhalf)

/-- Sharp `2 / (πθ)` Kuzmin–Landau bound (antitone first differences). -/
theorem kuzmin_landau_inv_bound_antitone (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2) (f : ℕ → ℝ)
    (hdiff : ∀ n < N, (k : ℝ) + θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ (k : ℝ) + 1 - θ)
    (hanti : ∀ i j, i ≤ j → j < N → f (j + 1) - f j ≤ f (i + 1) - f i) :
    ‖∑ n ∈ Finset.range N, ePhase (f n)‖ ≤ 2 / (Real.pi * θ) :=
  le_trans (kuzmin_landau_bound_antitone N hN k θ hθ0 hθhalf f hdiff hanti)
    (one_add_cos_div_sin_le hθ0 hθhalf)

/-! ## 4. Van der Corput Second-Derivative Test ($q = 2$) -/

/-- Discrete second difference `Δ²f(n) = f(n+2) - 2 f(n+1) + f(n)`. -/
def secondDiff (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f (n + 2) - 2 * f (n + 1) + f n

private lemma shifted_first_diff_eq_sum_secondDiff (f : ℕ → ℝ) (n h : ℕ) :
    (f (n + h + 1) - f (n + h)) - (f (n + 1) - f n) =
      ∑ j ∈ Finset.range h, secondDiff f (n + j) := by
  induction h with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    dsimp [secondDiff]
    have h1 : n + (m + 1) + 1 = n + m + 2 := by omega
    have h2 : n + (m + 1) = n + m + 1 := by omega
    rw [h1, h2]
    ring

private lemma weighted_harmonic_le_one_add_log (H : ℕ) (hH : 1 ≤ H) :
    ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / (H : ℝ)) / (h : ℝ) ≤ 1 + Real.log (H : ℝ) := by
  have h1 : ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / (H : ℝ)) / (h : ℝ) ≤
      ∑ h ∈ Finset.Ico 1 H, (1 : ℝ) / (h : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro h hh
    rw [Finset.mem_Ico] at hh
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : 1 - (h : ℝ) / (H : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ (h : ℝ) / (H : ℝ) := by positivity
      linarith
    exact div_le_div_of_nonneg_right hle hhpos.le
  refine le_trans h1 ?_
  by_cases hH1 : H = 1
  · subst hH1; simp
  · have hH2 : 2 ≤ H := by omega
    have hsplit : Finset.Ico 1 H = insert 1 (Finset.Icc 2 (H - 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (H - 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hlog := sum_inv_Icc_le_log (a := 1) (b := H - 1) le_rfl (by omega)
    have hlog_le : Real.log ((H - 1 : ℕ) : ℝ) ≤ Real.log (H : ℝ) := by
      apply Real.log_le_log (Nat.cast_pos.mpr (by omega))
      exact Nat.cast_le.mpr (by omega)
    simp only [Nat.cast_one, div_one, one_div] at hlog ⊢
    norm_num at hlog
    linarith

private lemma vdc_second_deriv_core (N H : ℕ) (hH : 1 ≤ H) (l L : ℝ)
    (hl : 0 < l) (hlL : l ≤ L) (hHL : (H : ℝ) * (l + L) ≤ 1) (f : ℕ → ℝ)
    (hd2 : ∀ m < N, l ≤ secondDiff f m ∧ secondDiff f m ≤ L)
    (hmono : (∀ i j, i ≤ j → j < N → secondDiff f i ≤ secondDiff f j) ∨
             (∀ i j, i ≤ j → j < N → secondDiff f j ≤ secondDiff f i)) :
    ‖∑ n ∈ Finset.range N, ePhase (f n)‖ ^ 2 ≤
      (((N + H - 1 : ℕ) : ℝ) / (H : ℝ)) *
        ((N : ℝ) + 4 * (1 + Real.log (H : ℝ)) / (Real.pi * l)) := by
  have hweyl := weyl_van_der_corput_unit_bound N H hH (fun n => ePhase (f n))
    (fun n _ => (norm_ePhase (f n)).le)
  refine le_trans hweyl ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  have hinner : ∀ h ∈ Finset.Ico 1 H,
      ‖∑ n ∈ Finset.range (N - h), ePhase (f (n + h)) * conj (ePhase (f n))‖ ≤
        2 / (Real.pi * ((h : ℝ) * l)) := by
    intro h hh
    rw [Finset.mem_Ico] at hh
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrew : ∀ n ∈ Finset.range (N - h),
        ePhase (f (n + h)) * conj (ePhase (f n)) = ePhase (f (n + h) - f n) :=
      fun n _ => (ePhase_sub (f (n + h)) (f n)).symm
    rw [Finset.sum_congr rfl hrew]
    by_cases hNh : N - h = 0
    · rw [hNh, Finset.range_zero, Finset.sum_empty, norm_zero]
      positivity
    · have hNh1 : 1 ≤ N - h := Nat.pos_of_ne_zero hNh
      have hθ0 : 0 < (h : ℝ) * l := mul_pos hhpos hl
      have hθhalf : (h : ℝ) * l ≤ 1 / 2 := by
        have hhH : (h : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (le_of_lt hh.2)
        nlinarith
      have hdiff_g : ∀ n < N - h,
          ((0 : ℤ) : ℝ) + (h : ℝ) * l ≤ (f (n + 1 + h) - f (n + 1)) - (f (n + h) - f n) ∧
          (f (n + 1 + h) - f (n + 1)) - (f (n + h) - f n) ≤ ((0 : ℤ) : ℝ) + 1 - (h : ℝ) * l := by
        intro n hn
        have hstep : (f (n + 1 + h) - f (n + 1)) - (f (n + h) - f n) =
            ∑ j ∈ Finset.range h, secondDiff f (n + j) := by
          have h1 : n + 1 + h = n + h + 1 := by omega
          rw [h1]
          have hs := shifted_first_diff_eq_sum_secondDiff f n h
          linarith
        rw [hstep]
        have hlo_sum : (h : ℝ) * l ≤ ∑ j ∈ Finset.range h, secondDiff f (n + j) := by
          calc
            (h : ℝ) * l = ∑ _j ∈ Finset.range h, l := by simp
            _ ≤ ∑ j ∈ Finset.range h, secondDiff f (n + j) :=
                Finset.sum_le_sum (fun j hj => (hd2 (n + j) (by rw [Finset.mem_range] at hj; omega)).1)
        have hhi_sum : ∑ j ∈ Finset.range h, secondDiff f (n + j) ≤ (h : ℝ) * L := by
          calc
            ∑ j ∈ Finset.range h, secondDiff f (n + j)
                ≤ ∑ _j ∈ Finset.range h, L :=
                  Finset.sum_le_sum (fun j hj => (hd2 (n + j) (by rw [Finset.mem_range] at hj; omega)).2)
            _ = (h : ℝ) * L := by simp
        have hL_le : (h : ℝ) * L ≤ 1 - (h : ℝ) * l := by
          have hhH : (h : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (le_of_lt hh.2)
          nlinarith
        simp only [Int.cast_zero, zero_add]
        exact ⟨hlo_sum, le_trans hhi_sum hL_le⟩
      have hmono_g :
          (∀ i j, i ≤ j → j < N - h →
            (f (i + 1 + h) - f (i + 1)) - (f (i + h) - f i) ≤
            (f (j + 1 + h) - f (j + 1)) - (f (j + h) - f j)) ∨
          (∀ i j, i ≤ j → j < N - h →
            (f (j + 1 + h) - f (j + 1)) - (f (j + h) - f j) ≤
            (f (i + 1 + h) - f (i + 1)) - (f (i + h) - f i)) := by
        rcases hmono with hm | ha
        · left
          intro i j hij hj
          have hi : (f (i + 1 + h) - f (i + 1)) - (f (i + h) - f i) =
              ∑ r ∈ Finset.range h, secondDiff f (i + r) := by
            have h1 : i + 1 + h = i + h + 1 := by omega
            rw [h1]; linarith [shifted_first_diff_eq_sum_secondDiff f i h]
          have hj' : (f (j + 1 + h) - f (j + 1)) - (f (j + h) - f j) =
              ∑ r ∈ Finset.range h, secondDiff f (j + r) := by
            have h1 : j + 1 + h = j + h + 1 := by omega
            rw [h1]; linarith [shifted_first_diff_eq_sum_secondDiff f j h]
          rw [hi, hj']
          exact Finset.sum_le_sum (fun r hr => hm (i + r) (j + r) (by omega) (by rw [Finset.mem_range] at hr; omega))
        · right
          intro i j hij hj
          have hi : (f (i + 1 + h) - f (i + 1)) - (f (i + h) - f i) =
              ∑ r ∈ Finset.range h, secondDiff f (i + r) := by
            have h1 : i + 1 + h = i + h + 1 := by omega
            rw [h1]; linarith [shifted_first_diff_eq_sum_secondDiff f i h]
          have hj' : (f (j + 1 + h) - f (j + 1)) - (f (j + h) - f j) =
              ∑ r ∈ Finset.range h, secondDiff f (j + r) := by
            have h1 : j + 1 + h = j + h + 1 := by omega
            rw [h1]; linarith [shifted_first_diff_eq_sum_secondDiff f j h]
          rw [hi, hj']
          exact Finset.sum_le_sum (fun r hr => ha (i + r) (j + r) (by omega) (by rw [Finset.mem_range] at hr; omega))
      exact le_trans
        (kuzmin_landau_core (N - h) hNh1 0 ((h : ℝ) * l) hθ0 hθhalf
          (fun n => f (n + h) - f n) hdiff_g hmono_g)
        (one_add_cos_div_sin_le hθ0 hθhalf)
  calc
    2 * ∑ h ∈ Finset.Ico 1 H,
        (1 - (h : ℝ) / (H : ℝ)) *
          ‖∑ n ∈ Finset.range (N - h), ePhase (f (n + h)) * conj (ePhase (f n))‖
        ≤ 2 * ∑ h ∈ Finset.Ico 1 H,
            (1 - (h : ℝ) / (H : ℝ)) * (2 / (Real.pi * ((h : ℝ) * l))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine Finset.sum_le_sum ?_
          intro h hh
          rw [Finset.mem_Ico] at hh
          have hcoeff : 0 ≤ 1 - (h : ℝ) / (H : ℝ) := by
            have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [sub_nonneg, div_le_one hHpos]
            exact Nat.cast_le.mpr (le_of_lt hh.2)
          exact mul_le_mul_of_nonneg_left (hinner h (Finset.mem_Ico.mpr hh)) hcoeff
    _ = (4 / (Real.pi * l)) * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / (H : ℝ)) / (h : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro h hh
          rw [Finset.mem_Ico] at hh
          have hhpos : (h : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hhpos, hpi, hl.ne']
          ring
    _ ≤ (4 / (Real.pi * l)) * (1 + Real.log (H : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (weighted_harmonic_le_one_add_log H hH) (by positivity)
    _ = 4 * (1 + Real.log (H : ℝ)) / (Real.pi * l) := by ring

/-- **Van der Corput second-derivative test ($q = 2$, monotone `Δ²f ∈ [l, L]`)**:
combining `weyl_van_der_corput_unit_bound` and `kuzmin_landau_inv_bound_monotone` gives
`‖∑_{n=0}^{N-1} e(f(n))‖² ≤ ((N + H - 1)/H) · (N + 4(1 + log H)/(π l))`
for every `H ≥ 1` with `H (l + L) ≤ 1`. -/
theorem vdc_second_deriv_bound_monotone (N H : ℕ) (hH : 1 ≤ H) (l L : ℝ)
    (hl : 0 < l) (hlL : l ≤ L) (hHL : (H : ℝ) * (l + L) ≤ 1) (f : ℕ → ℝ)
    (hd2 : ∀ m < N, l ≤ secondDiff f m ∧ secondDiff f m ≤ L)
    (hmono : ∀ i j, i ≤ j → j < N → secondDiff f i ≤ secondDiff f j) :
    ‖∑ n ∈ Finset.range N, ePhase (f n)‖ ^ 2 ≤
      (((N + H - 1 : ℕ) : ℝ) / (H : ℝ)) *
        ((N : ℝ) + 4 * (1 + Real.log (H : ℝ)) / (Real.pi * l)) :=
  vdc_second_deriv_core N H hH l L hl hlL hHL f hd2 (Or.inl hmono)

/-- **Van der Corput second-derivative test ($q = 2$, antitone `Δ²f ∈ [l, L]`)**:
directly applicable to reciprocal phases `f(n) = F / (n + θ_r)` (whose second difference is positive
and strictly decreasing). -/
theorem vdc_second_deriv_bound_antitone (N H : ℕ) (hH : 1 ≤ H) (l L : ℝ)
    (hl : 0 < l) (hlL : l ≤ L) (hHL : (H : ℝ) * (l + L) ≤ 1) (f : ℕ → ℝ)
    (hd2 : ∀ m < N, l ≤ secondDiff f m ∧ secondDiff f m ≤ L)
    (hanti : ∀ i j, i ≤ j → j < N → secondDiff f j ≤ secondDiff f i) :
    ‖∑ n ∈ Finset.range N, ePhase (f n)‖ ^ 2 ≤
      (((N + H - 1 : ℕ) : ℝ) / (H : ℝ)) *
        ((N : ℝ) + 4 * (1 + Real.log (H : ℝ)) / (Real.pi * l)) :=
  vdc_second_deriv_core N H hH l L hl hlL hHL f hd2 (Or.inr hanti)

/-! ## 5. Centered 3-Point Shell & $R_3(n)$ Discrete Curvature Identities -/

/-- Exact discrete second-difference identity for `R_3(n) = 6 ∑_{1 ≤ a < n} (n - a) B(a)`
(Theorem 2.11(5)): `R_3(b+1) - 2 R_3(b) + R_3(b-1) = 6 B(b)` for all `b ≥ 1`. -/
theorem R3_discrete_second_difference (B : ℕ → ℝ) (b : ℕ) (hb : 1 ≤ b) :
    let R3 : ℕ → ℝ := fun n => 6 * ∑ a ∈ Finset.Ico 1 n, ((n : ℝ) - (a : ℝ)) * B a
    R3 (b + 1) - 2 * R3 b + R3 (b - 1) = 6 * B b := by
  intro R3
  have h1 : Finset.Ico 1 (b + 1) = insert b (Finset.Ico 1 b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h2 : Finset.Ico 1 b = insert (b - 1) (Finset.Ico 1 (b - 1)) ∨ b = 1 := by
    by_cases hb1 : b = 1
    · right; exact hb1
    · left; ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  dsimp [R3]
  rw [h1, Finset.sum_insert (by simp)]
  rcases h2 with h2 | rfl
  · rw [h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hsplit :
        (∑ a ∈ Finset.Ico 1 (b - 1), (((b + 1 : ℕ) : ℝ) - (a : ℝ)) * B a) -
        2 * (∑ a ∈ Finset.Ico 1 (b - 1), ((b : ℝ) - (a : ℝ)) * B a) +
        (∑ a ∈ Finset.Ico 1 (b - 1), (((b - 1 : ℕ) : ℝ) - (a : ℝ)) * B a) = 0 := by
      have hcomb :
          (∑ a ∈ Finset.Ico 1 (b - 1), (((b + 1 : ℕ) : ℝ) - (a : ℝ)) * B a) -
          2 * (∑ a ∈ Finset.Ico 1 (b - 1), ((b : ℝ) - (a : ℝ)) * B a) +
          (∑ a ∈ Finset.Ico 1 (b - 1), (((b - 1 : ℕ) : ℝ) - (a : ℝ)) * B a) =
          ∑ a ∈ Finset.Ico 1 (b - 1),
            ((((b + 1 : ℕ) : ℝ) - (a : ℝ)) - 2 * ((b : ℝ) - (a : ℝ)) +
              (((b - 1 : ℕ) : ℝ) - (a : ℝ))) * B a := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro a _; ring
      rw [hcomb]
      refine Finset.sum_eq_zero ?_
      intro a _
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hb, Nat.cast_one]
      ring
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hb, Nat.cast_one] at hsplit ⊢
    linarith
  · simp; ring

/-- Exact centered 3-point shell expansion (Theorem 2.11(5) / Section 7):
`∑_{0 < a < b} (S₃(a, b) - S₂(a) - S₂(b) - S₂(b-a) + 2) = A₃(b) - (b - 1) S₂(b) - 2 ∑_{0 < a < b} (S₂(a) - 1)`. -/
theorem triple_shell_B_expansion (S2 : ℕ → ℝ) (S3 : ℕ → ℕ → ℝ) (b : ℕ) :
    ∑ a ∈ Finset.Ioo 0 b, (S3 a b - S2 a - S2 b - S2 (b - a) + 2) =
      (∑ a ∈ Finset.Ioo 0 b, S3 a b) - ((b - 1 : ℕ) : ℝ) * S2 b -
      2 * ∑ a ∈ Finset.Ioo 0 b, (S2 a - 1) := by
  have hrefl : ∑ a ∈ Finset.Ioo 0 b, S2 (b - a) = ∑ a ∈ Finset.Ioo 0 b, S2 a := by
    refine Finset.sum_nbij' (fun a => b - a) (fun a => b - a) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_coe, Finset.mem_Ioo] at ha ⊢; omega
    · intro a ha; simp only [Finset.mem_coe, Finset.mem_Ioo] at ha ⊢; omega
    · intro a ha; simp only [Finset.mem_coe, Finset.mem_Ioo] at ha; dsimp only; omega
    · intro a ha; simp only [Finset.mem_coe, Finset.mem_Ioo] at ha; dsimp only; omega
    · intro _ _; rfl
  have hcard : ((Finset.Ioo 0 b).card : ℝ) = ((b - 1 : ℕ) : ℝ) := by
    rw [Nat.card_Ioo]; simp
  have hexp :
      ∑ a ∈ Finset.Ioo 0 b, (S3 a b - S2 a - S2 b - S2 (b - a) + 2) =
      (∑ a ∈ Finset.Ioo 0 b, S3 a b) - (∑ a ∈ Finset.Ioo 0 b, S2 a) -
      (∑ _a ∈ Finset.Ioo 0 b, S2 b) - (∑ a ∈ Finset.Ioo 0 b, S2 (b - a)) +
      (∑ _a ∈ Finset.Ioo 0 b, (2 : ℝ)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 : ∑ a ∈ Finset.Ioo 0 b, (S2 a - 1) =
      (∑ a ∈ Finset.Ioo 0 b, S2 a) - ((b - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  rw [hexp, hrefl, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard, h2]
  ring

end SingularSeries
