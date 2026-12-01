import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! Exact endpoint statements for the v1.7.0 candidate. "Small" is
a whole-box assignment using the lower endpoint. No analytic bounds are assumed. -/

namespace SingularSeries.WallABoundaries

inductive BoxClass | small | steep | large | corner
  deriving DecidableEq, Repr

def InBoxClass (d0 star inner outer slope : ℝ) : BoxClass → Prop
  | .small  => outer ≤ d0
  | .steep  => d0 < outer ∧ slope < inner
  | .large  => d0 < outer ∧ inner ≤ slope ∧ star < outer
  | .corner => d0 < outer ∧ inner ≤ slope ∧ outer ≤ star

/-- Exhaustiveness and uniqueness; equality at each threshold belongs on its weak side. -/
theorem unique_box (d0 star inner outer slope : ℝ) :
    ∃! c, InBoxClass d0 star inner outer slope c := by
  by_cases h₀ : outer ≤ d0
  · refine ⟨.small, h₀, ?_⟩
    intro c hc
    cases c <;> simp_all [InBoxClass] <;> (try casesm* _ ∧ _) <;> linarith
  · by_cases h₁ : slope < inner
    · refine ⟨.steep, ⟨lt_of_not_ge h₀, h₁⟩, ?_⟩
      intro c hc
      cases c <;> simp_all [InBoxClass] <;> (try casesm* _ ∧ _) <;> linarith
    · by_cases h₂ : star < outer
      · refine ⟨.large, ⟨lt_of_not_ge h₀, le_of_not_gt h₁, h₂⟩, ?_⟩
        intro c hc
        cases c <;> simp_all [InBoxClass] <;> linarith
      · refine ⟨.corner, ⟨lt_of_not_ge h₀, le_of_not_gt h₁, le_of_not_gt h₂⟩, ?_⟩
        intro c hc
        cases c <;> simp_all [InBoxClass] <;> linarith

/-- Both orientations in the candidate, including the reduced outer D1' in T2. -/
theorem term1_and_swapped_term2 (d0 star d₁ d₂ d₁' : ℝ) :
    (∃! c, InBoxClass d0 star d₁ d₂ (d₂ ^ (11/20 : ℝ)) c) ∧
    (∃! c, InBoxClass d0 star d₂ d₁' (d₁' ^ (11/20 : ℝ)) c) :=
  ⟨unique_box .., unique_box ..⟩

theorem small_box_endpoint {d0 D d : ℝ} (h : D ≤ d0) (hd : d ≤ 2 * D) :
    d ≤ 2 * d0 := by linarith

/-- Raw term-small and raw box-corner overlap for a dyadic outer endpoint 8,
non-dyadic threshold 6, valid odd outer point 9 and inner endpoint 1. -/
theorem old_term_small_corner_overlap :
    (8 : ℝ) < 9 ∧ (9 : ℝ) ≤ 2 * 8 ∧ (9 : ℝ) ≤ 2 * 6 ∧
    InBoxClass 6 32 1 8 ((8 : ℝ) ^ (11/20 : ℝ)) .corner := by
  have hp : (1 : ℝ) ≤ (8 : ℝ) ^ (11/20 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, by exact ⟨by norm_num, hp, by norm_num⟩⟩

/-- A second witness whose open dyadic cells contain the distinct odd prime
terms d₁=3 and d₂=17. The thresholds here are a numerical model of the partition. -/
theorem old_prime_supported_overlap :
    Nat.Prime 3 ∧ Nat.Prime 17 ∧ (2 : ℝ) < 3 ∧ (3 : ℝ) ≤ 2 * 2 ∧
      (16 : ℝ) < 17 ∧ (17 : ℝ) ≤ 2 * 16 ∧ (17 : ℝ) ≤ 2 * 10 ∧
      InBoxClass 10 32 2 16 ((16 : ℝ) ^ (11/20 : ℝ)) .corner := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
     (by norm_num : (1/2 : ℝ) ≤ 11/20)
  rw [← Real.sqrt_eq_rpow] at h
  norm_num at h
  refine ⟨by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact ⟨by norm_num, by linarith, by norm_num⟩

/-- Ordered, distinct choices among the marked prime divisors. This count
does not itself establish the unique factorization bijection for pp'g. -/
theorem ordered_distinct_count {α : Type*} [DecidableEq α] (s : Finset α) :
    s.offDiag.card = s.card * (s.card - 1) := by
  rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]

/-- A restriction to boundary pairs can only decrease their total normalized weight. -/
theorem normalized_boundary_mass {α : Type*} [DecidableEq α]
    (s : Finset α) (t : Finset (α × α)) (h : t ⊆ s.offDiag) (hs : 2 ≤ s.card) :
    (t.card : ℝ) / ((s.card * (s.card - 1) : ℕ) : ℝ) ≤ 1 := by
  have hcard := Finset.card_le_card h
  rw [ordered_distinct_count] at hcard
  have hpos : 0 < s.card * (s.card - 1) :=
    Nat.mul_pos (by omega) (by omega)
  apply (div_le_one (by exact_mod_cast hpos)).2
  exact_mod_cast hcard

/-- Every ordered distinct pair of marked prime divisors has exactly one cofactor. -/
theorem unique_cofactor {ν p q : ℕ} (pp : p.Prime) (pq : q.Prime) (hpq : p ≠ q)
    (hp : p ∣ ν) (hq : q ∣ ν) : ∃! g : ℕ, ν = p*q*g := by
  obtain ⟨g, h⟩ := ((Nat.coprime_primes pp pq).2 hpq).mul_dvd_of_dvd_of_dvd hp hq
  exact ⟨g, h, fun _ ht => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pp.pos pq.pos) (ht.symm.trans h)⟩

/-- In the squarefree-at-marked-primes class the extracted cofactor contains neither prime. -/
theorem cofactor_unmarked {ν p q g : ℕ} (hn : ν = p*q*g)
    (hp : ¬p^2 ∣ ν) (hq : ¬q^2 ∣ ν) : (¬p ∣ g) ∧ (¬q ∣ g) := by
  constructor
  · rintro ⟨u, hu⟩
    apply hp
    exact ⟨q*u, by rw [hn, hu]; ring⟩
  · rintro ⟨u, hu⟩
    apply hq
    exact ⟨p*u, by rw [hn, hu]; ring⟩

/-- Window nonemptiness in logarithmic coordinates; j and η can be real. -/
theorem window_exponents (j η : ℝ) (hj : 1 < j) :
    (1 + η) / (2*j) < (1-η) / (2*(j-1)) ↔ 2*η*j < 1+η := by
  have h₁ : 0 < 2*j := by linarith
  have h₂ : 0 < 2*(j-1) := by linarith
  rw [div_lt_div_iff₀ h₁ h₂]
  constructor <;> intro h <;> nlinarith [h]

/-- Later j' starts a disjoint window below j, even at the closed upper endpoint. -/
theorem window_gap (j j' η : ℝ) (hj : 1 < j) (hjj : j+1 ≤ j')
    (hp : 0 < η) :
    (1-η)/(2*(j'-1)) < (1+η)/(2*j) := by
  have h₁ : 0 < 2*(j'-1) := by linarith
  have h₂ : 0 < 2*j := by linarith
  have hmono : (1+η)*(2*j) ≤ (1+η)*(2*(j'-1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [div_lt_div_iff₀ h₁ h₂]
  nlinarith [hmono, mul_pos hp (show 0 < j by linarith)]

inductive CellClass | full | empty | boundary
  deriving DecidableEq, Repr

def CellAt (L U budget : ℝ) : CellClass → Prop
  | .full => U ≤ budget
  | .empty => budget ≤ L
  | .boundary => L < budget ∧ budget < U

theorem unique_cell (L U b : ℝ) (hLU : L < U) : ∃! c, CellAt L U b c := by
  by_cases h₁ : U ≤ b
  · refine ⟨.full, h₁, ?_⟩
    intro c hc
    cases c <;> simp_all [CellAt] <;> linarith
  · by_cases h₂ : b ≤ L
    · refine ⟨.empty, h₂, ?_⟩
      intro c hc
      cases c <;> simp_all [CellAt] <;> linarith
    · refine ⟨.boundary, ⟨lt_of_not_ge h₂, lt_of_not_ge h₁⟩, ?_⟩
      intro c hc
      cases c <;> simp_all [CellAt] <;> linarith

/-- For a boundary product of two cells, all retained triples lie in the thin
shell x < c² pp'g, pp'g ≤ x. Here c=1+δ, and c>0,g>0 suffice for the implication. -/
theorem boundary_shell (P Q p q c g x : ℝ) (hP : 0 < P) (hQ : 0 < Q)
    (hp : P < p) (hq : Q < q) (hc : 0 < c) (hg : 0 < g)
    (hboundary : x < c^2 * (P*Q) * g) (hretained : p*q*g ≤ x) :
    x < c^2 * (p*q*g) ∧ p*q*g ≤ x := by
  have hprod : P*Q < p*q := mul_lt_mul_of_pos_left hq hP |>.trans
    (mul_lt_mul_of_pos_right hp (lt_trans hQ hq))
  have hmul : c^2*(P*Q)*g < c^2*(p*q)*g :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hprod (sq_pos_of_pos hc)) hg
  exact ⟨by simpa only [mul_assoc] using hboundary.trans hmul, hretained⟩


end SingularSeries.WallABoundaries
