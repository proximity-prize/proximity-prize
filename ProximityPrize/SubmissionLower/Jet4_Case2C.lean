import ProximityPrize.SubmissionLower.Jet4_Defs
import ProximityPrize.SubmissionLower.Low48BentCyclePrice
import ProximityPrize.SubmissionLower.Z6969Pack0836
import ProximityPrize.SubmissionLower.Jet4_PrimaryBank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

/-!
# Case 2C Persistent-Factor Bound for Operation Mog-6978 (`A = 179,652`, `h = 2,387`)

Proves `Koala6978.Jet4.Case2C.case2C_persistent_R_bound`: for any irreducible `R ∈ Row 4`
with `0 < (shape R).t` persistent in PR #714 (`IsPersistentPR714 R`) and any `Layer6971`
`FatEquations` `E` of order `18,873` (`Jet4_LayerHull2387`), we have
`Γ.card ≤ 194,000,000,000,000,000` (`≤ 69.79%` of `countBudget6978`).

Architecture (zero dead `Low6972`/`Z6970H2307LeadingBase`/`E6970` imports):
1. `Messages6978` incidence capacity (`46194 * card ≤ 82492 * d + 46194 ⇒ card ≤ 2 * d`).
2. `BJH3` Scale-6 5D polytope (`4 * H ≤ J ≤ B`) + `mixedDegree6` / `properCut6` / `divisorBound6`
   + exact Ehrhart `coeff 5 = (9/16) * bjhVolNum` (covers ALL persistent shapes `t ∈ {1, 2, 3}`
   uniformly with `K1_13.taylorLength = 133,672`).
3. Divisor / residual split with `indexDegree H' ≤ 6000` vs `> 6000` convex tradeoff.
4. Four strata: `singular` (`K1_13_7_1`), `divisors` (`ReducedCut` + `BJH3` + `lowerFlow` + `K1_13_6_3`),
   `curves` (`K1_13_7_5`), `isolated` (`K1_13_7_6`).
-/

namespace Koala6978.Jet4.Case2C

noncomputable section

/-! ## Section 1: `Messages6978` Incidence Capacity -/

section Incidence78

open Polynomial Finset
open P3 (K I node)
open K1_14_6 (occupancy)
open P0_10 (incidence_arithmetic)
open K1_13_6 (CurveSections SurfaceSections Pieces)
open ProximityPrize.Benchmark
open Koala6978.Jet4 (Messages6978)
open scoped BigOperators

theorem section_capacity_78 {w Γ s} (h : Messages6978 w Γ s) (d : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    46194 * Γ.card ≤ 82492 * d + 46194 := by
  apply Koala6978.Jet4.incidence79_to_78
  classical
  by_cases hm : Γ.card ≤ 1
  · omega
  let hits (γ : K) : Finset I := univ.filter fun i => (s γ).eval (node i) = w i
  let common : Finset I := univ.filter fun i => ∀ γ ∈ Γ, (s γ).eval (node i) = w i
  let nodes : Finset I := univ \ common
  have common_le (γ : K) (hγ : γ ∈ Γ) : common ⊆ hits γ := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2 γ hγ⟩
  have hit_count (γ : K) (hγ : γ ∈ Γ) : 179643 ≤ (hits γ).card := by
    obtain ⟨T, hT, ht⟩ := h.hits γ hγ
    exact hT.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ht i hi⟩)
  have pair_count (a : K) (ha : a ∈ Γ) (b : K) (hb : b ∈ Γ) (hab : a ≠ b) :
      (hits a ∩ hits b).card ≤ 133415 := by
    let P := s a - s b
    have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (h.distinct ha hb eq)
    refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective
      P hp _ ?_).trans ((natDegree_sub_le _ _).trans (max_le (h.degree79 a ha) (h.degree79 b hb)))
    intro i hi
    rw [eval_sub, (mem_filter.mp (mem_inter.mp hi).1).2, (mem_filter.mp (mem_inter.mp hi).2).2,
      sub_self]
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < Γ.card)
  have hcommon : common.card ≤ 133415 :=
    (card_le_card (subset_inter (common_le a ha) (common_le b hb))).trans
      (pair_count a ha b hb hab)
  let x := 179643 - common.card
  let t := 133415 - common.card
  have ht : t = x - 46228 := by dsimp [t, x]; omega
  have hx : 46228 ≤ x := by dsimp [x]; omega
  have hnodes : nodes.card = x + 82501 := by
    rw [card_sdiff_of_subset (subset_univ common), card_univ, IRSProfile.card_index]
    dsimp [x]
    omega
  have exists_trim (γ : K) :
      ∃ T : Finset I, γ ∈ Γ → T ⊆ hits γ \ common ∧ T.card = x := by
    by_cases hγ : γ ∈ Γ
    · have hc := hit_count γ hγ
      have hd : x ≤ (hits γ \ common).card := by
        rw [card_sdiff_of_subset (common_le γ hγ)]
        dsimp [x]
        omega
      obtain ⟨T, hT, hcT⟩ := exists_subset_card_eq hd
      exact ⟨T, fun _ => ⟨hT, hcT⟩⟩
    · exact ⟨∅, fun h => (hγ h).elim⟩
  choose T hT using exists_trim
  have into_nodes (γ : K) (hγ : γ ∈ Γ) : T γ ⊆ nodes := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp ((hT γ hγ).1 hi)).2⟩
  have overlap (a : K) (ha : a ∈ Γ) (b : K) (hb : b ∈ Γ) (hab : a ≠ b) :
      (T a ∩ T b).card ≤ t := by
    have cover : (T a ∩ T b) ∪ common ⊆ hits a ∩ hits b := by
      intro i hi
      rcases mem_union.mp hi with ht' | hc
      · exact mem_inter.mpr ⟨(mem_sdiff.mp ((hT a ha).1 (mem_inter.mp ht').1)).1,
          (mem_sdiff.mp ((hT b hb).1 (mem_inter.mp ht').2)).1⟩
      · exact mem_inter.mpr ⟨common_le a ha hc, common_le b hb hc⟩
    have disj : Disjoint (T a ∩ T b) common := disjoint_left.mpr fun i hi hi' =>
      (mem_sdiff.mp (into_nodes a ha (mem_inter.mp hi).1)).2 hi'
    have hc := (card_le_card cover).trans (pair_count a ha b hb hab)
    rw [card_union_of_disjoint disj] at hc
    dsimp [t]
    omega
  have occ_le (i : I) (hi : i ∈ nodes) :
      (Γ.filter fun γ => i ∈ T γ).card ≤ d := by
    have proper : ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i := by
      by_contra! hc
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, hc⟩)
    refine (card_le_card ?_).trans (hsection i proper)
    intro γ hγ
    obtain ⟨hγ, hi⟩ := mem_filter.mp hγ
    exact mem_filter.mpr ⟨hγ, (mem_filter.mp (mem_sdiff.mp ((hT γ hγ).1 hi)).1).2⟩
  obtain ⟨sec, first⟩ := occupancy Γ nodes T x t d
    (fun γ hγ => ⟨into_nodes γ hγ, (hT γ hγ).2⟩) overlap occ_le
  rw [hnodes, ht] at sec
  rw [hnodes] at first
  exact incidence_arithmetic 82501 _ _ 46228 _ (by omega) (by decide) hx (by decide) sec first

theorem curve_capacity_78 {w Γ s d} (h : Messages6978 w Γ s) (hc : CurveSections Γ s d) :
    46194 * Γ.card ≤ 82492 * d + 46194 :=
  section_capacity_78 h d (fun i => hc (node i) (w i))

theorem curve_capacity_integral_78 {w Γ s d} (h : Messages6978 w Γ s)
    (hc : CurveSections Γ s d) (hd : 0 < d) : Γ.card ≤ 2 * d := by
  have := curve_capacity_78 h hc
  omega

theorem pieces_curve_capacity_78 {w Γ s} (C : Pieces Γ) (h : Messages6978 w Γ s)
    (hc : C.curves s) : 46194 * C.union.card ≤ 82492 * C.total + 46194 * C.n := by
  classical
  have hc' (i : Fin C.n) := curve_capacity_78 (h.mono (C.subset i)) (hc i)
  calc
    _ ≤ 46194 * ∑ i, (C.piece i).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i, 46194 * (C.piece i).card := by rw [mul_sum]
    _ ≤ ∑ i : Fin C.n, (82492 * C.degree i + 46194) := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, sum_add_distrib, mul_sum, Nat.mul_comm]

theorem pieces_curve_capacity_integral_78 {w Γ s} (C : Pieces Γ) (h : Messages6978 w Γ s)
    (hc : C.curves s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 2 * C.total := by
  classical
  have hc' (i : Fin C.n) := curve_capacity_integral_78 (h.mono (C.subset i)) (hc i) (hd i)
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i : Fin C.n, 2 * C.degree i := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, mul_sum]

theorem surface_capacity_78 {w Γ s d} (h : Messages6978 w Γ s)
    (hs : SurfaceSections Γ s d) (hd : 0 < d) : Γ.card ≤ 4 * d := by
  classical
  have hsection (i : I) (hi : ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) :
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ 2 * d := by
    obtain ⟨C, hC, hc, hpos, hdeg⟩ := hs (node i) (w i) hi
    have hH := h.mono (filter_subset (fun γ => (s γ).eval (node i) = w i) Γ)
    exact (card_le_card hC).trans ((pieces_curve_capacity_integral_78 C hH hc hpos).trans
      (Nat.mul_le_mul_left 2 hdeg))
  have := section_capacity_78 h (2 * d) hsection
  omega

theorem pieces_surface_capacity_78 {w Γ s} (C : Pieces Γ) (h : Messages6978 w Γ s)
    (hc : C.surfaces s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 4 * C.total := by
  classical
  have hc' (i : Fin C.n) := surface_capacity_78 (h.mono (C.subset i)) (hc i) (hd i)
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i : Fin C.n, 4 * C.degree i := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, mul_sum]

end Incidence78

/-! ## Section 2: `IsPersistentPR714` Definition -/

/-- Exact maximum total degree `b` of a persistent `Row 4` factor in unmodified PR #714
    (`ExpandedWidePrimary6970` at `A = 179,652`, `D = 133,458`, `layerNeed = 17,381,408,813,923`)
    as a function of `j = indexDegree R`. -/
def maxPersistentB : ℕ → ℕ
  | 3 => 38
  | 4 => 35
  | 5 => 32
  | 6 => 29
  | 7 => 25
  | 8 => 21
  | 9 => 15
  | 10 => 7
  | _ => 0

/-- Persistence predicate for an irreducible `Row 4` factor `R` coming from unmodified PR #714
    (`ExpandedWidePrimary6970` at `A = 179,652`, `D = 133,458`):
    - shape `(b, j, t)` lies in the exact PR #714 persistence envelope (`1 ≤ t ≤ 3`, `3t ≤ j ≤ 10`,
      `b ≤ maxPersistentB j`), and
    - `x`-degree of every coefficient of `R` is bounded by `538,956,000` (immediately discharged
      from `R ∣ Q` for any nonzero `Q` in `ExpandedWidePrimary6970.primary_family 179652 133458`,
      which has `TrueWeightLE 133458 Q (3000 * 179652 - 1)`). -/
def IsPersistentPR714 (R : K1_13.Row 4) : Prop :=
  let s := K1_13.shape R
  1 ≤ s.t ∧ s.t ≤ 3 ∧ 3 * s.t ≤ s.j ∧ s.j ≤ 10 ∧ s.b ≤ maxPersistentB s.j ∧
    ∀ m ∈ R.support, (R.coeff m).natDegree ≤ 538956000

/-! ## Section 3: `BJH3` Scale-6 5D Polytope, Exact Ehrhart `coeff 5`, & `properCut6` -/

section BJH3

open Finset Polynomial MvPolynomial
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE OfDim LengthAt Component sectionIdeal)
open K1_13_6_2_4_1 (Grade Form unitGrade positiveDiagonal squarefree
  piece slotWeight gradedHilbert Represents line line_coeff cube_extract
  forms_of_counts homogeneous_cut_exact backwardDiff previous eq_sub_previous
  backwardDiff_degree_le previous_degree_le backwardDiff_coeff_squarefree
  previous_coeff squarefree_degree squarefree_apply TopNonnegative homogeneous_colon regular_colon)
open K1_13_6_2_4_3 (monomial_hilbert_count)
open Low48BentCycle (Family mixedDegree mixedDegree_eq mixedDegree_nonneg cycleComparison
  Generator SlotRing slot taggedMap gradedIdeal gradedIdeal_homogeneous
  mem_gradedIdeal_of_grade diagonalExponents diagonalIdeal diagonal_hilbert
  gradedIdeal_degree_le diagonal_unit diagonal_sum diagonal_nsmul grade_sum coeff_congr)
open scoped BigOperators Pointwise

abbrev BJHCap := ℕ × ℕ × ℕ

def bjhAdd (a b : BJHCap) : BJHCap := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def bjhScale (n : ℕ) (a : BJHCap) : BJHCap := (n * a.1, n * a.2.1, n * a.2.2)

def bjhSum {ι : Type*} (s : Finset ι) (a : ι → BJHCap) : BJHCap :=
  (∑ i ∈ s, (a i).1, ∑ i ∈ s, (a i).2.1, ∑ i ∈ s, (a i).2.2)

def Chamber3 (a : BJHCap) : Prop := 4 * a.2.2 ≤ a.2.1 ∧ a.2.1 ≤ a.1

def Allowed3 (a : BJHCap) (m : Exponent) : Prop :=
  m 0 + m 1 + m 2 + m 3 + m 4 ≤ a.1 ∧
  m 1 + 2 * m 2 + 3 * m 3 + 4 * m 4 ≤ a.2.1 ∧
  m 4 ≤ a.2.2

def latticePoints6 (a : BJHCap) : Set Exponent := {m | Allowed3 (bjhScale 6 a) m}

theorem coords6 (a : BJHCap) (m : Exponent) : m ∈ latticePoints6 a ↔
    m 0 + m 1 + m 2 + m 3 + m 4 ≤ 6 * a.1 ∧
    m 1 + 2 * m 2 + 3 * m 3 + 4 * m 4 ≤ 6 * a.2.1 ∧
    m 4 ≤ 6 * a.2.2 := Iff.rfl

theorem finite6 (a : BJHCap) : (latticePoints6 a).Finite := by
  refine (Finsupp.finite_of_degree_le (6 * a.1)).subset ?_
  intro m hm
  rw [Set.mem_ofPred_eq, Finsupp.degree_eq_sum, Fin.sum_univ_five]
  exact ((coords6 a m).mp hm).1

instance (a : BJHCap) : Finite (latticePoints6 a) := (finite6 a).to_subtype

theorem zero_mem6 (a : BJHCap) : 0 ∈ latticePoints6 a := by simp [coords6]

theorem chamber3_scale {a : BJHCap} (ha : Chamber3 a) (n : ℕ) : Chamber3 (bjhScale n a) := by
  refine ⟨?_, Nat.mul_le_mul_left n ha.2⟩
  simpa only [bjhScale, ← Nat.mul_left_comm n 4] using Nat.mul_le_mul_left n ha.1

theorem chamber3_sum {ι : Type*} (s : Finset ι) (a : ι → BJHCap)
    (ha : ∀ i ∈ s, Chamber3 (a i)) : Chamber3 (bjhSum s a) := by
  refine ⟨?_, Finset.sum_le_sum (fun i hi => (ha i hi).2)⟩
  exact (Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum (fun i hi => (ha i hi).1))

theorem lattice_add6 {a b : BJHCap} (ha : Chamber3 a) (hb : Chamber3 b) :
    latticePoints6 a + latticePoints6 b = latticePoints6 (bjhAdd a b) := by
  ext m
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp only [coords6, bjhAdd, Finsupp.add_apply] at *
    omega
  · intro hm
    obtain ⟨haH, haJ⟩ := ha
    obtain ⟨hbH, hbJ⟩ := hb
    simp only [coords6, bjhAdd] at hm
    obtain ⟨hmB, hmJ, hmH⟩ := hm
    let x4 := min (m 4) (6 * a.2.2)
    let y4 := m 4 - x4
    have h4 : x4 + y4 = m 4 ∧ x4 ≤ 6 * a.2.2 ∧ y4 ≤ 6 * b.2.2 := by dsimp [x4, y4]; omega
    let ja := 6 * a.2.1 - 4 * x4
    let jb := 6 * b.2.1 - 4 * y4
    have hj : ja + 4 * x4 = 6 * a.2.1 ∧ jb + 4 * y4 = 6 * b.2.1 := by dsimp [ja, jb]; omega
    have h6 : 6 ∣ ja ∨ 6 ∣ jb := by
      by_cases hlt : m 4 < 6 * a.2.2
      · right
        have hy0 : y4 = 0 := by dsimp [x4, y4]; omega
        exact ⟨b.2.1, by dsimp [jb]; omega⟩
      · left
        have hx0 : x4 = 6 * a.2.2 := by dsimp [x4]; omega
        exact ⟨a.2.1 - 4 * a.2.2, by dsimp [ja]; omega⟩
    let x3₀ := min (m 3) (ja / 3)
    let y3₀ := m 3 - x3₀
    have h3₀ : x3₀ + y3₀ = m 3 ∧ 3 * x3₀ ≤ ja ∧ 3 * y3₀ ≤ jb := by
      dsimp [x3₀, y3₀]
      rcases h6 with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
    let ra₀ := ja - 3 * x3₀
    let rb₀ := jb - 3 * y3₀
    let shift : Bool := (ra₀ % 2 == 1) && (rb₀ % 2 == 1)
    let x3 := if shift then x3₀ - 1 else x3₀
    let y3 := if shift then y3₀ + 1 else y3₀
    have h3 : x3 + y3 = m 3 ∧ 3 * x3 ≤ ja ∧ 3 * y3 ≤ jb ∧
        ((ja - 3 * x3) % 2 = 0 ∨ (jb - 3 * y3) % 2 = 0) := by
      by_cases hs : ra₀ % 2 = 1 ∧ rb₀ % 2 = 1
      · have hsh : shift = true := by simp [shift, hs.1, hs.2]
        have hx1 : 1 ≤ x3₀ := by dsimp [ra₀, ja] at hs; omega
        have hy1 : 1 ≤ y3₀ := by dsimp [rb₀, jb] at hs; omega
        have hrb3 : 3 ≤ rb₀ := by
          have hxcap : x3₀ = ja / 3 := by dsimp [x3₀, y3₀] at hy1 ⊢; omega
          have hnot6a : ¬ 6 ∣ ja := by
            rintro ⟨k, hk⟩
            dsimp [ra₀] at hs
            omega
          obtain ⟨k, hk⟩ := h6.resolve_left hnot6a
          dsimp [rb₀] at hs ⊢
          omega
        simp only [x3, y3, hsh]
        dsimp [ra₀, rb₀] at hs hrb3 ⊢
        omega
      · have hsh : shift = false := by
          simp only [shift, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases h1 : ra₀ % 2 = 1
          · exact Or.inr (fun h2 => hs ⟨h1, h2⟩)
          · exact Or.inl h1
        simp only [x3, y3, hsh]
        dsimp [ra₀, rb₀] at hs ⊢
        omega
    let ra := ja - 3 * x3
    let rb := jb - 3 * y3
    let x2 := min (m 2) (ra / 2)
    let y2 := m 2 - x2
    have h2 : x2 + y2 = m 2 ∧ 2 * x2 ≤ ra ∧ 2 * y2 ≤ rb := by
      dsimp [x2, y2, ra, rb]
      rcases h3.2.2.2 with he | he <;> omega
    let x1 := min (m 1) (ra - 2 * x2)
    let y1 := m 1 - x1
    have h1 : x1 + y1 = m 1 ∧ x1 + 2 * x2 ≤ ra ∧ y1 + 2 * y2 ≤ rb := by
      dsimp [x1, y1, ra, rb]
      omega
    let x0 := min (m 0) (6 * a.1 - (x1 + x2 + x3 + x4))
    let y0 := m 0 - x0
    have h0 : x0 + y0 = m 0 ∧ x0 + x1 + x2 + x3 + x4 ≤ 6 * a.1 ∧
        y0 + y1 + y2 + y3 + y4 ≤ 6 * b.1 := by
      dsimp [x0, y0]
      omega
    let v : Exponent := Finsupp.equivFunOnFinite.symm ![x0, x1, x2, x3, x4]
    let v' : Exponent := Finsupp.equivFunOnFinite.symm ![y0, y1, y2, y3, y4]
    refine ⟨v, (coords6 a v).mpr ?_, v', (coords6 b v').mpr ?_, ?_⟩
    · change x0 + x1 + x2 + x3 + x4 ≤ 6 * a.1 ∧
        x1 + 2 * x2 + 3 * x3 + 4 * x4 ≤ 6 * a.2.1 ∧ x4 ≤ 6 * a.2.2
      omega
    · change y0 + y1 + y2 + y3 + y4 ≤ 6 * b.1 ∧
        y1 + 2 * y2 + 3 * y3 + 4 * y4 ≤ 6 * b.2.1 ∧ y4 ≤ 6 * b.2.2
      omega
    · ext i
      fin_cases i
      · exact h0.1
      · exact h1.1
      · exact h2.1
      · exact h3.1
      · exact h4.1

theorem lattice_zero6 : latticePoints6 (0, 0, 0) = 0 := by
  ext m
  simp only [coords6, Nat.mul_zero, Set.mem_zero]
  constructor
  · rintro ⟨hm, _, _⟩
    ext i
    simp only [Finsupp.zero_apply]
    fin_cases i
    · change m 0 = 0; omega
    · change m 1 = 0; omega
    · change m 2 = 0; omega
    · change m 3 = 0; omega
    · change m 4 = 0; omega
  · rintro rfl
    simp

theorem lattice_scale6 (a : BJHCap) (ha : Chamber3 a) (n : ℕ) :
    n • latticePoints6 a = latticePoints6 (bjhScale n a) := by
  induction n with
  | zero => simpa [bjhScale] using lattice_zero6.symm
  | succ n ih =>
    rw [succ_nsmul, ih, lattice_add6 (chamber3_scale ha n) ha]
    rcases a with ⟨B, J, H⟩
    simp [bjhAdd, bjhScale, Nat.succ_mul]

theorem lattice_sum6 {ι : Type*} (s : Finset ι) (a : ι → BJHCap)
    (ha : ∀ i ∈ s, Chamber3 (a i)) :
    (∑ i ∈ s, latticePoints6 (a i)) = latticePoints6 (bjhSum s a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [bjhSum] using lattice_zero6.symm
  | insert i s hi ih =>
    have hs (j : ι) (hj : j ∈ s) : Chamber3 (a j) := ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, ih hs,
      lattice_add6 (ha i (Finset.mem_insert_self i s)) (chamber3_sum s a hs)]
    simp [bjhAdd, bjhSum, Finset.sum_insert hi]

/-! ### Exact Scale-6 Ehrhart Polynomial & `ambient_coeff6` -/

private def slice2Even (u r : ℚ) : ℚ := (u + 2) ^ 2 * (2 * r - u + 2) / 8
private def slice2Odd (u r : ℚ) : ℚ := (u + 1) * (u + 3) * (2 * r - u + 2) / 8

private theorem sum_x1_le (m1 r : ℕ) (hm : m1 ≤ r) :
    (∑ x1 ∈ range (m1 + 1), ((r - x1 + 1 : ℕ) : ℚ)) =
      ((m1 : ℚ) + 1) * (2 * (r : ℚ) + 2 - (m1 : ℚ)) / 2 := by
  induction m1 with
  | zero => simp; ring
  | succ k ih =>
    rw [sum_range_succ, ih (by omega)]
    have hsub : k + 1 ≤ r := hm
    push_cast [Nat.cast_sub hsub]
    ring

private theorem slice2_even_eq (k r : ℕ) (hr : 2 * k ≤ r) :
    (∑ x2 ∈ range (k + 1), ∑ x1 ∈ range (2 * k - 2 * x2 + 1),
      ((r - x2 - x1 + 1 : ℕ) : ℚ)) = slice2Even (2 * k : ℕ) r := by
  have hinner (x2 : ℕ) (hx : x2 ∈ range (k + 1)) :
      (∑ x1 ∈ range (2 * k - 2 * x2 + 1), ((r - x2 - x1 + 1 : ℕ) : ℚ)) =
        ((2 * (k : ℚ) - 2 * (x2 : ℚ) + 1) * (2 * (r : ℚ) - 2 * (k : ℚ) + 2)) / 2 := by
    have hx' : x2 ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hx)
    rw [sum_x1_le (2 * k - 2 * x2) (r - x2) (by omega)]
    have h1 : 2 * x2 ≤ 2 * k := by omega
    have h2 : x2 ≤ r := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    ring
  rw [sum_congr rfl hinner]
  have hsum : ∀ n : ℕ, (∑ x2 ∈ range n, (2 * (k : ℚ) - 2 * (x2 : ℚ) + 1)) =
      (n : ℚ) * (2 * (k : ℚ) + 2 - (n : ℚ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hpull : (∑ x2 ∈ range (k + 1),
      ((2 * (k : ℚ) - 2 * (x2 : ℚ) + 1) * (2 * (r : ℚ) - 2 * (k : ℚ) + 2)) / 2) =
      (∑ x2 ∈ range (k + 1), (2 * (k : ℚ) - 2 * (x2 : ℚ) + 1)) *
        (2 * (r : ℚ) - 2 * (k : ℚ) + 2) / 2 := by
    rw [← sum_div, ← sum_mul]
  rw [hpull, hsum (k + 1)]
  unfold slice2Even
  push_cast
  ring

private theorem slice2_odd_eq (k r : ℕ) (hr : 2 * k + 1 ≤ r) :
    (∑ x2 ∈ range (k + 1), ∑ x1 ∈ range (2 * k + 1 - 2 * x2 + 1),
      ((r - x2 - x1 + 1 : ℕ) : ℚ)) = slice2Odd (2 * k + 1 : ℕ) r := by
  have hinner (x2 : ℕ) (hx : x2 ∈ range (k + 1)) :
      (∑ x1 ∈ range (2 * k + 1 - 2 * x2 + 1), ((r - x2 - x1 + 1 : ℕ) : ℚ)) =
        ((2 * (k : ℚ) - 2 * (x2 : ℚ) + 2) * (2 * (r : ℚ) - 2 * (k : ℚ) + 1)) / 2 := by
    have hx' : x2 ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hx)
    rw [sum_x1_le (2 * k + 1 - 2 * x2) (r - x2) (by omega)]
    have h1 : 2 * x2 ≤ 2 * k + 1 := by omega
    have h2 : x2 ≤ r := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    ring
  rw [sum_congr rfl hinner]
  have hsum : ∀ n : ℕ, (∑ x2 ∈ range n, (2 * (k : ℚ) - 2 * (x2 : ℚ) + 2)) =
      (n : ℚ) * (2 * (k : ℚ) + 3 - (n : ℚ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hpull : (∑ x2 ∈ range (k + 1),
      ((2 * (k : ℚ) - 2 * (x2 : ℚ) + 2) * (2 * (r : ℚ) - 2 * (k : ℚ) + 1)) / 2) =
      (∑ x2 ∈ range (k + 1), (2 * (k : ℚ) - 2 * (x2 : ℚ) + 2)) *
        (2 * (r : ℚ) - 2 * (k : ℚ) + 1) / 2 := by
    rw [← sum_div, ← sum_mul]
  rw [hpull, hsum (k + 1)]
  unfold slice2Odd
  push_cast
  ring

private def pairSlice (J1 B1 z : ℚ) : ℚ :=
  slice2Even (J1 - 6 * z) (B1 - 2 * z) + slice2Odd (J1 - 6 * z - 3) (B1 - 2 * z - 1)

private def sumPairSlice (J1 B1 M : ℚ) : ℚ :=
  -3 * B1 * J1 * M ^ 2 + (1 / 2 : ℚ) * B1 * J1 ^ 2 * M + 6 * B1 * M ^ 3 - 5 * J1 * M ^ 3 +
    (7 / 4 : ℚ) * J1 ^ 2 * M ^ 2 - (1 / 4 : ℚ) * J1 ^ 3 * M + (9 / 2 : ℚ) * M ^ 4 +
    (7 / 2 : ℚ) * B1 * J1 * M - (21 / 2 : ℚ) * B1 * M ^ 2 + (19 / 4 : ℚ) * J1 * M ^ 2 -
    (11 / 8 : ℚ) * J1 ^ 2 * M - (5 / 2 : ℚ) * M ^ 3 + (11 / 2 : ℚ) * B1 * M -
    (11 / 2 : ℚ) * M ^ 2 + (9 / 2 : ℚ) * M

private theorem sum_pairSlice_eq (J1 B1 : ℚ) (M : ℕ) :
    (∑ z ∈ range M, pairSlice J1 B1 z) = sumPairSlice J1 B1 M := by
  induction M with
  | zero => simp [sumPairSlice]
  | succ M ih =>
    rw [sum_range_succ, ih]
    push_cast
    unfold sumPairSlice pairSlice slice2Even slice2Odd
    ring

private def slice3Rem0 (B J q : ℚ) : ℚ :=
  let B1 := 6 * B - 3 * q
  let J1 := 6 * J - 12 * q
  let K := J - 2 * q
  sumPairSlice J1 B1 K + slice2Even 0 (B1 - 2 * K)

private def slice3Rem1 (B J q : ℚ) : ℚ :=
  let B1 := 6 * B - 3 * q - 1
  let J1 := 6 * J - 12 * q - 4
  let K := J - 2 * q
  sumPairSlice J1 B1 (K - 1) + slice2Even 2 (B1 - 2 * (K - 1))

private def slice3Rem2 (B J q : ℚ) : ℚ :=
  let B1 := 6 * B - 3 * q - 2
  let J1 := 6 * J - 12 * q - 8
  let K := J - 2 * q
  sumPairSlice J1 B1 (K - 1)

private def block3Poly (B J q : ℚ) : ℚ :=
  1296 * B * J * q ^ 2 - 648 * B * J ^ 2 * q + 108 * B * J ^ 3 - 864 * B * q ^ 3 +
    936 * J * q ^ 3 - 864 * J ^ 2 * q ^ 2 + 342 * J ^ 3 * q - (99 / 2 : ℚ) * J ^ 4 -
    360 * q ^ 4 + 108 * B * J * q - 27 * B * J ^ 2 - 108 * B * q ^ 2 + 468 * J * q ^ 2 -
    (495 / 2 : ℚ) * J ^ 2 * q + (87 / 2 : ℚ) * J ^ 3 - 294 * q ^ 3 + 87 * B * J -
    174 * B * q + (449 / 2 : ℚ) * J * q - 67 * J ^ 2 - 181 * q ^ 2 - 6 * B + 31 * J -
    59 * q - 4

private theorem block3Poly_eq_sum (B J q : ℚ) :
    slice3Rem0 B J q + slice3Rem1 B J q + slice3Rem2 B J q = block3Poly B J q := by
  unfold slice3Rem0 slice3Rem1 slice3Rem2 sumPairSlice slice2Even block3Poly
  ring

private def sumBlock3Poly (B J N : ℚ) : ℚ :=
  432 * B * J * N ^ 3 - 324 * B * J ^ 2 * N ^ 2 + 108 * B * J ^ 3 * N - 216 * B * N ^ 4 +
    234 * J * N ^ 4 - 288 * J ^ 2 * N ^ 3 + 171 * J ^ 3 * N ^ 2 - (99 / 2 : ℚ) * J ^ 4 * N -
    72 * N ^ 5 - 594 * B * J * N ^ 2 + 297 * B * J ^ 2 * N + 396 * B * N ^ 3 -
    312 * J * N ^ 3 + (1233 / 4 : ℚ) * J ^ 2 * N ^ 2 - (255 / 2 : ℚ) * J ^ 3 * N +
    (213 / 2 : ℚ) * N ^ 4 + 249 * B * J * N - 249 * B * N ^ 2 + (449 / 4 : ℚ) * J * N ^ 2 -
    (349 / 4 : ℚ) * J ^ 2 * N - (100 / 3 : ℚ) * N ^ 3 + 63 * B * N - (13 / 4 : ℚ) * J * N -
    (25 / 2 : ℚ) * N ^ 2 + (22 / 3 : ℚ) * N

private theorem sum_block3_eq (B J : ℚ) (N : ℕ) :
    (∑ q ∈ range N, block3Poly B J q) = sumBlock3Poly B J N := by
  induction N with
  | zero => simp [sumBlock3Poly]
  | succ N ih =>
    rw [sum_range_succ, ih]
    push_cast
    unfold block3Poly sumBlock3Poly
    ring

private def totalCountPoly (B J H : ℚ) : ℚ :=
  216 * B * H * J ^ 3 - 1296 * B * H ^ 2 * J ^ 2 + 3456 * B * H ^ 3 * J - 3456 * B * H ^ 4 -
    99 * H * J ^ 4 + 684 * H ^ 2 * J ^ 3 - 2304 * H ^ 3 * J ^ 2 + 3744 * H ^ 4 * J -
    2304 * H ^ 5 + 162 * B * H * J ^ 2 - 648 * B * H ^ 2 * J + 864 * B * H ^ 3 +
    36 * B * J ^ 3 - 27 * H * J ^ 3 + 81 * H ^ 2 * J ^ 2 - 216 * H ^ 4 -
    (33 / 2 : ℚ) * J ^ 4 - 6 * B * H * J + 12 * B * H ^ 2 + 63 * B * J ^ 2 +
    (89 / 2 : ℚ) * H * J ^ 2 - 175 * H ^ 2 * J + (688 / 3 : ℚ) * H ^ 3 -
    (47 / 2 : ℚ) * J ^ 3 - 6 * B * H + 33 * B * J + (9 / 2 : ℚ) * H * J - 6 * H ^ 2 -
    (11 / 2 : ℚ) * J ^ 2 + 6 * B - (4 / 3 : ℚ) * H + (5 / 2 : ℚ) * J + 1

private theorem totalCountPoly_eq_sum (B J H : ℚ) :
    sumBlock3Poly B J (2 * H) + slice3Rem0 B J (2 * H) = totalCountPoly B J H := by
  unfold sumBlock3Poly slice3Rem0 sumPairSlice slice2Even totalCountPoly
  ring

private theorem sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    (∑ i ∈ range (2 * m), f i) = ∑ z ∈ range m, (f (2 * z) + f (2 * z + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

private theorem sum_range_three_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    (∑ i ∈ range (3 * m), f i) = ∑ q ∈ range m, (f (3 * q) + f (3 * q + 1) + f (3 * q + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 2 + 1 by omega, sum_range_succ,
      show 3 * m + 2 = 3 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    simp only [add_assoc]

private theorem slice3_sum_nat (J1 B1 : ℕ) (hJB : J1 ≤ B1) (heven : J1 % 2 = 0) :
    (∑ x3 ∈ range (J1 / 3 + 1),
      ∑ x2 ∈ range ((J1 - 3 * x3) / 2 + 1),
      ∑ x1 ∈ range (J1 - 3 * x3 - 2 * x2 + 1),
        ((B1 - x3 - x2 - x1 + 1 : ℕ) : ℚ)) =
      ∑ x3 ∈ range (J1 / 3 + 1),
        if x3 % 2 = 0 then slice2Even (J1 - 3 * x3 : ℕ) (B1 - x3 : ℕ)
        else slice2Odd (J1 - 3 * x3 : ℕ) (B1 - x3 : ℕ) := by
  apply sum_congr rfl
  intro x3 hx3
  have hx3' : 3 * x3 ≤ J1 := by have := mem_range.mp hx3; omega
  by_cases hp : x3 % 2 = 0
  · rw [ite_eq_left hp]
    let k := (J1 - 3 * x3) / 2
    have hk : 2 * k = J1 - 3 * x3 := by dsimp [k]; omega
    have hsub := slice2_even_eq k (B1 - x3) (by omega)
    rw [hk] at hsub
    simpa only [k, hk, Nat.sub_sub] using hsub
  · rw [ite_eq_right hp]
    let k := (J1 - 3 * x3) / 2
    have hk : 2 * k + 1 = J1 - 3 * x3 := by dsimp [k]; omega
    have hsub := slice2_odd_eq k (B1 - x3) (by omega)
    rw [hk] at hsub
    simpa only [k, hk, Nat.sub_sub] using hsub

private theorem slice3_rem0_eq (B J q : ℕ) (hJB : J ≤ B) (hq : 2 * q ≤ J) :
    (∑ x3 ∈ range ((6 * J - 12 * q) / 3 + 1),
      ∑ x2 ∈ range ((6 * J - 12 * q - 3 * x3) / 2 + 1),
      ∑ x1 ∈ range (6 * J - 12 * q - 3 * x3 - 2 * x2 + 1),
        ((6 * B - 3 * q - x3 - x2 - x1 + 1 : ℕ) : ℚ)) = slice3Rem0 B J q := by
  let J1 := 6 * J - 12 * q
  let B1 := 6 * B - 3 * q
  let K := J - 2 * q
  rw [slice3_sum_nat J1 B1 (by dsimp [J1, B1]; omega) (by dsimp [J1]; omega)]
  have hdiv : J1 / 3 = 2 * K := by dsimp [J1, K]; omega
  rw [hdiv, sum_range_succ, sum_range_two_mul]
  have hlast : (if (2 * K) % 2 = 0 then slice2Even (J1 - 3 * (2 * K) : ℕ) (B1 - 2 * K : ℕ)
      else slice2Odd (J1 - 3 * (2 * K) : ℕ) (B1 - 2 * K : ℕ)) =
      slice2Even 0 (6 * (B : ℚ) - 3 * (q : ℚ) - 2 * ((J : ℚ) - 2 * (q : ℚ))) := by
    rw [ite_eq_left (by omega)]
    have h0 : J1 - 3 * (2 * K) = 0 := by dsimp [J1, K]; omega
    rw [h0]
    have hB1 : 2 * K ≤ B1 := by dsimp [B1, K]; omega
    have hqB : 3 * q ≤ 6 * B := by omega
    unfold slice2Even
    push_cast [Nat.cast_sub hB1, B1, K, Nat.cast_sub hqB, Nat.cast_sub hq]
    ring
  have hpair (z : ℕ) (hz : z ∈ range K) :
      (if (2 * z) % 2 = 0 then slice2Even (J1 - 3 * (2 * z) : ℕ) (B1 - 2 * z : ℕ)
        else slice2Odd (J1 - 3 * (2 * z) : ℕ) (B1 - 2 * z : ℕ)) +
      (if (2 * z + 1) % 2 = 0 then slice2Even (J1 - 3 * (2 * z + 1) : ℕ) (B1 - (2 * z + 1) : ℕ)
        else slice2Odd (J1 - 3 * (2 * z + 1) : ℕ) (B1 - (2 * z + 1) : ℕ)) =
      pairSlice (6 * (J : ℚ) - 12 * (q : ℚ)) (6 * (B : ℚ) - 3 * (q : ℚ)) z := by
    have hz' : z < K := mem_range.mp hz
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    have h1 : 3 * (2 * z) ≤ J1 := by dsimp [J1, K] at hz' ⊢; omega
    have h2 : 2 * z ≤ B1 := by dsimp [B1, K] at hz' ⊢; omega
    have h3 : 3 * (2 * z + 1) ≤ J1 := by dsimp [J1, K] at hz' ⊢; omega
    have h4 : 2 * z + 1 ≤ B1 := by dsimp [B1, K] at hz' ⊢; omega
    have h5 : 12 * q ≤ 6 * J := by omega
    have h6 : 3 * q ≤ 6 * B := by omega
    unfold pairSlice slice2Even slice2Odd
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4,
      J1, B1, Nat.cast_sub h5, Nat.cast_sub h6]
    ring
  rw [sum_congr rfl hpair, hlast, sum_pairSlice_eq]
  unfold slice3Rem0
  push_cast [K, Nat.cast_sub hq]
  rfl

private theorem slice3_rem1_eq (B J q : ℕ) (hJB : J ≤ B) (hq : 2 * q + 2 ≤ J) :
    (∑ x3 ∈ range ((6 * J - 12 * q - 4) / 3 + 1),
      ∑ x2 ∈ range ((6 * J - 12 * q - 4 - 3 * x3) / 2 + 1),
      ∑ x1 ∈ range (6 * J - 12 * q - 4 - 3 * x3 - 2 * x2 + 1),
        ((6 * B - 3 * q - 1 - x3 - x2 - x1 + 1 : ℕ) : ℚ)) = slice3Rem1 B J q := by
  let J1 := 6 * J - 12 * q - 4
  let B1 := 6 * B - 3 * q - 1
  let K := J - 2 * q
  rw [slice3_sum_nat J1 B1 (by dsimp [J1, B1]; omega) (by dsimp [J1]; omega)]
  have hdiv : J1 / 3 = 2 * (K - 1) := by dsimp [J1, K]; omega
  rw [hdiv, sum_range_succ, sum_range_two_mul]
  have hlast : (if (2 * (K - 1)) % 2 = 0 then slice2Even (J1 - 3 * (2 * (K - 1)) : ℕ) (B1 - 2 * (K - 1) : ℕ)
      else slice2Odd (J1 - 3 * (2 * (K - 1)) : ℕ) (B1 - 2 * (K - 1) : ℕ)) =
      slice2Even 2 (6 * (B : ℚ) - 3 * (q : ℚ) - 1 - 2 * (((J : ℚ) - 2 * (q : ℚ)) - 1)) := by
    rw [ite_eq_left (by omega)]
    have h0 : J1 - 3 * (2 * (K - 1)) = 2 := by dsimp [J1, K]; omega
    rw [h0]
    have hB1 : 2 * (K - 1) ≤ B1 := by dsimp [B1, K]; omega
    have hqB : 3 * q ≤ 6 * B := by omega
    have hqB1 : 1 ≤ 6 * B - 3 * q := by omega
    have hK1 : 1 ≤ K := by dsimp [K]; omega
    have hqJ : 2 * q ≤ J := by omega
    unfold slice2Even
    push_cast [Nat.cast_sub hB1, B1, Nat.cast_sub hqB1, Nat.cast_sub hqB,
      Nat.cast_sub hK1, K, Nat.cast_sub hqJ]
    ring
  have hpair (z : ℕ) (hz : z ∈ range (K - 1)) :
      (if (2 * z) % 2 = 0 then slice2Even (J1 - 3 * (2 * z) : ℕ) (B1 - 2 * z : ℕ)
        else slice2Odd (J1 - 3 * (2 * z) : ℕ) (B1 - 2 * z : ℕ)) +
      (if (2 * z + 1) % 2 = 0 then slice2Even (J1 - 3 * (2 * z + 1) : ℕ) (B1 - (2 * z + 1) : ℕ)
        else slice2Odd (J1 - 3 * (2 * z + 1) : ℕ) (B1 - (2 * z + 1) : ℕ)) =
      pairSlice (6 * (J : ℚ) - 12 * (q : ℚ) - 4) (6 * (B : ℚ) - 3 * (q : ℚ) - 1) z := by
    have hz' : z < K - 1 := mem_range.mp hz
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    have h1 : 3 * (2 * z) ≤ J1 := by dsimp [J1, K] at hz' ⊢; omega
    have h2 : 2 * z ≤ B1 := by dsimp [B1, K] at hz' ⊢; omega
    have h3 : 3 * (2 * z + 1) ≤ J1 := by dsimp [J1, K] at hz' ⊢; omega
    have h4 : 2 * z + 1 ≤ B1 := by dsimp [B1, K] at hz' ⊢; omega
    have h5 : 12 * q ≤ 6 * J := by omega
    have h5b : 4 ≤ 6 * J - 12 * q := by omega
    have h6 : 3 * q ≤ 6 * B := by omega
    have h6b : 1 ≤ 6 * B - 3 * q := by omega
    unfold pairSlice slice2Even slice2Odd
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4,
      J1, B1, Nat.cast_sub h5b, Nat.cast_sub h5, Nat.cast_sub h6b, Nat.cast_sub h6]
    ring
  rw [sum_congr rfl hpair, hlast, sum_pairSlice_eq]
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hqJ : 2 * q ≤ J := by omega
  unfold slice3Rem1
  push_cast [Nat.cast_sub hK1, K, Nat.cast_sub hqJ]
  rfl

private theorem slice3_rem2_eq (B J q : ℕ) (hJB : J ≤ B) (hq : 2 * q + 2 ≤ J) :
    (∑ x3 ∈ range ((6 * J - 12 * q - 8) / 3 + 1),
      ∑ x2 ∈ range ((6 * J - 12 * q - 8 - 3 * x3) / 2 + 1),
      ∑ x1 ∈ range (6 * J - 12 * q - 8 - 3 * x3 - 2 * x2 + 1),
        ((6 * B - 3 * q - 2 - x3 - x2 - x1 + 1 : ℕ) : ℚ)) = slice3Rem2 B J q := by
  let J1 := 6 * J - 12 * q - 8
  let B1 := 6 * B - 3 * q - 2
  let K := J - 2 * q
  rw [slice3_sum_nat J1 B1 (by dsimp [J1, B1]; omega) (by dsimp [J1]; omega)]
  have hdiv : J1 / 3 + 1 = 2 * (K - 1) := by dsimp [J1, K]; omega
  rw [hdiv, sum_range_two_mul]
  have hpair (z : ℕ) (hz : z ∈ range (K - 1)) :
      (if (2 * z) % 2 = 0 then slice2Even (J1 - 3 * (2 * z) : ℕ) (B1 - 2 * z : ℕ)
        else slice2Odd (J1 - 3 * (2 * z) : ℕ) (B1 - 2 * z : ℕ)) +
      (if (2 * z + 1) % 2 = 0 then slice2Even (J1 - 3 * (2 * z + 1) : ℕ) (B1 - (2 * z + 1) : ℕ)
        else slice2Odd (J1 - 3 * (2 * z + 1) : ℕ) (B1 - (2 * z + 1) : ℕ)) =
      pairSlice (6 * (J : ℚ) - 12 * (q : ℚ) - 8) (6 * (B : ℚ) - 3 * (q : ℚ) - 2) z := by
    have hz' : z < K - 1 := mem_range.mp hz
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    have h1 : 3 * (2 * z) ≤ J1 := by dsimp [J1, K] at hz' ⊢; omega
    have h2 : 2 * z ≤ B1 := by dsimp [B1, K] at hz' ⊢; omega
    have h3 : 3 * (2 * z + 1) ≤ J1 := by dsimp [J1, K] at hz' ⊢; omega
    have h4 : 2 * z + 1 ≤ B1 := by dsimp [B1, K] at hz' ⊢; omega
    have h5 : 12 * q ≤ 6 * J := by omega
    have h5b : 8 ≤ 6 * J - 12 * q := by omega
    have h6 : 3 * q ≤ 6 * B := by omega
    have h6b : 2 ≤ 6 * B - 3 * q := by omega
    unfold pairSlice slice2Even slice2Odd
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4,
      J1, B1, Nat.cast_sub h5b, Nat.cast_sub h5, Nat.cast_sub h6b, Nat.cast_sub h6]
    ring
  rw [sum_congr rfl hpair, sum_pairSlice_eq]
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hqJ : 2 * q ≤ J := by omega
  unfold slice3Rem2
  push_cast [Nat.cast_sub hK1, K, Nat.cast_sub hqJ]
  rfl

private theorem card_eq6 (a : BJHCap) (ha : Chamber3 a) :
    ((latticePoints6 a).ncard : ℚ) = totalCountPoly a.1 a.2.1 a.2.2 := by
  classical
  rcases a with ⟨B, J, H⟩
  dsimp only [Chamber3] at ha
  obtain ⟨hHJ, hJB⟩ := ha
  -- Build bijection between `latticePoints6 (B, J, H)` and nested sigma type
  let S :=
    (x4 : Fin (6 * H + 1)) ×
    (x3 : Fin ((6 * J - 4 * x4.val) / 3 + 1)) ×
    (x2 : Fin ((6 * J - 4 * x4.val - 3 * x3.val) / 2 + 1)) ×
    (x1 : Fin (6 * J - 4 * x4.val - 3 * x3.val - 2 * x2.val + 1)) ×
    Fin (6 * B - x4.val - x3.val - x2.val - x1.val + 1)
  have e : latticePoints6 (B, J, H) ≃ S :=
    { toFun := fun ⟨m, hm⟩ =>
        have hc := (coords6 (B, J, H) m).mp hm
        ⟨⟨m 4, by dsimp only at hc; omega⟩,
         ⟨m 3, by dsimp only at hc ⊢; omega⟩,
         ⟨m 2, by dsimp only at hc ⊢; omega⟩,
         ⟨m 1, by dsimp only at hc ⊢; omega⟩,
         ⟨m 0, by dsimp only at hc ⊢; omega⟩⟩
      invFun := fun ⟨x4, x3, x2, x1, x0⟩ =>
        ⟨Finsupp.equivFunOnFinite.symm ![x0.val, x1.val, x2.val, x3.val, x4.val],
          (coords6 (B, J, H) _).mpr ⟨by
              change x0.val + x1.val + x2.val + x3.val + x4.val ≤ 6 * B
              have h0 := x0.isLt; have h1 := x1.isLt; have h2 := x2.isLt
              have h3 := x3.isLt; have h4 := x4.isLt; omega,
            by
              change x1.val + 2 * x2.val + 3 * x3.val + 4 * x4.val ≤ 6 * J
              have h1 := x1.isLt; have h2 := x2.isLt; have h3 := x3.isLt; have h4 := x4.isLt
              omega,
            by
              change x4.val ≤ 6 * H
              have h4 := x4.isLt; omega⟩⟩
      left_inv := fun ⟨m, hm⟩ => by
        apply Subtype.ext
        ext i
        fin_cases i <;> rfl
      right_inv := fun ⟨x4, x3, x2, x1, x0⟩ => by
        rfl }
  let : Fintype ↑(latticePoints6 (B, J, H)) := Fintype.ofFinite _
  have hcard : (latticePoints6 (B, J, H)).ncard = Fintype.card S := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_congr e]
  rw [hcard]
  simp only [S, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, Nat.cast_add]
  have hrange :
      (∑ x4 : Fin (6 * H + 1),
        ∑ x3 : Fin ((6 * J - 4 * x4.val) / 3 + 1),
        ∑ x2 : Fin ((6 * J - 4 * x4.val - 3 * x3.val) / 2 + 1),
        ∑ x1 : Fin (6 * J - 4 * x4.val - 3 * x3.val - 2 * x2.val + 1),
          ((6 * B - x4.val - x3.val - x2.val - x1.val + 1 : ℕ) : ℚ)) =
      ∑ x4 ∈ range (6 * H + 1),
        ∑ x3 ∈ range ((6 * J - 4 * x4) / 3 + 1),
        ∑ x2 ∈ range ((6 * J - 4 * x4 - 3 * x3) / 2 + 1),
        ∑ x1 ∈ range (6 * J - 4 * x4 - 3 * x3 - 2 * x2 + 1),
          ((6 * B - x4 - x3 - x2 - x1 + 1 : ℕ) : ℚ) := by
    rw [Fin.sum_univ_eq_sum_range (fun x4 =>
      ∑ x3 : Fin ((6 * J - 4 * x4) / 3 + 1),
        ∑ x2 : Fin ((6 * J - 4 * x4 - 3 * x3.val) / 2 + 1),
          ∑ x1 : Fin (6 * J - 4 * x4 - 3 * x3.val - 2 * x2.val + 1),
            ((6 * B - x4 - x3.val - x2.val - x1.val + 1 : ℕ) : ℚ))]
    refine sum_congr rfl fun x4 _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun x3 =>
      ∑ x2 : Fin ((6 * J - 4 * x4 - 3 * x3) / 2 + 1),
        ∑ x1 : Fin (6 * J - 4 * x4 - 3 * x3 - 2 * x2.val + 1),
          ((6 * B - x4 - x3 - x2.val - x1.val + 1 : ℕ) : ℚ))]
    refine sum_congr rfl fun x3 _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun x2 =>
      ∑ x1 : Fin (6 * J - 4 * x4 - 3 * x3 - 2 * x2 + 1),
        ((6 * B - x4 - x3 - x2 - x1.val + 1 : ℕ) : ℚ))]
    refine sum_congr rfl fun x2 _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun x1 =>
      ((6 * B - x4 - x3 - x2 - x1 + 1 : ℕ) : ℚ))]
  change (∑ x4 : Fin (6 * H + 1),
        ∑ x3 : Fin ((6 * J - 4 * x4.val) / 3 + 1),
        ∑ x2 : Fin ((6 * J - 4 * x4.val - 3 * x3.val) / 2 + 1),
        ∑ x1 : Fin (6 * J - 4 * x4.val - 3 * x3.val - 2 * x2.val + 1),
          (((6 * B - x4.val - x3.val - x2.val - x1.val : ℕ) : ℚ) + 1)) = _
  simp only [show ∀ n : ℕ, ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) from fun n => by push_cast; rfl]
  rw [hrange, sum_range_succ, show 6 * H = 3 * (2 * H) by omega, sum_range_three_mul]
  have hlast := slice3_rem0_eq B J (2 * H) hJB (by omega)
  have hqblock (q : ℕ) (hq : q ∈ range (2 * H)) :
      (∑ x3 ∈ range ((6 * J - 4 * (3 * q)) / 3 + 1),
        ∑ x2 ∈ range ((6 * J - 4 * (3 * q) - 3 * x3) / 2 + 1),
        ∑ x1 ∈ range (6 * J - 4 * (3 * q) - 3 * x3 - 2 * x2 + 1),
          ((6 * B - 3 * q - x3 - x2 - x1 + 1 : ℕ) : ℚ)) +
      (∑ x3 ∈ range ((6 * J - 4 * (3 * q + 1)) / 3 + 1),
        ∑ x2 ∈ range ((6 * J - 4 * (3 * q + 1) - 3 * x3) / 2 + 1),
        ∑ x1 ∈ range (6 * J - 4 * (3 * q + 1) - 3 * x3 - 2 * x2 + 1),
          ((6 * B - (3 * q + 1) - x3 - x2 - x1 + 1 : ℕ) : ℚ)) +
      (∑ x3 ∈ range ((6 * J - 4 * (3 * q + 2)) / 3 + 1),
        ∑ x2 ∈ range ((6 * J - 4 * (3 * q + 2) - 3 * x3) / 2 + 1),
        ∑ x1 ∈ range (6 * J - 4 * (3 * q + 2) - 3 * x3 - 2 * x2 + 1),
          ((6 * B - (3 * q + 2) - x3 - x2 - x1 + 1 : ℕ) : ℚ)) =
      block3Poly B J q := by
    have hq' : q < 2 * H := mem_range.mp hq
    have h0 := slice3_rem0_eq B J q hJB (by omega)
    have h1 := slice3_rem1_eq B J q hJB (by omega)
    have h2 := slice3_rem2_eq B J q hJB (by omega)
    have e0 : 4 * (3 * q) = 12 * q := by omega
    have e1 : 6 * J - 4 * (3 * q + 1) = 6 * J - 12 * q - 4 := by omega
    have e1b : 6 * B - (3 * q + 1) = 6 * B - 3 * q - 1 := by omega
    have e2 : 6 * J - 4 * (3 * q + 2) = 6 * J - 12 * q - 8 := by omega
    have e2b : 6 * B - (3 * q + 2) = 6 * B - 3 * q - 2 := by omega
    rw [e0, e1, e1b, e2, e2b, h0, h1, h2]
    exact block3Poly_eq_sum B J q
  rw [sum_congr rfl hqblock, sum_block3_eq]
  have elast : 4 * (3 * (2 * H)) = 12 * (2 * H) := by omega
  rw [elast, hlast]
  push_cast
  exact totalCountPoly_eq_sum B J H

/-- Exact numerator `13824 * vol5_BJH(B, J, H)` over `ℤ` (and `ℚ`). -/
def bjhVolNumZ (B J H : ℤ) : ℤ :=
  (24 * B - 6 * J) * (J ^ 4 - (J - 4 * H) ^ 4) - 4 * (J ^ 5 - (J - 4 * H) ^ 5)

def bjhVolNumQ (B J H : ℚ) : ℚ :=
  (24 * B - 6 * J) * (J ^ 4 - (J - 4 * H) ^ 4) - 4 * (J ^ 5 - (J - 4 * H) ^ 5)

private def ehrhartPoly6 (B J H : ℚ) : Polynomial ℚ :=
  let c5 := 9 * bjhVolNumQ B J H / 16
  let c4 := 162 * B * H * J ^ 2 - 648 * B * H ^ 2 * J + 864 * B * H ^ 3 + 36 * B * J ^ 3 -
    27 * H * J ^ 3 + 81 * H ^ 2 * J ^ 2 - 216 * H ^ 4 - (33 / 2 : ℚ) * J ^ 4
  let c3 := -6 * B * H * J + 12 * B * H ^ 2 + 63 * B * J ^ 2 + (89 / 2 : ℚ) * H * J ^ 2 -
    175 * H ^ 2 * J + (688 / 3 : ℚ) * H ^ 3 - (47 / 2 : ℚ) * J ^ 3
  let c2 := -6 * B * H + 33 * B * J + (9 / 2 : ℚ) * H * J - 6 * H ^ 2 - (11 / 2 : ℚ) * J ^ 2
  let c1 := 6 * B - (4 / 3 : ℚ) * H + (5 / 2 : ℚ) * J
  Polynomial.C c5 * Polynomial.X ^ 5 + Polynomial.C c4 * Polynomial.X ^ 4 +
    Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
    Polynomial.C c1 * Polynomial.X + Polynomial.C 1

private theorem ehrhartPoly6_eval (B J H n : ℚ) :
    (ehrhartPoly6 B J H).eval n = totalCountPoly (n * B) (n * J) (n * H) := by
  unfold ehrhartPoly6 bjhVolNumQ totalCountPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

private theorem ehrhartPoly6_coeff5 (B J H : ℚ) :
    (ehrhartPoly6 B J H).coeff 5 = 9 * bjhVolNumQ B J H / 16 := by
  unfold ehrhartPoly6
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num

theorem ambient_coeff6 (a : BJHCap) (ha : Chamber3 a) :
    (affineHilbertPolynomial
      (Ideal.comap (monomialMap GeoField (latticePoints6 a)) (⊥ : Ideal K1_13_6_2.GeoJets5))).coeff 5 =
      9 * bjhVolNumQ a.1 a.2.1 a.2.2 / 16 := by
  let I := Ideal.comap (monomialMap GeoField (latticePoints6 a)) (⊥ : Ideal K1_13_6_2.GeoJets5)
  have hP : affineHilbertPolynomial I = ehrhartPoly6 a.1 a.2.1 a.2.2 := by
    apply Polynomial.eq_of_eventually_atTop_eval_natCast_eq
    filter_upwards [eventually_eval_affineHilbertPolynomial I] with n hn
    rw [hn, ehrhartPoly6_eval]
    have hcard := card_eq6 (bjhScale n a) (chamber3_scale ha n)
    rw [← lattice_scale6 a ha n] at hcard
    have hm := monomial_hilbert_count (latticePoints6 a) (zero_mem6 a) n
    rw [show ((n • latticePoints6 a).ncard : ℚ) = ((affineHilbertFunction I n : ℕ) : ℚ) from
      by exact_mod_cast hm.symm] at hcard
    simpa only [bjhScale, Nat.cast_mul] using hcard
  change (affineHilbertPolynomial I).coeff 5 = _
  rw [hP, ehrhartPoly6_coeff5]

/-! ### Polarization Remove-Baseline for `bjhVolNumQ` -/

private def zeroDiagonal6 (s : Finset (Fin 5)) (i : Fin 5) : ℚ := if i ∈ s then 1 else 0

private theorem zero_cube_prod6 (a : Grade) :
    (∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
      ∏ j ∈ (univ : Finset (Fin 5)) \ J, (0 : ℚ) ^ a j) =
      ∏ j : Fin 5, ((1 : ℚ) - (0 : ℚ) ^ a j) := by
  classical
  rw [Finset.prod_sub (fun _ => (1 : ℚ)) (fun j => (0 : ℚ) ^ a j)]
  refine Finset.sum_bij (fun J _ => univ \ J) ?_ ?_ ?_ ?_
  · intro J _; simp
  · intro J _ K _ h
    simpa using congrArg (fun U : Finset (Fin 5) => univ \ U) h
  · intro J _; exact ⟨univ \ J, by simp, by simp⟩
  · intro J _; simp [Finset.card_sdiff_of_subset (Finset.subset_univ J)]

private theorem zero_cube_monomial6 (a : Grade) (r : ℚ) :
    (∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
      MvPolynomial.eval (zeroDiagonal6 J) (monomial a r)) =
      r * ∏ j : Fin 5, ((1 : ℚ) - (0 : ℚ) ^ a j) := by
  rw [← zero_cube_prod6, Finset.mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have hv (j : Fin 5) : zeroDiagonal6 J j ^ a j =
      if j ∈ (univ : Finset (Fin 5)) \ J then (0 : ℚ) ^ a j else 1 := by
    by_cases hj : j ∈ J <;> simp [zeroDiagonal6, hj]
  simp_rw [hv]
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  ring

private theorem zero_cube_monomial_top6 {a : Grade} (ha : a.degree = 5) (r : ℚ) :
    (∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
      MvPolynomial.eval (zeroDiagonal6 J) (monomial a r)) =
      (monomial a r).coeff (squarefree univ) := by
  classical
  rw [zero_cube_monomial6]
  by_cases h : squarefree (univ : Finset (Fin 5)) ≤ a
  · have he : squarefree (univ : Finset (Fin 5)) = a := by
      obtain ⟨b, hab⟩ := le_iff_exists_add.mp h
      have hd := congrArg Finsupp.degree hab
      rw [ha, map_add, squarefree_degree, card_univ, Fintype.card_fin] at hd
      have hb : b.degree = 0 := by omega
      rw [hab, (Finsupp.degree_eq_zero_iff _).mp hb, add_zero]
    subst a
    simp [squarefree_apply]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hm : a j = 0 := by simpa [squarefree_apply] using hj
    rw [Finset.prod_eq_zero (mem_univ j) (by simp [hm]), mul_zero, MvPolynomial.coeff_monomial]
    exact (ite_eq_right (fun he => h he.ge)).symm

private theorem zero_cube6 (p : Form) :
    (∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
      MvPolynomial.eval (zeroDiagonal6 J) (homogeneousComponent 5 p)) =
      p.coeff (squarefree univ) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a r =>
    simp only [homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
    by_cases h : 5 = a.degree
    · simpa only [ite_eq_left h] using zero_cube_monomial_top6 h.symm r
    · have hne : a ≠ squarefree univ := fun h' => h (by rw [h', squarefree_degree]; simp)
      simp [h, MvPolynomial.coeff_monomial, hne]
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hp hq

private def bjhLinear (caps : Fin 5 → BJHCap) (f : BJHCap → ℕ) : Form :=
  ∑ i : Fin 5, MvPolynomial.C (f (caps i) : ℚ) * MvPolynomial.X i

private theorem bjhLinear_homogeneous (caps : Fin 5 → BJHCap) (f : BJHCap → ℕ) :
    (bjhLinear caps f).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact isHomogeneous_C_mul_X _ _

private def bjhForm (caps : Fin 5 → BJHCap) : Form :=
  let b := bjhLinear caps Prod.fst
  let j := bjhLinear caps (fun p => p.2.1)
  let h := bjhLinear caps (fun p => p.2.2)
  let u := j - 4 * h
  (24 * b - 6 * j) * (j ^ 4 - u ^ 4) - 4 * (j ^ 5 - u ^ 5)

private theorem bjhForm_homogeneous (caps : Fin 5 → BJHCap) : (bjhForm caps).IsHomogeneous 5 := by
  unfold bjhForm
  have hb : (bjhLinear caps Prod.fst).IsHomogeneous 1 := bjhLinear_homogeneous caps _
  have hj : (bjhLinear caps (fun p => p.2.1)).IsHomogeneous 1 := bjhLinear_homogeneous caps _
  have hh : (bjhLinear caps (fun p => p.2.2)).IsHomogeneous 1 := bjhLinear_homogeneous caps _
  have hmulC : ∀ {p : Form} {d : ℕ} (c : ℚ), p.IsHomogeneous d → (MvPolynomial.C c * p).IsHomogeneous d := by
    intro p d c hp
    simpa only [zero_add] using (isHomogeneous_C (σ := Fin 5) c).mul hp
  have h4h : (4 * bjhLinear caps (fun p => p.2.2)).IsHomogeneous 1 := by
    simpa only [map_ofNat] using hmulC (4 : ℚ) hh
  have h24b : (24 * bjhLinear caps Prod.fst).IsHomogeneous 1 := by
    simpa only [map_ofNat] using hmulC (24 : ℚ) hb
  have h6j : (6 * bjhLinear caps (fun p => p.2.1)).IsHomogeneous 1 := by
    simpa only [map_ofNat] using hmulC (6 : ℚ) hj
  have hu : (bjhLinear caps (fun p => p.2.1) - 4 * bjhLinear caps (fun p => p.2.2)).IsHomogeneous 1 :=
    hj.sub h4h
  have h1 : (24 * bjhLinear caps Prod.fst - 6 * bjhLinear caps (fun p => p.2.1)).IsHomogeneous 1 :=
    h24b.sub h6j
  have h2 : (bjhLinear caps (fun p => p.2.1) ^ 4 -
      (bjhLinear caps (fun p => p.2.1) - 4 * bjhLinear caps (fun p => p.2.2)) ^ 4).IsHomogeneous 4 :=
    (hj.pow 4).sub (hu.pow 4)
  have h3 : (bjhLinear caps (fun p => p.2.1) ^ 5 -
      (bjhLinear caps (fun p => p.2.1) - 4 * bjhLinear caps (fun p => p.2.2)) ^ 5).IsHomogeneous 5 :=
    (hj.pow 5).sub (hu.pow 5)
  have h43 : (4 * (bjhLinear caps (fun p => p.2.1) ^ 5 -
      (bjhLinear caps (fun p => p.2.1) - 4 * bjhLinear caps (fun p => p.2.2)) ^ 5)).IsHomogeneous 5 := by
    simpa only [map_ofNat] using hmulC (4 : ℚ) h3
  have h12 : ((24 * bjhLinear caps Prod.fst - 6 * bjhLinear caps (fun p => p.2.1)) *
      (bjhLinear caps (fun p => p.2.1) ^ 4 -
        (bjhLinear caps (fun p => p.2.1) - 4 * bjhLinear caps (fun p => p.2.2)) ^ 4)).IsHomogeneous 5 := by
    simpa only [show 1 + 4 = 5 by rfl] using h1.mul h2
  exact h12.sub h43

private theorem eval_bjhForm (caps : Fin 5 → BJHCap) (w : Fin 5 → ℚ) :
    MvPolynomial.eval w (bjhForm caps) =
      bjhVolNumQ (∑ i : Fin 5, ((caps i).1 : ℚ) * w i)
        (∑ i : Fin 5, ((caps i).2.1 : ℚ) * w i)
        (∑ i : Fin 5, ((caps i).2.2 : ℚ) * w i) := by
  simp only [bjhForm, bjhVolNumQ, bjhLinear, map_sub, map_mul, map_pow,
    map_ofNat, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem bjh_remove_baseline (caps : Fin 5 → BJHCap) :
    (∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
      (let p := bjhSum univ (fun i => bjhScale (positiveDiagonal J i) (caps i))
       bjhVolNumQ p.1 p.2.1 p.2.2)) =
      ∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        (let p := bjhSum J caps
         bjhVolNumQ p.1 p.2.1 p.2.2) := by
  have heval_pos (J : Finset (Fin 5)) :
      let p := bjhSum univ (fun i => bjhScale (positiveDiagonal J i) (caps i))
      MvPolynomial.eval (fun i => (positiveDiagonal J i : ℚ)) (bjhForm caps) =
        bjhVolNumQ p.1 p.2.1 p.2.2 := by
    rw [eval_bjhForm]
    simp only [bjhSum, bjhScale, Nat.cast_sum, Nat.cast_mul, mul_comm]
  have heval_zero (J : Finset (Fin 5)) :
      MvPolynomial.eval (zeroDiagonal6 J) (bjhForm caps) =
        bjhVolNumQ (bjhSum J caps).1 (bjhSum J caps).2.1 (bjhSum J caps).2.2 := by
    classical
    rw [eval_bjhForm]
    simp only [zeroDiagonal6, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
      bjhSum, Nat.cast_sum]
  simp_rw [← heval_pos, ← heval_zero]
  have hhom := homogeneousComponent_eq_self (bjhForm_homogeneous caps)
  have h5 : 5 = (univ : Finset (Fin 5)).card := by simp
  calc
    _ = (bjhForm caps).coeff (squarefree univ) := by
      have hs := cube_extract univ (bjhForm caps)
      simp_rw [line_coeff, ← h5, hhom] at hs
      exact hs
    _ = _ := by
      rw [← zero_cube6 (bjhForm caps), hhom]

/-! ### `mixedDegree6`, `properCut6`, `divisorBound6`, and `ambient_budget6` -/

def mixedDegree6 (B : Family) [∀ i, Finite (B i)] (P : Ideal K1_13_6_2.GeoJets5) (I : Finset (Fin 5)) : ℚ :=
  (1 / 3 : ℚ) ^ I.card * mixedDegree B P I

theorem mixedDegree6_nonneg (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal K1_13_6_2.GeoJets5) (I : Finset (Fin 5)) (hdim : DimLE P I.card) :
    0 ≤ mixedDegree6 B P I :=
  mul_nonneg (pow_nonneg (by norm_num) _) (mixedDegree_nonneg B h0 P I hdim)

theorem mixedDegree6_empty (B : Family) [∀ i, Finite (B i)] (P : Ideal K1_13_6_2.GeoJets5) :
    mixedDegree6 B P ∅ = mixedDegree B P ∅ := by
  simp [mixedDegree6]

theorem cycleComparison6 (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i)
    (J : Ideal K1_13_6_2.GeoJets5) (I : Finset (Fin 5)) (hJ : DimLE J I.card)
    {ι : Type} (S : Finset ι) (C : ι → Ideal K1_13_6_2.GeoJets5) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι))
    (h : ∀ a ∈ S, ∃ h : J.IsMinimalPrime (C a), (w a : ℕ∞) ≤ LengthAt J (C a) h.isPrime) :
    (∑ a ∈ S, (w a : ℚ) * mixedDegree6 B (C a) I) ≤ mixedDegree6 B J I := by
  have hbase := cycleComparison B h0 hcoords J I hJ S C w hinj h
  have hc : (0 : ℚ) ≤ (1 / 3 : ℚ) ^ I.card := pow_nonneg (by norm_num) _
  calc
    (∑ a ∈ S, (w a : ℚ) * mixedDegree6 B (C a) I) =
        (1 / 3 : ℚ) ^ I.card * ∑ a ∈ S, (w a : ℚ) * mixedDegree B (C a) I := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold mixedDegree6
      ring
    _ ≤ (1 / 3 : ℚ) ^ I.card * mixedDegree B J I := mul_le_mul_of_nonneg_left hbase hc
    _ = mixedDegree6 B J I := rfl

private theorem gradedIdeal_colon6 {B : Family} {P Q : Ideal K1_13_6_2.GeoJets5} {g : SlotRing B}
    {e : Grade} (hg : g ∈ piece (slot B) e)
    (h : ∀ a : K1_13_6_2.GeoJets5, a * taggedMap B g ∈ P ↔ a ∈ Q) :
    (gradedIdeal B P).colon {g} = gradedIdeal B Q := by
  ext a
  rw [mem_iff_weightedHomogeneousComponent_mem _ _
      (homogeneous_colon (slot B) (gradedIdeal_homogeneous B P) hg),
    mem_iff_weightedHomogeneousComponent_mem _ _ (gradedIdeal_homogeneous B Q)]
  apply forall_congr'
  intro t
  let z := weightedHomogeneousComponent (slotWeight (slot B)) t a
  have hz : z ∈ piece (slot B) t := weightedHomogeneousComponent_mem _ _ _
  have hzg : z * g ∈ piece (slot B) (t + e) :=
    (weightedHomogeneousComponent_isWeightedHomogeneous t a).mul hg
  change z ∈ (gradedIdeal B P).colon {g} ↔ z ∈ gradedIdeal B Q
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_gradedIdeal_of_grade hzg,
    mem_gradedIdeal_of_grade hz, map_mul, h]

private theorem exists_slot_lift6 (B : Family) (i : Fin 5) (D : K1_13_6_2.GeoJets5)
    (hD : ∀ m ∈ D.support, m ∈ B i) :
    ∃ g : SlotRing B, g ∈ piece (slot B) (unitGrade i) ∧ taggedMap B g = D := by
  classical
  let gen (m : D.support) : Generator B := ⟨i, ⟨m, hD m m.property⟩⟩
  refine ⟨∑ m : D.support, MvPolynomial.C (D.coeff m) * MvPolynomial.X (gen m), ?_, ?_⟩
  · apply Submodule.sum_mem
    intro m _
    have hc : (MvPolynomial.C (D.coeff m) : SlotRing B).IsWeightedHomogeneous (slotWeight (slot B)) 0 :=
      isWeightedHomogeneous_C _ _
    have hx : (MvPolynomial.X (gen m) : SlotRing B).IsWeightedHomogeneous (slotWeight (slot B)) (unitGrade i) :=
      isWeightedHomogeneous_X GeoField (slotWeight (slot B)) (gen m)
    rw [mem_weightedHomogeneousSubmodule]
    simpa only [zero_add] using hc.mul hx
  · simp only [map_sum, map_mul, taggedMap, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, MvPolynomial.C_mul_monomial, mul_one, gen]
    rw [Finset.sum_coe_sort D.support (fun m => monomial m (D.coeff m))]
    exact D.as_sum.symm

private theorem represents_unique6 {f : Grade → ℚ} {p q : Form}
    (hp : Represents p f) (hq : Represents q f) : p = q := by
  obtain ⟨N, hN⟩ := hp
  obtain ⟨M, hM⟩ := hq
  exact K1_13_6_2_4_1.eq_of_grid (N := max N M) fun u hu => by
    rw [hN u (fun j => (le_max_left N M).trans (hu j)),
      hM u (fun j => (le_max_right N M).trans (hu j))]

private theorem gradedIdeal_mono6 (B : Family) {P Q : Ideal K1_13_6_2.GeoJets5} (h : P ≤ Q) :
    gradedIdeal B P ≤ gradedIdeal B Q := by
  intro a ha
  rw [mem_iff_weightedHomogeneousComponent_mem _ _ (gradedIdeal_homogeneous B Q)]
  rw [mem_iff_weightedHomogeneousComponent_mem _ _ (gradedIdeal_homogeneous B P)] at ha
  intro t
  have hz := weightedHomogeneousComponent_mem (slotWeight (slot B)) a t
  have hat := ha t
  rw [mem_gradedIdeal_of_grade hz] at hat ⊢
  exact h hat

private theorem top_coeff_mono6 {p q : Form} {a : Grade}
    (hp : p.totalDegree ≤ a.degree) (hq : q.totalDegree ≤ a.degree)
    (h : TopNonnegative (p - q)) : q.coeff a ≤ p.coeff a := by
  have hd : (p - q).totalDegree ≤ a.degree :=
    (totalDegree_sub p q).trans (max_le hp hq)
  exact sub_nonneg.mp (by simpa only [coeff_sub] using h a hd)

private theorem power_colon {P : Ideal K1_13_6_2.GeoJets5} {D : K1_13_6_2.GeoJets5}
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) (k : ℕ) (a : K1_13_6_2.GeoJets5) :
    a * D ^ k ∈ sectionIdeal P (D ^ (k + 1)) ↔ a ∈ sectionIdeal P D := by
  have hmk : ∀ x y : K1_13_6_2.GeoJets5, x ∈ sectionIdeal P y ↔
      Ideal.Quotient.mk P x ∈ Ideal.span {Ideal.Quotient.mk P y} := by
    intro x y
    rw [sectionIdeal, Ideal.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hq
      exact ⟨Ideal.Quotient.mk P c, by
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_add, map_mul, mul_comm]⟩
    · rintro ⟨c, hc⟩
      obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
      have hdiff : x - y * c' ∈ P := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hc, sub_self]
      have h1 : x = (x - y * c') + y * c' := by ring
      rw [h1]
      exact Submodule.add_mem_sup hdiff (Ideal.mem_span_singleton.mpr ⟨c', rfl⟩)
  rw [hmk, hmk, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  have hregk : IsLeftRegular (Ideal.Quotient.mk P D ^ k) := IsLeftRegular.pow k hreg
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply hregk
    calc
      Ideal.Quotient.mk P D ^ k * Ideal.Quotient.mk P a =
          Ideal.Quotient.mk P (a * D ^ k) := by rw [map_mul, map_pow, mul_comm]
      _ = Ideal.Quotient.mk P (D ^ (k + 1)) * c := hc
      _ = Ideal.Quotient.mk P D ^ k * (Ideal.Quotient.mk P D * c) := by
        rw [map_pow, pow_succ, mul_assoc]
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [map_mul, map_pow, hc, map_pow, pow_succ]
    ring

private theorem pow_step_form (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal K1_13_6_2.GeoJets5) (I : Finset (Fin 5)) (i : Fin 5) (hdim : DimLE P (I.card + 1))
    (D : K1_13_6_2.GeoJets5) (hreg : IsLeftRegular (Ideal.Quotient.mk P D))
    (k : ℕ) (_hk : 1 ≤ k) (hDk : ∀ m ∈ (D ^ k).support, m ∈ B i)
    {p₁ pk pk1 : Form}
    (hp₁ : Represents p₁ (fun t => gradedHilbert (slot B) (gradedIdeal B (sectionIdeal P D)) t))
    (hpk : Represents pk (fun t => gradedHilbert (slot B) (gradedIdeal B (sectionIdeal P (D ^ k))) t))
    (hpk1 : Represents pk1 (fun t => gradedHilbert (slot B) (gradedIdeal B (sectionIdeal P (D ^ (k + 1)))) t)) :
    p₁.coeff (squarefree I) + pk.coeff (squarefree I) ≤ pk1.coeff (squarefree I) := by
  let hcounts := K1_13_6_2_4_1_1.proof
  have hdiag (Q : Ideal K1_13_6_2.GeoJets5) (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    diagonal_hilbert B h0 Q t n
  obtain ⟨g, hg, htag⟩ := exists_slot_lift6 B i (D ^ k) hDk
  have hcol : (gradedIdeal B (sectionIdeal P (D ^ (k + 1)))).colon {g} =
      gradedIdeal B (sectionIdeal P D) :=
    gradedIdeal_colon6 hg (fun a => by rw [htag]; exact power_colon hreg k a)
  have hle : gradedIdeal B (sectionIdeal P (D ^ (k + 1))) ⊔ Ideal.span {g} ≤
      gradedIdeal B (sectionIdeal P (D ^ k)) := by
    refine sup_le (gradedIdeal_mono6 B (sup_le le_sup_left
      ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨D, pow_succ D k⟩))))) ?_
    rw [Ideal.span_singleton_le_iff_mem, mem_gradedIdeal_of_grade hg, htag]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  obtain ⟨hhom, hex⟩ := homogeneous_cut_exact (slot B)
    (gradedIdeal B (sectionIdeal P (D ^ (k + 1))))
    (gradedIdeal_homogeneous B _) i g hg
  rw [hcol] at hex
  obtain ⟨r, pk', hr, hpk', hpos⟩ := forms_of_counts hcounts (Generator B) (slot B)
    (gradedIdeal B (sectionIdeal P (D ^ (k + 1))) ⊔ Ideal.span {g})
    (gradedIdeal B (sectionIdeal P (D ^ k))) hhom (gradedIdeal_homogeneous B _) hle
  have hpk_eq : pk' = pk := represents_unique6 hpk' hpk
  subst hpk_eq
  have hreq : r = pk1 - previous i p₁ := eq_sub_previous i hr hpk1 hp₁ hex
  have hdp₁ := gradedIdeal_degree_le B _ (K1_13_6_2_4.dim_le_after_section hreg hdim) hp₁ (hdiag _)
  have hdpk := gradedIdeal_degree_le B _
    (K1_13_6_2_4.dim_le_after_section (by rw [map_pow]; exact IsLeftRegular.pow k hreg) hdim)
    hpk (hdiag _)
  have hdpk1 := gradedIdeal_degree_le B _
    (K1_13_6_2_4.dim_le_after_section (by rw [map_pow]; exact IsLeftRegular.pow (k + 1) hreg) hdim)
    hpk1 (hdiag _)
  have hdeg := squarefree_degree I
  have hdr : r.totalDegree ≤ I.card := by
    rw [hreq]
    exact (totalDegree_sub _ _).trans (max_le hdpk1 (previous_degree_le i hdp₁))
  have hm := top_coeff_mono6 (hdr.trans_eq hdeg.symm) (hdpk.trans_eq hdeg.symm) hpos
  rw [hreq, MvPolynomial.coeff_sub, previous_coeff i (squarefree I) (hdp₁.trans_eq hdeg.symm)] at hm
  linarith

theorem properCut6 (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal K1_13_6_2.GeoJets5) (I : Finset (Fin 5)) (i : Fin 5)
    (hi : i ∉ I) (hdim : DimLE P (I.card + 1)) (D : K1_13_6_2.GeoJets5)
    (hD : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ∀ m ∈ (D ^ k).support, m ∈ B i)
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    mixedDegree6 B (sectionIdeal P D) I ≤ mixedDegree6 B P (insert i I) := by
  let hcounts := K1_13_6_2_4_1_1.proof
  have hdiag (Q : Ideal K1_13_6_2.GeoJets5) (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    diagonal_hilbert B h0 Q t n
  have getForm (Q : Ideal K1_13_6_2.GeoJets5) :
      ∃ q : Form, Represents q (fun t => gradedHilbert (slot B) (gradedIdeal B Q) t) := by
    obtain ⟨q, _, hq, _, _⟩ := forms_of_counts hcounts (Generator B) (slot B)
      (gradedIdeal B Q) (gradedIdeal B Q) (gradedIdeal_homogeneous B Q)
      (gradedIdeal_homogeneous B Q) le_rfl
    exact ⟨q, hq⟩
  obtain ⟨p, hp⟩ := getForm P
  obtain ⟨p1, hp1⟩ := getForm (sectionIdeal P D)
  obtain ⟨p2, hp2⟩ := getForm (sectionIdeal P (D ^ 2))
  obtain ⟨p3, hp3⟩ := getForm (sectionIdeal P (D ^ 3))
  obtain ⟨p4, hp4⟩ := getForm (sectionIdeal P (D ^ 4))
  obtain ⟨p5, hp5⟩ := getForm (sectionIdeal P (D ^ 5))
  obtain ⟨p6, hp6⟩ := getForm (sectionIdeal P (D ^ 6))
  have hp1' : Represents p1 (fun t => gradedHilbert (slot B) (gradedIdeal B (sectionIdeal P (D ^ 1))) t) := by
    simpa only [pow_one] using hp1
  have s1 := pow_step_form B h0 P I i hdim D hreg 1 (by decide) (hD 1 (by decide) (by decide)) hp1 hp1' hp2
  have s2 := pow_step_form B h0 P I i hdim D hreg 2 (by decide) (hD 2 (by decide) (by decide)) hp1 hp2 hp3
  have s3 := pow_step_form B h0 P I i hdim D hreg 3 (by decide) (hD 3 (by decide) (by decide)) hp1 hp3 hp4
  have s4 := pow_step_form B h0 P I i hdim D hreg 4 (by decide) (hD 4 (by decide) (by decide)) hp1 hp4 hp5
  have s5 := pow_step_form B h0 P I i hdim D hreg 5 (by decide) (hD 5 (by decide) (by decide)) hp1 hp5 hp6
  -- Top step: p6 ≤ backwardDiff i p using D^6 ∈ B i
  obtain ⟨f6, hf6, htag6⟩ := exists_slot_lift6 B i (D ^ 6) (hD 6 (by decide) (by decide))
  have hcol6 : (gradedIdeal B P).colon {f6} = gradedIdeal B P :=
    gradedIdeal_colon6 hf6 (fun a => by
      rw [htag6]
      have hreg6 : IsLeftRegular (Ideal.Quotient.mk P (D ^ 6)) := by
        rw [map_pow]; exact IsLeftRegular.pow 6 hreg
      constructor
      · intro ha
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        exact hreg6 (show Ideal.Quotient.mk P (D ^ 6) * Ideal.Quotient.mk P a =
            Ideal.Quotient.mk P (D ^ 6) * 0 by
          rw [mul_comm, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ha, mul_zero])
      · intro ha; exact P.mul_mem_right _ ha)
  have hle6 : gradedIdeal B P ⊔ Ideal.span {f6} ≤ gradedIdeal B (sectionIdeal P (D ^ 6)) := by
    refine sup_le (gradedIdeal_mono6 B le_sup_left) ?_
    rw [Ideal.span_singleton_le_iff_mem, mem_gradedIdeal_of_grade hf6, htag6]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  obtain ⟨hhom6, hex6⟩ := homogeneous_cut_exact (slot B) (gradedIdeal B P)
    (gradedIdeal_homogeneous B P) i f6 hf6
  rw [hcol6] at hex6
  obtain ⟨q6, p6', hq6, hp6', hpos6⟩ := forms_of_counts hcounts (Generator B) (slot B)
    (gradedIdeal B P ⊔ Ideal.span {f6}) (gradedIdeal B (sectionIdeal P (D ^ 6)))
    hhom6 (gradedIdeal_homogeneous B _) hle6
  have hp6eq : p6' = p6 := represents_unique6 hp6' hp6
  subst hp6eq
  have hq6eq : q6 = backwardDiff i p := eq_sub_previous i hq6 hp hp hex6
  have hdp := gradedIdeal_degree_le B P hdim hp (hdiag P)
  have hdp6 := gradedIdeal_degree_le B _
    (K1_13_6_2_4.dim_le_after_section (by rw [map_pow]; exact IsLeftRegular.pow 6 hreg) hdim)
    hp6 (hdiag _)
  have hdeg := squarefree_degree I
  have hm6 := top_coeff_mono6
    ((hq6eq ▸ backwardDiff_degree_le i hdp).trans_eq hdeg.symm)
    (hdp6.trans_eq hdeg.symm) hpos6
  rw [hq6eq, backwardDiff_coeff_squarefree i hi hdp] at hm6
  have h6le : 6 * p1.coeff (squarefree I) ≤ p.coeff (squarefree (insert i I)) := by
    linarith only [s1, s2, s3, s4, s5, hm6]
  unfold mixedDegree6
  rw [mixedDegree_eq B (sectionIdeal P D) I hp1 (hdiag _),
    mixedDegree_eq B P (insert i I) hp (hdiag P),
    Finset.card_insert_of_notMem hi, pow_succ, pow_succ]
  have hpos2 : (0 : ℚ) < (2 : ℚ) ^ I.card := pow_pos (by norm_num) _
  have hpos3 : (0 : ℚ) < (3 : ℚ) ^ I.card := pow_pos (by norm_num) _
  have hrew1 : (1 / 3 : ℚ) ^ I.card * (p1.coeff (squarefree I) / (2 : ℚ) ^ I.card) =
      p1.coeff (squarefree I) / ((3 : ℚ) ^ I.card * (2 : ℚ) ^ I.card) := by
    rw [one_div, inv_pow]; ring
  have hrew2 : ((1 / 3 : ℚ) ^ I.card * (1 / 3 : ℚ)) *
      (p.coeff (squarefree (insert i I)) / ((2 : ℚ) ^ I.card * 2)) =
      p.coeff (squarefree (insert i I)) / (6 * ((3 : ℚ) ^ I.card * (2 : ℚ) ^ I.card)) := by
    rw [one_div, inv_pow]; ring
  rw [hrew1, hrew2]
  rw [div_le_div_iff₀ (mul_pos hpos3 hpos2) (mul_pos (by norm_num) (mul_pos hpos3 hpos2))]
  have hnn : (0 : ℚ) ≤ (3 : ℚ) ^ I.card * (2 : ℚ) ^ I.card := le_of_lt (mul_pos hpos3 hpos2)
  calc
    p1.coeff (squarefree I) * (6 * ((3 : ℚ) ^ I.card * (2 : ℚ) ^ I.card))
        = (6 * p1.coeff (squarefree I)) * ((3 : ℚ) ^ I.card * (2 : ℚ) ^ I.card) := by ring
    _ ≤ p.coeff (squarefree (insert i I)) * ((3 : ℚ) ^ I.card * (2 : ℚ) ^ I.card) :=
      mul_le_mul_of_nonneg_right h6le hnn

theorem divisorBound6 (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i)
    (P : Ideal K1_13_6_2.GeoJets5) (I : Finset (Fin 5)) (i : Fin 5)
    (hP : P.IsPrime) (hi : i ∉ I) (hd : OfDim P (I.card + 1))
    (D : K1_13_6_2.GeoJets5) (hD : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ∀ m ∈ (D ^ k).support, m ∈ B i)
    (hprop : D ∉ P)
    {ι : Type} (S : Finset ι) (C : ι → Ideal K1_13_6_2.GeoJets5) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι)) (hcomp : ∀ a ∈ S, Component P D (C a) (w a)) :
    (∑ a ∈ S, (w a : ℚ) * mixedDegree6 B (C a) I) ≤ mixedDegree6 B P (insert i I) := by
  let _ := hP
  have hr : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  have hdle : DimLE P (I.card + 1) := le_of_eq hd
  exact (cycleComparison6 B h0 hcoords (sectionIdeal P D) I
    (K1_13_6_2_4.dim_le_after_section hr hdle)
    S C w hinj (fun a ha => ⟨(hcomp a ha).minimal, (hcomp a ha).length_le⟩)).trans
    (properCut6 B h0 P I i hi hdle D hD hr)

def rawFamily3 (caps : Fin 5 → BJHCap) : Family := fun i => {m | Allowed3 (caps i) m}

def capFamily6 (caps : Fin 5 → BJHCap) : Family := fun i => latticePoints6 (caps i)

instance (caps : Fin 5 → BJHCap) (i : Fin 5) : Finite (capFamily6 caps i) :=
  inferInstanceAs (Finite (latticePoints6 (caps i)))

def capSum6 (caps : Fin 5 → BJHCap) (t : Grade) : BJHCap :=
  bjhSum Finset.univ (fun i => bjhScale (t i) (caps i))

theorem diagonal_cap6 (caps : Fin 5 → BJHCap) (h : ∀ i, Chamber3 (caps i)) (t : Grade) :
    diagonalExponents (capFamily6 caps) t = latticePoints6 (capSum6 caps t) := by
  have h0 (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  calc
    diagonalExponents (capFamily6 caps) t =
        ∑ i : Fin 5, diagonalExponents (capFamily6 caps) (t i • unitGrade i) := by
      conv_lhs => rw [← grade_sum t]
      exact diagonal_sum _ _ _
    _ = ∑ i : Fin 5, latticePoints6 (bjhScale (t i) (caps i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diagonal_nsmul, diagonal_unit _ h0]
      exact lattice_scale6 _ (h i) _
    _ = _ := lattice_sum6 _ _ (fun i _ => chamber3_scale (h i) (t i))

def bjhMixZ (caps : Fin 5 → BJHCap) : ℤ :=
  ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℤ) ^ (5 - J.card) *
    (let p := bjhSum J caps; bjhVolNumZ p.1 p.2.1 p.2.2)

def bjhMix (caps : Fin 5 → BJHCap) : ℕ := (bjhMixZ caps).toNat

theorem ambient_budget6 (caps : Fin 5 → BJHCap) (h : ∀ i, Chamber3 (caps i)) :
    (13824 : ℚ) * mixedDegree6 (capFamily6 caps) ⊥ Finset.univ ≤ (bjhMix caps : ℚ) := by
  have hcap : 32 * mixedDegree (capFamily6 caps) ⊥ Finset.univ =
      ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        (9 * bjhVolNumQ (capSum6 caps (positiveDiagonal J)).1
          (capSum6 caps (positiveDiagonal J)).2.1
          (capSum6 caps (positiveDiagonal J)).2.2 / 16) := by
    unfold mixedDegree
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [show (2 : ℚ) ^ 5 = 32 by norm_num, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num)]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [coeff_congr _ _ (diagonal_cap6 caps h _)]
    have hch : Chamber3 (capSum6 caps (positiveDiagonal J)) :=
      chamber3_sum _ _ (fun i _ => chamber3_scale (h i) _)
    rw [ambient_coeff6 _ hch]
  have hscale : (13824 : ℚ) * mixedDegree6 (capFamily6 caps) ⊥ Finset.univ =
      (16 / 9 : ℚ) * (32 * mixedDegree (capFamily6 caps) ⊥ Finset.univ) := by
    unfold mixedDegree6
    simp only [Finset.card_univ, Fintype.card_fin]
    ring
  rw [hscale, hcap, Finset.mul_sum]
  have hsimp :
      (∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset,
        (16 / 9 : ℚ) * ((-1 : ℚ) ^ (5 - J.card) *
          (9 * bjhVolNumQ (capSum6 caps (positiveDiagonal J)).1
            (capSum6 caps (positiveDiagonal J)).2.1
            (capSum6 caps (positiveDiagonal J)).2.2 / 16))) =
      ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        (let p := bjhSum Finset.univ (fun i => bjhScale (positiveDiagonal J i) (caps i))
         bjhVolNumQ p.1 p.2.1 p.2.2) := by
    refine Finset.sum_congr rfl fun J _ => ?_
    dsimp only [capSum6]
    ring
  rw [hsimp, bjh_remove_baseline caps]
  have hcast :
      (∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        bjhVolNumQ (bjhSum J caps).1 (bjhSum J caps).2.1 (bjhSum J caps).2.2) =
      (bjhMixZ caps : ℚ) := by
    unfold bjhMixZ bjhVolNumZ bjhVolNumQ
    push_cast
    rfl
  rw [hcast]
  exact_mod_cast (show bjhMixZ caps ≤ ((bjhMixZ caps).toNat : ℤ) by omega)

theorem pow_support_cap6 {a : BJHCap} {D : K1_13_6_2.GeoJets5}
    (hD : ∀ m ∈ D.support, Allowed3 a m) (k : ℕ) (hk : k ≤ 6) :
    ∀ m ∈ (D ^ k).support, m ∈ latticePoints6 a := by
  have hmul : ∀ n : ℕ, ∀ m ∈ (D ^ n).support, Allowed3 (bjhScale n a) m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      rw [pow_zero] at hm
      have hm0 : m = 0 := by
        simpa [MvPolynomial.support_one] using hm
      subst hm0
      simp [Allowed3]
    | succ n ih =>
      intro m hm
      rw [pow_succ] at hm
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      have hu' := ih u hu
      have hv' := hD v hv
      simp only [Allowed3, bjhScale, Finsupp.add_apply, Nat.succ_mul] at hu' hv' ⊢
      omega
  intro m hm
  have h' := hmul k m hm
  simp only [coords6, Allowed3, bjhScale] at h' ⊢
  have h1 := Nat.mul_le_mul_right a.1 hk
  have h2 := Nat.mul_le_mul_right a.2.1 hk
  have h3 := Nat.mul_le_mul_right a.2.2 hk
  omega

end BJH3

/-! ## Section 4: `buy_divisors_78`, `residual_strata_78`, `isolated_bound_78`, `singular_bound_78`, `highCurve_bound_78` -/

section Strata78

open Polynomial Finset MvPolynomial UniqueFactorizationMonoid
open P3 (K I node)
open K1_13 (Geom Row Shape shape InBox embed extend atJet OnFactor OrderAt indexDegree chart ceilDiv mixed32)
open K1_13_4 (Lower inclX inclConst GenericX lowerIndex LowerOrder trajectory translate)
open K1_13_6 (GeoJets GeoField toGeneric separant)
open K1_13_7 (LowerCaps ProperLowerPair LowerPoint pointIdeal pairIdeal tripleIdeal
  localColength genericRow lowerPoint lowerPoint_injective RegularAt)
open K1_13_7_3 (inclX_injective support_toGeneric clear_denominators eval_toGeneric
  order_toGeneric order_cancel order_clear caps_of_support ne_of_support caps_mul proper_clear)
open K1_13_7_3_2 (iterPartial source_support translate_iter exact_iter_not_dvd exists_separant)
open Koala6978.Jet4 (Messages6978)
open scoped BigOperators

abbrev fatOrder78 : ℕ := 18873
abbrev divisorOrder78 : ℕ := 17200
abbrev residualOrder78 : ℕ := fatOrder78 - divisorOrder78 + 1
abbrev isolatedOrder78 : ℕ := 170
abbrev curveLength78 : ℕ :=
  (fatOrder78 - isolatedOrder78 + 1) * (fatOrder78 - divisorOrder78 + 2 - isolatedOrder78)
abbrev pointLength78 : ℕ := fatOrder78 * residualOrder78 * isolatedOrder78
abbrev resBox78 : Shape := ⟨405380800, 137080000, 0⟩

def bucketBox78 : Fin 4 → Shape × Shape
  | 0 => (⟨17682, 5739, 0⟩, ⟨405380800, 137080000, 0⟩)
  | 1 => (⟨17682, 8208, 0⟩, ⟨405380800, 42462800, 0⟩)
  | 2 => (⟨24250, 5739, 0⟩, ⟨137080000, 137080000, 0⟩)
  | 3 => (⟨24250, 8208, 0⟩, ⟨112963600, 42462800, 0⟩)

def HighCurve78 (P Q : Row 3) (y : LowerPoint) : Prop :=
  ∃ q : PrimeSpectrum K1_13_7.Lower,
    q.asIdeal ∈ (pairIdeal P Q).minimalPrimes ∧ q.asIdeal.height = 2 ∧
      q.asIdeal ≤ pointIdeal y ∧
      (curveLength78 : ℕ∞) ≤ localColength q (pairIdeal P Q) ∧
      localColength q (pairIdeal P Q) < ⊤

def IsolatedFat78 (P Q R : Row 3) (y : LowerPoint) : Prop :=
  ∃ q : PrimeSpectrum K1_13_7.Lower,
    q.asIdeal = pointIdeal y ∧ q.asIdeal ∈ (tripleIdeal P Q R).minimalPrimes ∧
      (pointLength78 : ℕ∞) ≤ localColength q (tripleIdeal P Q R) ∧
      localColength q (tripleIdeal P Q R) < ⊤

/-! ### 4.1 `buy_divisors_78` with `indexDegree H' ≤ 6000` vs `> 6000` split -/

private theorem exact_exponent_78 {P f : Lower} (hf : Prime f)
    (hlow : K1_13_7_3.LowPowers P divisorOrder78) :
    ∃ a < divisorOrder78, f ^ a ∣ P ∧ ¬ f ^ (a + 1) ∣ P := by
  classical
  have hex : ∃ n : ℕ, ¬ f ^ n ∣ P := ⟨divisorOrder78, hlow f hf⟩
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    have hz : Nat.find hex = 0 := by omega
    exact Nat.find_spec hex (by simp [hz])
  have hle := Nat.find_min' hex (hlow f hf)
  let a := Nat.find hex - 1
  have ha : a + 1 = Nat.find hex := Nat.sub_add_cancel hpos
  refine ⟨a, by omega, not_not.mp (Nat.find_min hex (by omega : a < Nat.find hex)), ?_⟩
  rw [ha]
  exact Nat.find_spec hex

private theorem index_weight_78 (m : K1_13_7_3_2.Exponent) :
    Finsupp.weight (R := ℕ) (Fin.val : Fin 3 → ℕ) m = m.sum (fun i e => i.val * e) := by
  simp only [Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm]

private def admissible78 (P : Lower) (pb pj : ℕ) : Submodule GenericX Lower where
  carrier := {Q |
    (∀ m ∈ Q.support, m.degree ≤ pb ∧
      Finsupp.weight (R := ℕ) (Fin.val : Fin 3 → ℕ) m ≤ pj) ∧
    ∀ y, LowerOrder P y fatOrder78 → LowerOrder Q y residualOrder78}
  zero_mem' := by simp [LowerOrder]
  add_mem' := by
    intro Q R hQ hR
    change (_ ∧ _) at hQ hR ⊢
    refine ⟨fun m hm => ?_, fun y hy m hm => ?_⟩
    · exact (Finset.mem_union.mp (support_add hm)).elim (hQ.1 m) (hR.1 m)
    · rw [map_add] at hm
      exact (Finset.mem_union.mp (support_add hm)).elim (hQ.2 y hy m) (hR.2 y hy m)
  smul_mem' := by
    intro c Q hQ
    change (_ ∧ _) at hQ ⊢
    rw [Algebra.smul_def]
    change (_ ∧ ∀ y, LowerOrder P y fatOrder78 → LowerOrder (MvPolynomial.C c * Q) y residualOrder78)
    refine ⟨fun m hm => hQ.1 m (support_C_mul_le Q c hm), fun y hy m hm => ?_⟩
    rw [map_mul, show translate y (MvPolynomial.C c) = MvPolynomial.C c by simp [K1_13_4.translate]] at hm
    exact hQ.2 y hy m (support_C_mul_le (translate y Q) c hm)

private theorem iter_mem_admissible78 {P : Lower} {pb pj : ℕ} (hb : P.totalDegree ≤ pb)
    (hj : lowerIndex P ≤ pj) (i : Fin 3) {a : ℕ} (ha : a < divisorOrder78) :
    iterPartial i a P ∈ admissible78 P pb pj := by
  refine ⟨fun m hm => ?_, fun y hy m hm => ?_⟩
  · have hs := source_support i a P hm
    have htotal := (le_totalDegree hs).trans hb
    change (m + Finsupp.single i a).degree ≤ _ at htotal
    rw [map_add, Finsupp.degree_single] at htotal
    have hindex := (Finset.le_sup (f := fun x : K1_13_7_3_2.Exponent => x.sum (fun j e => j.val * e)) hs).trans hj
    rw [← index_weight_78, map_add] at hindex
    exact ⟨(Nat.le_add_right _ _).trans htotal, (Nat.le_add_right _ _).trans hindex⟩
  · rw [translate_iter] at hm
    have hord := hy _ (source_support i a (translate y P) hm)
    change fatOrder78 ≤ (m + Finsupp.single i a).degree at hord
    change residualOrder78 ≤ m.degree
    rw [map_add, Finsupp.degree_single] at hord
    change a < 17200 at ha
    change 18873 ≤ m.degree + a at hord
    change 1674 ≤ m.degree
    omega

private theorem proper_partial_78 (P : Lower) (hP : P ≠ 0) {pb pj : ℕ}
    (hpb : pb < K1.p) (hb : P.totalDegree ≤ pb) (hj : lowerIndex P ≤ pj)
    (hlow : K1_13_7_3.LowPowers P divisorOrder78) :
    ∃ Q : Lower, Q ≠ 0 ∧ Q.totalDegree ≤ pb ∧ lowerIndex Q ≤ pj ∧ IsRelPrime P Q ∧
      ∀ y, LowerOrder P y fatOrder78 → LowerOrder Q y residualOrder78 := by
  classical
  let partials : Set Lower := {Q | ∃ (i : Fin 3) (a : ℕ), a < divisorOrder78 ∧ Q = iterPartial i a P}
  let N := Submodule.span GenericX partials
  have hN : N ≤ admissible78 P pb pj := Submodule.span_le.mpr (by
    rintro _ ⟨i, a, ha, rfl⟩
    exact iter_mem_admissible78 hb hj i ha)
  have hPN : P ∈ N := Submodule.subset_span ⟨0, 0, by decide, rfl⟩
  let _ : StrongNormalizationMonoid Lower := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : Infinite GenericX := Infinite.of_injective inclConst inclConst.injective
  let factors := (normalizedFactors P).toFinset
  let forbidden : Option ↥factors → Submodule GenericX N
    | none => ⊥
    | some f => ((Ideal.span {f.val}).restrictScalars GenericX).comap N.subtype
  have hproper (k : Option ↥factors) : forbidden k ≠ ⊤ := by
    cases k with
    | none =>
      intro he
      have hm : (⟨P, hPN⟩ : N) ∈ forbidden none := he ▸ Submodule.mem_top
      exact hP (congrArg Subtype.val ((Submodule.mem_bot GenericX).mp hm))
    | some f =>
      have hm : f.val ∈ normalizedFactors P := Multiset.mem_toFinset.mp f.property
      have hf := prime_of_normalized_factor f.val hm
      have hfp := dvd_of_mem_normalizedFactors hm
      obtain ⟨i, hi⟩ := exists_separant hf
        (((totalDegree_le_of_dvd_of_isDomain hfp hP).trans hb).trans_lt hpb)
      obtain ⟨a, ha, hdiv, hnext⟩ := exact_exponent_78 hf hlow
      obtain ⟨U, hU⟩ := hdiv
      have hnd : ¬ f.val ∣ U := by
        rintro ⟨V, hv⟩
        exact hnext ⟨V, by rw [hU, hv, pow_succ, mul_assoc]⟩
      have hc : ¬ f.val ∣ iterPartial i a P := by
        rw [hU]
        exact exact_iter_not_dvd i hf hi a (ha.trans (by decide)) hnd
      let G : N := ⟨iterPartial i a P, Submodule.subset_span ⟨i, a, ha, rfl⟩⟩
      intro he
      have hg : G ∈ forbidden (some f) := he ▸ Submodule.mem_top
      exact hc (Ideal.mem_span_singleton.mp hg)
  obtain ⟨Q, hQ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (ι := Option ↥factors) (K := GenericX) (M := N) forbidden hproper
  have hgood := hN Q.property
  refine ⟨Q.val, ?_, ?_, ?_, ?_, hgood.2⟩
  · exact fun hz => hQ none ((Submodule.mem_bot GenericX).mpr (Subtype.ext hz))
  · exact Finset.sup_le (fun m hm => (hgood.1 m hm).1)
  · exact Finset.sup_le (fun m hm => (index_weight_78 m) ▸ (hgood.1 m hm).2)
  · apply (isRelPrime_iff_no_prime_factors hP).mpr
    intro d hdP hdQ hd
    obtain ⟨f, hf, hassoc⟩ := exists_mem_normalizedFactors_of_dvd hP hd.irreducible hdP
    exact hQ (some ⟨f, Multiset.mem_toFinset.mpr hf⟩)
      (Ideal.mem_span_singleton.mpr (hassoc.dvd_iff_dvd_left.mp hdQ))

private theorem lowerIndex_eq_weighted (F : Lower) :
    lowerIndex F = MvPolynomial.weightedTotalDegree Fin.val F := by
  unfold lowerIndex MvPolynomial.weightedTotalDegree
  simp only [Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm]

private theorem weighted_pow_lower {F : Lower} (hF : F ≠ 0) (n : ℕ) :
    MvPolynomial.weightedTotalDegree Fin.val (F ^ n) =
      n * MvPolynomial.weightedTotalDegree Fin.val F := by
  induction n with
  | zero => rw [pow_zero, ← MvPolynomial.C_1, MvPolynomial.weightedTotalDegree_C, zero_mul]
  | succ n ih =>
    rw [pow_succ, MvPolynomial.weightedTotalDegree_mul Fin.val _ _ (pow_ne_zero _ hF) hF, ih,
      Nat.succ_mul]

private theorem split_high_78 (R : Lower) (hR : R ≠ 0) (b j τ : ℕ) (hτ : 0 < τ)
    (hb : R.totalDegree ≤ b) (hj : lowerIndex R ≤ j) :
    ∃ H A P : Lower, H ≠ 0 ∧ A ≠ 0 ∧ P ≠ 0 ∧ R = A * P ∧ H ^ τ ∣ A ∧ A ∣ H ^ b ∧
      H.totalDegree ≤ b / τ ∧ lowerIndex H ≤ j / τ ∧
      P.totalDegree ≤ b ∧ lowerIndex P ≤ j ∧
      ∀ f : Lower, Prime f → ¬ f ^ τ ∣ P := by
  classical
  let : StrongNormalizationMonoid Lower := UniqueFactorizationMonoid.strongNormalizationMonoid
  let factors := normalizedFactors R
  let high := factors.filter (fun f => τ ≤ factors.count f)
  let low := factors.filter (fun f => ¬ τ ≤ factors.count f)
  let H := high.dedup.prod
  let A := high.prod
  obtain ⟨u, hu⟩ := prod_normalizedFactors hR
  let P := low.prod * (u : Lower)
  have hpart : high + low = factors := Multiset.filter_add_not _ _
  have hRAP : R = A * P := by
    change R = high.prod * (low.prod * (u : Lower))
    rw [← mul_assoc, ← Multiset.prod_add, hpart]
    exact hu.symm
  have hhigh : high ≤ factors := Multiset.filter_le _ _
  have hlow : low ≤ factors := Multiset.filter_le _ _
  have hdedup : high.dedup ≤ factors := (Multiset.dedup_le _).trans hhigh
  have hH : H ≠ 0 := Multiset.prod_ne_zero fun hz =>
    zero_notMem_normalizedFactors R (Multiset.mem_of_le hdedup hz)
  have hA : A ≠ 0 := left_ne_zero_of_mul (hRAP ▸ hR)
  have hP : P ≠ 0 := right_ne_zero_of_mul (hRAP ▸ hR)
  have factors_of_sub {s : Multiset Lower} (hs : s ≤ factors) : normalizedFactors s.prod = s := by
    calc
      normalizedFactors s.prod = s.map normalize :=
        normalizedFactors_prod_eq s fun f hf => irreducible_of_normalized_factor f
          (Multiset.mem_of_le hs hf)
      _ = s.map id := Multiset.map_congr rfl fun f hf =>
        normalize_normalized_factor f (Multiset.mem_of_le hs hf)
      _ = s := Multiset.map_id' s
  have hnfH : normalizedFactors H = high.dedup := factors_of_sub hdedup
  have hnfA : normalizedFactors A = high := factors_of_sub hhigh
  have hnfP : normalizedFactors P = low :=
    (Associated.normalizedFactors_eq (show Associated low.prod P from ⟨u, rfl⟩)).symm.trans
      (factors_of_sub hlow)
  have hpurchase : H ^ τ ∣ A := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hH) hA,
      normalizedFactors_pow, hnfH, hnfA, Multiset.le_iff_count]
    intro f
    rw [Multiset.count_nsmul, Multiset.count_dedup]
    by_cases hf : f ∈ high
    · have ht : τ ≤ factors.count f := (Multiset.mem_filter.mp hf).2
      have hc : high.count f = factors.count f :=
        Multiset.count_filter_of_pos (p := fun g => τ ≤ factors.count g) ht
      simpa only [hf, ite_true, mul_one, hc] using ht
    · simp [hf]
  have deg_pos {f : Lower} (hf : Prime f) : 0 < f.totalDegree := by
    by_contra! h
    have he : f = MvPolynomial.C (f.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have hc : f.coeff 0 ≠ 0 := fun hz => hf.ne_zero (by rw [he, hz, map_zero])
    exact hf.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  have wpow (w : Fin 3 → ℕ) {F : Lower} (hF : F ≠ 0) (n : ℕ) :
      MvPolynomial.weightedTotalDegree w (F ^ n) = n * MvPolynomial.weightedTotalDegree w F := by
    induction n with
    | zero => rw [pow_zero, ← MvPolynomial.C_1, MvPolynomial.weightedTotalDegree_C, zero_mul]
    | succ n ih =>
        rw [pow_succ, MvPolynomial.weightedTotalDegree_mul w _ _ (pow_ne_zero _ hF) hF, ih,
          Nat.succ_mul]
  have hexponent (f : Lower) (hf : f ∈ factors) : factors.count f ≤ b := by
    have hp := prime_of_normalized_factor f hf
    have hdiv : f ^ factors.count f ∣ R := by
      rw [Multiset.pow_count]
      exact (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
        (prod_normalizedFactors hR).dvd
    have hdegree := MvPolynomial.weightedTotalDegree_le_of_dvd (1 : Fin 3 → ℕ) hdiv hR
    rw [wpow _ hp.ne_zero, MvPolynomial.weightedTotalDegree_one,
      MvPolynomial.weightedTotalDegree_one] at hdegree
    exact (Nat.le_mul_of_pos_right _ (deg_pos hp)).trans (hdegree.trans hb)
  have hremoved : A ∣ H ^ b := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hA (pow_ne_zero _ hH),
      normalizedFactors_pow, hnfH, hnfA, Multiset.le_iff_count]
    intro f
    rw [Multiset.count_nsmul, Multiset.count_dedup]
    by_cases hf : f ∈ high
    · simp only [hf, ite_true, mul_one]
      exact (Multiset.count_le_of_le f hhigh).trans (hexponent f (Multiset.mem_of_le hhigh hf))
    · simp [hf]
  have hAdiv : A ∣ R := ⟨P, hRAP⟩
  have hPdiv : P ∣ R := ⟨A, hRAP.trans (mul_comm A P)⟩
  have hbudget (w : Fin 3 → ℕ) (B : ℕ) (hB : MvPolynomial.weightedTotalDegree w R ≤ B) :
      MvPolynomial.weightedTotalDegree w H ≤ B / τ := by
    have hd := MvPolynomial.weightedTotalDegree_le_of_dvd w (hpurchase.trans hAdiv) hR
    rw [wpow w hH, Nat.mul_comm τ] at hd
    exact (Nat.le_div_iff_mul_le hτ).mpr (hd.trans hB)
  refine ⟨H, A, P, hH, hA, hP, hRAP, hpurchase, hremoved, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [MvPolynomial.weightedTotalDegree_one] using
      (hbudget 1 b (by simpa only [MvPolynomial.weightedTotalDegree_one] using hb))
  · simpa only [← lowerIndex_eq_weighted] using
      (hbudget Fin.val j (by simpa only [← lowerIndex_eq_weighted] using hj))
  · exact (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hPdiv hR).trans hb
  · rw [lowerIndex_eq_weighted] at hj ⊢
    exact (MvPolynomial.weightedTotalDegree_le_of_dvd Fin.val hPdiv hR).trans hj
  · intro f hf hdiv
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hf.ne_zero) hP).mp hdiv
    rw [hf.irreducible.normalizedFactors_pow, hnfP, Multiset.le_iff_count] at hle
    have hc := hle (normalize f)
    rw [Multiset.count_replicate_self, Multiset.count_filter] at hc
    split at hc <;> omega

theorem buy_divisors_78 (E : Low6969Fat.FatEquations) :
    ∃ (k : Fin 4) (D P Q : Row 3),
      let db := (bucketBox78 k).1
      let pb := (bucketBox78 k).2
      D ≠ 0 ∧ LowerCaps D db.b db.j ∧
      LowerCaps P pb.b pb.j ∧ LowerCaps Q pb.b pb.j ∧
      LowerCaps P resBox78.b resBox78.j ∧ LowerCaps Q resBox78.b resBox78.j ∧
      ProperLowerPair P Q ∧ ∀ S : Polynomial Geom,
        (atJet E.common S = 0 ∨ OrderAt E.residual S fatOrder78) →
        atJet D S = 0 ∨ (OrderAt P S fatOrder78 ∧ OrderAt Q S residualOrder78) := by
  let R := MvPolynomial.map inclX E.residual
  have hsR : E.residual.support = R.support := (support_toGeneric _).symm
  have hnR : R ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ inclX_injective)).mpr E.residual_ne
  have hbR : R.totalDegree ≤ resBox78.b := by
    simpa only [MvPolynomial.totalDegree, hsR] using E.residual_total
  have hjR : lowerIndex R ≤ resBox78.j := by
    simpa only [lowerIndex, indexDegree, hsR] using E.residual_index
  obtain ⟨H, A, P, hnH, hnA, hnP, heq, hpurch, hdiv, hbH, hjH, hbP, hjP, hlow⟩ :=
    split_high_78 R hnR resBox78.b resBox78.j divisorOrder78 (by decide) hbR hjR
  have hsumB : divisorOrder78 * H.totalDegree + P.totalDegree ≤ resBox78.b := by
    have wpow1 (n : ℕ) : MvPolynomial.weightedTotalDegree (1 : Fin 3 → ℕ) (H ^ n) =
        n * MvPolynomial.weightedTotalDegree (1 : Fin 3 → ℕ) H := by
      induction n with
      | zero => rw [pow_zero, ← MvPolynomial.C_1, MvPolynomial.weightedTotalDegree_C, zero_mul]
      | succ n ih =>
        rw [pow_succ, MvPolynomial.weightedTotalDegree_mul _ _ _ (pow_ne_zero _ hnH) hnH, ih,
          Nat.succ_mul]
    have h1 := MvPolynomial.weightedTotalDegree_le_of_dvd (1 : Fin 3 → ℕ) hpurch hnA
    rw [wpow1, MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one] at h1
    have h2 : R.totalDegree = A.totalDegree + P.totalDegree := by
      rw [heq, MvPolynomial.totalDegree_mul_of_isDomain hnA hnP]
    omega
  have hsumJ : divisorOrder78 * lowerIndex H + lowerIndex P ≤ resBox78.j := by
    have h1 := MvPolynomial.weightedTotalDegree_le_of_dvd Fin.val hpurch hnA
    rw [weighted_pow_lower hnH] at h1
    have h2 : MvPolynomial.weightedTotalDegree Fin.val R =
        MvPolynomial.weightedTotalDegree Fin.val A + MvPolynomial.weightedTotalDegree Fin.val P := by
      rw [heq, MvPolynomial.weightedTotalDegree_mul Fin.val _ _ hnA hnP]
    rw [lowerIndex_eq_weighted, lowerIndex_eq_weighted]
    rw [lowerIndex_eq_weighted] at hjR
    omega
  let k : Fin 4 :=
    if H.totalDegree ≤ 17000 then
      if lowerIndex H ≤ 5500 then 0 else 1
    else
      if lowerIndex H ≤ 5500 then 2 else 3
  have hbP' : P.totalDegree ≤ (bucketBox78 k).2.b := by
    dsimp only [k]
    split_ifs with hB hJ hJ
    · exact hbP
    · exact hbP
    · change P.totalDegree ≤ 137080000
      change 17200 * H.totalDegree + P.totalDegree ≤ 405380800 at hsumB
      omega
    · change P.totalDegree ≤ 112963600
      change 17200 * H.totalDegree + P.totalDegree ≤ 405380800 at hsumB
      omega
  have hjP' : lowerIndex P ≤ (bucketBox78 k).2.j := by
    dsimp only [k]
    split_ifs with hB hJ hJ
    · exact hjP
    · change lowerIndex P ≤ 42462800
      change 17200 * lowerIndex H + lowerIndex P ≤ 137080000 at hsumJ
      omega
    · exact hjP
    · change lowerIndex P ≤ 42462800
      change 17200 * lowerIndex H + lowerIndex P ≤ 137080000 at hsumJ
      omega
  have hpk_le_res : (bucketBox78 k).2.b ≤ resBox78.b ∧ (bucketBox78 k).2.j ≤ resBox78.j := by
    dsimp only [k]; split_ifs <;> decide
  obtain ⟨Q, hnQ, hbQ', hjQ', hrel, horderQ⟩ :=
    proper_partial_78 P hnP (hpk_le_res.1.trans_lt (by decide : resBox78.b < K1.p)) hbP' hjP' hlow
  obtain ⟨dH, H', _, hsH, hmH⟩ := clear_denominators H
  obtain ⟨dP, P', hdP, hsP, hmP⟩ := clear_denominators P
  obtain ⟨dQ, Q', hdQ, hsQ, hmQ⟩ := clear_denominators Q
  have hnH' := ne_of_support hsH hnH
  have hcover : ∀ S : Polynomial Geom,
      (atJet E.common S = 0 ∨ OrderAt E.residual S fatOrder78) →
      atJet (E.common * H') S = 0 ∨ (OrderAt P' S fatOrder78 ∧ OrderAt Q' S residualOrder78) := by
    intro S hS
    by_cases hd : atJet (E.common * H') S = 0
    · exact Or.inl hd
    right
    have hc : atJet E.common S ≠ 0 := fun h => hd (by
      simp [atJet, show MvPolynomial.eval (K1_13.jet S) E.common = 0 from h])
    have hHval : MvPolynomial.eval (trajectory S) H ≠ 0 := by
      intro hz
      have hh := eval_toGeneric H' S
      rw [hmH, map_mul, hz, mul_zero] at hh
      have hz' : atJet H' S = 0 := inclX_injective (hh.symm.trans (map_zero _).symm)
      exact hd (by simp [atJet, show MvPolynomial.eval (K1_13.jet S) H' = 0 from hz'])
    have hAval : MvPolynomial.eval (trajectory S) A ≠ 0 := by
      have hh := map_dvd (MvPolynomial.eval (trajectory S)) hdiv
      rw [map_pow] at hh
      intro hz
      exact pow_ne_zero _ hHval (zero_dvd_iff.mp (hz ▸ hh))
    have hRord : LowerOrder R (trajectory S) fatOrder78 :=
      (order_toGeneric E.residual S _).mpr (hS.resolve_left hc)
    rw [heq] at hRord
    have hPord := order_cancel hAval hRord
    exact ⟨order_clear hdP hmP S hPord, order_clear hdQ hmQ S (horderQ _ hPord)⟩
  have hHcap : LowerCaps (E.common * H') (bucketBox78 k).1.b (bucketBox78 k).1.j := by
    have hH_b : H.totalDegree ≤ (bucketBox78 k).1.b - 682 := by
      dsimp only [k]
      split_ifs with hB hJ hJ
      · exact hB.trans (by decide)
      · exact hB.trans (by decide)
      · exact hbH.trans (by decide)
      · exact hbH.trans (by decide)
    have hH_j : lowerIndex H ≤ (bucketBox78 k).1.j - 239 := by
      dsimp only [k]
      split_ifs with hB hJ hJ
      · exact hJ.trans (by decide)
      · exact hjH.trans (by decide)
      · exact hJ.trans (by decide)
      · exact hjH.trans (by decide)
    have hcH : LowerCaps H' ((bucketBox78 k).1.b - 682) ((bucketBox78 k).1.j - 239) :=
      caps_of_support hsH hH_b hH_j
    have hm := caps_mul E.common_ne hnH' ⟨E.common_total, E.common_index⟩ hcH
    have hge : 682 ≤ (bucketBox78 k).1.b ∧ 239 ≤ (bucketBox78 k).1.j := by
      dsimp only [k]; split_ifs <;> decide
    have hm1 : (E.common * H').totalDegree ≤ 682 + ((bucketBox78 k).1.b - 682) := hm.1
    have hm2 : indexDegree (E.common * H') ≤ 239 + ((bucketBox78 k).1.j - 239) := hm.2
    exact ⟨by omega, by omega⟩
  refine ⟨k, E.common * H', P', Q', mul_ne_zero E.common_ne hnH', hHcap,
    caps_of_support hsP hbP' hjP', caps_of_support hsQ hbQ' hjQ',
    caps_of_support hsP (hbP'.trans hpk_le_res.1) (hjP'.trans hpk_le_res.2),
    caps_of_support hsQ (hbQ'.trans hpk_le_res.1) (hjQ'.trans hpk_le_res.2),
    ⟨ne_of_support hsP hnP, ne_of_support hsQ hnQ, proper_clear hnP hnQ hrel hdP hdQ hmP hmQ⟩,
    hcover⟩

/-! ### 4.2 `residual_strata_78` -/

private def thirdCuts78 (P Q : Row 3) : Submodule Geom (Row 3) where
  carrier := {R | LowerCaps R resBox78.b resBox78.j ∧
    ∀ S : Polynomial Geom, OrderAt P S fatOrder78 → OrderAt Q S residualOrder78 →
      OrderAt R S isolatedOrder78}
  zero_mem' := by
    constructor
    · simp [LowerCaps, indexDegree]
    · intro S _ _
      change ∀ m ∈ (K1_13_7_4.shiftHom S 0).support, _
      simp
  add_mem' := by
    intro R T hR hT
    change LowerCaps R _ _ ∧ _ at hR
    change LowerCaps T _ _ ∧ _ at hT
    obtain ⟨⟨hRb, hRj⟩, hr⟩ := hR
    obtain ⟨⟨hTb, hTj⟩, ht⟩ := hT
    change LowerCaps (R + T) _ _ ∧ _
    refine ⟨⟨(MvPolynomial.totalDegree_add R T).trans (max_le hRb hTb), ?_⟩, ?_⟩
    · apply Finset.sup_le
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
      · exact (Finset.le_sup hm).trans hRj
      · exact (Finset.le_sup hm).trans hTj
    · intro S hp hq m hm
      change m ∈ (K1_13_7_4.shiftHom S (R + T)).support at hm
      rw [map_add] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
      · exact hr S hp hq m hm
      · exact ht S hp hq m hm
  smul_mem' := by
    intro a R hR
    change LowerCaps R _ _ ∧ _ at hR
    obtain ⟨⟨hRb, hRj⟩, hr⟩ := hR
    change LowerCaps (a • R) _ _ ∧ _
    have hs : a • R = MvPolynomial.C (Polynomial.C a) * R := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_eq Geom (Polynomial Geom) (Row 3)]
      rfl
    rw [hs]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (Finset.sup_mono (K1_13_7_4.support_mul_C_subset R (Polynomial.C a))).trans hRb
    · exact (Finset.sup_mono (K1_13_7_4.support_mul_C_subset R (Polynomial.C a))).trans hRj
    · intro S hp hq m hm
      change m ∈ (K1_13_7_4.shiftHom S (MvPolynomial.C (Polynomial.C a) * R)).support at hm
      rw [map_mul, K1_13_7_4.shiftHom, MvPolynomial.eval₂Hom_C] at hm
      exact hr S hp hq m (K1_13_7_4.support_mul_C_subset _ _ hm)

private theorem local_length_78 : K1_13_7_4.c2 :=
  K1_13_7_4_2.of_children K1_13_7_4_2_1.proof K1_13_7_4_2_2.proof

private theorem avoid_low_78 {P Q : Row 3}
    (hpq : ProperLowerPair P Q) (hp : LowerCaps P resBox78.b resBox78.j)
    (hq : LowerCaps Q resBox78.b resBox78.j) :
    ∃ R ∈ thirdCuts78 P Q, ∀ (q : PrimeSpectrum K1_13_7.Lower),
      q.asIdeal ∈ (pairIdeal P Q).minimalPrimes →
      localColength q (pairIdeal P Q) < (curveLength78 : ℕ∞) → genericRow R ∉ q.asIdeal := by
  classical
  let partials (F : Row 3) (d : ℕ) : Set (Row 3) :=
    {D | ∃ a, K1_13_7_4.multiOrder a < d ∧ D = K1_13_7_4.hassePartial a F}
  let V := Submodule.span Geom (partials P 18704 ∪ partials Q 1505)
  have hadm : V ≤ thirdCuts78 P Q := by
    apply Submodule.span_le.mpr
    rintro D (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · refine ⟨K1_13_7_4.hasse_caps a hp, ?_⟩
      intro S hPS _ m hm
      exact (by dsimp only [isolatedOrder78, fatOrder78]; omega :
          isolatedOrder78 ≤ fatOrder78 - K1_13_7_4.multiOrder a).trans
        (K1_13_7_4.hasse_order P S a _ hPS m hm)
    · refine ⟨K1_13_7_4.hasse_caps a hq, ?_⟩
      intro S _ hQS m hm
      exact (by dsimp only [isolatedOrder78, residualOrder78, fatOrder78, divisorOrder78]; omega :
          isolatedOrder78 ≤ residualOrder78 - K1_13_7_4.multiOrder a).trans
        (K1_13_7_4.hasse_order Q S a _ hQS m hm)
  let bad := {p : Ideal K1_13_7.Lower | p ∈ (pairIdeal P Q).minimalPrimes ∧
    ∃ q : PrimeSpectrum K1_13_7.Lower, q.asIdeal = p ∧
      localColength q (pairIdeal P Q) < (curveLength78 : ℕ∞)}
  have hf : bad.Finite :=
    (pairIdeal P Q).finite_minimalPrimes_of_isNoetherianRing.subset fun _ h => h.1
  have hw : ∀ p ∈ bad, ∃ R ∈ V, genericRow R ∉ p := by
    intro p hp'
    obtain ⟨hmin, q, rfl, hsmall⟩ := hp'
    have hheight : q.asIdeal.height = 2 := K1_13_7_4.pair_height hpq hmin
    by_contra! h
    have hP : K1_13_7_4.VanishesTo q (genericRow P) 18704 :=
      K1_13_7_4_1.proof q P 18704 hheight fun a ha => h _ (Submodule.subset_span (Or.inl ⟨a, ha, rfl⟩))
    have hQ : K1_13_7_4.VanishesTo q (genericRow Q) 1505 :=
      K1_13_7_4_1.proof q Q 1505 hheight fun a ha => h _ (Submodule.subset_span (Or.inr ⟨a, ha, rfl⟩))
    have hrange : Ideal.span (Set.range ![genericRow P, genericRow Q]) = pairIdeal P Q := by
      simp only [pairIdeal, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union]
    have hlarge := local_length_78 2 (Or.inl rfl) q ![genericRow P, genericRow Q] ![18704, 1505]
      hheight (hrange ▸ hmin)
      (by simp [Fin.forall_fin_two]) (by simpa [Fin.forall_fin_two] using And.intro hP hQ)
    have hnum : (∏ i : Fin 2, (![18704, 1505] : Fin 2 → ℕ) i) = curveLength78 := by
      rw [Fin.prod_univ_two]; decide
    rw [hnum, hrange] at hlarge
    exact (not_le_of_gt hsmall) hlarge
  obtain ⟨R, hR, havoid⟩ := K1_13_7_4.exists_avoiding V bad hf hw
  exact ⟨R, hadm hR, fun q hmin hlow => havoid q.asIdeal ⟨hmin, q, rfl, hlow⟩⟩

theorem residual_strata_78 (P Q : Row 3) (hpq : ProperLowerPair P Q)
    (hP : LowerCaps P resBox78.b resBox78.j)
    (hQ : LowerCaps Q resBox78.b resBox78.j) :
    ∃ R : Row 3, LowerCaps R resBox78.b resBox78.j ∧
      ∀ S : Polynomial Geom, OrderAt P S fatOrder78 → OrderAt Q S residualOrder78 →
        HighCurve78 P Q (lowerPoint S) ∨ IsolatedFat78 P Q R (lowerPoint S) := by
  obtain ⟨R, hR, havoid⟩ := avoid_low_78 hpq hP hQ
  refine ⟨R, hR.1, ?_⟩
  intro S hPS hQS
  by_cases hhigh : HighCurve78 P Q (lowerPoint S)
  · exact Or.inl hhigh
  right
  let q := K1_13_7_4.pointPrime (lowerPoint S)
  have hRub := hR.2 S hPS hQS
  have hp : K1_13_7_4.VanishesTo q (genericRow P) fatOrder78 := K1_13_7_4.point_order hPS
  have hq : K1_13_7_4.VanishesTo q (genericRow Q) residualOrder78 := K1_13_7_4.point_order hQS
  have hr : K1_13_7_4.VanishesTo q (genericRow R) isolatedOrder78 := K1_13_7_4.point_order hRub
  have hle : tripleIdeal P Q R ≤ q.asIdeal := K1_13_7_4.triple_le_iff.mpr
    ⟨K1_13_7_4.vanishes_at_prime (by decide) hp, K1_13_7_4.vanishes_at_prime (by decide) hq,
      K1_13_7_4.vanishes_at_prime (by decide) hr⟩
  have height_three_of_le (p : PrimeSpectrum K1_13_7.Lower)
      (hpI : tripleIdeal P Q R ≤ p.asIdeal) (hpq' : p.asIdeal ≤ q.asIdeal) :
      p.asIdeal.height = 3 := by
    obtain ⟨I, hI, hIp⟩ := Ideal.exists_minimalPrimes_le
      (K1_13_7_4.pair_le_iff.mpr ⟨(K1_13_7_4.triple_le_iff.mp hpI).1,
        (K1_13_7_4.triple_le_iff.mp hpI).2.1⟩)
    let t : PrimeSpectrum K1_13_7.Lower := ⟨I, hI.isPrime⟩
    have : I.IsPrime := hI.isPrime
    have ht : t.asIdeal.height = 2 := K1_13_7_4.pair_height hpq hI
    have hlow : localColength t (pairIdeal P Q) < (curveLength78 : ℕ∞) := by
      apply lt_of_not_ge
      intro h
      exact hhigh ⟨t, hI, ht, hIp.trans hpq', h, K1_13_7_4.localColength_lt_top hI⟩
    have hlt : t.asIdeal < p.asIdeal := by
      apply lt_of_le_of_ne hIp
      intro heq
      apply havoid t hI hlow
      change genericRow R ∈ I
      rw [heq]
      exact (K1_13_7_4.triple_le_iff.mp hpI).2.2
    have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [ht] at hh
    exact le_antisymm (K1_13_7_4.height_le_three p) hh
  have hheight := height_three_of_le q hle le_rfl
  have hmin : q.asIdeal ∈ (tripleIdeal P Q R).minimalPrimes := by
    refine ⟨⟨q.isPrime, hle⟩, ?_⟩
    intro I hI hIq
    let p : PrimeSpectrum K1_13_7.Lower := ⟨I, hI.1⟩
    have : I.IsPrime := hI.1
    have hph := height_three_of_le p hI.2 hIq
    have heq : I = q.asIdeal := Ideal.eq_of_le_of_height_le I hIq (by
      change q.asIdeal.height ≤ p.asIdeal.height
      rw [hheight, hph])
    exact heq.ge
  refine ⟨q, rfl, hmin, ?_, K1_13_7_4.localColength_lt_top hmin⟩
  have hrange : Ideal.span (Set.range ![genericRow P, genericRow Q, genericRow R]) =
      tripleIdeal P Q R := by
    simp only [tripleIdeal, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  have hlen := local_length_78 3 (Or.inr rfl) q ![genericRow P, genericRow Q, genericRow R]
    ![fatOrder78, residualOrder78, isolatedOrder78] hheight (hrange ▸ hmin)
    (by simp [Fin.forall_fin_succ])
    (by simpa [Fin.forall_fin_succ] using And.intro hp (And.intro hq hr))
  rw [hrange] at hlen
  have hnum : (∏ i : Fin 3, (![fatOrder78, residualOrder78, isolatedOrder78] : Fin 3 → ℕ) i) =
      pointLength78 := by
    rw [Fin.prod_univ_three]; decide
  rwa [hnum] at hlen

/-! ### 4.3 `isolated_bound_78` -/

private abbrev isoTotalCap78 : ℕ := 405380800
private abbrev isoHalfIndexCap78 : ℕ := 68540000
private abbrev isoChartExp78 := K1_13_7_6.cap isoTotalCap78 (2 * isoHalfIndexCap78)
private abbrev isoChartMap78 := MvPolynomial.monomialMap K1_13_7.GeometricX isoChartExp78

private theorem isoChartMap78_surjective : Function.Surjective isoChartMap78 := by
  apply MvPolynomial.monomialMap_surjective
  intro i
  change (Finsupp.single i 1).degree ≤ isoTotalCap78 ∧
    Finsupp.single i 1 1 + 2 * Finsupp.single i 1 2 ≤ 2 * isoHalfIndexCap78
  fin_cases i <;> norm_num [Finsupp.degree_single, Finsupp.single_apply, isoTotalCap78, isoHalfIndexCap78]

private theorem isoChart_lift78 (P : Row 3) (hP : LowerCaps P isoTotalCap78 (2 * isoHalfIndexCap78)) :
    ∃ L : MvPolynomial isoChartExp78 K1_13_7.GeometricX,
      isoChartMap78 L = genericRow P ∧ L.totalDegree ≤ 1 := by
  have hmem : genericRow P ∈ MvPolynomial.restrictSupport K1_13_7.GeometricX isoChartExp78 := by
    intro e he
    have he' : e ∈ P.support := MvPolynomial.support_map_subset _ _ he
    refine ⟨(MvPolynomial.le_totalDegree he').trans hP.1, ?_⟩
    rw [← K1_13_7_6.indexWeight_eq]
    exact (Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m.sum fun i a => i.val * a) he').trans hP.2
  exact ⟨MvPolynomial.monomialLift (genericRow P) hmem,
    MvPolynomial.monomialMap_monomialLift (genericRow P) hmem,
    MvPolynomial.totalDegree_monomialLift_le_one (genericRow P) hmem⟩

private theorem isoChartDegree_bound78 :
    K1_13_7_6.chartDegree isoChartMap78 K1_13_7_6.zeroPrime ≤
      6 * (isoHalfIndexCap78 : ℚ) ^ 2 * (isoTotalCap78 - isoHalfIndexCap78 : ℚ) := by
  let a : ℚ := isoHalfIndexCap78
  let b : ℚ := isoTotalCap78 - isoHalfIndexCap78
  let H : Polynomial ℚ := Polynomial.C (a ^ 2 * b) * Polynomial.X ^ 3 +
    Polynomial.C (a ^ 2 + 2 * a * b) * Polynomial.X ^ 2 +
    Polynomial.C (2 * a + b) * Polynomial.X ^ 1 + Polynomial.C 1
  have hdim : (MvPolynomial.affineHilbertPolynomial (RingHom.ker isoChartMap78)).natDegree = 3 := by
    rw [MvPolynomial.natDegree_affineHilbertPolynomial_ker_of_surjective isoChartMap78 isoChartMap78_surjective,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hH : H.natDegree ≤ 3 := by
    dsimp only [H]
    apply Polynomial.natDegree_add_le_of_degree_le _ (by simp)
    apply Polynomial.natDegree_add_le_of_degree_le _
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide))
    apply Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_C_mul_X_pow_le _ _)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide)
  have hB : ∀ n : ℕ, 2 * (isoHalfIndexCap78 * n) ≤ isoTotalCap78 * n := fun n => by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (by decide)
  have hfit : ∀ n : ℕ, (MvPolynomial.affineHilbertFunction (RingHom.ker isoChartMap78) n : ℚ) ≤
      H.eval (n : ℚ) := by
    intro n
    let S := K1_13_7_6.cap (isoTotalCap78 * n) ((2 * isoHalfIndexCap78) * n)
    let M := MvPolynomial.restrictSupport K1_13_7.GeometricX S
    let _ : Module.Finite K1_13_7.GeometricX M := MvPolynomial.restrictSupport_finite (Set.toFinite S)
    have hmap (L : MvPolynomial isoChartExp78 K1_13_7.GeometricX) (hL : L.totalDegree ≤ n) :
        isoChartMap78 L ∈ M :=
      MvPolynomial.restrictSupport_mono K1_13_7.GeometricX (K1_13_7_6.nsmul_cap_subset _ _ n)
        (MvPolynomial.monomialMap_mem_restrictSupport_nsmul (K1_13_7_6.zero_mem_cap _ _) hL)
    have hle : MvPolynomial.affineHilbertFunction (RingHom.ker isoChartMap78) n ≤ S.ncard := by
      calc
        MvPolynomial.affineHilbertFunction (RingHom.ker isoChartMap78) n ≤
            Module.finrank K1_13_7.GeometricX
              (M.map (Ideal.Quotient.mkₐ K1_13_7.GeometricX ⊥).toLinearMap) := by
          rw [RingHom.ker_eq_comap_bot]
          exact MvPolynomial.affineHilbertFunction_comap_le_finrank_map isoChartMap78 ⊥ M hmap
        _ ≤ Module.finrank K1_13_7.GeometricX M := Submodule.finrank_map_le _ _
        _ = S.ncard := by
          rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K1_13_7.GeometricX S),
            Nat.card_coe_set_eq]
    dsimp only [S] at hle
    rw [Nat.mul_assoc, K1_13_7_6.cap_ncard _ _ (hB n)] at hle
    refine (Nat.cast_le.mpr hle).trans_eq ?_
    have hsub : isoHalfIndexCap78 * n ≤ isoTotalCap78 * n + 1 := by have := hB n; omega
    push_cast [Nat.cast_sub hsub]
    simp only [H, a, b, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  change MvPolynomial.affineDegree ((⊥ : Ideal K1_13_7.Lower).comap isoChartMap78) ≤ _
  rw [← RingHom.ker_eq_comap_bot]
  refine (MvPolynomial.affineDegree_le_of_eventually_affineHilbertFunction_le hdim hH
    (Filter.Eventually.of_forall hfit)).trans_eq ?_
  norm_num [H, a, b, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one]

abbrev isolatedPrice78 : ℕ :=
  ceilDiv (3 * resBox78.j ^ 2 * (2 * resBox78.b - resBox78.j)) (4 * pointLength78)

theorem isolated_bound_78 (P Q R : Row 3)
    (hP : LowerCaps P resBox78.b resBox78.j)
    (hQ : LowerCaps Q resBox78.b resBox78.j)
    (hR : LowerCaps R resBox78.b resBox78.j)
    (points : Finset LowerPoint) (hpoints : ∀ y ∈ points, IsolatedFat78 P Q R y) :
    points.card ≤ isolatedPrice78 := by
  classical
  let f := genericRow P
  let g := genericRow Q
  let h := genericRow R
  let D := K1_13_7_6.chartDegree isoChartMap78
  have hcuts : ∀ t : K1_13_7.Lower, t ∈ ({f, g, h} : Set K1_13_7.Lower) →
      ∃ L : MvPolynomial isoChartExp78 K1_13_7.GeometricX,
        isoChartMap78 L = t ∧ L.totalDegree ≤ 1 := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact isoChart_lift78 P hP
    · exact isoChart_lift78 Q hQ
    · exact isoChart_lift78 R hR
  have hpay : ∀ t : K1_13_7.Lower, t ∈ ({f, g, h} : Set K1_13_7.Lower) →
      ∀ p : PrimeSpectrum K1_13_7.Lower, t ∉ p.asIdeal →
        ∀ qs : Finset (PrimeSpectrum K1_13_7.Lower),
          (∀ q ∈ qs, q.asIdeal ∈ (K1_13_7_6.cutIdeal p t).minimalPrimes) →
          (∀ q ∈ qs, localColength q (K1_13_7_6.cutIdeal p t) < ⊤) →
          K1_13_7_6.cutCost D p t qs ≤ D p := by
    intro t ht p hp qs hmin hfin
    obtain ⟨L, rfl, hL⟩ := hcuts t ht
    exact K1_13_7_6_1.proof isoChartMap78 isoChartMap78_surjective p L hL hp qs hmin hfin
  have hpoints_cost := (K1_13_7_6_2.of_children K1_13_7_6_2_1.proof
    K1_13_7_6_2_2.proof) f g h D
    (fun q => MvPolynomial.affineDegree_nonneg (q.asIdeal.comap isoChartMap78))
    (fun y q hy => (K1_13_7_6.chartDegree_eq_one isoChartMap78 isoChartMap78_surjective y q hy).ge)
    hpay points pointLength78 hpoints
  have hleQ : (points.card : ℚ) * (pointLength78 : ℚ) ≤
      6 * (isoHalfIndexCap78 : ℚ) ^ 2 * ((isoTotalCap78 : ℚ) - isoHalfIndexCap78) :=
    hpoints_cost.trans isoChartDegree_bound78
  have hcost : points.card * pointLength78 ≤
      6 * isoHalfIndexCap78 ^ 2 * (isoTotalCap78 - isoHalfIndexCap78) := by
    apply (Nat.cast_le (α := ℚ)).mp
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub (by decide : isoHalfIndexCap78 ≤ isoTotalCap78)] using hleQ
  have hvol : 4 * (6 * isoHalfIndexCap78 ^ 2 * (isoTotalCap78 - isoHalfIndexCap78)) =
      3 * resBox78.j ^ 2 * (2 * resBox78.b - resBox78.j) := by
    norm_num [isoHalfIndexCap78, isoTotalCap78, resBox78]
  unfold isolatedPrice78 ceilDiv
  have hpos : 0 < 4 * pointLength78 := by norm_num [pointLength78, fatOrder78, residualOrder78, divisorOrder78, isolatedOrder78]
  apply (Nat.le_div_iff_mul_le hpos).mpr
  have hm := Nat.mul_le_mul_left 4 hcost
  rw [hvol] at hm
  have hm' : points.card * (4 * pointLength78) ≤ 3 * resBox78.j ^ 2 * (2 * resBox78.b - resBox78.j) := by
    linarith only [hm]
  rw [Nat.add_sub_assoc hpos]
  exact hm'.trans (Nat.le_add_right _ _)

/-! ### 4.4 `singular_bound_78` (at `K1_13.taylorLength = 133,672`) -/

def singularPrice78 (x : Shape) : ℕ :=
  let p := x.chamber
  let h := chart (K1_13.taylorLength + 4) p
  if 1 < x.t then ceilDiv (4 * x.t * mixed32 p p h h) 32 + x.t * x.b ^ 2 + 1 else 0

private theorem regular_derivative_78 (f : Row 4) (S : Polynomial Geom)
    (htop : (shape f).t < K1.p) (hon : OnFactor f S) (hs : atJet (separant f) S = 0) :
    ∃ j, 0 < j ∧ j < (shape f).t ∧
      atJet ((separant^[j]) f) S = 0 ∧ atJet (separant ((separant^[j]) f)) S ≠ 0 := by
  classical
  let t := (shape f).t
  let P := K1_13_7_1.topAt S f
  have hdeg : P.natDegree ≤ t := Polynomial.natDegree_map_le.trans_eq (K1_13_1.topView_degree f)
  have hnz : (derivative^[t] P).coeff 0 ≠ 0 := by
    rw [coeff_iterate_derivative, Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    change (t.factorial : Polynomial Geom) * P.coeff t ≠ 0
    rw [← map_natCast (Polynomial.C : Geom →+* Polynomial Geom)]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (K1_13_7_1.factorial_cast_ne_zero htop))
      (by simpa only [P, t, K1_13_7_1.topAt_coeff] using hon.2)
  have hc : derivative^[t] P = Polynomial.C ((derivative^[t] P).coeff 0) :=
    eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative _ _).trans (by omega : P.natDegree - t ≤ 0))
  have he (k : ℕ) : atJet ((separant^[k]) f) S =
      (derivative^[k] P).eval (K1_13.jet S (3 : Fin 4)) := by
    rw [← K1_13_7_1.eval_topAt]
    congr 1
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      change (K1_13_1.topView (separant ((separant^[k]) f))).map (MvPolynomial.eval (K1_13.jet S)) = _
      rw [K1_13_7_1.topView_separant, ← derivative_map]
      exact congrArg derivative ih
  have ht_nonzero : atJet ((separant^[t]) f) S ≠ 0 := by
    rw [he, hc, Polynomial.eval_C]
    exact hnz
  have hex : ∃ k, atJet ((separant^[k]) f) S ≠ 0 := ⟨t, ht_nonzero⟩
  let k := Nat.find hex
  have hk : atJet ((separant^[k]) f) S ≠ 0 := Nat.find_spec hex
  have hkt : k ≤ t := Nat.find_min' hex ht_nonzero
  have hk0 : k ≠ 0 := fun h => hk (by simpa only [h, Function.iterate_zero_apply] using hon.1)
  have hk1 : k ≠ 1 := fun h => hk (by simpa only [h, Function.iterate_one] using hs)
  have hprev : k - 1 + 1 = k := by omega
  refine ⟨k - 1, by omega, by omega, not_ne_iff.mp (Nat.find_min hex (by omega : k - 1 < k)), ?_⟩
  have he' : (separant^[k]) f = separant ((separant^[k - 1]) f) := by
    conv_lhs => rw [← hprev]
    rw [Function.iterate_succ_apply']
  simpa only [he'] using hk

private theorem deriv_chart_le_78 (p : Shape) (hp : K1_13_7_1.Chamber p) (ht : 1 < p.t) :
    InBox (chart (K1_13.taylorLength + 4) (P0_9_7_1.derivativeBox p))
      (chart (K1_13.taylorLength + 4) p) := by
  obtain ⟨hjb, htj⟩ := hp
  have hB : 1 + 2 * (K1_13.taylorLength + 4) * (p.b - 1 - 1) ≤
      1 + 2 * (K1_13.taylorLength + 4) * (p.b - 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have hJ : 2 * (K1_13.taylorLength + 4) * (p.j - 3 - 3) + (K1_13.taylorLength + 4) + 3 ≤
      2 * (K1_13.taylorLength + 4) * (p.j - 3) + (K1_13.taylorLength + 4) + 3 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) _
  have hT : 2 * (K1_13.taylorLength + 4) * (p.t - 1 - 1) + (K1_13.taylorLength + 4) + 1 ≤
      2 * (K1_13.taylorLength + 4) * (p.t - 1) + (K1_13.taylorLength + 4) + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) _
  exact ⟨max_le_max hB hJ, hJ, min_le_min hT (Nat.div_le_div_right hJ)⟩

theorem singular_bound_78 {w Γ s} (hm : Messages6978 w Γ s) (f : Row 4)
    (hf : Irreducible f) (htpos : 0 < (shape f).t) (htle : (shape f).t ≤ 3)
    (hmarks : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ ¬ RegularAt f (extend (s γ))) :
    Γ.card ≤ singularPrice78 (shape f) := by
  classical
  let t := (shape f).t
  have hcover (γ : K) (hγ : γ ∈ Γ) :
      ∃ j, 0 < j ∧ j < t ∧
        atJet ((separant^[j]) f) (extend (s γ)) = 0 ∧
        RegularAt ((separant^[j]) f) (extend (s γ)) :=
    regular_derivative_78 f _ (htle.trans_lt (by decide : 3 < K1.p)) (hmarks γ hγ).1
      (Classical.not_not.mp (hmarks γ hγ).2)
  by_cases ht : 1 < t
  · let p := (shape f).chamber
    let h := chart (K1_13.taylorLength + 4) p
    let m := mixed32 p p h h
    let part (j : Fin t) := Γ.filter fun γ =>
      0 < j.val ∧ atJet ((separant^[j.val]) f) (extend (s γ)) = 0 ∧
        RegularAt ((separant^[j.val]) f) (extend (s γ))
    have hall : Γ ⊆ Finset.univ.biUnion part := by
      intro γ hγ
      obtain ⟨j, hj, hjt, hz, hr⟩ := hcover γ hγ
      exact Finset.mem_biUnion.mpr ⟨⟨j, hjt⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hγ, hj, hz, hr⟩⟩
    have hpart (j : Fin t) : (part j).card ≤ 4 * (m / 32) := by
      by_cases hj : 0 < j.val
      · by_cases hne : (part j).Nonempty
        · obtain ⟨γ₀, hγ₀⟩ := hne
          let g := (separant^[j.val]) f
          have hg0 : g ≠ 0 := by
            intro hz
            exact (Finset.mem_filter.mp hγ₀).2.2.2 (by simp [show (separant^[j.val]) f = 0 from hz, atJet])
          have hpf : InBox (shape f) p := ⟨le_max_left _ _, le_rfl, le_rfl⟩
          have hpg : InBox (shape g) p := by
            have hb := K1_13_7_1.derivative_in_box f j.val
            exact ⟨hb.1.trans hpf.1, hb.2.1.trans hpf.2.1, hb.2.2.trans hpf.2.2⟩
          have hp := K1_13_7_1.shape_chamber f
          have hpt : 1 < p.t := ht
          let q := P0_9_7_1.derivativeBox p
          have hq : K1_13_7_1.Chamber q := by
            have hjb : p.j ≤ p.b := hp.1
            have htj : 3 * p.t ≤ p.j := hp.2
            change p.j - 3 ≤ p.b - 1 ∧ 3 * (p.t - 1) ≤ p.j - 3
            omega
          obtain ⟨C, hC, hrecover⟩ := K1_13_7_1.exists_chart g q (P0_9_7_1.derivative_box f hj) hq (by change 0 < p.t - 1; omega)
          have hbox := deriv_chart_le_78 p hp ht
          have hC' : C.Fits h :=
            ⟨⟨hC.1.1.trans hbox.1, hC.1.2.1.trans hbox.2.1, hC.1.2.2.trans hbox.2.2⟩,
              fun i => ⟨(hC.2 i).1.trans hbox.1, (hC.2 i).2.1.trans hbox.2.1, (hC.2 i).2.2.trans hbox.2.2⟩⟩
          have hndvd : ¬ f ∣ g := by
            rintro ⟨u, hu⟩
            have hu0 : u ≠ 0 := fun hz => hg0 (by rw [hu, hz, mul_zero])
            have hd := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hu0
            have hdeg := K1_13_7_1.derivative_degree f j.val
            change g.degreeOf 3 ≤ f.degreeOf 3 - j.val at hdeg
            rw [hu, hd] at hdeg
            change 0 < f.degreeOf 3 at htpos
            omega
          have hbound : K1_13_7_1.SliceBound (toGeneric f) (toGeneric g) C (m / 32) := by
            intro a b points hpts
            exact (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr (by
              rw [Nat.mul_comm]
              exact P0_9_7_1.sparse_bound p h hp (K1_13_7_1.chart_chamber _ _) _ _ _ _
                (K1_13_7_1.toGeneric_fits hpf) (K1_13_7_1.toGeneric_fits hpg)
                (C.pullback_fits hC' a) (C.pullback_fits hC' b) points (fun y hy => (hpts y hy).1))
          have hsub : part j ⊆ Γ := Finset.filter_subset _ Γ
          have hmSub := hm.mono hsub
          obtain ⟨B, hcov, hsurf, hpos, hsum⟩ :=
            P0_9_7_1.surface_sections (toGeneric f) (toGeneric g)
              (fun hz => hf.ne_zero (K1_13_7_1.toGeneric_injective (hz.trans (map_zero _).symm)))
              (fun hz => hg0 (K1_13_7_1.toGeneric_injective (hz.trans (map_zero _).symm)))
              (K1_13_7_1.proper_generic f g hf hndvd)
              C (m / 32) hbound (part j) s hmSub.distinct (fun a ha => by
                have hfa := Finset.mem_filter.mp ha
                refine ⟨(hmSub.degree a ha).trans (by decide : 133458 ≤ 133671), ?_, ?_,
                  hrecover _ hfa.2.2.1 hfa.2.2.2⟩
                · rw [K1_13_7_1.evalGeneric_toGeneric, (hmarks a hfa.1).1.1, map_zero]
                · rw [K1_13_7_1.evalGeneric_toGeneric, hfa.2.2.1, map_zero])
          exact (Finset.card_le_card hcov).trans
            ((pieces_surface_capacity_78 B hmSub hsurf hpos).trans (Nat.mul_le_mul_left 4 hsum))
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      · simp [part, hj]
    have hprice : 4 * t * (m / 32) ≤ ceilDiv (4 * t * m) 32 := by
      unfold ceilDiv
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left (4 * t) (Nat.div_mul_le_self m 32)).trans (by omega)
    unfold singularPrice78
    rw [ite_eq_left ht]
    calc
      Γ.card ≤ (Finset.univ.biUnion part).card := Finset.card_le_card hall
      _ ≤ ∑ j : Fin t, (part j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin t, 4 * (m / 32) := Finset.sum_le_sum fun j _ => hpart j
      _ = 4 * t * (m / 32) := by simp [Nat.mul_comm, Nat.mul_assoc]
      _ ≤ ceilDiv (4 * t * m) 32 := hprice
      _ ≤ ceilDiv (4 * t * m) 32 + (shape f).t * (shape f).b ^ 2 + 1 :=
        (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · have hempty : Γ = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨γ, hγ⟩
      obtain ⟨j, hj, hjt, _, _⟩ := hcover γ hγ
      omega
    simp [hempty]

/-! ### 4.5 `highCurve_bound_78` (parameterized by `pBox`, at `K1_13.taylorLength = 133,672`) -/

def highCurvePrice78 (x pBox : Shape) : ℕ :=
  let p := x.chamber
  let h := chart (K1_13.taylorLength + 4) p
  ceilDiv (82492 * mixed32 p pBox pBox h + 46194 * mixed32 p pBox pBox p)
    (32 * 46194 * curveLength78)

private theorem supported_lower78 {pBox : Shape} {P : Row 3} (hP : LowerCaps P pBox.b pBox.j) :
    K1_13_7_5.Supported pBox (K1_13_7_5.liftRow P) := by
  classical
  intro m hm
  change m ∈ (MvPolynomial.rename Fin.castSucc (genericRow P)).support at hm
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3), Finset.mem_image] at hm
  obtain ⟨n, hn, rfl⟩ := hm
  have hn' : n ∈ P.support := MvPolynomial.support_map_subset K1_13_7.genericCoeff P hn
  refine ⟨?_, ?_, ?_⟩
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact (MvPolynomial.le_totalDegree hn').trans hP.1
  · rw [Finsupp.sum_mapDomain_index (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add ..)]
    exact (Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m.sum (fun i a => i.val * a)) hn').trans hP.2
  · have hlast : (3 : Fin 4) ∉ Set.range (@Fin.castSucc 3) := by
      rintro ⟨i, hi⟩
      exact Fin.castSucc_ne_last i hi
    exact (Finsupp.mapDomain_of_notMem_range n _ hlast).le.trans (Nat.zero_le _)

private theorem regular_chart_78 (f : Row 4) (htpos : 0 < (shape f).t) :
    ∃ C : K1_13_7_5.ValueChart (chart (K1_13.taylorLength + 4) (shape f).chamber),
      ∀ S : Polynomial K, S.natDegree ≤ 133458 → OnFactor f (extend S) →
        RegularAt f (extend S) → C.recovers S := by
  let M := K1_13.taylorLength
  let L := M + 4
  have hchar : M < K1.p := by decide
  have horder (j : Fin M) : j.val ≤ L := j.isLt.le.trans (Nat.le_add_right _ _)
  obtain ⟨hD, hN⟩ := P0_9_7_3_2.coefficients_fit L f (shape f).chamber
    ⟨le_max_left _ _, le_rfl, le_rfl⟩ (K1_13_7_1.shape_chamber f) htpos
  obtain ⟨C, hC⟩ := P0_9_7_3_1.values_of_coefficients
    (toGeneric (K1_13_7_1.denominator L f))
    (fun j : Fin M => toGeneric (P0_9_7_3_2.coefficientNumerator L f j.val))
    hD (fun j => hN j.val (horder j))
  refine ⟨C, fun S hS hon hr => ?_⟩
  obtain ⟨hne, hcoeff⟩ := P0_9_7_3_2.coefficients_recover L f (extend S) hon.1 hr
  exact hC S (hS.trans_lt (by decide : 133458 < M))
    ⟨hne, fun j => hcoeff j.val (horder j) (j.isLt.trans hchar)⟩

private structure LiftedCurve78 (f : Row 4) (P Q : Row 3) (r : PrimeSpectrum K1_13_7_5.Jets) : Prop where
  component : r.asIdeal ∈ (K1_13_7_5.liftIdeal f P Q).minimalPrimes
  height : r.asIdeal.height = 3
  heavy : (curveLength78 : ℕ∞) ≤ K1_13_7_5.liftLength r (K1_13_7_5.liftIdeal f P Q)
  finite : K1_13_7_5.liftLength r (K1_13_7_5.liftIdeal f P Q) < ⊤

private theorem lift_curve_78 (f : Row 4) (P Q : Row 3) (S : Polynomial Geom)
    (hf : OnFactor f S) (hcurve : HighCurve78 P Q (lowerPoint S)) :
    ∃ r : PrimeSpectrum K1_13_7_5.Jets, LiftedCurve78 f P Q r ∧
      r.asIdeal < K1_13_7_5.jetPointIdeal (K1_13_7_5.jetPoint S) := by
  obtain ⟨q, hmin, hht, hy, hweight, _⟩ := hcurve
  obtain ⟨p, hover, hr, hry⟩ := K1_13_7_5_1.exists_ambient_component hf hmin hy
  let r := PrimeSpectrum.comap (K1_13_7_5_1.chartMap f) p
  have hc : r.asIdeal.comap K1_13_7_5_1.lowerInclusion = q.asIdeal := by
    change (p.asIdeal.comap (K1_13_7_5_1.chartMap f)).comap K1_13_7_5_1.lowerInclusion = _
    rw [Ideal.comap_comap, K1_13_7_5_1.chartMap_comp_lower]
    exact hover.over.symm
  obtain ⟨ht, hproper⟩ := K1_13_7_5_1.ambient_component_height_and_strict hf hht hy hr hry hc
  have ha : (K1_13_7_5_1.upperPolynomial f).leadingCoeff ≠ 0 :=
    fun h => K1_13_7_5_1.upperPolynomial_lead_nonzero hf (by rw [h, map_zero])
  exact ⟨r, ⟨hr, ht, hweight.trans (K1_13_7_5_1.lift_length_ge p rfl ha),
    K1_13_7_5_1.lift_length_finite hr⟩, hproper⟩

private theorem choose_section_78 {w Γ s} (hm : Messages6978 w Γ s) {H : Shape}
    (C : K1_13_7_5.ValueChart H) (hC : ∀ γ ∈ Γ, C.recovers (s γ))
    {r : PrimeSpectrum K1_13_7_5.Jets}
    (hr : ∀ γ ∈ Γ, r.asIdeal ≤ K1_13_7_5.jetPointIdeal (K1_13_7_5.jetPoint (extend (s γ)))) :
    ∃ (F : K1_13_7_5.Jets) (selected : Finset K1_13_7_5.JetPoint),
      K1_13_7_5.Supported H F ∧ F ∉ r.asIdeal ∧
      (∀ y ∈ selected, r.asIdeal ≤ K1_13_7_5.jetPointIdeal y ∧ MvPolynomial.eval y F = 0) ∧
      46194 * Γ.card ≤ 82492 * selected.card + 46194 := by
  classical
  let hit (i : I) := Γ.filter fun γ => (s γ).eval (node i) = w i
  let active := (Finset.univ : Finset I).filter fun i => ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i
  by_cases ha : active.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image active (fun i => (hit i).card) ha
    let F : K1_13_7_5.Jets := C.numerator i - MvPolynomial.C (K1_13_7_5.constantCoeff (w i)) * C.denominator
    let selected := (hit i).image fun γ => K1_13_7_5.jetPoint (extend (s γ))
    have hcard : selected.card = (hit i).card := by
      apply Finset.card_image_of_injOn
      intro a ha' b hb' hab
      exact hm.distinct (Finset.filter_subset _ _ ha') (Finset.filter_subset _ _ hb')
        (Polynomial.map_injective embed embed.injective (K1_13_7_5.jetPoint_injective hab))
    refine ⟨F, selected, K1_13_7_5.chart_section C i (w i), ?_, ?_, ?_⟩
    · intro hmem
      obtain ⟨γ₀, hγ₀, hne⟩ := (Finset.mem_filter.mp hi).2
      exact hne ((K1_13_7_5.eval_chart_section (hC γ₀ hγ₀) i (w i)).mp
        (RingHom.mem_ker.mp (hr γ₀ hγ₀ hmem)))
    · intro y hy
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
      have hγ' := Finset.mem_filter.mp hγ
      exact ⟨hr γ hγ'.1, (K1_13_7_5.eval_chart_section (hC γ hγ'.1) i (w i)).mpr hγ'.2⟩
    · rw [hcard]
      exact section_capacity_78 hm (hit i).card fun j hj =>
        hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  · refine ⟨1, ∅, ?_, r.isPrime.one_notMem, by simp, ?_⟩
    · simpa only [map_one] using K1_13_7_5.supported_C H (1 : K1_13_7.GeometricX)
    · apply section_capacity_78 hm 0
      intro i hi
      exact (ha ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).elim

private theorem sparse_sections_78 {f : Row 4} {pBox : Shape}
    (hpBox : K1_13_7_1.Chamber pBox)
    (P Q : Row 3) (hP : LowerCaps P pBox.b pBox.j) (hQ : LowerCaps Q pBox.b pBox.j)
    (R : Finset (PrimeSpectrum K1_13_7_5.Jets))
    (hR : ∀ r ∈ R, LiftedCurve78 f P Q r)
    (H : Shape) (hch : K1_13_7_1.Chamber H ∧ 1 ≤ H.t)
    (cut : PrimeSpectrum K1_13_7_5.Jets → K1_13_7_5.Jets)
    (points : PrimeSpectrum K1_13_7_5.Jets → Finset K1_13_7_5.JetPoint)
    (hpoints : ∀ r ∈ R, K1_13_7_5.Supported H (cut r) ∧ cut r ∉ r.asIdeal ∧
      ∀ y ∈ points r, r.asIdeal ≤ K1_13_7_5.jetPointIdeal y ∧ MvPolynomial.eval y (cut r) = 0) :
    32 * curveLength78 * (∑ r ∈ R, (points r).card) ≤
      mixed32 (shape f).chamber pBox pBox H := by
  classical
  let p := (shape f).chamber
  let J := K1_13_7_5.liftIdeal f P Q
  have hp : K1_13_7_1.Chamber p := K1_13_7_1.shape_chamber f
  have hopen (r : PrimeSpectrum K1_13_7_5.Jets) (hr : r ∈ R) :
      ∃ a, K1_13_7_5_3.CurveOpen J r a :=
    K1_13_7_5_3_2.proof J r (hR r hr).component (hR r hr).height (hR r hr).finite
  let guard (r : PrimeSpectrum K1_13_7_5.Jets) : K1_13_7_5.Jets :=
    if hr : r ∈ R then Classical.choose (hopen r hr) else 0
  have hguard (r : PrimeSpectrum K1_13_7_5.Jets) (hr : r ∈ R) :
      K1_13_7_5_3.CurveOpen J r (guard r) := by
    simpa only [guard, dite_eq_left hr] using Classical.choose_spec (hopen r hr)
  obtain ⟨D, selected, hD, hselected⟩ :=
    P0_9_7_3.common_section H (K1_13_7_5_3.supported_coordinate hch.1 hch.2) R
      (fun r hr => (hR r hr).height) guard (fun r hr => (hguard r hr).1) cut points hpoints
  have hdisjoint : (R : Set (PrimeSpectrum K1_13_7_5.Jets)).PairwiseDisjoint selected := by
    intro r hr s hs hrs
    apply Finset.disjoint_left.mpr
    intro y hyr hys
    have hmem : guard r ∈ s.asIdeal :=
      (hguard r hr).2.1 s.asIdeal (hR s hs).component (fun heq => hrs (PrimeSpectrum.ext heq.symm))
    have hcontains := ((hselected s hs).2.1.2 y hys).1
    have heval : MvPolynomial.eval y (guard r) = 0 := RingHom.mem_ker.mp (hcontains hmem)
    exact (hselected r hr).2.2 y hyr heval
  let all := R.biUnion selected
  have hisolated (y : K1_13_7_5.JetPoint) (hy : y ∈ all) :
      K1_13_7_5_3.IsolatedLengthGE (K1_13_7_5_3.cutIdeal J D) curveLength78 y := by
    obtain ⟨r, hr, hyr⟩ := Finset.mem_biUnion.mp hy
    have h := hselected r hr
    obtain ⟨hcontains, hzero⟩ := h.2.1.2 y hyr
    obtain ⟨hmin, hlen⟩ := (hguard r hr).2.2 D h.2.1.1 y hcontains (h.2.2 y hyr) hzero
    exact ⟨hmin, (hR r hr).heavy.trans hlen⟩
  have hbound :=
    P0_9_7_3.sparse_length p pBox H hp hpBox hch.1 (K1_13_7_5.geometricFactor f)
      (K1_13_7_5.liftRow P) (K1_13_7_5.liftRow Q) D
      (K1_13_7_5_3.supported_anchor f) (supported_lower78 hP) (supported_lower78 hQ) hD
      curveLength78 all hisolated
  rw [K1_13_7_5_3.mixed_matches K1_13_7_5_3_4.proof hp hpBox hpBox hch.1] at hbound
  have hbound_int :
      ((32 * curveLength78 * all.card : ℕ) : ℤ) ≤
        K1_13.difference (K1_13.difference (K1_13.difference (K1_13.difference K1_13.volume32 p) pBox) pBox) H
          ⟨0, 0, 0⟩ := by
    apply (Int.cast_le (R := ℝ)).mp
    simpa only [Int.cast_natCast] using hbound
  have hbound_nat : 32 * curveLength78 * all.card ≤ mixed32 p pBox pBox H := by
    simpa only [mixed32, Int.toNat_natCast] using Int.toNat_le_toNat hbound_int
  refine le_trans ?_ hbound_nat
  apply Nat.mul_le_mul_left
  rw [Finset.card_biUnion hdisjoint]
  exact Finset.sum_le_sum fun r hr => (hselected r hr).1

theorem highCurve_bound_78 {w Γ s} (hm : Messages6978 w Γ s) (f : Row 4)
    (htpos : 0 < (shape f).t)
    (hmarks : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)))
    {pBox : Shape} (hpBox : K1_13_7_1.Chamber pBox)
    (P Q : Row 3)
    (hP : LowerCaps P pBox.b pBox.j) (hQ : LowerCaps Q pBox.b pBox.j)
    (hhigh : ∀ γ ∈ Γ, HighCurve78 P Q (lowerPoint (extend (s γ)))) :
    Γ.card ≤ highCurvePrice78 (shape f) pBox := by
  classical
  let H := chart (K1_13.taylorLength + 4) (shape f).chamber
  have hH_ch : K1_13_7_1.Chamber H ∧ 1 ≤ H.t := by
    refine ⟨K1_13_7_1.chart_chamber _ _, ?_⟩
    let L := K1_13.taylorLength + 4
    change 1 ≤ min (2 * L * ((shape f).chamber.t - 1) + L + 1)
      ((2 * L * ((shape f).chamber.j - 3) + L + 3) / 3)
    exact le_min (by omega) (by omega)
  have hlift (γ : K) (hγ : γ ∈ Γ) :=
    lift_curve_78 f P Q (extend (s γ)) (hmarks γ hγ).1 (hhigh γ hγ)
  choose lift hLift hPoint using hlift
  let R := Γ.attach.image fun γ : {a // a ∈ Γ} => lift γ.val γ.property
  let piece (r : PrimeSpectrum K1_13_7_5.Jets) := Γ.filter fun γ =>
    r.asIdeal ≤ K1_13_7_5.jetPointIdeal (K1_13_7_5.jetPoint (extend (s γ)))
  have hR (r : PrimeSpectrum K1_13_7_5.Jets) (hr : r ∈ R) :
      LiftedCurve78 f P Q r ∧ ∃ γ ∈ Γ,
        r.asIdeal < K1_13_7_5.jetPointIdeal (K1_13_7_5.jetPoint (extend (s γ))) := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨hLift γ.val γ.property, γ.val, γ.property, hPoint γ.val γ.property⟩
  have hcover : Γ.card ≤ ∑ r ∈ R, (piece r).card := by
    refine (Finset.card_le_card (t := R.biUnion piece) ?_).trans Finset.card_biUnion_le
    intro γ hγ
    exact Finset.mem_biUnion.mpr ⟨lift γ hγ,
      Finset.mem_image.mpr ⟨Subtype.mk γ hγ, Finset.mem_attach _ _, rfl⟩,
      Finset.mem_filter.mpr ⟨hγ, (hPoint γ hγ).le⟩⟩
  obtain ⟨C, hC⟩ := regular_chart_78 f htpos
  have hsections (r : PrimeSpectrum K1_13_7_5.Jets) :
      ∃ (F : K1_13_7_5.Jets) (selected : Finset K1_13_7_5.JetPoint),
        K1_13_7_5.Supported H F ∧ F ∉ r.asIdeal ∧
        (∀ y ∈ selected, r.asIdeal ≤ K1_13_7_5.jetPointIdeal y ∧ MvPolynomial.eval y F = 0) ∧
        46194 * (piece r).card ≤ 82492 * selected.card + 46194 :=
    choose_section_78 (hm.mono (Finset.filter_subset _ _)) C
      (fun γ hγ => hC (s γ) (hm.degree γ (Finset.mem_filter.mp hγ).1)
        (hmarks γ (Finset.mem_filter.mp hγ).1).1 (hmarks γ (Finset.mem_filter.mp hγ).1).2)
      (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  choose cut selected hCut hProper hY hFee using hsections
  have hDegree := sparse_sections_78 hpBox P Q hP hQ R (fun r hr => (hR r hr).1) H hH_ch
    cut selected (fun r _ => ⟨hCut r, hProper r, hY r⟩)
  have hlinear (r : PrimeSpectrum K1_13_7_5.Jets) :
      ∃ (F : K1_13_7_5.Jets) (singlePoint : Finset K1_13_7_5.JetPoint),
        (r ∈ R → K1_13_7_5.Supported (shape f).chamber F ∧ F ∉ r.asIdeal ∧
          ∀ y ∈ singlePoint, r.asIdeal ≤ K1_13_7_5.jetPointIdeal y ∧ MvPolynomial.eval y F = 0) ∧
        (r ∈ R → singlePoint.card = 1) := by
    by_cases hr : r ∈ R
    · obtain ⟨γ, _, hpoint⟩ := (hR r hr).2
      obtain ⟨F, hF, hproper, hmem, hzero⟩ := P0_9_7_3.choose_linear_cut htpos hpoint
      exact ⟨F, {K1_13_7_5.jetPoint (extend (s γ))},
        fun _ => ⟨hF, hproper, by simpa using And.intro hmem hzero⟩, fun _ => by simp⟩
    · exact ⟨0, ∅, fun h => (hr h).elim, fun h => (hr h).elim⟩
  choose linear singlePoint hLinear hOne using hlinear
  have hCount := sparse_sections_78 hpBox P Q hP hQ R (fun r hr => (hR r hr).1)
    (shape f).chamber ⟨K1_13_7_1.shape_chamber f, htpos⟩ linear singlePoint hLinear
  rw [Finset.sum_congr rfl hOne, Finset.sum_const, smul_eq_mul, Nat.mul_one] at hCount
  have hsum : 46194 * Γ.card ≤ 82492 * (∑ r ∈ R, (selected r).card) + 46194 * R.card := by
    calc
      46194 * Γ.card ≤ 46194 * (∑ r ∈ R, (piece r).card) := Nat.mul_le_mul_left _ hcover
      _ = ∑ r ∈ R, 46194 * (piece r).card := Finset.mul_sum ..
      _ ≤ ∑ r ∈ R, (82492 * (selected r).card + 46194) := Finset.sum_le_sum fun r _ => hFee r
      _ = 82492 * (∑ r ∈ R, (selected r).card) + 46194 * R.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
          Nat.mul_comm R.card]
  unfold highCurvePrice78 ceilDiv
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 32 * 46194 * curveLength78)).mpr
  have h1 := Nat.mul_le_mul_left (32 * curveLength78) hsum
  have h2 := Nat.mul_le_mul_left 82492 hDegree
  have h3 := Nat.mul_le_mul_left 46194 hCount
  have hcomb : 32 * curveLength78 * (46194 * Γ.card) ≤
      82492 * mixed32 (shape f).chamber pBox pBox H +
        46194 * mixed32 (shape f).chamber pBox pBox (shape f).chamber := by
    calc
      _ ≤ 32 * curveLength78 * (82492 * (∑ r ∈ R, (selected r).card) + 46194 * R.card) := h1
      _ = 82492 * (32 * curveLength78 * (∑ r ∈ R, (selected r).card)) +
            46194 * (32 * curveLength78 * R.card) := by ring
      _ ≤ _ := Nat.add_le_add h2 h3
  have hmul : Γ.card * (32 * 46194 * curveLength78) =
      32 * curveLength78 * (46194 * Γ.card) := by ring
  have hden : 1 ≤ 32 * 46194 * curveLength78 := by
    norm_num [curveLength78, fatOrder78, divisorOrder78, isolatedOrder78]
  dsimp only [H] at hcomb
  omega

end Strata78

/-! ## Section 5: `ReducedCut78`, `nonInv_bound_78`, and `terminal_bound_78` (`BJH3` Scale-6) -/

section DivisorsPart1

open Polynomial Finset MvPolynomial UniqueFactorizationMonoid
open P3 (K I node)
open K1_13 (Geom Row Shape shape InBox embed extend atJet jet OnFactor OrderAt indexDegree
  chart ceilDiv mixed32 taylorLength)
open K1_13_1 (indexDegree_eq)
open K1_13_6 (GeoJets GeoField toGeneric genericCoeffs evalGeneric separant partialFlow
  intersectionIdeal divisorIdeal cycleLength CanonicalChart Invariant markIdeal Pieces
  CurveSections jetNumerator eval_jetNumerator membershipTest nextTest)
open K1_13_6_1 (mark_curve sectionDegree)
open K1_13_7 (LowerCaps RegularAt)
open K1_13_7_1 (GeoFits toGeneric_fits shape_chamber TaylorChart AffineForm)
open K1_13_7_2 (LiftedSurface liftLower lowerFlow eval_liftLower eval_lowerFlow lifted_at_mark)
open K1_13_7_2_1 (geometric_injective liftLower_ne_zero degreeOf_liftLower partialFlow_weight
  comap_span_prime local_length_one tangent_invariant lifted_height)
open K1_13_7_2_3 (ProperComponent)
open P0_9_7_2 (local_generators)
open Koala6978.Jet4 (Messages6978)
open scoped BigOperators

/-! ### 5.1 `ReducedCut78` -/

structure ReducedCut78 (f : Row 4) (D q : Row 3) (db : Shape) : Prop where
  ne_zero : q ≠ 0
  dvd : q ∣ D
  caps : LowerCaps q db.b db.j
  proper : IsRelPrime (toGeneric f) (toGeneric (liftLower q))
  roots : ∀ S : Polynomial Geom, atJet D S = 0 → atJet q S = 0
  flow_box : InBox (shape (lowerFlow q)) ⟨db.b, db.j + 1, 1⟩
  simple : ∀ surface : Ideal GeoJets, (h : LiftedSurface f q surface) →
    surface.height = 2 ∧ cycleLength (intersectionIdeal f (liftLower q)) surface
      h.minimal.isPrime = 1
  invariant : ∀ surface : Ideal GeoJets, LiftedSurface f q surface →
    toGeneric (lowerFlow q) ∈ surface → Invariant f surface

private theorem proper_lift_78 {f : Row 4} (hf : Irreducible f) (htpos : 0 < (shape f).t)
    {q : Row 3} (hq : q ≠ 0) :
    IsRelPrime (toGeneric f) (toGeneric (liftLower q)) := by
  apply (isRelPrime_iff_no_prime_factors (fun hz => hf.ne_zero
    (geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
  intro r hrf hrq hr
  obtain ⟨a, ha, he⟩ := comap_span_prime hr hf.ne_zero hrf
  have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
    apply Ideal.mem_span_singleton.mp
    rw [← he]
    exact Ideal.mem_span_singleton.mpr h
  have haf : a ∣ f := had hrf
  have hfa : f ∣ a := (ha.irreducible.associated_of_dvd hf haf).dvd'
  obtain ⟨R, hR⟩ := hfa.trans (had hrq)
  have hRn : R ≠ 0 := fun hz => liftLower_ne_zero hq (by simp [hR, hz])
  have hdeg := degreeOf_liftLower q
  rw [hR, ← weightedTotalDegree_piSingle, weightedTotalDegree_mul _ _ _ hf.ne_zero hRn,
    weightedTotalDegree_piSingle, weightedTotalDegree_piSingle] at hdeg
  change 0 < f.degreeOf 3 at htpos
  omega

private theorem reduced_divisor_78 {b j : ℕ} (D : Row 3) (hD : D ≠ 0) (hcap : LowerCaps D b j) :
    ∃ q : Row 3, q ≠ 0 ∧ q ∣ D ∧ LowerCaps q b j ∧ Squarefree q ∧
      (∀ S : Polynomial Geom, atJet D S = 0 → atJet q S = 0) := by
  let : StrongNormalizationMonoid (Row 3) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let q := radical D
  have hd : q ∣ D := radical_dvd_self (a := D)
  have hq : q ≠ 0 := fun hz => hD (zero_dvd_iff.mp (hz ▸ hd))
  refine ⟨q, hq, hd, ?_, squarefree_radical, ?_⟩
  · obtain ⟨R, hR⟩ := hd
    have hRn : R ≠ 0 := fun hz => hD (by simp [hR, hz])
    refine ⟨?_, ?_⟩
    · have h := hcap.1
      rw [hR, totalDegree_mul_of_isDomain hq hRn] at h
      omega
    · have h := hcap.2
      rw [hR, indexDegree_eq, weightedTotalDegree_mul _ _ _ hq hRn, ← indexDegree_eq,
        ← indexDegree_eq] at h
      omega
  · obtain ⟨m, hm⟩ := exists_dvd_radical_self_pow hD
    intro S hS
    let ev := MvPolynomial.eval (jet S : Fin 3 → Polynomial Geom)
    have hh := map_dvd ev hm
    rw [map_pow, show ev D = 0 from hS] at hh
    exact eq_zero_of_pow_eq_zero (zero_dvd_iff.mp hh)

private theorem flow_box_78 {q : Row 3} {b j : ℕ} (hb : 1 ≤ b) (hj : 2 ≤ j)
    (hq : LowerCaps q b j) :
    InBox (shape (lowerFlow q)) ⟨b, j + 1, 1⟩ := by
  have lift_weight (w : Fin 4 → ℕ) :
      (liftLower q).weightedTotalDegree w = q.weightedTotalDegree (w ∘ Fin.castSucc) :=
    weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)
  refine ⟨?_, ?_, ?_⟩
  · have h := partialFlow_weight 1 b 0 (by simp) (fun _ => hb) (liftLower q) (by
      simpa only [lift_weight, show (1 : Fin 4 → ℕ) ∘ Fin.castSucc = 1 from rfl,
        weightedTotalDegree_one] using hq.1)
    simpa only [shape, lowerFlow, weightedTotalDegree_one, Nat.add_zero] using h
  · have h := partialFlow_weight Fin.val j 1 (fun i => by simp [Fin.val_succ])
      (fun i => (Nat.le_of_lt_succ i.isLt).trans hj) (liftLower q) (by
        simpa only [lift_weight, show (Fin.val : Fin 4 → ℕ) ∘ Fin.castSucc = Fin.val from rfl,
          ← indexDegree_eq] using hq.2)
    simpa only [shape, lowerFlow, ← indexDegree_eq] using h
  · let w : Fin 4 → ℕ := Pi.single 3 1
    have h := partialFlow_weight w 0 1 (fun i => by fin_cases i <;> decide)
      (fun i => by fin_cases i <;> decide) (liftLower q) (by
        simp [w, weightedTotalDegree_piSingle, degreeOf_liftLower])
    simpa [shape, lowerFlow, w, weightedTotalDegree_piSingle] using h

theorem reduce_78 (f : Row 4) (hf : Irreducible f) (htpos : 0 < (shape f).t)
    {db : Shape} (hdbB : 1 ≤ db.b) (hdbJ : 2 ≤ db.j) (hdbP : db.b < K1.p)
    (D : Row 3) (hD : D ≠ 0) (hcap : LowerCaps D db.b db.j) :
    ∃ q : Row 3, ReducedCut78 f D q db := by
  obtain ⟨q, hq, hdvd, hqcap, hsq, hroots⟩ := reduced_divisor_78 D hD hcap
  have hgeom := K1_13_7_2_1_1.proof q hsq (hqcap.1.trans_lt hdbP)
  have hproper := proper_lift_78 hf htpos hq
  have hlocal (surface : Ideal GeoJets) (h : LiftedSurface f q surface) :
      K1_13_7_2_1.LocalGenerators f q surface h.minimal.isPrime :=
    local_generators f q hgeom surface h
  have hflow := flow_box_78 hdbB hdbJ hqcap
  exact ⟨q, hq, hdvd, hqcap, hproper, hroots, hflow,
    fun surface h => ⟨lifted_height hf.ne_zero hproper h,
      local_length_one h.minimal.isPrime (hlocal surface h)⟩,
    fun surface h => tangent_invariant h (hlocal surface h)⟩

theorem liftLower_box_78 {q : Row 3} {db : Shape} (hq : LowerCaps q db.b db.j) :
    InBox (shape (liftLower q)) db := by
  have lift_weight (w : Fin 4 → ℕ) :
      (liftLower q).weightedTotalDegree w = q.weightedTotalDegree (w ∘ Fin.castSucc) :=
    weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)
  refine ⟨?_, ?_, ?_⟩
  · change (liftLower q).totalDegree ≤ db.b
    rw [← weightedTotalDegree_one, lift_weight]
    simpa only [show (1 : Fin 4 → ℕ) ∘ Fin.castSucc = 1 from rfl, weightedTotalDegree_one] using hq.1
  · change indexDegree (liftLower q) ≤ db.j
    rw [indexDegree_eq, lift_weight]
    simpa only [show (Fin.val : Fin 4 → ℕ) ∘ Fin.castSucc = Fin.val from rfl, ← indexDegree_eq] using hq.2
  · change (liftLower q).degreeOf 3 ≤ db.t
    rw [degreeOf_liftLower]
    exact Nat.zero_le _

/-! ### 5.2 `nonInv_bound_78` (Non-Invariant Divisor Surfaces) -/

def nonInvPrice78 (x db : Shape) : ℕ :=
  let p := x.chamber
  let h := chart (taylorLength + 4) p
  let fl : Shape := ⟨db.b, db.j + 1, 1⟩
  ceilDiv (82492 * mixed32 p db fl h) (32 * 46194) + ceilDiv (mixed32 p db fl p) 32

private def valForm78 (x a : K) : AffineForm :=
  (- K1_13_6_2_2.const (embed a),
    fun i => (K1_13_6_2_2.const (embed x) - K1_13_6_2_2.centre) ^ i.val)

private theorem eval_valForm78 {C : TaylorChart} {S : Polynomial K}
    (hdeg : S.natDegree < taylorLength) (hrec : C.Recovers (extend S)) (x a : K) :
    evalGeneric (extend S) (C.pullback (valForm78 x a)) = 0 ↔ S.eval x = a := by
  have hsum :
      (∑ i : K1_13_7_1.TaylorIndex,
        (K1_13_6_2_2.const (embed x) - K1_13_6_2_2.centre) ^ i.val *
          genericCoeffs (hasseDeriv i.val (extend S))) =
        K1_13_6_2_2.const ((extend S).eval (embed x)) := by
    have hd : (Polynomial.taylor K1_13_6_2_2.centre ((extend S).map K1_13_6_2_2.const)).natDegree <
        taylorLength := by
      rw [Polynomial.natDegree_taylor, Polynomial.natDegree_map]
      exact Polynomial.natDegree_map_le.trans_lt hdeg
    rw [← Polynomial.eval_map_apply K1_13_6_2_2.const (embed x),
      ← Polynomial.taylor_eval_sub K1_13_6_2_2.centre,
      Polynomial.eval_eq_sum_range' hd]
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ =>
      (K1_13_6_2_2.const (embed x) - K1_13_6_2_2.centre) ^ n *
        genericCoeffs (hasseDeriv n (extend S)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcent (P : Polynomial Geom) :
        (P.map K1_13_6_2_2.const).eval K1_13_6_2_2.centre = genericCoeffs P := by
      rw [Polynomial.eval_map]
      simpa only [Polynomial.eval₂_C_X] using
        (Polynomial.hom_eval₂ P Polynomial.C genericCoeffs Polynomial.X).symm
    rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map (f := K1_13_6_2_2.const), hcent, mul_comm]
  have hev : evalGeneric (extend S) (C.pullback (valForm78 x a)) =
      evalGeneric (extend S) C.denom *
        (K1_13_6_2_2.const (embed (S.eval x)) - K1_13_6_2_2.const (embed a)) := by
    unfold TaylorChart.pullback valForm78
    have hC (c : GeoField) : evalGeneric (extend S) (MvPolynomial.C c) = c := by simp [evalGeneric]
    simp only [map_add, map_mul, map_sum, hC, hrec.2]
    have hmul : (∑ i : K1_13_7_1.TaylorIndex,
        (K1_13_6_2_2.const (embed x) - K1_13_6_2_2.centre) ^ i.val *
          (evalGeneric (extend S) C.denom * genericCoeffs (hasseDeriv i.val (extend S)))) =
        evalGeneric (extend S) C.denom * ∑ i : K1_13_7_1.TaylorIndex,
          (K1_13_6_2_2.const (embed x) - K1_13_6_2_2.centre) ^ i.val *
            genericCoeffs (hasseDeriv i.val (extend S)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, hsum, Polynomial.eval_map_apply]
    ring
  rw [hev, mul_eq_zero, or_iff_right hrec.1, sub_eq_zero]
  exact ⟨fun h => embed.injective (K1_13_6_2_2.const.injective h),
    fun h => congrArg (K1_13_6_2_2.const.comp embed) h⟩

private theorem sparse_curve_bound_78 : K1_13_7_2_3.c1 :=
  K1_13_7_2_3_1.of_children K1_13_7_2_3_1_1.proof
    (K1_13_7_2_3_1_2.of_children K1_13_7_2_3_1_2_1.proof K1_13_7_2_3_1_2_2.proof)
    K1_13_7_2_3_1_3.proof

private theorem sparse_section_bound_78 : K1_13_7_2_3.c2 :=
  K1_13_7_2_3_2.of_children K1_13_6_1_5_2_1.proof K1_13_6_1_5_2_2.proof

theorem nonInv_bound_78 {w Γ s} (hm : Messages6978 w Γ s) (f : Row 4)
    (htpos : 0 < (shape f).t) {db : Shape} (hdbCh : K1_13_7_1.Chamber db)
    (hdbFl : K1_13_7_1.Chamber ⟨db.b, db.j + 1, 1⟩)
    {D q : Row 3} (hq : ReducedCut78 f D q db)
    (hmarks : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)))
    (hni : ∀ γ ∈ Γ, ∃ surface : Ideal GeoJets, LiftedSurface f q surface ∧
      surface ≤ markIdeal (extend (s γ)) ∧ toGeneric (lowerFlow q) ∉ surface) :
    Γ.card ≤ nonInvPrice78 (shape f) db := by
  classical
  let p := (shape f).chamber
  let h := chart (taylorLength + 4) p
  let fl : Shape := ⟨db.b, db.j + 1, 1⟩
  have hp : K1_13_7_1.Chamber p := shape_chamber f
  have hpt : 0 < p.t := htpos
  have hh : K1_13_7_1.Chamber h := K1_13_7_1.chart_chamber _ _
  have hht : 0 < h.t := by
    let L := taylorLength + 4
    change 0 < min (2 * L * (p.t - 1) + L + 1) ((2 * L * (p.j - 3) + L + 3) / 3)
    exact lt_min (by omega) (by omega)
  obtain ⟨C, hC, hrec⟩ := K1_13_7_1.exists_chart f p ⟨le_max_left _ _, le_rfl, le_rfl⟩ hp hpt
  have hfind (γ : Γ) : ∃ (K_c surface : Ideal GeoJets), LiftedSurface f q surface ∧
      ProperComponent surface (toGeneric (lowerFlow q)) K_c ∧
      K_c ≤ markIdeal (extend (s γ.val)) := by
    obtain ⟨surface, hZ, hZS, hfl⟩ := hni γ.val γ.property
    have hqZ : toGeneric (liftLower q) ∈ surface := hZ.minimal.le (Ideal.subset_span (by simp))
    have hqS : atJet q (extend (s γ.val)) = 0 := by
      simpa only [eval_liftLower] using K1_13_7_2.mem_markIdeal.mp (hZS hqZ)
    have hvan : atJet (lowerFlow q) (extend (s γ.val)) = 0 :=
      eval_lowerFlow (hmarks γ.val γ.property).1.1 (hmarks γ.val γ.property).2 hqS
    obtain ⟨K_c, hK, hKS⟩ := mark_curve hZS hvan
    exact ⟨K_c, surface, hZ, ⟨hZ.minimal.isPrime, (hq.simple surface hZ).1, hfl, hK⟩, hKS⟩
  choose chooseCurve chooseSurface hsurface hproper hon using hfind
  let curves := Γ.attach.image chooseCurve
  have hcurves (K_c : Ideal GeoJets) (hK : K_c ∈ curves) :
      ∃ surface, (Ideal.span {toGeneric f, toGeneric (liftLower q)}).IsMinimalPrime surface ∧
        ProperComponent surface (toGeneric (lowerFlow q)) K_c ∧
        GeoFits (toGeneric (lowerFlow q)) fl := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hK
    exact ⟨chooseSurface γ, (hsurface γ).minimal, hproper γ, toGeneric_fits hq.flow_box⟩
  have hbound (a : Shape) (ha : K1_13_7_1.Chamber a) (hat : 0 < a.t) :
      32 * (∑ K_c ∈ curves, sectionDegree K_c (a.scale 6)) ≤
        6 * mixed32 p db fl a :=
    sparse_curve_bound_78 p db fl a hp hdbCh hdbFl ha hat _ _ hq.proper
      (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩)
      (toGeneric_fits (liftLower_box_78 hq.caps))
      (fun _ => toGeneric (lowerFlow q)) curves hcurves
  let part (K_c : Ideal GeoJets) := Γ.filter fun γ => K_c ≤ markIdeal (extend (s γ))
  let d (K_c : Ideal GeoJets) := sectionDegree K_c (h.scale 6) / 6
  let e := curves.equivFin.symm
  let B : Pieces Γ := ⟨curves.card, fun i => part (e i), fun _ => Finset.filter_subset _ _, fun i => d (e i)⟩
  have hBcurves : B.curves s := by
    intro i x a hmiss
    obtain ⟨surface, _, hKc, _⟩ := hcurves (e i) (e i).property
    let g (γ : K) := K1_13_6_2.actualPoint (extend (s γ))
    let A := (part (e i)).filter fun γ => (s γ).eval x = a
    let U := C.pullback (valForm78 x a)
    have hval (γ : K) (hγ : γ ∈ part (e i)) :
        evalGeneric (extend (s γ)) U = 0 ↔ (s γ).eval x = a := by
      have hγΓ := (Finset.mem_filter.mp hγ).1
      exact eval_valForm78
        ((hm.degree γ hγΓ).trans_lt (by decide : 133458 < taylorLength))
        (hrec _ (hmarks γ hγΓ).1.1 (hmarks γ hγΓ).2) x a
    have hU : U ∉ (e i).val := by
      obtain ⟨γ, hγ, hne⟩ := hmiss
      intro hmem
      exact hne ((hval γ hγ).mp ((Finset.mem_filter.mp hγ).2 hmem))
    have hpts : ∀ y ∈ A.image g, (e i).val ≤ RingHom.ker (MvPolynomial.eval y) ∧
        MvPolynomial.eval y U = 0 := by
      intro y hy
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hpart, hvalue⟩ := Finset.mem_filter.mp hγ
      exact ⟨(Finset.mem_filter.mp hpart).2, (hval γ hpart).mpr hvalue⟩
    have hcard : (A.image g).card = A.card := by
      apply Finset.card_image_of_injOn
      intro γ hγ δ hδ he
      exact hm.distinct (Finset.filter_subset _ _ (Finset.filter_subset _ _ hγ))
        (Finset.filter_subset _ _ (Finset.filter_subset _ _ hδ))
        (Polynomial.map_injective embed embed.injective (K1_13_6_2.actualPoint_injective he))
    have hb := (sparse_section_bound_78 h hh hht surface _ (e i).val hKc).2 U (A.image g)
      (C.pullback_fits hC _) hU hpts
    rw [hcard] at hb
    change A.card ≤ d (e i)
    dsimp only [d]
    omega
  have hBcover : Γ ⊆ B.union := by
    intro γ hγ
    let α : Γ := ⟨γ, hγ⟩
    have hc : chooseCurve α ∈ curves := Finset.mem_image.mpr ⟨α, Finset.mem_attach _ _, rfl⟩
    let i := curves.equivFin ⟨chooseCurve α, hc⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    change γ ∈ part (e i)
    rw [show e i = ⟨chooseCurve α, hc⟩ from e.apply_symm_apply _]
    exact Finset.mem_filter.mpr ⟨hγ, hon α⟩
  have hBtot : 32 * B.total ≤ mixed32 p db fl h := by
    have hs : 6 * B.total ≤ ∑ K_c ∈ curves, sectionDegree K_c (h.scale 6) := by
      change 6 * (∑ i, d (e i)) ≤ _
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ i, sectionDegree (e i).val (h.scale 6) :=
          Finset.sum_le_sum fun i _ => Nat.mul_div_le _ _
        _ = _ := by
          rw [← Finset.sum_attach curves (fun K_c => sectionDegree K_c (h.scale 6))]
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hb := hbound h hh hht
    omega
  have hBn : 32 * B.n ≤ mixed32 p db fl p := by
    have hs : 6 * B.n ≤ ∑ K_c ∈ curves, sectionDegree K_c (p.scale 6) := by
      calc
        _ = ∑ _ ∈ curves, 6 := by simp [B, Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun K_c hc => by
          obtain ⟨surface, _, hKc, _⟩ := hcurves K_c hc
          exact (sparse_section_bound_78 p hp hpt surface _ K_c hKc).1
    have hb := hbound p hp hpt
    omega
  have hcap := pieces_curve_capacity_78 B hm hBcurves
  have hcard : Γ.card ≤ B.union.card := Finset.card_le_card hBcover
  have h1 : 46194 * (B.union.card - B.n) ≤ 82492 * B.total := by omega
  have h2 : 32 * 46194 * (B.union.card - B.n) ≤ 82492 * mixed32 p db fl h := by
    calc 32 * 46194 * (B.union.card - B.n) = 32 * (46194 * (B.union.card - B.n)) := by ring
      _ ≤ 32 * (82492 * B.total) := Nat.mul_le_mul_left 32 h1
      _ = 82492 * (32 * B.total) := by ring
      _ ≤ 82492 * mixed32 p db fl h := Nat.mul_le_mul_left 82492 hBtot
  have h3 : B.union.card - B.n ≤ ceilDiv (82492 * mixed32 p db fl h) (32 * 46194) := by
    unfold ceilDiv
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 32 * 46194)).mpr (by omega)
  have h4 : B.n ≤ ceilDiv (mixed32 p db fl p) 32 := by
    unfold ceilDiv
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr (by omega)
  have h5 : B.union.card ≤ ceilDiv (82492 * mixed32 p db fl h) (32 * 46194) +
      ceilDiv (mixed32 p db fl p) 32 := by omega
  exact hcard.trans h5

/-! ### 5.3 `terminal_bound_78` (5D Lifted Chart + `BJH3` Scale-6) -/

def bjhGraphCap (p : Shape) : BJHCap := (max p.b (p.j + 1), p.j + 1, 1)

def bjhLiftedCap (p : Shape) (k : ℕ) : BJHCap :=
  let J := 4 + k * (p.j - 2)
  (max (1 + k * (p.b - 1)) J, J, min (min (1 + k) ((2 + k * p.t) / 2)) (J / 4))

def caps6Main (p db : Shape) : Fin 5 → BJHCap :=
  ![(p.b, p.j, 0), (db.b, db.j, 0), bjhGraphCap p,
    bjhLiftedCap p (taylorLength - 4), bjhLiftedCap p (taylorLength - 3)]

def caps6Count (p db : Shape) : Fin 5 → BJHCap :=
  ![(p.b, p.j, 0), (db.b, db.j, 0), bjhGraphCap p,
    bjhLiftedCap p (taylorLength - 4), bjhGraphCap p]

def terminalPrice78 (x db : Shape) : ℕ :=
  let p := x.chamber
  ceilDiv (bjhMix (caps6Main p db)) 13824 + ceilDiv (bjhMix (caps6Count p db)) 13824

private theorem bjhGraphCap_chamber {p : Shape} (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t) :
    Chamber3 (bjhGraphCap p) := by
  have h1 := hp.1; have h2 := hp.2
  simp only [Chamber3, bjhGraphCap]
  exact ⟨by omega, le_max_right _ _⟩

private theorem bjhLiftedCap_chamber (p : Shape) (k : ℕ) :
    Chamber3 (bjhLiftedCap p k) := by
  simp only [Chamber3, bjhLiftedCap]
  refine ⟨?_, le_max_right _ _⟩
  have hle : min (min (1 + k) ((2 + k * p.t) / 2)) ((4 + k * (p.j - 2)) / 4) ≤
      (4 + k * (p.j - 2)) / 4 := min_le_right _ _
  omega

private theorem caps6Main_chamber {p db : Shape} (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t)
    (hdb : K1_13_7_1.Chamber db) : ∀ i, Chamber3 (caps6Main p db i) := by
  intro i
  fin_cases i
  · exact ⟨Nat.zero_le _, hp.1⟩
  · exact ⟨Nat.zero_le _, hdb.1⟩
  · exact bjhGraphCap_chamber hp ht
  · exact bjhLiftedCap_chamber p _
  · exact bjhLiftedCap_chamber p _

private theorem caps6Count_chamber {p db : Shape} (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t)
    (hdb : K1_13_7_1.Chamber db) : ∀ i, Chamber3 (caps6Count p db i) := by
  intro i
  fin_cases i
  · exact ⟨Nat.zero_le _, hp.1⟩
  · exact ⟨Nat.zero_le _, hdb.1⟩
  · exact bjhGraphCap_chamber hp ht
  · exact bjhLiftedCap_chamber p _
  · exact bjhGraphCap_chamber hp ht

private theorem allowed3_of_bent_graph {p : Shape} {D : K1_13_6_2.GeoJets5}
    (hD : Low48BentSupport.Box (Low48BentSupport.graph p) D) :
    ∀ m ∈ D.support, Allowed3 (bjhGraphCap p) m := by
  intro m hm
  have h := hD m hm
  exact ⟨h.1, h.2.1, h.2.2.2⟩

private theorem allowed3_of_bent_lifted {p : Shape} {k : ℕ} {D : K1_13_6_2.GeoJets5}
    (hD : Low48BentSupport.Box (Low48BentSupport.lifted p k) D) :
    ∀ m ∈ D.support, Allowed3 (bjhLiftedCap p k) m := by
  intro m hm
  have h := hD m hm
  simp only [Low48BentLattice.Allowed, Low48BentSupport.lifted] at h
  simp only [Allowed3, bjhLiftedCap]
  refine ⟨h.1.trans (le_max_left _ _), h.2.1, le_min h.2.2.2 ?_⟩
  omega

private theorem allowed3_old_section {q : Shape} {P : Row 4} (hP : InBox (shape P) q) :
    ∀ m ∈ (K1_13_6_2_4.oldEmbedding (toGeneric P)).support, Allowed3 (q.b, q.j, 0) m := by
  have hbox := K1_13_6_2_4.old_section_box hP
  intro m hm
  have h1 := (hbox.1 m hm).1
  have h2 := (hbox.1 m hm).2.1
  have h4 := hbox.2 m hm
  simp only [Fin.sum_univ_four] at h1 h2
  change m 0 + m 1 + m 2 + m 3 ≤ q.b at h1
  change 0 * m 0 + 1 * m 1 + 2 * m 2 + 3 * m 3 ≤ q.j at h2
  change m 4 ≤ 0 at h4
  change m 0 + m 1 + m 2 + m 3 + m 4 ≤ q.b ∧
    m 1 + 2 * m 2 + 3 * m 3 + 4 * m 4 ≤ q.j ∧ m 4 ≤ 0
  omega

private theorem bjhGraphCap_unit {p : Shape} (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t)
    (v : Fin 5) : Allowed3 (bjhGraphCap p) (Finsupp.single v 1) := by
  have h1 := hp.1; have h2 := hp.2
  fin_cases v <;> simp [Allowed3, bjhGraphCap] <;> omega

private theorem bjh_coords {p : Shape} {caps : Fin 5 → BJHCap} (h2 : caps 2 = bjhGraphCap p)
    (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t) :
    ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 caps i := by
  intro v
  refine ⟨2, ?_⟩
  rw [capFamily6, h2, coords6]
  have hu := bjhGraphCap_unit hp ht v
  simp only [Allowed3] at hu
  omega

private def branchWeight {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) : ℕ := by
  classical
  exact if cycleLength (divisorIdeal b.surface (membershipTest b.g))
    b.curve b.divisor.isPrime = 1 then 1 else 2

private theorem branch_simple_weight {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) :
    (branchWeight b : ℕ∞) ≤ cycleLength (divisorIdeal b.surface (membershipTest b.g))
      b.curve b.divisor.isPrime := by
  classical
  have hcast : (K1_13_6_2_3.localWeight (divisorIdeal b.surface (membershipTest b.g)) b.curve : ℕ∞) =
      cycleLength (divisorIdeal b.surface (membershipTest b.g)) b.curve b.divisor.isPrime :=
    K1_13_6_2_3.weight_cast b.divisor
  have hpos : 0 < K1_13_6_2_3.localWeight (divisorIdeal b.surface (membershipTest b.g)) b.curve :=
    K1_13_6_2_3.weight_pos b.divisor
  unfold branchWeight
  by_cases hs : cycleLength (divisorIdeal b.surface (membershipTest b.g))
      b.curve b.divisor.isPrime = 1
  · rw [ite_eq_left hs, hs]; rfl
  · rw [ite_eq_right hs, ← hcast]
    have hne : K1_13_6_2_3.localWeight (divisorIdeal b.surface (membershipTest b.g)) b.curve ≠ 1 := by
      intro h; exact hs (hcast.symm.trans (congrArg (fun n : ℕ => (n : ℕ∞)) h))
    exact ENat.natCast_le_natCast.mpr (by omega)

private def branchLocalCurve {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) :
    Ideal b.Local := b.curve.map b.localMap

private def branchRegularEval {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) : b.Local →+* GeoField :=
  IsLocalization.Away.lift b.sigma (isUnit_iff_ne_zero.mpr h.2)

private def branchLiftedEval {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) : K1_13_6_2.GeoJets5 →+* GeoField :=
  (branchRegularEval b p h).comp b.onGraph

private def branchGraphLift {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (P : Ideal GeoJets) : Ideal K1_13_6_2.GeoJets5 :=
  (P.map b.localMap).comap b.onGraph

private theorem branch_regularEval_localMap {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) (P : GeoJets) :
    branchRegularEval b p h (b.localMap P) = MvPolynomial.eval p P :=
  IsLocalization.Away.lift_eq b.sigma (isUnit_iff_ne_zero.mpr h.2) P

private theorem branch_graph_on_old {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) :
    b.onGraph.comp K1_13_6_2_4.oldEmbedding = b.localMap := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [K1_13_6_2_4.oldEmbedding, K1_13_6_2.Branch.onGraph]
  · intro i; simp [K1_13_6_2_4.oldEmbedding, K1_13_6_2.Branch.onGraph]

private theorem branch_graph_old {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) (D : GeoJets) :
    b.onGraph (K1_13_6_2_4.oldEmbedding D) = b.localMap D :=
  RingHom.congr_fun (branch_graph_on_old b) D

private theorem branch_onGraph_lift4 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (P : Row 4) :
    b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 P)) = b.localMap (toGeneric P) := by
  change b.onGraph (MvPolynomial.map genericCoeffs (MvPolynomial.rename Fin.castSucc P)) = _
  rw [MvPolynomial.map_rename]
  exact branch_graph_old b (toGeneric P)

private theorem branch_denominator_onGraph {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (k : ℕ) :
    b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator b.g k)) =
      b.localMap b.sigma ^ k := by
  rw [K1_13_6_2_2.denominator, map_pow, map_pow, branch_onGraph_lift4]
  rfl

private theorem branch_onGraph_graph {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) :
    b.onGraph b.graph = 0 := by
  have heq : b.graph = K1_13_6_2_4.oldEmbedding (toGeneric (partialFlow b.g)) +
      K1_13_6_2_4.oldEmbedding (MvPolynomial.C (4 : GeoField) * b.sigma) *
        MvPolynomial.X (Fin.last 4) := by
    simp [K1_13_6_2.Branch.graph, K1_13_6_2_4.oldEmbedding]
  rw [heq, map_add, map_mul, branch_graph_old, branch_graph_old, map_mul]
  have hx : b.onGraph (MvPolynomial.X (Fin.last 4)) =
      b.localMap (MvPolynomial.C (-(4 : GeoField)⁻¹) * toGeneric (partialFlow b.g)) *
        IsLocalization.Away.invSelf b.sigma := by
    rw [K1_13_6_2.Branch.onGraph, MvPolynomial.eval₂Hom_X', Fin.lastCases_last]
  have hσ : b.localMap b.sigma * IsLocalization.Away.invSelf b.sigma = 1 :=
    IsLocalization.Away.mul_invSelf b.sigma
  have h4 : b.localMap (MvPolynomial.C (4 : GeoField)) *
      b.localMap (MvPolynomial.C (-(4 : GeoField)⁻¹)) = -1 := by
    rw [← map_mul, ← map_mul, mul_neg, mul_inv_cancel₀ K1_13_6_2_4_5.four_ne_zero,
      map_neg, map_one, map_neg, map_one]
  rw [hx, map_mul]
  calc
    _ = b.localMap (toGeneric (partialFlow b.g)) +
        (b.localMap (MvPolynomial.C (4 : GeoField)) *
          b.localMap (MvPolynomial.C (-(4 : GeoField)⁻¹))) *
        (b.localMap b.sigma * IsLocalization.Away.invSelf b.sigma) *
        b.localMap (toGeneric (partialFlow b.g)) := by ac_rfl
    _ = 0 := by rw [h4, hσ, mul_one, neg_one_mul, add_neg_cancel]

private def toBranch78 {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) :
    K1_13_6_2_2_2.Chart b.g →+* b.Local :=
  IsLocalization.Away.lift (separant b.g)
    (g := b.localMap.comp (MvPolynomial.map genericCoeffs))
    (IsLocalization.Away.algebraMap_isUnit b.sigma)

private theorem toBranch78_incl {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) (P : Row 4) :
    toBranch78 b (K1_13_6_2_2_2.incl b.g P) = b.localMap (toGeneric P) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem toBranch78_inv {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) :
    toBranch78 b (K1_13_6_2_2_2.invS b.g) = IsLocalization.Away.invSelf b.sigma := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := b.Local) b.sigma).mul_left_cancel
  rw [IsLocalization.Away.mul_invSelf]
  have hm := congrArg (toBranch78 b) (K1_13_6_2_2_2.S_mul_invS b.g)
  simpa only [K1_13_6_2_2_2.S, map_mul, toBranch78_incl, map_one,
    K1_13_6_2.Branch.sigma, K1_13_6_2.Branch.localMap] using hm

private theorem toBranch78_graph {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l) (P : Row 5) :
    toBranch78 b (K1_13_6_2_2_2.graphMap b.g P) = b.onGraph (K1_13_6_2_2.generic5 P) := by
  have hold (U : Row 4) : toBranch78 b (K1_13_6_2_2_2.graphMap b.g (K1_13_6_2_2.lift4 U)) =
      b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 U)) := by
    rw [K1_13_6_2_2_2.graphMap_lift, toBranch78_incl, branch_onGraph_lift4]
  have h : (toBranch78 b).comp (K1_13_6_2_2_2.graphMap b.g) = b.onGraph.comp K1_13_6_2_2.generic5 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa only [MvPolynomial.rename_C, RingHom.comp_apply] using hold (MvPolynomial.C a)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hq : genericCoeffs (Polynomial.C K1_13_6_2_2_2.negQuarter) = -(4 : GeoField)⁻¹ := by
          change (genericCoeffs.comp Polynomial.C) K1_13_6_2_2_2.negQuarter = _
          rw [K1_13_6_2_2_2.negQuarter, map_neg, map_inv₀, map_ofNat]
        change toBranch78 b (K1_13_6_2_2_2.graphMap b.g (MvPolynomial.X (Fin.last 4))) =
          b.onGraph (K1_13_6_2_2.generic5 (MvPolynomial.X (Fin.last 4)))
        rw [K1_13_6_2_2_2.graphMap_X_last, MvPolynomial.map_X, K1_13_6_2.Branch.onGraph,
          MvPolynomial.eval₂Hom_X', Fin.lastCases_last]
        simp only [K1_13_6_2_2_2.W, K1_13_6_2_2_2.q, K1_13_6_2_2_2.constants, RingHom.comp_apply,
          map_mul, toBranch78_incl, toBranch78_inv, toGeneric, MvPolynomial.map_C, hq]
      · simpa only [MvPolynomial.rename_X, RingHom.comp_apply] using hold (MvPolynomial.X j)
  exact DFunLike.congr_fun h P

private theorem branch_compare_onGraph {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (k : ℕ) :
    b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator b.g k)) *
        b.localMap b.sigma ^ (k + 8) =
      b.localMap (toGeneric (jetNumerator b.g (k + 4))) := by
  have h := congrArg (toBranch78 b) (K1_13_6_2_2_2.compare_numerators b.g k)
  simpa only [map_mul, map_pow, toBranch78_graph, K1_13_6_2_2_2.S, toBranch78_incl,
    K1_13_6_2.Branch.sigma] using h

private theorem branch_numerator_associated {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (k : ℕ) :
    Associated (b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator b.g k)))
      (b.localMap (toGeneric (jetNumerator b.g (k + 4)))) := by
  rw [← branch_compare_onGraph b k]
  exact associated_mul_unit_right _ _ (IsLocalization.Away.algebraMap_pow_isUnit b.sigma (k + 8))

private theorem branch_g_actual {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    {S : Polynomial Geom} (h : b.Contains (K1_13_6_2.actualPoint S)) :
    atJet b.g S = 0 := by
  have hgS : toGeneric b.g ∈ b.curve :=
    (le_sup_left.trans b.divisor.le) (b.chart.2.1 b.r le_rfl)
  have hev := h.1 hgS
  change MvPolynomial.eval (K1_13_6_2.actualPoint S) (toGeneric b.g) = 0 at hev
  rw [show MvPolynomial.eval (K1_13_6_2.actualPoint S) (toGeneric b.g) =
    genericCoeffs (atJet b.g S) from (MvPolynomial.map_eval genericCoeffs (jet S) b.g).symm] at hev
  have hinj : Function.Injective genericCoeffs :=
    (algebraMap K1_13_6.GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) K1_13_6.GenericField)
  exact hinj (hev.trans (map_zero _).symm)

private def branchValuePoly (M : ℕ) (g : Row 4) (k : ℕ) (x a : K) : K1_13_6_2.GeoJets5 :=
  (∑ i ∈ Finset.range M, MvPolynomial.C (K1_13_6_2_2.taylorScalar (embed x) i) *
      K1_13_6_2_2.generic5 (K1_13_6_2_2.padded g k i)) -
    MvPolynomial.C (K1_13_6_2_2.const (embed a)) *
      K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator g k)

private theorem branch_value_section {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (k : ℕ) (hk : taylorLength ≤ k + 5) (x a : K) :
    ∀ S : Polynomial K, S.natDegree < taylorLength →
      ∀ h : b.Contains (K1_13_6_2.actualPoint (extend S)),
        branchLiftedEval b (K1_13_6_2.actualPoint (extend S)) h
          (branchValuePoly taylorLength b.g k x a) = 0 ↔ S.eval x = a := by
  have hM : taylorLength ≤ K1.p := by decide
  have eval_const (p : K1_13_6_2.JetPoint) (h : b.Contains p) (c : GeoField) :
      branchLiftedEval b p h (MvPolynomial.C c) = c := by
    simp [branchLiftedEval, branch_regularEval_localMap]
  have eval_den (p : K1_13_6_2.JetPoint) (h : b.Contains p) (m : ℕ) :
      branchLiftedEval b p h (K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator b.g m)) =
        MvPolynomial.eval p b.sigma ^ m := by
    simp [branchLiftedEval, branch_denominator_onGraph, branch_regularEval_localMap]
  have eval_pad {T : Polynomial Geom} (h : b.Contains (K1_13_6_2.actualPoint T))
      (m i : ℕ) (hi : i ≤ m + 4) :
      branchLiftedEval b (K1_13_6_2.actualPoint T) h
          (K1_13_6_2_2.generic5 (K1_13_6_2_2.padded b.g m i)) =
        K1_13_6_2_2.ordinary T i * MvPolynomial.eval (K1_13_6_2.actualPoint T) b.sigma ^ m := by
    by_cases hi4 : i < 4
    · rw [K1_13_6_2_2.padded, dite_eq_left hi4]
      simp only [map_mul, MvPolynomial.map_C, eval_const, eval_den]
      have he : branchLiftedEval b (K1_13_6_2.actualPoint T) h
          (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 (MvPolynomial.X ⟨i, hi4⟩))) =
          genericCoeffs (hasseDeriv i T) := by
        change branchRegularEval b (K1_13_6_2.actualPoint T) h
          (b.onGraph (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 (MvPolynomial.X _)))) = _
        rw [branch_onGraph_lift4, branch_regularEval_localMap]
        simp [toGeneric, K1_13_6_2.actualPoint, jet]
      rw [he, K1_13_6_2_2.ordinary, K1_13_6_2_2.ordinary_eq_hasse, map_mul]
    · rw [K1_13_6_2_2.padded, dite_eq_right hi4]
      simp only [map_mul, eval_den]
      let j := i - 4
      have hj : j + 4 = i := by dsimp only [j]; omega
      have hjk : j ≤ m := by omega
      have hg := branch_g_actual b h
      let sv := MvPolynomial.eval (K1_13_6_2.actualPoint T) b.sigma
      let e := branchRegularEval b (K1_13_6_2.actualPoint T) h
      have he := congrArg e (branch_compare_onGraph b j)
      simp only [map_mul, map_pow, e, branch_regularEval_localMap] at he
      have hEval (P : Row 4) :
          MvPolynomial.eval (K1_13_6_2.actualPoint T) (toGeneric P) = genericCoeffs (atJet P T) :=
        (MvPolynomial.map_eval genericCoeffs (jet T) P).symm
      rw [hEval, eval_jetNumerator _ _ hg, map_mul, map_pow, hj] at he
      have hs : genericCoeffs (atJet (separant b.g) T) = sv := (hEval _).symm
      rw [hs, show 2 * i = j + (j + 8) by omega, pow_add sv j (j + 8)] at he
      have hnum : branchLiftedEval b (K1_13_6_2.actualPoint T) h
          (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator b.g j)) =
          K1_13_6_2_2.ordinary T i * sv ^ j := by
        apply mul_right_cancel₀ (pow_ne_zero (j + 8) h.2)
        exact he.trans (show sv ^ j * sv ^ (j + 8) * K1_13_6_2_2.ordinary T i =
          (K1_13_6_2_2.ordinary T i * sv ^ j) * sv ^ (j + 8) by ac_rfl)
      change branchLiftedEval b (K1_13_6_2.actualPoint T) h
          (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator b.g j)) * sv ^ (m - j) =
        K1_13_6_2_2.ordinary T i * sv ^ m
      rw [hnum, mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
  intro S hS h
  let p := K1_13_6_2.actualPoint (extend S)
  let e := branchLiftedEval b p h
  let sv := MvPolynomial.eval p b.sigma
  have hsum :
      (∑ i ∈ Finset.range taylorLength,
        e (MvPolynomial.C (K1_13_6_2_2.taylorScalar (embed x) i) *
          K1_13_6_2_2.generic5 (K1_13_6_2_2.padded b.g k i))) =
        K1_13_6_2_2.const ((extend S).eval (embed x)) * sv ^ k := by
    have hd : (Polynomial.taylor K1_13_6_2_2.centre ((extend S).map K1_13_6_2_2.const)).natDegree <
        taylorLength := by
      rw [Polynomial.natDegree_taylor, Polynomial.natDegree_map]
      exact Polynomial.natDegree_map_le.trans_lt hS
    have htay :
        (∑ i ∈ Finset.range taylorLength,
          K1_13_6_2_2.taylorScalar (embed x) i * K1_13_6_2_2.ordinary (extend S) i) =
          K1_13_6_2_2.const ((extend S).eval (embed x)) := by
      rw [← Polynomial.eval_map_apply K1_13_6_2_2.const (embed x),
        ← Polynomial.taylor_eval_sub K1_13_6_2_2.centre, Polynomial.eval_eq_sum_range' hd]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hcent (P : Polynomial Geom) :
          (P.map K1_13_6_2_2.const).eval K1_13_6_2_2.centre = genericCoeffs P := by
        rw [Polynomial.eval_map]
        simpa only [Polynomial.eval₂_C_X] using
          (Polynomial.hom_eval₂ P Polynomial.C genericCoeffs Polynomial.X).symm
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, hcent]
      have hord : K1_13_6_2_2.ordinary (extend S) i =
          (i.factorial : GeoField) * genericCoeffs (hasseDeriv i (extend S)) := by
        unfold K1_13_6_2_2.ordinary
        rw [K1_13_6_2_2.ordinary_eq_hasse, map_mul, Polynomial.C_eq_natCast, map_natCast]
      have hn : i < K1.p := (Finset.mem_range.mp hi).trans_le hM
      rw [hord, K1_13_6_2_2.taylorScalar]
      calc
        _ = ((i.factorial : GeoField)⁻¹ * (i.factorial : GeoField)) *
              (genericCoeffs (hasseDeriv i (extend S)) *
                (K1_13_6_2_2.const (embed x) - K1_13_6_2_2.centre) ^ i) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (K1_13_6_2_2.factorial_ne_zero hn), one_mul]
    rw [← htay, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hki : i ≤ k + 4 := by have := Finset.mem_range.mp hi; omega
    simp only [map_mul, e, eval_const, p, eval_pad h k i hki, sv, mul_assoc]
  change e (branchValuePoly taylorLength b.g k x a) = 0 ↔ _
  unfold branchValuePoly
  rw [map_sub, map_sum, hsum, map_mul, eval_const, eval_den]
  change K1_13_6_2_2.const ((extend S).eval (embed x)) * sv ^ k -
    K1_13_6_2_2.const (embed a) * sv ^ k = 0 ↔ _
  rw [Polynomial.eval_map_apply, ← sub_mul, mul_eq_zero,
    or_iff_left (pow_ne_zero k h.2), sub_eq_zero]
  exact ⟨fun he => embed.injective (K1_13_6_2_2.const.injective he),
    fun he => congrArg (K1_13_6_2_2.const.comp embed) he⟩

private theorem branchValuePoly_allowed3 {p : Shape} {g : Row 4}
    (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t) (hG : InBox (shape g) p)
    {M k : ℕ} (hk : M ≤ k + 5) (x a : K) :
    ∀ m ∈ (branchValuePoly M g k x a).support, Allowed3 (bjhLiftedCap p k) m := by
  have hcs := Low48BentSupport.chart_support ⟨hp.1, hp.2⟩ ht hG
  have hden := allowed3_of_bent_lifted (hcs.2 k).1
  have hpad (i : ℕ) (hi : i ≤ k + 4) := allowed3_of_bent_lifted ((hcs.2 k).2 i hi)
  have hmulC (c : GeoField) (D : K1_13_6_2.GeoJets5)
      (hD : ∀ m ∈ D.support, Allowed3 (bjhLiftedCap p k) m) :
      ∀ m ∈ (MvPolynomial.C c * D).support, Allowed3 (bjhLiftedCap p k) m := fun m hm => by
    have hs : (MvPolynomial.C c * D).support ⊆ D.support := by
      intro u hu
      by_contra hnu
      apply MvPolynomial.mem_support_iff.mp hu
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnu, mul_zero]
    exact hD m (hs hm)
  intro m hm
  unfold branchValuePoly at hm
  rw [sub_eq_add_neg] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hs | hd
  · obtain ⟨i, hi, him⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    exact hmulC _ _ (hpad i (by have := Finset.mem_range.mp hi; omega)) m him
  · rw [MvPolynomial.support_neg] at hd
    exact hmulC _ _ hden m hd

private theorem branch_graphLift_comap {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (P : Ideal GeoJets) (hP : P.IsPrime) (hreg : b.sigma ∉ P) :
    (branchGraphLift b P).comap K1_13_6_2_4.oldEmbedding = P := by
  rw [branchGraphLift, Ideal.comap_comap, branch_graph_on_old]
  ext D
  change algebraMap GeoJets b.Local D ∈ P.map (algebraMap GeoJets b.Local) ↔ D ∈ P
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers b.sigma) b.Local]
  constructor
  · rintro ⟨m, ⟨n, rfl⟩, hm⟩
    exact (hP.mem_or_mem hm).resolve_left (fun hpow => hreg (hP.mem_of_pow_mem n hpow))
  · intro hD; exact ⟨1, (Submonoid.powers b.sigma).one_mem, by simpa using hD⟩

private theorem branch_factor_onGraph {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    {A : Type*} [CommRing A] (k : K1_13_6_2.GeoJets5 →+* A)
    (hs : IsUnit (k (K1_13_6_2_4.oldEmbedding b.sigma))) (hg : k b.graph = 0) :
    k = (IsLocalization.Away.lift b.sigma (g := k.comp K1_13_6_2_4.oldEmbedding) hs).comp b.onGraph := by
  have heq : b.graph = K1_13_6_2_4.oldEmbedding (toGeneric (partialFlow b.g)) +
      K1_13_6_2_4.oldEmbedding (MvPolynomial.C (4 : GeoField) * b.sigma) *
        MvPolynomial.X (Fin.last 4) := by
    simp [K1_13_6_2.Branch.graph, K1_13_6_2_4.oldEmbedding]
  let φ : b.Local →+* A := IsLocalization.Away.lift b.sigma (g := k.comp K1_13_6_2_4.oldEmbedding) hs
  let ψ := φ.comp b.onGraph
  have hold (D : GeoJets) : ψ (K1_13_6_2_4.oldEmbedding D) = k (K1_13_6_2_4.oldEmbedding D) := by
    change φ (b.onGraph (K1_13_6_2_4.oldEmbedding D)) = _
    rw [branch_graph_old]
    exact IsLocalization.Away.lift_eq b.sigma hs D
  have hψ : ψ b.graph = 0 := by simp [ψ, branch_onGraph_graph]
  change k = ψ
  apply MvPolynomial.ringHom_ext
  · intro a; simpa [K1_13_6_2_4.oldEmbedding] using (hold (MvPolynomial.C a)).symm
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [heq, map_add, map_mul] at hg hψ
      rw [hold, hold] at hψ
      have hμ : IsUnit (k (K1_13_6_2_4.oldEmbedding (MvPolynomial.C (4 : GeoField) * b.sigma))) := by
        rw [map_mul, map_mul]
        exact ((isUnit_iff_ne_zero.mpr K1_13_6_2_4_5.four_ne_zero).map
          (k.comp (K1_13_6_2_4.oldEmbedding.comp MvPolynomial.C))).mul hs
      exact hμ.mul_right_inj.mp (add_left_cancel (hg.trans hψ.symm))
    · simpa [K1_13_6_2_4.oldEmbedding] using (hold (MvPolynomial.X j)).symm

private theorem branch_graphLift_prime {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (P : Ideal GeoJets) (hP : P.IsPrime) (hs : b.sigma ∉ P) :
    (branchGraphLift b P).IsPrime := by
  have hdis : Disjoint (↑(Submonoid.powers b.sigma) : Set GeoJets) P := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨n, rfl⟩ hn
    exact hs (hP.mem_of_pow_mem n hn)
  let : (P.map b.localMap).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers b.sigma) b.Local P hP hdis
  exact Ideal.comap_isPrime b.onGraph _

private theorem branch_prime_eq_graphLift {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (T : Ideal K1_13_6_2.GeoJets5) (hT : T.IsPrime)
    (hs : K1_13_6_2_4.oldEmbedding b.sigma ∉ T) (hg : b.graph ∈ T) :
    T = branchGraphLift b (T.comap K1_13_6_2_4.oldEmbedding) := by
  let := hT
  let A := FractionRing (K1_13_6_2.GeoJets5 ⧸ T)
  let k := (algebraMap (K1_13_6_2.GeoJets5 ⧸ T) A).comp (Ideal.Quotient.mk T)
  have hk (x : K1_13_6_2.GeoJets5) : k x = 0 ↔ x ∈ T := by
    change algebraMap (K1_13_6_2.GeoJets5 ⧸ T) A (Ideal.Quotient.mk T x) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hs' : IsUnit (k (K1_13_6_2_4.oldEmbedding b.sigma)) := isUnit_iff_ne_zero.mpr (mt (hk _).mp hs)
  let φ : b.Local →+* A := IsLocalization.Away.lift b.sigma (g := k.comp K1_13_6_2_4.oldEmbedding) hs'
  have hφ : φ.comp b.localMap = k.comp K1_13_6_2_4.oldEmbedding :=
    IsLocalization.Away.lift_comp b.sigma hs'
  have hker : (RingHom.ker φ).comap b.localMap = T.comap K1_13_6_2_4.oldEmbedding := by
    ext x
    change φ (b.localMap x) = 0 ↔ K1_13_6_2_4.oldEmbedding x ∈ T
    rw [show φ (b.localMap x) = k (K1_13_6_2_4.oldEmbedding x) from RingHom.congr_fun hφ x, hk]
  rw [branchGraphLift, ← hker]
  have he : ((RingHom.ker φ).comap b.localMap).map b.localMap =
      RingHom.ker φ := IsLocalization.map_under (Submonoid.powers b.sigma) b.Local _
  rw [he]
  ext D
  change D ∈ T ↔ φ (b.onGraph D) = 0
  exact (hk D).symm.trans (Iff.of_eq (congrArg (fun j : K1_13_6_2.GeoJets5 →+* A => j D = 0)
    (branch_factor_onGraph b k hs' ((hk _).mpr hg))))

private theorem branch_hgraph {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (hZ : (K1_13_6_2_4.cylinder b.surface).IsPrime)
    (hZd : K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder b.surface) 3) :
    b.graph ∉ K1_13_6_2_4.cylinder b.surface ∧
    K1_13_6_2_4.Component (K1_13_6_2_4.cylinder b.surface) b.graph (branchGraphLift b b.surface) 1 ∧
    K1_13_6_2_4.OfDim (branchGraphLift b b.surface) 2 := by
  have heq : b.graph = K1_13_6_2_4.oldEmbedding (toGeneric (partialFlow b.g)) +
      K1_13_6_2_4.oldEmbedding (MvPolynomial.C (4 : GeoField) * b.sigma) *
        MvPolynomial.X (Fin.last 4) := by
    simp [K1_13_6_2.Branch.graph, K1_13_6_2_4.oldEmbedding]
  have hproper : b.graph ∉ K1_13_6_2_4.cylinder b.surface := by
    intro h
    have hm (x : GeoJets) : K1_13_6_2_4_5.substituteLast x b.graph ∈ b.surface := by
      have hle : K1_13_6_2_4.cylinder b.surface ≤ b.surface.comap (K1_13_6_2_4_5.substituteLast x) := by
        rw [K1_13_6_2_4.cylinder, Ideal.map_le_iff_le_comap, Ideal.comap_comap,
          K1_13_6_2_4_5.substituteLast_old, Ideal.comap_id]
      exact hle h
    have evalGraph (x : GeoJets) : K1_13_6_2_4_5.substituteLast x b.graph =
        toGeneric (partialFlow b.g) + (MvPolynomial.C (4 : GeoField) * b.sigma) * x := by
      have ho (D : GeoJets) : K1_13_6_2_4_5.substituteLast x (K1_13_6_2_4.oldEmbedding D) = D :=
        RingHom.congr_fun (K1_13_6_2_4_5.substituteLast_old x) D
      rw [heq, map_add, map_mul, ho, ho, K1_13_6_2_4_5.substituteLast, MvPolynomial.eval₂Hom_X',
        Fin.lastCases_last]
    have h0 := hm 0; have h1 := hm 1
    rw [evalGraph, mul_zero, add_zero] at h0
    rw [evalGraph, mul_one] at h1
    have hσ : MvPolynomial.C (4 : GeoField) * b.sigma ∈ b.surface :=
      (b.surface.add_mem_iff_right h0).mp h1
    have hu : IsUnit (MvPolynomial.C (4 : GeoField) : GeoJets) :=
      (isUnit_iff_ne_zero.mpr K1_13_6_2_4_5.four_ne_zero).map MvPolynomial.C
    exact b.chart.2.2 ((b.base.isPrime.mem_or_mem hσ).resolve_left
      (fun hc => b.base.isPrime.ne_top (b.surface.eq_top_of_isUnit_mem hc hu)))
  have hG : (K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder b.surface) b.graph).IsMinimalPrime
      (branchGraphLift b b.surface) := by
    refine ⟨⟨branch_graphLift_prime b b.surface b.base.isPrime b.chart.2.2,
      sup_le (by
          rw [K1_13_6_2_4.cylinder, Ideal.map_le_iff_le_comap, branchGraphLift, Ideal.comap_comap,
            branch_graph_on_old]
          exact Ideal.le_comap_map)
        ((Ideal.span_singleton_le_iff_mem _).mpr (by
          change b.onGraph b.graph ∈ b.surface.map b.localMap
          rw [branch_onGraph_graph]; exact Ideal.zero_mem _))⟩, ?_⟩
    intro T hT hTG
    have hs : K1_13_6_2_4.oldEmbedding b.sigma ∉ T := by
      intro h
      have hm : b.sigma ∈ (branchGraphLift b b.surface).comap K1_13_6_2_4.oldEmbedding := hTG h
      rw [branch_graphLift_comap b b.surface b.base.isPrime b.chart.2.2] at hm
      exact b.chart.2.2 hm
    have hg : b.graph ∈ T := hT.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hb : b.surface ≤ T.comap K1_13_6_2_4.oldEmbedding :=
      Ideal.map_le_iff_le_comap.mp (le_sup_left.trans hT.2)
    rw [branch_prime_eq_graphLift b T hT.1 hs hg]
    exact Ideal.comap_mono (Ideal.map_mono hb)
  exact ⟨hproper, ⟨hG, K1_13_6_2_4.one_le_length hG⟩,
    K1_13_6_2_4_5.dim_after_proper_cut (d := 2) hZ hZd hproper hG⟩

private theorem branch_hmember {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    {E : K1_13_6_2.GeoJets5}
    (hprime : (branchGraphLift b b.surface).IsPrime)
    (hdim : K1_13_6_2_4.OfDim (branchGraphLift b b.surface) 2)
    (hE : Associated (b.onGraph E) (b.localMap b.member)) :
    E ∉ branchGraphLift b b.surface ∧
    K1_13_6_2_4.Component (branchGraphLift b b.surface) E (branchGraphLift b b.curve)
      (branchWeight b) ∧
    K1_13_6_2_4.OfDim (branchGraphLift b b.curve) 1 := by
  classical
  have hEprop : E ∉ branchGraphLift b b.surface := by
    intro hmem
    have hlocal : b.localMap b.member ∈ b.surface.map b.localMap :=
      (b.surface.map b.localMap).mem_of_dvd hE.dvd hmem
    have hold : K1_13_6_2_4.oldEmbedding b.member ∈ branchGraphLift b b.surface := by
      change b.onGraph (K1_13_6_2_4.oldEmbedding b.member) ∈ b.surface.map b.localMap
      rw [branch_graph_old]
      exact hlocal
    have hcont := branch_graphLift_comap b b.surface b.base.isPrime b.chart.2.2
    exact b.proper (hcont ▸ hold)
  have hC : (K1_13_6_2_4.sectionIdeal (branchGraphLift b b.surface) E).IsMinimalPrime
      (branchGraphLift b b.curve) := by
    have hSC : b.surface ≤ b.curve := le_sup_left.trans b.divisor.le
    have hm : b.member ∈ b.curve := b.divisor.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    refine ⟨⟨branch_graphLift_prime b b.curve b.divisor.isPrime b.regularCurve,
      sup_le (Ideal.comap_mono (Ideal.map_mono hSC)) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩, ?_⟩
    · change b.onGraph E ∈ b.curve.map b.localMap
      exact (b.curve.map b.localMap).mem_of_dvd hE.dvd' (Ideal.mem_map_of_mem _ hm)
    · intro T hT hTC
      let P := T.comap K1_13_6_2_4.oldEmbedding
      have hP : P.IsPrime := by let := hT.1; exact Ideal.comap_isPrime K1_13_6_2_4.oldEmbedding _
      have hPC : P ≤ b.curve := by
        have hle := Ideal.comap_mono (f := K1_13_6_2_4.oldEmbedding) hTC
        rwa [branch_graphLift_comap b b.curve b.divisor.isPrime b.regularCurve] at hle
      have hS : b.surface ≤ P := by
        have hle := Ideal.comap_mono (f := K1_13_6_2_4.oldEmbedding)
          (le_sup_left.trans hT.2 : branchGraphLift b b.surface ≤ T)
        rwa [branch_graphLift_comap b b.surface b.base.isPrime b.chart.2.2] at hle
      have hreg : b.sigma ∉ P := fun h => b.regularCurve (hPC h)
      have hEq : T = branchGraphLift b P := branch_prime_eq_graphLift b T hT.1 hreg
        (hT.2 (Ideal.mem_sup_left (by
          change b.onGraph b.graph ∈ b.surface.map b.localMap
          rw [branch_onGraph_graph]; exact Ideal.zero_mem _)))
      have hEmem : E ∈ T := hT.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      rw [hEq] at hEmem
      have hold : K1_13_6_2_4.oldEmbedding b.member ∈ branchGraphLift b P := by
        change b.onGraph (K1_13_6_2_4.oldEmbedding b.member) ∈ P.map b.localMap
        rw [branch_graph_old]
        exact (P.map b.localMap).mem_of_dvd hE.dvd hEmem
      have hmP : b.member ∈ P := by
        have hh : b.member ∈ (branchGraphLift b P).comap K1_13_6_2_4.oldEmbedding := hold
        rwa [branch_graphLift_comap b P hP hreg] at hh
      have hCP : b.curve ≤ P :=
        b.divisor.2 ⟨hP, sup_le hS ((Ideal.span_singleton_le_iff_mem _).mpr hmP)⟩ hPC
      rw [hEq]
      exact Ideal.comap_mono (Ideal.map_mono hCP)
  have hlen : cycleLength (divisorIdeal b.surface (membershipTest b.g)) b.curve b.divisor.isPrime ≤
      K1_13_6_2_4.LengthAt (K1_13_6_2_4.sectionIdeal (branchGraphLift b b.surface) E)
        (branchGraphLift b b.curve) hC.isPrime := by
    let C := branchGraphLift b b.curve
    let : C.IsPrime := hC.isPrime
    let : b.curve.IsPrime := b.divisor.isPrime
    let A := Localization.AtPrime C
    let B := Localization.AtPrime b.curve
    let M := IsLocalRing.maximalIdeal B
    let I := K1_13_6_2_4.sectionIdeal (branchGraphLift b b.surface) E
    let J := divisorIdeal b.surface (membershipTest b.g)
    let L := J.map (algebraMap GeoJets B)
    have hσ : IsUnit (algebraMap GeoJets B b.sigma) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff B b.curve b.sigma).mpr b.regularCurve
    let φ : b.Local →+* B := IsLocalization.Away.lift b.sigma hσ
    let θ := φ.comp b.onGraph
    have hφ : φ.comp b.localMap = algebraMap GeoJets B :=
      IsLocalization.Away.lift_comp b.sigma hσ
    have hφM : M.comap φ = b.curve.map b.localMap := by
      have hco : (M.comap φ).comap b.localMap = b.curve := by
        rw [Ideal.comap_comap, hφ]
        exact IsLocalization.AtPrime.under_maximalIdeal B b.curve
      calc
        M.comap φ = ((M.comap φ).comap b.localMap).map b.localMap :=
          (IsLocalization.map_under (Submonoid.powers b.sigma) b.Local (M.comap φ)).symm
        _ = _ := congrArg (Ideal.map b.localMap) hco
    have hθM : M.comap θ = C := by
      change M.comap (φ.comp b.onGraph) = (b.curve.map b.localMap).comap b.onGraph
      rw [← Ideal.comap_comap, hφM]
    have hθold : θ.comp K1_13_6_2_4.oldEmbedding = algebraMap GeoJets B := by
      change (φ.comp b.onGraph).comp K1_13_6_2_4.oldEmbedding = _
      rw [RingHom.comp_assoc, branch_graph_on_old, hφ]
    have hθunit (x : C.primeCompl) : IsUnit (θ x) := by
      have hn : θ x ∉ M := by
        intro hm
        have hh : (x : K1_13_6_2.GeoJets5) ∈ M.comap θ := hm
        rw [hθM] at hh
        exact x.2 hh
      simpa only [M, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] using hn
    let ψ : A →+* B := IsLocalization.lift hθunit
    have hψ : ψ.comp (algebraMap K1_13_6_2.GeoJets5 A) = θ := IsLocalization.lift_comp hθunit
    have hsurj : Function.Surjective ψ := by
      apply (IsLocalization.lift_surjective_iff hθunit).mpr
      intro v
      obtain ⟨⟨num, den⟩, hv⟩ := IsLocalization.surj b.curve.primeCompl v
      have hden : K1_13_6_2_4.oldEmbedding den ∈ C.primeCompl := by
        change K1_13_6_2_4.oldEmbedding den ∉ C
        intro hd
        have hm : (den : GeoJets) ∈ C.comap K1_13_6_2_4.oldEmbedding := hd
        change (den : GeoJets) ∈ (branchGraphLift b b.curve).comap K1_13_6_2_4.oldEmbedding at hm
        rw [branch_graphLift_comap b b.curve b.divisor.isPrime b.regularCurve] at hm
        exact den.2 hm
      refine ⟨⟨K1_13_6_2_4.oldEmbedding num, ⟨K1_13_6_2_4.oldEmbedding den, hden⟩⟩, ?_⟩
      change v * θ (K1_13_6_2_4.oldEmbedding den) = θ (K1_13_6_2_4.oldEmbedding num)
      have hold (x : GeoJets) : θ (K1_13_6_2_4.oldEmbedding x) = algebraMap GeoJets B x :=
        RingHom.congr_fun hθold x
      simpa only [hold] using hv
    have hI : I ≤ L.comap θ := by
      apply sup_le
      · change (b.surface.map b.localMap).comap b.onGraph ≤ L.comap (φ.comp b.onGraph)
        rw [← Ideal.comap_comap]
        apply Ideal.comap_mono
        apply Ideal.map_le_iff_le_comap.mp
        rw [Ideal.map_map, hφ]
        exact Ideal.map_mono le_sup_left
      · apply (Ideal.span_singleton_le_iff_mem _).mpr
        change φ (b.onGraph E) ∈ L
        have hm : b.member ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
        have hm' : φ (b.localMap b.member) ∈ L := by
          rw [show φ (b.localMap b.member) = algebraMap GeoJets B b.member from
            RingHom.congr_fun hφ _]
          exact Ideal.mem_map_of_mem _ hm
        exact L.mem_of_dvd (map_dvd φ hE.dvd') hm'
    have hIL : I.map (algebraMap K1_13_6_2.GeoJets5 A) ≤ L.comap ψ := by
      rwa [Ideal.map_le_iff_le_comap, Ideal.comap_comap, hψ]
    exact K1_13_6_2_4_5.length_le_of_surjection ψ hsurj hIL
  exact ⟨hEprop, ⟨hC, (branch_simple_weight b).trans hlen⟩,
    K1_13_6_2_4_5.dim_after_proper_cut (d := 1) hprime hdim hEprop hC⟩

private def branchLiftedPoint {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) : Fin 5 → GeoField := by
  classical
  exact if h : b.Contains p then fun i => branchLiftedEval b p h (MvPolynomial.X i)
    else Fin.lastCases 0 p

private theorem branch_eval_liftedPoint {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) :
    MvPolynomial.eval (branchLiftedPoint b p) = branchLiftedEval b p h := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [branchLiftedEval, K1_13_6_2.Branch.onGraph, branch_regularEval_localMap]
  · intro i; simp [branchLiftedPoint, h]

private theorem branch_liftedPoint_old {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) (i : Fin 4) :
    branchLiftedPoint b p i.castSucc = p i := by
  simp [branchLiftedPoint, h, branchLiftedEval, K1_13_6_2.Branch.onGraph,
    branch_regularEval_localMap]

private theorem branch_liftedPoint_mem {f Q : Row 4} {l : ℕ} (b : K1_13_6_2.Branch f Q l)
    (p : K1_13_6_2.JetPoint) (h : b.Contains p) :
    branchGraphLift b b.curve ≤ K1_13_6_2_4.pointIdeal (branchLiftedPoint b p) := by
  have hk : branchLocalCurve b ≤ RingHom.ker (branchRegularEval b p h) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro P hP
    change branchRegularEval b p h (b.localMap P) = 0
    rw [branch_regularEval_localMap]
    exact h.1 hP
  intro D hD
  change MvPolynomial.eval (branchLiftedPoint b p) D = 0
  rw [branch_eval_liftedPoint b p h]
  exact hk hD

private theorem point_degree6 (B : Low48BentCycle.Family) [∀ i, Finite (B i)]
    (z : Fin 5 → GeoField) :
    mixedDegree6 B (K1_13_6_2_4.pointIdeal z) ∅ = 1 := by
  rw [mixedDegree6_empty]
  let A := Low48BentCycle.diagonalExponents B (K1_13_6_2_4_1.positiveDiagonal ∅)
  let φ := (MvPolynomial.aeval z).comp (MvPolynomial.monomialMap GeoField A)
  have hφ : Function.Surjective φ := fun a => ⟨MvPolynomial.C a, φ.commutes a⟩
  have heq : (K1_13_6_2_4.pointIdeal z).comap (MvPolynomial.monomialMap GeoField A) =
      RingHom.ker φ := rfl
  let e := Ideal.quotientKerAlgEquivOfSurjective hφ
  let := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  unfold Low48BentCycle.mixedDegree
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, tsub_self,
    pow_zero, one_mul, div_one]
  change (MvPolynomial.affineHilbertPolynomial
    ((K1_13_6_2_4.pointIdeal z).comap (MvPolynomial.monomialMap GeoField A))).coeff 0 = 1
  rw [heq, MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero,
    e.toLinearEquiv.finrank_eq, Module.finrank_self, Nat.cast_one]

private theorem point_bound6 {caps : Fin 5 → BJHCap}
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 caps i)
    (hlast : ∀ v : Fin 5, Allowed3 (caps 4) (Finsupp.single v 1))
    {P : Ideal K1_13_6_2.GeoJets5} (hP : P.IsPrime) (hdim : K1_13_6_2_4.OfDim P 1)
    (U : Finset (Fin 5 → GeoField))
    (hU : ∀ z ∈ U, P ≤ K1_13_6_2_4.pointIdeal z)
    (hcut : U.card ≤ 1 ∨ ∃ D : K1_13_6_2.GeoJets5,
      (∀ m ∈ D.support, Allowed3 (caps 4) m) ∧ D ∉ P ∧
      ∀ z ∈ U, MvPolynomial.eval z D = 0) :
    (U.card : ℚ) ≤ mixedDegree6 (capFamily6 caps) P {4} := by
  classical
  have h0 (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have cut_bound (D : K1_13_6_2.GeoJets5) (hD : ∀ m ∈ D.support, Allowed3 (caps 4) m)
      (hprop : D ∉ P) (hvan : ∀ z ∈ U, MvPolynomial.eval z D = 0) :
      (U.card : ℚ) ≤ mixedDegree6 (capFamily6 caps) P {4} := by
    have hb := divisorBound6 (capFamily6 caps) h0 hcoords P ∅ 4 hP (by simp)
      (by simpa using hdim) D (fun k _ hk => pow_support_cap6 hD k hk) hprop
      U K1_13_6_2_4.pointIdeal (fun _ => 1) K1_13_6_2_4.pointIdeal_injective.injOn
      (fun z hz => K1_13_6_2_4.point_component hP hdim (hU z hz) hprop (hvan z hz))
    simpa [point_degree6] using hb
  rcases hcut with hsmall | ⟨D, hD, hprop, hvan⟩
  · by_cases hempty : U = ∅
    · apply cut_bound (MvPolynomial.C 1) (fun m hm => by
        have hm0 : m = 0 := by simpa [MvPolynomial.support_one] using hm
        subst hm0; simp [Allowed3])
      · rw [map_one]; exact (Ideal.ne_top_iff_one P).mp hP.ne_top
      · simp [hempty]
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hlt : P < K1_13_6_2_4.pointIdeal z := by
      refine lt_of_le_of_ne (hU z hz) ?_
      intro h
      rw [h, K1_13_6_2_4.OfDim, K1_13_6_2_4.pointIdeal] at hdim
      have e := (MvPolynomial.eval z).quotientKerEquivOfSurjective (K1_13_6_2_4.eval_surjective z)
      rw [e.ringKrullDim, ringKrullDim_eq_zero_of_field] at hdim
      exact (by decide : (0 : WithBot ℕ∞) ≠ 1) hdim
    obtain ⟨v, hv⟩ := K1_13_6_2_4.exists_coordinate_cut hlt
    have hDv : ∀ m ∈ (MvPolynomial.X v - MvPolynomial.C (z v) : K1_13_6_2.GeoJets5).support,
        Allowed3 (caps 4) m := by
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hm) with hX | hC
      · rw [MvPolynomial.support_X, Finset.mem_singleton] at hX
        exact hX ▸ hlast v
      · by_cases hzv : z v = 0
        · simp [hzv] at hC
        · rw [MvPolynomial.support_C, ite_eq_right hzv, Finset.mem_singleton] at hC
          subst hC; simp [Allowed3]
    apply cut_bound _ hDv hv
    intro y hy
    have hyz := Finset.card_le_one.mp hsmall y hy z hz
    subst y; simp
  · exact cut_bound D hD hprop hvan

/-- Core 5D `BJH3` Scale-6 branch assembly for a fixed family of caps `caps`
    whose slots 0..3 match `(p, db, graph, lifted(L-4))`. -/
private theorem branches_budget6 {f Q : Row 4} {db : Shape}
    (hf : Irreducible f) (htpos : 0 < (shape f).t) (hQ : ¬ f ∣ Q)
    (hQbox : InBox (shape Q) db)
    (caps : Fin 5 → BJHCap) (hch : ∀ i, Chamber3 (caps i))
    (hc0 : caps 0 = ((shape f).chamber.b, (shape f).chamber.j, 0))
    (hc1 : caps 1 = (db.b, db.j, 0))
    (hc2 : caps 2 = bjhGraphCap (shape f).chamber)
    (hc3 : caps 3 = bjhLiftedCap (shape f).chamber (taylorLength - 4))
    (branches : Finset (K1_13_6_2.Branch f Q 1))
    (hr0 : ∀ b ∈ branches, b.r = 0)
    (hinj : Set.InjOn (fun b : K1_13_6_2.Branch f Q 1 => (b.surface, b.curve)) (branches : Set _)) :
    (∑ b ∈ branches,
      (branchWeight b : ℚ) *
        mixedDegree6 (capFamily6 caps) (branchGraphLift b b.curve) {4}) ≤
      (bjhMix caps : ℚ) / 13824 := by
  classical
  let p := (shape f).chamber
  have hp : K1_13_7_1.Chamber p := shape_chamber f
  have h0 (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have hcoords := bjh_coords hc2 hp htpos
  -- Step 1: initial bound on surfaces via `P0_9_6_2_3.cylinder_comparison`
  let surfaces := branches.image K1_13_6_2.Branch.surface
  let A := K1_13_6_2_4.sectionIdeal ⊥ (K1_13_6_2_4.oldEmbedding (toGeneric f))
  let J := K1_13_6_2_4.sectionIdeal A (K1_13_6_2_4.oldEmbedding (toGeneric Q))
  obtain ⟨hregQ, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f Q hf hQ
  have hregf : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal K1_13_6_2.GeoJets5)
      (K1_13_6_2_4.oldEmbedding (toGeneric f))) := by
    apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
    exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne
      (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero)
  have hAdim : K1_13_6_2_4.DimLE A 4 :=
    K1_13_6_2_4.dim_le_after_section hregf K1_13_6_2_4.ambient_dim
  have hJdim : K1_13_6_2_4.DimLE J 3 := K1_13_6_2_4.dim_le_after_section hregQ hAdim
  have hSinfo (S : Ideal GeoJets) (hS : S ∈ surfaces) :
      ∃ b ∈ branches, b.surface = S ∧ (K1_13_6_2_4.cylinder S).IsPrime ∧
        K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder S) 3 ∧
        ∃ hc : J.IsMinimalPrime (K1_13_6_2_4.cylinder S),
          (1 : ℕ∞) ≤ K1_13_6_2_4.LengthAt J (K1_13_6_2_4.cylinder S) hc.isPrime := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hd, hc, hl⟩ := hAlg b.surface b.base
    exact ⟨b, hb, rfl, hc.isPrime, hd, hc, b.high.trans hl⟩
  have hsurf_sum :
      (∑ S ∈ surfaces, mixedDegree6 (capFamily6 caps) (K1_13_6_2_4.cylinder S) {2, 3, 4}) ≤
        mixedDegree6 (capFamily6 caps) ⊥ Finset.univ := by
    have hs := cycleComparison6 (capFamily6 caps) h0 hcoords J {2, 3, 4} hJdim
      surfaces K1_13_6_2_4.cylinder (fun _ => 1) K1_13_6_2_4.cylinder_injective.injOn
      (fun S hS => (hSinfo S hS).choose_spec.2.2.2.2)
    have hcutQ := properCut6 (capFamily6 caps) h0 A {2, 3, 4} 1 (by decide) hAdim
      (K1_13_6_2_4.oldEmbedding (toGeneric Q))
      (fun k _ hk => by rw [capFamily6, hc1]; exact pow_support_cap6 (allowed3_old_section hQbox) k hk)
      hregQ
    have hcutf := properCut6 (capFamily6 caps) h0 ⊥ {1, 2, 3, 4} 0 (by decide)
      K1_13_6_2_4.ambient_dim (K1_13_6_2_4.oldEmbedding (toGeneric f))
      (fun k _ hk => by
        rw [capFamily6, hc0]
        exact pow_support_cap6 (allowed3_old_section (P := f) (q := p) ⟨le_max_left _ _, le_rfl, le_rfl⟩) k hk)
      hregf
    have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
    rw [hall] at hcutf
    simpa only [Nat.cast_one, one_mul] using hs.trans (hcutQ.trans hcutf)
  -- Step 2: for each surface `S`, cut by `graph f` and `numerator f (L - 4)`
  have hcs := Low48BentSupport.chart_support ⟨hp.1, hp.2⟩ htpos ⟨le_max_left _ _, le_rfl, le_rfl⟩
  let E : K1_13_6_2.GeoJets5 :=
    K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator f (taylorLength - 4))
  have hE_eq : K1_13_6_2_2.padded f (taylorLength - 4) taylorLength =
      K1_13_6_2_2.numerator f (taylorLength - 4) := by
    have := K1_13_6_2_2.padded_last f (taylorLength - 4)
    simpa only [show taylorLength - 4 + 4 = taylorLength by decide] using this
  have hE_allowed : ∀ m ∈ E.support, Allowed3 (bjhLiftedCap p (taylorLength - 4)) m := by
    have hp' := (hcs.2 (taylorLength - 4)).2 taylorLength (by decide)
    rw [hE_eq] at hp'
    exact allowed3_of_bent_lifted hp'
  have hG_allowed : ∀ m ∈ (K1_13_6_2_2.generic5 (K1_13_6_2_2.rawGraph f)).support,
      Allowed3 (bjhGraphCap p) m := allowed3_of_bent_graph hcs.1
  have hfiber (S : Ideal GeoJets) (hS : S ∈ surfaces) :
      (∑ b ∈ branches.filter (fun b => b.surface = S),
        (branchWeight b : ℚ) *
          mixedDegree6 (capFamily6 caps) (branchGraphLift b b.curve) {4}) ≤
        mixedDegree6 (capFamily6 caps) (K1_13_6_2_4.cylinder S) {2, 3, 4} := by
    let F := branches.filter fun b => b.surface = S
    obtain ⟨b₀, hb₀, hS₀, hcylP, hcylD, _⟩ := hSinfo S hS
    have hr₀ : b₀.r = 0 := hr0 b₀ hb₀
    have hg₀ : b₀.g = f := by simp [K1_13_6_2.Branch.g, hr₀]
    have hgraph_eq : b₀.graph = K1_13_6_2_2.generic5 (K1_13_6_2_2.rawGraph f) := by
      unfold K1_13_6_2.Branch.graph K1_13_6_2_2.generic5 K1_13_6_2_2.rawGraph
      simp [hg₀, K1_13_6_2.Branch.sigma, K1_13_6_2_2.lift4, toGeneric, MvPolynomial.map_rename, map_ofNat]
    have hS_eq : b₀.surface = S := hS₀
    obtain ⟨hgp, hgcomp, hgdim⟩ := branch_hgraph b₀ (hS_eq ▸ hcylP) (hS_eq ▸ hcylD)
    have hGL_eq (b : K1_13_6_2.Branch f Q 1) (hb : b ∈ F) :
        branchGraphLift b b.surface = branchGraphLift b₀ b₀.surface := by
      have hbf := Finset.mem_filter.mp hb
      have hreq : b.r = b₀.r := (hr0 b hbf.1).trans hr₀.symm
      have hseq : b.surface = b₀.surface := hbf.2.trans hS₀.symm
      cases b; cases b₀; dsimp only at hreq hseq; subst hreq; subst hseq; rfl
    have hE_assoc (b : K1_13_6_2.Branch f Q 1) (hb : b ∈ F) :
        Associated (b.onGraph E) (b.localMap b.member) := by
      have hrb : b.r = 0 := hr0 b (Finset.mem_filter.mp hb).1
      have hgb : b.g = f := by simp [K1_13_6_2.Branch.g, hrb]
      have hk0 : taylorLength - 4 + 4 = taylorLength := by decide
      have hnum := branch_numerator_associated b (taylorLength - 4)
      have hmem : b.member = toGeneric (jetNumerator f (taylorLength - 4 + 4)) := by
        rw [K1_13_6_2.Branch.member, membershipTest, hgb, hk0]
      rw [hmem]
      simpa only [E, hgb] using hnum
    have hstep3 := divisorBound6 (capFamily6 caps) h0 hcoords
      (branchGraphLift b₀ b₀.surface) {4} 3 hgcomp.minimal.isPrime (by decide) hgdim E
      (fun k _ hk => by rw [capFamily6, hc3]; exact pow_support_cap6 hE_allowed k hk)
      (branch_hmember b₀ hgcomp.minimal.isPrime hgdim
        (hE_assoc b₀ (Finset.mem_filter.mpr ⟨hb₀, hS₀⟩))).1
      F (fun b => branchGraphLift b b.curve) branchWeight
      (by
        intro b₁ hb₁ b₂ hb₂ heq
        dsimp only at heq
        have hf₁ := Finset.mem_filter.mp hb₁; have hf₂ := Finset.mem_filter.mp hb₂
        have hc_eq : b₁.curve = b₂.curve := by
          have h1 := branch_graphLift_comap b₁ b₁.curve b₁.divisor.isPrime b₁.regularCurve
          have h2 := branch_graphLift_comap b₂ b₂.curve b₂.divisor.isPrime b₂.regularCurve
          rw [← h1, ← h2, heq]
        exact hinj hf₁.1 hf₂.1 (Prod.ext (hf₁.2.trans hf₂.2.symm) hc_eq))
      (fun b hb => by
        have hm := branch_hmember b (hGL_eq b hb ▸ hgcomp.minimal.isPrime)
          (hGL_eq b hb ▸ hgdim) (hE_assoc b hb)
        simpa only [hGL_eq b hb] using hm.2.1)
    have hstep2 := divisorBound6 (capFamily6 caps) h0 hcoords
      (K1_13_6_2_4.cylinder b₀.surface) {3, 4} 2 (hS_eq ▸ hcylP) (by decide)
      (hS_eq ▸ hcylD) b₀.graph
      (fun k _ hk => by
        rw [capFamily6, hc2, hgraph_eq]
        exact pow_support_cap6 hG_allowed k hk)
      hgp {b₀.surface} (fun _ => branchGraphLift b₀ b₀.surface) (fun _ => 1)
      (by intro x hx y hy _; rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy])
      (fun _ _ => hgcomp)
    simp only [Finset.sum_singleton, Nat.cast_one, one_mul] at hstep2
    have h23 : insert (2 : Fin 5) {3, 4} = ({2, 3, 4} : Finset (Fin 5)) := by decide
    have h34 : insert (3 : Fin 5) {4} = ({3, 4} : Finset (Fin 5)) := by decide
    rw [h23, hS_eq] at hstep2
    rw [h34, hS_eq] at hstep3
    exact hstep3.trans hstep2
  have htotal :
      (∑ b ∈ branches,
        (branchWeight b : ℚ) *
          mixedDegree6 (capFamily6 caps) (branchGraphLift b b.curve) {4}) ≤
        mixedDegree6 (capFamily6 caps) ⊥ Finset.univ := by
    calc
      _ = ∑ S ∈ surfaces, ∑ b ∈ branches.filter (fun b => b.surface = S),
            (branchWeight b : ℚ) *
              mixedDegree6 (capFamily6 caps) (branchGraphLift b b.curve) {4} :=
        (Finset.sum_fiberwise_of_maps_to (fun b hb => Finset.mem_image_of_mem _ hb) _).symm
      _ ≤ ∑ S ∈ surfaces, mixedDegree6 (capFamily6 caps) (K1_13_6_2_4.cylinder S) {2, 3, 4} :=
        Finset.sum_le_sum hfiber
      _ ≤ _ := hsurf_sum
  have hamb := ambient_budget6 caps hch
  linarith

theorem terminal_bound_78 {w Γ s} (hm : Messages6978 w Γ s) (f : Row 4)
    (hf : Irreducible f) (htpos : 0 < (shape f).t)
    {db : Shape} (hdbCh : K1_13_7_1.Chamber db)
    {D q : Row 3} (hq : ReducedCut78 f D q db)
    (_hmarks : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)))
    (hterm : ∀ γ ∈ Γ, ∃ b : K1_13_6_2.Branch f (liftLower q) 1,
      b.r = 0 ∧ b.Contains (K1_13_6_2.actualPoint (extend (s γ)))) :
    Γ.card ≤ terminalPrice78 (shape f) db := by
  classical
  let p := (shape f).chamber
  have hp : K1_13_7_1.Chamber p := shape_chamber f
  have hQndvd : ¬ f ∣ liftLower q := by
    rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := fun hz => liftLower_ne_zero hq.ne_zero (by rw [hu, hz, mul_zero])
    have hd := degreeOf_liftLower q
    rw [hu, MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hu0] at hd
    change 0 < f.degreeOf 3 at htpos
    omega
  have hQbox := liftLower_box_78 hq.caps
  -- Choose a canonical branch for each `(surface, curve)` pair
  choose bOf hb0 hbCont using fun γ : Γ => hterm γ.val γ.property
  let pairs := Γ.attach.image fun γ => ((bOf γ).surface, (bOf γ).curve)
  have hpair_ex (pr : Ideal GeoJets × Ideal GeoJets) (hpr : pr ∈ pairs) :
      ∃ b : K1_13_6_2.Branch f (liftLower q) 1, b.r = 0 ∧ (b.surface, b.curve) = pr := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hpr
    exact ⟨bOf γ, hb0 γ, rfl⟩
  let pick (pr : Ideal GeoJets × Ideal GeoJets) (hpr : pr ∈ pairs) :=
    (hpair_ex pr hpr).choose
  let branches := pairs.attach.image fun pr => pick pr.val pr.property
  have hbr0 (b : K1_13_6_2.Branch f (liftLower q) 1) (hb : b ∈ branches) : b.r = 0 := by
    obtain ⟨pr, _, rfl⟩ := Finset.mem_image.mp hb
    exact (hpair_ex pr.val pr.property).choose_spec.1
  have hbr_inj : Set.InjOn (fun b : K1_13_6_2.Branch f (liftLower q) 1 => (b.surface, b.curve))
      (branches : Set _) := by
    intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨pr₁, _, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨pr₂, _, rfl⟩ := Finset.mem_image.mp hb₂
    have hp1 := (hpair_ex pr₁.val pr₁.property).choose_spec.2
    have hp2 := (hpair_ex pr₂.val pr₂.property).choose_spec.2
    have hpe : pr₁ = pr₂ := Subtype.ext (hp1.symm.trans (heq.trans hp2))
    subst hpe; rfl
  let fibre (b : K1_13_6_2.Branch f (liftLower q) 1) :=
    Γ.filter fun γ => b.Contains (K1_13_6_2.actualPoint (extend (s γ)))
  have hcover : Γ ⊆ branches.biUnion fibre := by
    intro γ hγ
    let pr := ((bOf ⟨γ, hγ⟩).surface, (bOf ⟨γ, hγ⟩).curve)
    have hpr : pr ∈ pairs := Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩
    let b := pick pr hpr
    have hb_mem : b ∈ branches := Finset.mem_image.mpr ⟨⟨pr, hpr⟩, Finset.mem_attach _ _, rfl⟩
    have hbr_eq : b.r = 0 := (hpair_ex pr hpr).choose_spec.1
    have hbc_eq : b.curve = (bOf ⟨γ, hγ⟩).curve :=
      congrArg Prod.snd (hpair_ex pr hpr).choose_spec.2
    have hbg_eq : b.g = (bOf ⟨γ, hγ⟩).g := by
      simp [K1_13_6_2.Branch.g, hbr_eq, hb0 ⟨γ, hγ⟩]
    have hcont : b.Contains (K1_13_6_2.actualPoint (extend (s γ))) := by
      have hc := hbCont ⟨γ, hγ⟩
      exact ⟨hbc_eq ▸ hc.1, by simpa only [K1_13_6_2.Branch.sigma, hbg_eq] using hc.2⟩
    exact Finset.mem_biUnion.mpr ⟨b, hb_mem, Finset.mem_filter.mpr ⟨hγ, hcont⟩⟩
  -- For each branch `b ∈ branches`, bound `(fibre b).card` in terms of `mixedDegree6` on `caps6Main` and `caps6Count`
  have hcs := Low48BentSupport.chart_support ⟨hp.1, hp.2⟩ htpos ⟨le_max_left _ _, le_rfl, le_rfl⟩
  let E_mem : K1_13_6_2.GeoJets5 :=
    K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator f (taylorLength - 4))
  let E_next : K1_13_6_2.GeoJets5 :=
    K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator f (taylorLength - 3))
  have hEnext_allowed : ∀ m ∈ E_next.support, Allowed3 (bjhLiftedCap p (taylorLength - 3)) m := by
    have hp' := (hcs.2 (taylorLength - 3)).2 (taylorLength + 1) (by decide)
    have heq' : K1_13_6_2_2.padded f (taylorLength - 3) (taylorLength + 1) =
        K1_13_6_2_2.numerator f (taylorLength - 3) := by
      have := K1_13_6_2_2.padded_last f (taylorLength - 3)
      simpa only [show taylorLength - 3 + 4 = taylorLength + 1 by decide] using this
    rw [heq'] at hp'
    exact allowed3_of_bent_lifted hp'
  have hlast_main (v : Fin 5) : Allowed3 (caps6Main p db 4) (Finsupp.single v 1) := by
    have h1 := hp.1; have h2 := hp.2
    fin_cases v <;> simp [caps6Main, Allowed3, bjhLiftedCap] <;> omega
  have hlast_cnt (v : Fin 5) : Allowed3 (caps6Count p db 4) (Finsupp.single v 1) :=
    bjhGraphCap_unit hp htpos v
  have hcoords_main := bjh_coords (caps := caps6Main p db) rfl hp htpos
  have hcoords_cnt := bjh_coords (caps := caps6Count p db) rfl hp htpos
  obtain ⟨_, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f (liftLower q) hf hQndvd
  have hbr_curve_info (b : K1_13_6_2.Branch f (liftLower q) 1) (hb : b ∈ branches) :
      (branchGraphLift b b.curve).IsPrime ∧ K1_13_6_2_4.OfDim (branchGraphLift b b.curve) 1 := by
    obtain ⟨hd, hc, _⟩ := hAlg b.surface b.base
    obtain ⟨_, hgcomp, hgdim⟩ := branch_hgraph b hc.isPrime hd
    have hrb := hbr0 b hb
    have hgb : b.g = f := by simp [K1_13_6_2.Branch.g, hrb]
    have hk0 : taylorLength - 4 + 4 = taylorLength := by decide
    have hnum := branch_numerator_associated b (taylorLength - 4)
    have hmem : b.member = toGeneric (jetNumerator f (taylorLength - 4 + 4)) := by
      rw [K1_13_6_2.Branch.member, membershipTest, hgb, hk0]
    have hE_assoc : Associated (b.onGraph E_mem) (b.localMap b.member) := by
      rw [hmem]; simpa only [E_mem, hgb] using hnum
    have hmem' := branch_hmember b hgcomp.minimal.isPrime hgdim hE_assoc
    exact ⟨hmem'.2.1.minimal.isPrime, hmem'.2.2⟩
  have hfibre_bound (b : K1_13_6_2.Branch f (liftLower q) 1) (hb : b ∈ branches) :
      ((fibre b).card : ℚ) ≤
        (branchWeight b : ℚ) *
          mixedDegree6 (capFamily6 (caps6Main p db)) (branchGraphLift b b.curve) {4} +
        (branchWeight b : ℚ) *
          mixedDegree6 (capFamily6 (caps6Count p db)) (branchGraphLift b b.curve) {4} := by
    obtain ⟨hCprime, hCdim⟩ := hbr_curve_info b hb
    have hrb := hbr0 b hb
    have hgb : b.g = f := by simp [K1_13_6_2.Branch.g, hrb]
    have hnn_cnt : 0 ≤ mixedDegree6 (capFamily6 (caps6Count p db)) (branchGraphLift b b.curve) {4} :=
      mixedDegree6_nonneg _ (fun i => zero_mem6 _) _ {4} (by rw [Finset.card_singleton]; exact le_of_eq hCdim)
    have htoU_card (T : Finset K) (hT : T ⊆ fibre b) :
        (T.image (fun γ => branchLiftedPoint b (K1_13_6_2.actualPoint (extend (s γ))))).card = T.card := by
      apply Finset.card_image_of_injOn
      intro γ₁ hγ₁ γ₂ hγ₂ heq
      have h1 := Finset.mem_filter.mp (hT hγ₁)
      have h2 := Finset.mem_filter.mp (hT hγ₂)
      have hpt : K1_13_6_2.actualPoint (extend (s γ₁)) = K1_13_6_2.actualPoint (extend (s γ₂)) := by
        funext i
        have := congrFun heq i.castSucc
        dsimp only at this
        rwa [branch_liftedPoint_old b _ h1.2 i, branch_liftedPoint_old b _ h2.2 i] at this
      exact hm.distinct h1.1 h2.1
        (Polynomial.map_injective embed embed.injective (K1_13_6_2.actualPoint_injective hpt))
    unfold branchWeight
    by_cases hsimp : cycleLength (divisorIdeal b.surface (membershipTest b.g))
        b.curve b.divisor.isPrime = 1
    · rw [ite_eq_left hsimp, Nat.cast_one, one_mul, one_mul]
      have hnext_not : b.next ∉ b.curve := b.terminal.resolve_left (not_not.mpr hsimp)
      have hEnext_assoc : Associated (b.onGraph E_next) (b.localMap b.next) := by
        have hnum := branch_numerator_associated b (taylorLength - 3)
        have ht3 : taylorLength - 3 + 4 = taylorLength + 1 := by decide
        rw [hgb, ht3] at hnum
        simpa only [K1_13_6_2.Branch.next, nextTest, hgb] using hnum
      have hEnext_not : E_next ∉ branchGraphLift b b.curve := by
        intro hmem
        have hloc : b.localMap b.next ∈ b.curve.map b.localMap :=
          (b.curve.map b.localMap).mem_of_dvd hEnext_assoc.dvd hmem
        have hold : K1_13_6_2_4.oldEmbedding b.next ∈ branchGraphLift b b.curve := by
          change b.onGraph (K1_13_6_2_4.oldEmbedding b.next) ∈ b.curve.map b.localMap
          rw [branch_graph_old]; exact hloc
        exact hnext_not ((branch_graphLift_comap b b.curve b.divisor.isPrime b.regularCurve) ▸ hold)
      let U := (fibre b).image (fun γ => branchLiftedPoint b (K1_13_6_2.actualPoint (extend (s γ))))
      have hUcard : U.card = (fibre b).card := htoU_card (fibre b) (Finset.Subset.refl _)
      have hUmem : ∀ z ∈ U, branchGraphLift b b.curve ≤ K1_13_6_2_4.pointIdeal z := by
        intro z hz
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
        exact branch_liftedPoint_mem b _ (Finset.mem_filter.mp hγ).2
      have hUvan : ∀ z ∈ U, MvPolynomial.eval z E_next = 0 := by
        intro z hz
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
        have hγf := Finset.mem_filter.mp hγ
        rw [branch_eval_liftedPoint b _ hγf.2]
        have hcmp := congrArg (branchRegularEval b _ hγf.2) (branch_compare_onGraph b (taylorLength - 3))
        simp only [map_mul, map_pow, branch_regularEval_localMap] at hcmp
        have hEval (P : Row 4) :
            MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ))) (toGeneric P) =
              genericCoeffs (atJet P (extend (s γ))) :=
          (MvPolynomial.map_eval genericCoeffs (jet (extend (s γ))) P).symm
        rw [hEval, eval_jetNumerator _ _ (branch_g_actual b hγf.2)] at hcmp
        have hzero : (Polynomial.derivative (R := Geom))^[taylorLength - 3 + 4] (extend (s γ)) = 0 :=
          Polynomial.iterate_derivative_eq_zero (by
            rw [Polynomial.natDegree_map]
            exact (hm.degree γ hγf.1).trans_lt (by decide))
        rw [hzero, mul_zero, map_zero] at hcmp
        have hres := (mul_eq_zero.mp hcmp).resolve_right (pow_ne_zero _ hγf.2.2)
        simpa only [branchLiftedEval, RingHom.comp_apply, E_next, hgb] using hres
      have hpb := point_bound6 hcoords_main hlast_main hCprime hCdim U hUmem
        (Or.inr ⟨E_next, hEnext_allowed, hEnext_not, hUvan⟩)
      rw [hUcard] at hpb
      linarith
    · rw [ite_eq_right hsimp]
      by_cases hne : (fibre b).Nonempty
      · let hmSub : Messages6978 w (fibre b) s := hm.mono (Finset.filter_subset _ Γ)
        have hsec_deg (i : I) (hi : ∃ γ ∈ fibre b, (s γ).eval (node i) ≠ w i) :
            (((fibre b).filter fun γ => (s γ).eval (node i) = w i).card : ℚ) ≤
              mixedDegree6 (capFamily6 (caps6Main p db)) (branchGraphLift b b.curve) {4} := by
          let hit := (fibre b).filter fun γ => (s γ).eval (node i) = w i
          let U := hit.image (fun γ => branchLiftedPoint b (K1_13_6_2.actualPoint (extend (s γ))))
          have hUcard : U.card = hit.card := htoU_card hit (Finset.filter_subset _ _)
          let V := branchValuePoly taylorLength f (taylorLength - 3) (node i) (w i)
          have hV_not : V ∉ branchGraphLift b b.curve := by
            obtain ⟨γ₀, hγ₀, hne₀⟩ := hi
            have hγ₀f := Finset.mem_filter.mp hγ₀
            intro hmem
            have hz := branch_liftedPoint_mem b _ hγ₀f.2 hmem
            change MvPolynomial.eval (branchLiftedPoint b _) V = 0 at hz
            rw [branch_eval_liftedPoint b _ hγ₀f.2] at hz
            have hiff := branch_value_section b (taylorLength - 3) (by decide) (node i) (w i)
              (s γ₀) ((hm.degree γ₀ hγ₀f.1).trans_lt (by decide : 133458 < taylorLength)) hγ₀f.2
            rw [hgb] at hiff
            exact hne₀ (hiff.mp hz)
          have hV_van : ∀ z ∈ U, MvPolynomial.eval z V = 0 := by
            intro z hz
            obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
            have h1 := Finset.mem_filter.mp hγ
            have h2 := Finset.mem_filter.mp h1.1
            rw [branch_eval_liftedPoint b _ h2.2]
            have hiff := branch_value_section b (taylorLength - 3) (by decide) (node i) (w i)
              (s γ) ((hm.degree γ h2.1).trans_lt (by decide : 133458 < taylorLength)) h2.2
            rw [hgb] at hiff
            exact hiff.mpr h1.2
          have hpb := point_bound6 hcoords_main hlast_main hCprime hCdim U
            (fun z hz => by
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
              exact branch_liftedPoint_mem b _ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
            (Or.inr ⟨V, branchValuePoly_allowed3 hp htpos ⟨le_max_left _ _, le_rfl, le_rfl⟩
              (by decide) _ _, hV_not, hV_van⟩)
          rwa [hUcard] at hpb
        have hone : (1 : ℚ) ≤
            mixedDegree6 (capFamily6 (caps6Count p db)) (branchGraphLift b b.curve) {4} := by
          obtain ⟨γ₀, hγ₀⟩ := hne
          let z₀ := branchLiftedPoint b (K1_13_6_2.actualPoint (extend (s γ₀)))
          have hpb := point_bound6 hcoords_cnt hlast_cnt hCprime hCdim {z₀}
            (fun z hz => by
              obtain rfl := Finset.mem_singleton.mp hz
              exact branch_liftedPoint_mem b _ (Finset.mem_filter.mp hγ₀).2)
            (Or.inl (by simp))
          simpa using hpb
        let M := mixedDegree6 (capFamily6 (caps6Main p db)) (branchGraphLift b b.curve) {4}
        have hMnn : 0 ≤ M :=
          mixedDegree6_nonneg _ (fun i => zero_mem6 _) _ {4} (by rw [Finset.card_singleton]; exact le_of_eq hCdim)
        let active := (Finset.univ : Finset I).filter fun i =>
          ∃ γ ∈ fibre b, (s γ).eval (node i) ≠ w i
        by_cases ha : active.Nonempty
        · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image active
            (fun i => ((fibre b).filter fun γ => (s γ).eval (node i) = w i).card) ha
          let d := ((fibre b).filter fun γ => (s γ).eval (node i) = w i).card
          have hsec : 46194 * (fibre b).card ≤ 82492 * d + 46194 :=
            section_capacity_78 hmSub d fun j hj =>
              hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          have hdM : (d : ℚ) ≤ M := hsec_deg i (Finset.mem_filter.mp hi).2
          have hsecQ : (46194 : ℚ) * ((fibre b).card : ℚ) ≤ 82492 * (d : ℚ) + 46194 := by
            exact_mod_cast hsec
          push_cast
          linarith
        · have hsec : 46194 * (fibre b).card ≤ 82492 * 0 + 46194 :=
            section_capacity_78 hmSub 0 fun j hj =>
              (ha ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).elim
          have hle1 : ((fibre b).card : ℚ) ≤ 1 := by
            have : (fibre b).card ≤ 1 := by omega
            exact_mod_cast this
          push_cast
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have hnn_main : 0 ≤ mixedDegree6 (capFamily6 (caps6Main p db)) (branchGraphLift b b.curve) {4} :=
          mixedDegree6_nonneg _ (fun i => zero_mem6 _) _ {4} (by rw [Finset.card_singleton]; exact le_of_eq hCdim)
        push_cast
        linarith
  have hB1 := branches_budget6 hf htpos hQndvd hQbox (caps6Main p db)
    (caps6Main_chamber hp htpos hdbCh) rfl rfl rfl rfl branches hbr0 hbr_inj
  have hB2 := branches_budget6 hf htpos hQndvd hQbox (caps6Count p db)
    (caps6Count_chamber hp htpos hdbCh) rfl rfl rfl rfl branches hbr0 hbr_inj
  have hcardQ : (Γ.card : ℚ) ≤
      (bjhMix (caps6Main p db) : ℚ) / 13824 + (bjhMix (caps6Count p db) : ℚ) / 13824 := by
    calc
      (Γ.card : ℚ) ≤ ((branches.biUnion fibre).card : ℚ) := by
        exact_mod_cast Finset.card_le_card hcover
      _ ≤ ∑ b ∈ branches, ((fibre b).card : ℚ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ b ∈ branches,
            ((branchWeight b : ℚ) *
              mixedDegree6 (capFamily6 (caps6Main p db)) (branchGraphLift b b.curve) {4} +
            (branchWeight b : ℚ) *
              mixedDegree6 (capFamily6 (caps6Count p db)) (branchGraphLift b b.curve) {4}) :=
        Finset.sum_le_sum hfibre_bound
      _ = (∑ b ∈ branches,
            (branchWeight b : ℚ) *
              mixedDegree6 (capFamily6 (caps6Main p db)) (branchGraphLift b b.curve) {4}) +
          (∑ b ∈ branches,
            (branchWeight b : ℚ) *
              mixedDegree6 (capFamily6 (caps6Count p db)) (branchGraphLift b b.curve) {4}) :=
        Finset.sum_add_distrib
      _ ≤ _ := add_le_add hB1 hB2
  have hnat : 13824 * Γ.card ≤ bjhMix (caps6Main p db) + bjhMix (caps6Count p db) := by
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    linarith
  change Γ.card ≤ ceilDiv (bjhMix (caps6Main p db)) 13824 + ceilDiv (bjhMix (caps6Count p db)) 13824
  unfold ceilDiv
  omega

end DivisorsPart1

/-! ## Section 6: `DivisorsPart2` (`continued_bound_78` & `divisors_bound_78`) -/

section DivisorsPart2

set_option maxHeartbeats 1600000
set_option maxRecDepth 200000

open Polynomial Finset MvPolynomial
open P3 (K I node)
open K1_13 (Geom Row Shape shape InBox embed extend atJet jet OnFactor OrderAt indexDegree
  chart ceilDiv taylorLength)
open K1_13_6 (GeoJets GeoField GenericField toGeneric genericCoeffs evalGeneric separant partialFlow
  flowNumerator intersectionIdeal divisorIdeal cycleLength CanonicalChart Invariant markIdeal Pieces
  CurveSections SurfaceSections jetNumerator eval_jetNumerator membershipTest nextTest)
open K1_13_6_3 (CoeffRing CoeffIdeal JetIdeal FreshCoeffRing dimension extendIdeal freshJetMap
  freshImage FreshBirational FreshRegular SimpleCut Integrated
  componentConstants onComponent JetField coeffPoint markPoint marksOn mem_marksOn
  degreeAllowance degreeAllowance_pos piecesOf mem_piecesOf piecesOf_le_degree
  curveSections_of_prime surfaceSections_of_prime valueCut valueCut_degree valueCut_eval
  geomConstants genericArgument jetLinear coefficientKernel trajectory)
open K1_13_6_3_2 (chartTaylor componentRow)
open K1_13_7 (LowerCaps RegularAt)
open K1_13_7_2 (LiftedSurface liftLower lowerFlow eval_liftLower ThreefoldSections ThreefoldPieces)
open K1_13_7_2_5 (wholeComponents properComponents)
open Koala6978.Jet4 (Messages6978)
open scoped BigOperators Polynomial WithZero

/-! ### 6.1 Threefold Incidence Capacity & Prime Threefold Sections -/

theorem threefold_capacity_78 {w Γ s} (h : Messages6978 w Γ s) {d : ℕ}
    (ht : ThreefoldSections Γ s d) (hd : 0 < d) : Γ.card ≤ 8 * d := by
  classical
  have hsection : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ 4 * d := by
    intro i hi
    obtain ⟨C, hC, hc, hpos, hdeg⟩ := ht (node i) (w i) hi
    have hH := h.mono (filter_subset (fun γ => (s γ).eval (node i) = w i) Γ)
    exact (card_le_card hC).trans ((pieces_surface_capacity_78 C hH hc hpos).trans
      (Nat.mul_le_mul_left 4 hdeg))
  have hsec := section_capacity_78 h (4 * d) hsection
  omega

theorem threefold_pieces_capacity_78 {w Γ s} (C : Pieces Γ) (h : Messages6978 w Γ s)
    (hc : ThreefoldPieces C s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 8 * C.total := by
  classical
  have hc' (i : Fin C.n) := threefold_capacity_78 (h.mono (C.subset i)) (hc i) (hd i)
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i : Fin C.n, 8 * C.degree i := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, mul_sum]

private theorem proper_cut_78 {Γ : Finset K} {s : K → Polynomial K} {A : CoeffIdeal} {x a : K}
    (hdegree : ∀ γ ∈ Γ, (s γ).natDegree < taylorLength)
    (hpoints : ∀ γ ∈ Γ, markPoint s γ ∈ zeroLocus Geom A)
    (hmiss : ∃ γ ∈ Γ, (s γ).eval x ≠ a) : valueCut x a ∉ A := by
  obtain ⟨γ, hγ, hne⟩ := hmiss
  exact fun hmem => hne ((valueCut_eval (hdegree γ hγ)).mp (hpoints γ hγ _ hmem))

private theorem mark_on_cut_78 {s : K → Polynomial K} {A : CoeffIdeal} {x a γ : K}
    (hdegree : (s γ).natDegree < taylorLength) (hpoint : markPoint s γ ∈ zeroLocus Geom A)
    (hvalue : (s γ).eval x = a) :
    markPoint s γ ∈ zeroLocus Geom (A ⊔ Ideal.span {valueCut x a}) :=
  mem_zeroLocus_sup_span_singleton_iff.mpr ⟨hpoint, (valueCut_eval hdegree).mpr hvalue⟩

private theorem threefoldSections_of_prime_78 {Γ : Finset K} {s : K → Polynomial K} {A : CoeffIdeal}
    (hp : A.IsPrime) (hdim : dimension A = 3)
    (hdegree : ∀ γ ∈ Γ, (s γ).natDegree < taylorLength)
    (hdistinct : Set.InjOn (markPoint s) (Γ : Set K))
    (hpoints : ∀ γ ∈ Γ, markPoint s γ ∈ zeroLocus Geom A) :
    ThreefoldSections Γ s (degreeAllowance A) := by
  classical
  let _ := hp
  intro x a hmiss
  let H := Γ.filter fun γ => (s γ).eval x = a
  let J := A ⊔ Ideal.span {valueCut x a}
  let T := J.minimalPrimesFinset.filter fun B => (marksOn H s B).Nonempty
  have hproper := proper_cut_78 hdegree hpoints hmiss
  have hsubset (B : CoeffIdeal) (_ : B ∈ T) : marksOn H s B ⊆ H :=
    fun _ h => (mem_marksOn.mp h).1
  have hprime (B : CoeffIdeal) (hB : B ∈ T) : J.IsMinimalPrime B :=
    Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hB).1
  refine ⟨piecesOf T (marksOn H s) hsubset, ?_, ?_, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨hΓ, hvalue⟩ := Finset.mem_filter.mp hγ
    have hzero : markPoint s γ ∈ zeroLocus Geom J :=
      mark_on_cut_78 (hdegree γ hΓ) (hpoints γ hΓ) hvalue
    obtain ⟨B, hB, hxB⟩ := exists_retainedMinimalPrime_of_mem_zeroLocus
      J (1 : CoeffRing) _ hzero (by simp)
    have hmarks : γ ∈ marksOn H s B := mem_marksOn.mpr ⟨hγ, hxB⟩
    exact mem_piecesOf.mpr ⟨B, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr
      (Ideal.mem_retainedMinimalPrimes.mp hB).1, ⟨γ, hmarks⟩⟩, hmarks⟩
  · intro i
    let B := T.equivFin.symm i
    have hm := hprime B B.property
    have hd := principalCut_natDegree_affineHilbertPolynomial_add_one hproper hm
    change dimension (B : CoeffIdeal) + 1 = dimension A at hd
    have hdimB : dimension (B : CoeffIdeal) = 2 := by omega
    apply surfaceSections_of_prime hm.isPrime hdimB
    · exact fun γ hγ => hdegree γ (Finset.mem_filter.mp (mem_marksOn.mp hγ).1).1
    · exact hdistinct.mono fun γ hγ => (Finset.mem_filter.mp (mem_marksOn.mp hγ).1).1
    · exact fun _ hγ => (mem_marksOn.mp hγ).2
  · intro i
    let B := T.equivFin.symm i
    exact degreeAllowance_pos (hprime B B.property).isPrime
      (Finset.mem_filter.mp B.property).2
  · apply Nat.le_floor
    have hsum := principalCut_sum_affineDegree_minimalPrimes_le hproper (valueCut_degree x a)
    exact piecesOf_le_degree.trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun B _ _ => affineDegree_nonneg B).trans
      (by simpa only [Nat.cast_one, one_mul] using hsum))

/-! ### 6.2 Whole-Component Properties, `SimpleCut` Invariance, and Integration of `f` -/

private theorem generic_degree_le_78 (g : Row 4) : (toGeneric g).totalDegree ≤ g.totalDegree := by
  rw [toGeneric, MvPolynomial.totalDegree_eq, MvPolynomial.totalDegree_eq]
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

private theorem generic_ne_zero_78 {f : Row 4} (hf : Irreducible f) : toGeneric f ≠ 0 := by
  have hinj : Function.Injective genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  exact (map_ne_zero_iff (MvPolynomial.map genericCoeffs) (MvPolynomial.map_injective _ hinj)).mpr
    hf.ne_zero

private theorem whole_dimension_78 {f : Row 4} {component : JetIdeal} (hf : Irreducible f)
    (hZ : (Ideal.span {toGeneric f}).IsMinimalPrime component) : dimension component = 3 := by
  have h := natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton
    (generic_ne_zero_78 hf) hZ
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  change dimension component + 1 = 4 at h
  omega

private theorem whole_sum_78 {f : Row 4} (hf : Irreducible f) :
    ∑ component ∈ wholeComponents f, affineDegree component ≤ ((shape f).chamber.b : ℚ) := by
  have hn : toGeneric f ∉ (⊥ : JetIdeal) := fun h => generic_ne_zero_78 hf (Ideal.mem_bot.mp h)
  have hd : (toGeneric f).totalDegree ≤ (shape f).chamber.b :=
    (generic_degree_le_78 f).trans (Nat.le_max_left _ _)
  simpa only [wholeComponents, bot_sup_eq, affineDegree_bot, mul_one] using
    principalCut_sum_affineDegree_minimalPrimes_le (P := (⊥ : JetIdeal)) hn hd

private theorem whole_invariant_78 {f : Row 4} (hf : Irreducible f) {P : JetIdeal}
    (hP : (Ideal.span {toGeneric f}).IsMinimalPrime P) : Invariant f P := by
  let : P.IsPrime := hP.isPrime
  have hmem : toGeneric f ∈ P := hP.le (Ideal.subset_span (Set.mem_singleton _))
  have hne : P ≠ ⊥ := fun h => generic_ne_zero_78 hf (Ideal.mem_bot.mp (h ▸ hmem))
  have hheight : P.height = 1 := by
    apply le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP)
    exact Order.one_le_iff_ne_zero.mpr (fun h => hne (Ideal.height_eq_zero_iff_eq_bot.mp h))
  obtain ⟨r, hrP, hr⟩ := hP.isPrime.exists_mem_prime_of_ne_bot hne
  have he := P.eq_span_singleton_of_height_eq_one hheight hrP hr
  have hrf : r ∣ toGeneric f := Ideal.mem_span_singleton.mp (he ▸ hmem)
  obtain ⟨a, ha, haeq⟩ := K1_13_7_2_1.comap_span_prime hr hf.ne_zero hrf
  have hc : P.comap (MvPolynomial.map genericCoeffs) = Ideal.span {a} := by
    rw [he]; exact haeq
  have had : a ∣ f := Ideal.mem_span_singleton.mp (hc ▸ (show f ∈ P.comap (MvPolynomial.map genericCoeffs) from hmem))
  have hassoc := ha.irreducible.associated_of_dvd hf had
  have hcontr : P.comap (MvPolynomial.map genericCoeffs) = Ideal.span {f} :=
    hc.trans (le_antisymm
      (Ideal.span_singleton_le_span_singleton.mpr hassoc.dvd')
      (Ideal.span_singleton_le_span_singleton.mpr hassoc.dvd))
  intro Q hQ
  have hQmem : Q ∈ Ideal.span {f} := hcontr ▸ hQ
  obtain ⟨R, rfl⟩ := Ideal.mem_span_singleton.mp hQmem
  change flowNumerator f (f * R) ∈ P.comap (MvPolynomial.map genericCoeffs)
  rw [hcontr, K1_13_7_2_1.flow_mul, K1_13_7_2_1.flow_self, mul_zero, add_zero,
    Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

private theorem simple_saturation_78 (g : Row 4) (surface P : JetIdeal)
    (hdesc : (surface.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = surface)
    (hsimple : SimpleCut g surface P) :
    ∀ x ∈ P.comap K1_13_6_3_1.sepToGeo, ∃ t ∉ P.comap K1_13_6_3_1.sepToGeo,
      t * x ∈ surface.comap K1_13_6_3_1.sepToGeo ⊔
        Ideal.span {K1_13_6_3_1.rowToSep (membershipTest g)} := by
  let _ : Algebra K1_13_6_3_1.SepJets GeoJets :=
    MvPolynomial.algebraMvPolynomial (R := K1_13_6_3_1.SepField) (S := GeoField)
  have : P.IsPrime := hsimple.minimal.isPrime
  let q := P.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have : P.LiesOver q := ⟨rfl⟩
  let A := Localization.AtPrime q
  let B := Localization.AtPrime P
  let _ : Algebra A B := Localization.AtPrime.algebraOfLiesOver q P
  have : Module.Flat K1_13_6_3_1.SepJets GeoJets := P0_9_6_3.flat_sepToGeo
  have : IsLocalHom (algebraMap A B) := by
    change IsLocalHom (Localization.localRingHom q P K1_13_6_3_1.sepToGeo rfl)
    infer_instance
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let J : Ideal K1_13_6_3_1.SepJets :=
    surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (membershipTest g)}
  have hJ : J.map (algebraMap K1_13_6_3_1.SepJets GeoJets) =
      divisorIdeal surface (membershipTest g) := by
    change (surface.comap K1_13_6_3_1.sepToGeo ⊔
      Ideal.span {K1_13_6_3_1.rowToSep (membershipTest g)}).map K1_13_6_3_1.sepToGeo = _
    rw [Ideal.map_sup, hdesc, Ideal.map_span, Set.image_singleton,
      K1_13_6_3_1.sepToGeo_rowToSep, divisorIdeal]
  have hJB : (J.map (algebraMap K1_13_6_3_1.SepJets A)).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets GeoJets B, ← Ideal.map_map, hJ]
    exact P0_9_6_3.map_eq_maximal_of_length_one _ P hsimple.one
  intro x hx
  have hxB : algebraMap A B (algebraMap K1_13_6_3_1.SepJets A x) ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets GeoJets B,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx
  rw [← hJB] at hxB
  have hxA : algebraMap K1_13_6_3_1.SepJets A x ∈ J.map (algebraMap K1_13_6_3_1.SepJets A) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B)
      (J.map (algebraMap K1_13_6_3_1.SepJets A))]
    exact hxB
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A J x).mp hxA

private theorem simpleCut_invariant_78 {f Q : Row 4} {surface P : JetIdeal}
    (hz : (intersectionIdeal f Q).IsMinimalPrime surface)
    (hlen : cycleLength (intersectionIdeal f Q) surface hz.isPrime < (K1.p : ℕ∞))
    (hsep : toGeneric (separant f) ∉ surface)
    (hI : Invariant f surface)
    (hcut : SimpleCut f surface P) : Invariant f P := by
  let T := surface.comap K1_13_6_3_1.sepToGeo
  let q := P.comap K1_13_6_3_1.sepToGeo
  let s := K1_13_6_3_1.rowToSep (separant f)
  let e := K1_13_6_3_1.rowToSep (membershipTest f)
  have : T.IsPrime := hz.isPrime.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := hcut.minimal.isPrime.comap K1_13_6_3_1.sepToGeo
  obtain ⟨D, hD, hstable⟩ := K1_13_6_3_1_2.proof f surface hz.isPrime hI
  have hle : T ≤ q := Ideal.comap_mono (le_sup_left.trans hcut.minimal.le)
  have he : e ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (membershipTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.minimal.le (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hsat := simple_saturation_78 f surface P (K1_13_6_3_1_1.proof f Q surface hz hlen) hcut
  have hs : s ∉ T := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (separant f)) ∉ surface
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hsq : s ^ 2 ∣ e := P0_9_6_3.sep_sq_dvd_jet f D hD taylorLength (by decide)
  have hs' : s ∉ q := P0_9_6_3.nonvanishing_of_simple_cut T q hle hs hsq hsat
  have hnext : K1_13_6_3_1.rowToSep (nextTest f) ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (nextTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.next
  change K1_13_6_3_1.rowToSep (jetNumerator f (taylorLength + 1)) ∈ q at hnext
  rw [P0_9_6_3.step_in_sep f D hD taylorLength] at hnext
  change s * D e - (↑(2 * taylorLength) : K1_13_6_3_1.SepJets) * D s * e ∈ q at hnext
  have hDe : D e ∈ q :=
    (‹q.IsPrime›.mem_or_mem ((q.sub_mem_iff_left (q.mul_mem_left _ he)).mp hnext)).resolve_left hs'
  intro U hU
  have hU' : K1_13_6_3_1.rowToSep U ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep U) ∈ P
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hflow : D (K1_13_6_3_1.rowToSep U) ∈ q :=
    P0_9_6_3.stable_of_simple_cut T q hle D hstable he hDe hsat _ hU'
  rw [← K1_13_6_3_1.sepToGeo_rowToSep]
  change K1_13_6_3_1.rowToSep (flowNumerator f U) ∈ q
  exact (hD U) ▸ hflow

private theorem persistent_trueWeight_78 {f : Row 4} (hpers : IsPersistentPR714 f) :
    K1_13.TrueWeightLE f 544035498 := by
  intro m hm
  have hcoeff := hpers.2.2.2.2.2 m hm
  have hbmax : maxPersistentB (shape f).j ≤ 38 := by
    have hj1 := hpers.1; have hj2 := hpers.2.2.1; have hj3 := hpers.2.2.2.1
    have : (shape f).j = 3 ∨ (shape f).j = 4 ∨ (shape f).j = 5 ∨ (shape f).j = 6 ∨
        (shape f).j = 7 ∨ (shape f).j = 8 ∨ (shape f).j = 9 ∨ (shape f).j = 10 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hdeg : m.sum (fun _ k => k) ≤ 38 := by
    have h1 : m.sum (fun _ k => k) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
    have h2 : f.totalDegree ≤ maxPersistentB (shape f).j := hpers.2.2.2.2.1
    omega
  have hsum : m.sum (fun i k => (taylorLength - 1 - i.val) * k) ≤
      (taylorLength - 1) * m.sum (fun _ k => k) := by
    unfold Finsupp.sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hmul : (taylorLength - 1) * m.sum (fun _ k => k) ≤ (taylorLength - 1) * 38 :=
    Nat.mul_le_mul_left _ hdeg
  change (f.coeff m).natDegree + m.sum (fun i k => (taylorLength - 1 - i.val) * k) ≤ 544035498
  have : (taylorLength - 1) * 38 = 5079498 := by decide
  omega

private theorem fresh_mem_of_points_78 {A : CoeffIdeal} (hA : A.IsPrime)
    (T : Polynomial CoeffRing)
    (hT : ∀ a ∈ zeroLocus Geom A, T.map (MvPolynomial.eval a) = 0) :
    Polynomial.eval₂RingHom (MvPolynomial.map geomConstants) (MvPolynomial.C genericArgument) T ∈
      extendIdeal A := by
  have hc (n : ℕ) : T.coeff n ∈ A := by
    rw [← hA.radical, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Geom)]
    intro a ha
    change MvPolynomial.eval a (T.coeff n) = 0
    rw [← Polynomial.coeff_map, hT a ha, Polynomial.coeff_zero]
  let ev : Polynomial CoeffRing →+* FreshCoeffRing :=
    Polynomial.eval₂RingHom (MvPolynomial.map geomConstants) (MvPolynomial.C genericArgument)
  change ev T ∈ extendIdeal A
  rw [congrArg ev T.as_sum_range, map_sum]
  apply Ideal.sum_mem
  intro n _
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc n))

private def universalPoly78 : Polynomial CoeffRing :=
  ∑ j : Fin taylorLength, Polynomial.monomial j.val (MvPolynomial.X j)

private def universalJets78 (R : Row 4) : Polynomial CoeffRing :=
  MvPolynomial.eval₂ (Polynomial.mapRingHom (MvPolynomial.C : Geom →+* CoeffRing))
    (fun i : Fin 4 => Polynomial.hasseDeriv i.val universalPoly78) R

private def pointPoly78 (a : Fin taylorLength → Geom) : Polynomial Geom :=
  ∑ j : Fin taylorLength, Polynomial.monomial j.val (a j)

private theorem pointPoly78_degree (a : Fin taylorLength → Geom) :
    (pointPoly78 a).natDegree < taylorLength := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ (n := taylorLength - 1) _ ?_) (by decide)
  intro j _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_pred_of_lt j.isLt)

private theorem pointPoly78_coeff (a : Fin taylorLength → Geom) (i : Fin taylorLength) :
    (pointPoly78 a).coeff i.val = a i := by
  classical
  simp only [pointPoly78, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_monomial]
  · intro j _ hji
    have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [Polynomial.coeff_monomial, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem map_universalJets78 (a : Fin taylorLength → Geom) (R : Row 4) :
    (universalJets78 R).map (MvPolynomial.eval a) = atJet R (pointPoly78 a) := by
  have hU : universalPoly78.map (MvPolynomial.eval a) = pointPoly78 a := by
    rw [← Polynomial.coe_mapRingHom]
    simp only [universalPoly78, pointPoly78, map_sum, Polynomial.coe_mapRingHom,
      Polynomial.map_monomial, MvPolynomial.eval_X]
  rw [← Polynomial.coe_mapRingHom, universalJets78, MvPolynomial.hom_eval₂, atJet]
  refine congrArg₂ (fun f g => MvPolynomial.eval₂ f g R) ?_ ?_
  · rw [Polynomial.mapRingHom_comp]
    have h : (MvPolynomial.eval a).comp (MvPolynomial.C : Geom →+* CoeffRing) = RingHom.id Geom :=
      RingHom.ext fun x => MvPolynomial.eval_C x
    rw [h, Polynomial.mapRingHom_id]
  · funext i
    simp only [Polynomial.coe_mapRingHom, ← Polynomial.hasseDeriv_map, hU, jet]

private theorem evaluateFresh_universalJets78 (R : Row 4) :
    Polynomial.eval₂RingHom (MvPolynomial.map geomConstants) (MvPolynomial.C genericArgument)
      (universalJets78 R) = freshJetMap (toGeneric R) := by
  let ev : Polynomial CoeffRing →+* FreshCoeffRing :=
    Polynomial.eval₂RingHom (MvPolynomial.map geomConstants) (MvPolynomial.C genericArgument)
  have hhasse (i : ℕ) : ev (Polynomial.hasseDeriv i universalPoly78) = jetLinear genericArgument i := by
    classical
    simp only [universalPoly78, map_sum, jetLinear]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.hasseDeriv_monomial]
    simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      map_mul, map_natCast, MvPolynomial.map_X, map_pow]
    ac_rfl
  change (ev.comp (MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i : Fin 4 => Polynomial.hasseDeriv i.val universalPoly78))) R =
    (freshJetMap.comp (MvPolynomial.map genericCoeffs)) R
  apply RingHom.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, freshJetMap, ev]
    change Polynomial.eval₂ (MvPolynomial.map geomConstants) (MvPolynomial.C genericArgument)
        (a.map MvPolynomial.C) = MvPolynomial.C (genericCoeffs a)
    have hm : (MvPolynomial.map geomConstants).comp (MvPolynomial.C : Geom →+* CoeffRing) =
        (MvPolynomial.C : GeoField →+* FreshCoeffRing).comp geomConstants :=
      RingHom.ext fun x => by simp
    rw [Polynomial.eval₂_map, hm, ← Polynomial.hom_eval₂]
    have hx : Polynomial.eval₂RingHom geomConstants genericArgument = genericCoeffs :=
      Polynomial.ringHom_ext (fun b => Polynomial.eval₂_C _ _) (Polynomial.eval₂_X _ _)
    change MvPolynomial.C ((Polynomial.eval₂RingHom geomConstants genericArgument) a) = _
    rw [hx]
  · intro i
    simpa only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
      freshJetMap] using hhasse i.val

private theorem point_chart_78 {A : CoeffIdeal} {g : Row 4}
    (hg : toGeneric g ∈ freshImage A) {a : Fin taylorLength → Geom}
    (ha : a ∈ zeroLocus Geom A) : atJet g (pointPoly78 a) = 0 := by
  let fp : FreshCoeffRing →+* GeoField := MvPolynomial.eval (geomConstants ∘ a)
  have hfp_comp : fp.comp (MvPolynomial.map geomConstants) = geomConstants.comp (MvPolynomial.eval a) := by
    apply MvPolynomial.ringHom_ext <;> intro b <;> simp [fp]
  have hfp_ev : fp.comp (Polynomial.eval₂RingHom (MvPolynomial.map geomConstants)
      (MvPolynomial.C genericArgument)) =
      genericCoeffs.comp (Polynomial.mapRingHom (MvPolynomial.eval a)) := by
    apply Polynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      exact RingHom.congr_fun hfp_comp b
    · simp [fp, genericArgument]
  have hker : extendIdeal A ≤ RingHom.ker fp := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change (fp.comp (MvPolynomial.map geomConstants)) b = 0
    have h0 : MvPolynomial.eval a b = 0 := ha b hb
    rw [hfp_comp, RingHom.comp_apply, h0, map_zero]
  change freshJetMap (toGeneric g) ∈ extendIdeal A at hg
  rw [← evaluateFresh_universalJets78] at hg
  have hz := hker hg
  change (fp.comp _) (universalJets78 g) = 0 at hz
  rw [hfp_ev, RingHom.comp_apply, Polynomial.coe_mapRingHom, map_universalJets78] at hz
  have hinj : Function.Injective genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  exact hinj (hz.trans (map_zero _).symm)

private theorem mem_freshImage_membershipTest_78 {A : CoeffIdeal} (hA : A.IsPrime) {f : Row 4}
    (hf : toGeneric f ∈ freshImage A) : toGeneric (membershipTest f) ∈ freshImage A := by
  change freshJetMap (toGeneric (membershipTest f)) ∈ extendIdeal A
  rw [← evaluateFresh_universalJets78]
  apply fresh_mem_of_points_78 hA
  intro a ha
  rw [map_universalJets78, membershipTest, eval_jetNumerator _ _ (point_chart_78 hf ha),
    Polynomial.iterate_derivative_eq_zero (pointPoly78_degree a), mul_zero]

private theorem integrate_f_78 {f : Row 4} (hpers : IsPersistentPR714 f)
    {P : JetIdeal} (hp : P.IsPrime)
    (hfP : toGeneric f ∈ P) (hsepP : toGeneric (separant f) ∉ P)
    (hmemP : toGeneric (membershipTest f) ∈ P) (hinvP : Invariant f P) :
    ∃ A : CoeffIdeal,
      A.IsPrime ∧ (extendIdeal A).IsPrime ∧ FreshBirational A ∧
      dimension (freshImage A) = dimension A ∧
      freshImage A ≤ P ∧ toGeneric f ∈ freshImage A ∧
      toGeneric (separant f) ∉ freshImage A ∧
      toGeneric (membershipTest f) ∈ freshImage A ∧
      ∀ S : Polynomial Geom, S.natDegree < taylorLength → P ≤ markIdeal S →
        atJet (separant f) S ≠ 0 → coeffPoint S ∈ zeroLocus Geom A := by
  let _ : P.IsPrime := hp
  let e := K1_13_6_3_2.rowAt P
  let x := K1_13_6_3_2.abscissa e
  let y := K1_13_6_3_2.jetCoordinate e 0
  let k := K1_13_6_3_2.toComponent P
  obtain ⟨D, hx, hshift, haction⟩ := K1_13_6_3_2_1.proof f P hp hfP hsepP hinvP
  have hs : e (separant f) ≠ 0 := fun hz => hsepP ((K1_13_6_3_2.rowAt_eq_zero P _).mp hz)
  have hM : ((D : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[taylorLength]) y = 0 := by
    have hz := (K1_13_6_3_2.rowAt_eq_zero P (membershipTest f)).mpr hmemP
    change e (jetNumerator f taylorLength) = 0 at hz
    rw [K1_13_6_3_2.jetNumerator_eq_iterate e f D haction] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs)
  have hcanon : chartTaylor e f = K1_13_6_3_2.differentialTaylor D x y := by
    unfold chartTaylor K1_13_6_3_2.differentialTaylor
    apply congrArg (K1_13_6_3_2.fromTaylor (M := taylorLength) x)
    funext i
    unfold K1_13_6_3_2.dividedIterate
    rw [K1_13_6_3_2.jetNumerator_eq_iterate e f D haction,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
  have hmap : (K1_13_6_3_2.differentialTaylor D x y).map k = chartTaylor (componentRow P) f := by
    rw [← hcanon]
    exact P0_9_6_3_1.chartTaylor_toComponent P f
  have hdeg : (chartTaylor (componentRow P) f).natDegree < taylorLength := by
    rw [← hmap]
    exact Polynomial.natDegree_map_le.trans_lt
      (K1_13_6_3_2.fromTaylor_degree _ _ (by decide))
  have hinitial (i : Fin 4) : K1_13_6_3_2.dividedIterate D y i.val = K1_13_6_3_2.jetCoordinate e i :=
    P0_9_6_3_1.initial_dividedIterate e D hshift i
  have hconstants : k.comp (algebraMap Geom (K1_13_6_3_2.ContractedField P)) = componentConstants P :=
    RingHom.ext fun a => K1_13_6_3_2.toComponent_constantsAt P a
  have htraj : trajectory (componentConstants P) f (chartTaylor (componentRow P) f) = 0 := by
    have hzero : MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom
        (fun i => K1_13_6_3_2.dividedIterate D y i.val) f = 0 := by
      simp only [hinitial]
      exact (P0_9_6_3_1.rowAt_eval P f).trans ((K1_13_6_3_2.rowAt_eq_zero P f).mpr hfP)
    have hh := congrArg (fun U : Polynomial (K1_13_6_3_2.ContractedField P) => U.map k)
      (K1_13_6_3_2_2.proof (K1_13_6_3_2.ContractedField P) D x y hx hM f 544035498
        (persistent_trueWeight_78 hpers) (by decide) hzero)
    rw [K1_13_6_3_2.map_trajectory, hconstants, hmap, Polynomial.map_zero] at hh
    exact hh
  have hjet (i : Fin 4) :
      (Polynomial.hasseDeriv i.val (chartTaylor (componentRow P) f)).eval
        (onComponent P (MvPolynomial.C genericArgument)) = onComponent P (MvPolynomial.X i) := by
    rw [← hmap]
    change (Polynomial.hasseDeriv i.val ((K1_13_6_3_2.differentialTaylor D x y).map k)).eval
      (onComponent P (MvPolynomial.C genericArgument)) = _
    rw [Polynomial.hasseDeriv_map, ← K1_13_6_3_2.toComponent_abscissa P]
    change ((Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).map k).eval (k x) = _
    rw [Polynomial.eval_map_apply]
    have hT := K1_13_6_3_2.fromTaylor_hasse x
      (fun j : Fin taylorLength => K1_13_6_3_2.dividedIterate D y j.val)
      (i.castLE (by decide : 4 ≤ taylorLength))
    change (Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).eval x =
      K1_13_6_3_2.dividedIterate D y i.val at hT
    rw [hT, hinitial]
    exact K1_13_6_3_2.toComponent_jetCoordinate P i
  let U := chartTaylor (componentRow P) f
  let A := coefficientKernel (componentConstants P) U
  have hspec := K1_13_6_3_2_3.proof f P hfP hsepP
  have hint : @Integrated f f f P hp U := ⟨hdeg, hjet, htraj, htraj, htraj, hspec⟩
  have hAprime : A.IsPrime := RingHom.ker_isPrime _
  obtain ⟨hAe, hAdim_ext, _⟩ := K1_13_6_3_3_1.proof A hAprime
  obtain ⟨_, hfresh_le, hfA, hsepA⟩ := K1_13_6_3_3.trajectory_to_fresh hint hsepP
  have hbir : FreshBirational A :=
    P0_9_6_3.fresh_birational K1_13_6_3_3_2.proof hAprime hAe hfA hsepA
  have hdim_eq : dimension (freshImage A) = dimension A :=
    (P0_9_6_3.dim_fresh_of_recovery K1_13_6_3_3_2.proof hAprime hAe hfA hsepA).trans hAdim_ext
  have hmemA : toGeneric (membershipTest f) ∈ freshImage A :=
    mem_freshImage_membershipTest_78 hAprime hfA
  exact ⟨A, hAprime, hAe, hbir, hdim_eq, hfresh_le, hfA, hsepA, hmemA, hspec⟩

private theorem le_of_freshImage_le_78 {f : Row 4} {A B : CoeffIdeal}
    (hA : A.IsPrime) (hAe : (extendIdeal A).IsPrime)
    (hB : B.IsPrime) (hBe : (extendIdeal B).IsPrime)
    (hfB : toGeneric f ∈ freshImage B) (hsepB : toGeneric (separant f) ∉ freshImage B)
    (hfA : toGeneric f ∈ freshImage A) (hsepA : toGeneric (separant f) ∉ freshImage A)
    (hle : freshImage B ≤ freshImage A) : B ≤ A := by
  obtain ⟨_, _, hAc⟩ := K1_13_6_3_3_1.proof A hA
  obtain ⟨_, _, hBc⟩ := K1_13_6_3_3_1.proof B hB
  rw [← hAc, ← hBc]
  apply Ideal.comap_mono
  intro h hh
  have hrec : ∀ p : FreshCoeffRing, ∃ (u : GeoJets) (e : ℕ),
      ∀ D : CoeffIdeal, D.IsPrime → (extendIdeal D).IsPrime →
        toGeneric f ∈ freshImage D → toGeneric (separant f) ∉ freshImage D →
        p * freshJetMap (toGeneric (separant f)) ^ e - freshJetMap u ∈ extendIdeal D := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨MvPolynomial.C a, 0, fun D _ _ _ _ => ?_⟩
      simp [freshJetMap]
    | add p p' ih ih' =>
      obtain ⟨u, e, hu⟩ := ih
      obtain ⟨v, d, hv⟩ := ih'
      let s := toGeneric (separant f)
      refine ⟨u * s ^ d + v * s ^ e, e + d, fun D hDp hDe hg hs => ?_⟩
      let q := Ideal.Quotient.mk (extendIdeal D)
      have hu' := Ideal.Quotient.eq_zero_iff_mem.mpr (hu D hDp hDe hg hs)
      have hv' := Ideal.Quotient.eq_zero_iff_mem.mpr (hv D hDp hDe hg hs)
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (p * freshJetMap s ^ e - freshJetMap u) = 0 at hu'
      change q (p' * freshJetMap s ^ d - freshJetMap v) = 0 at hv'
      change q ((p + p') * freshJetMap s ^ (e + d) - freshJetMap (u * s ^ d + v * s ^ e)) = 0
      simp only [map_add, map_mul, map_sub, map_pow, pow_add] at hu' hv' ⊢
      linear_combination q (freshJetMap s) ^ d * hu' + q (freshJetMap s) ^ e * hv'
    | mul_X p i ih =>
      obtain ⟨u, e, hu⟩ := ih
      obtain ⟨v, d, hv⟩ := K1_13_6_3_3_2.proof f i
      let s := toGeneric (separant f)
      refine ⟨u * v, e + d, fun D hDp hDe hg hs => ?_⟩
      let q := Ideal.Quotient.mk (extendIdeal D)
      have hu' := Ideal.Quotient.eq_zero_iff_mem.mpr (hu D hDp hDe hg hs)
      have hv' := Ideal.Quotient.eq_zero_iff_mem.mpr (hv D hDp hDe hg hs)
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (p * freshJetMap s ^ e - freshJetMap u) = 0 at hu'
      change q (MvPolynomial.X i * freshJetMap s ^ d - freshJetMap v) = 0 at hv'
      change q ((p * MvPolynomial.X i) * freshJetMap s ^ (e + d) - freshJetMap (u * v)) = 0
      simp only [map_mul, map_sub, map_pow, pow_add, sub_eq_zero] at hu' hv' ⊢
      calc
        _ = (q p * q (freshJetMap s) ^ e) * (q (MvPolynomial.X i) * q (freshJetMap s) ^ d) := by ac_rfl
        _ = _ := by rw [hu', hv']
  obtain ⟨u, e, hrel⟩ := hrec h
  let s := freshJetMap (toGeneric (separant f))
  have hdiffB : h * s ^ e - freshJetMap u ∈ extendIdeal B := hrel B hB hBe hfB hsepB
  have hdiffA : h * s ^ e - freshJetMap u ∈ extendIdeal A := hrel A hA hAe hfA hsepA
  have huB : u ∈ freshImage B :=
    ((extendIdeal B).sub_mem_iff_right (Ideal.mul_mem_right (s ^ e) _ hh)).1 hdiffB
  have huA : freshJetMap u ∈ extendIdeal A := hle huB
  have hns : s ^ e ∉ extendIdeal A := fun hp => hsepA (hAe.mem_of_pow_mem e hp)
  exact (hAe.mem_or_mem (((extendIdeal A).sub_mem_iff_left huA).1 hdiffA)).resolve_right hns

/-! ### 6.3 `surface_degree_bound_78` (`dim A = 2`, at `K1_13.taylorLength = 133,672`) -/

private theorem surface_boundary_degree_78 : K1_13_6_3_5.c3 := by
  intro R hR hprime hhom hdim
  let _ : Algebra Geom GeoField := geomConstants.toAlgebra
  have hdiv : K1_13_6_3_5_3.c2 :=
    K1_13_6_3_5_3_2.of_children K1_13_6_3_5_3_2_1.proof K1_13_6_3_5_3_2_2.proof
  have hproj : K1_13_6_3_5_3.c3 :=
    K1_13_6_3_5_3_3.of_children K1_13_6_3_5_3_3_1.proof K1_13_6_3_5_3_3_2.proof
      K1_13_6_3_5_3_3_3.proof K1_13_6_3_5_3_3_4.proof
  obtain ⟨D⟩ := K1_13_6_3_5_3_1.proof R hR hprime hhom hdim
  have hdivD := hdiv GeoField D.Fresh D.freshCurve
  let : CharP D.Old K1.p := charP_of_injective_ringHom
    ((algebraMap Geom D.Old).comp embed).injective K1.p
  have hdeg : D.polynomial.natDegree < taylorLength := Nat.lt_succ_iff.mpr D.degree_le
  have hchar : D.polynomial.natDegree < K1.p := D.degree_le.trans_lt (by decide)
  let B := K1_13_6_3_5_3.factorsOfMonic D.monic hchar (by decide : 2 < K1.p)
  let z := fun i => (B.factor i).eval₂ D.includeOld D.center
  let r₃ := K1_13_6_3_5_3.ratios (D.jets (n := 3)) 0
  let r₄ := K1_13_6_3_5_3.ratios (D.jets (n := 4)) 0
  have hc₀ : genericArgument ≠ 0 := by
    have hinj : Function.Injective genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp
        (IsFractionRing.injective (Polynomial Geom) GenericField)
    simpa only [genericArgument, map_zero] using
      hinj.ne (show (Polynomial.X : Polynomial Geom) ≠ 0 from Polynomial.X_ne_zero)
  have hv (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :=
    K1_13_6_3_5_3_6.proof D.Old D.Fresh D.includeOld D.center D.polynomial B v.value
      taylorLength hdeg (v.on_constants _ hc₀) D.independent (K1_13_6_3_5_3_5.proof R D v)
  have hcoeff : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients =
      ∑ i, B.multiplicity i *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.poleOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value D.coefficients =
          ∑ i, B.multiplicity i * K1_13_6_3_5_3.poleOrder v.value (z i) := (hv v).1
    unfold K1_13_6_3_5_3.tupleHeight
    simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).1)
  have hjet : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ =
      ∑ i, min (B.multiplicity i) 2 *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.zeroOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value r₃ =
          ∑ i, min (B.multiplicity i) 2 * K1_13_6_3_5_3.zeroOrder v.value (z i) := (hv v).2
    unfold K1_13_6_3_5_3.tupleHeight
    simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).2.1)
  have hmore : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ ≤
      K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ :=
    K1_13_6_3_5_3.tupleHeight_le_of_inclusion hdivD r₃ r₄ (Fin.castLE (by decide : 3 ≤ 4))
      (fun _ => rfl)
  have hcmp : 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ := by
    refine le_trans ?_ (Nat.mul_le_mul_left 133671 hmore)
    rw [hcoeff, hjet, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(hdivD (z i)).2.2.1, ← mul_assoc, ← mul_assoc]
    apply Nat.mul_le_mul_right
    have hm : B.multiplicity i ≤ 133671 := (B.le_degree i).trans D.degree_le
    omega
  let u := D.coefficients
  let v := D.jets (n := 4)
  have hcone : extendIdeal R = K1_13_6_3_5_3.coneIdeal GeoField u := D.equation
  let i : Fin taylorLength := ⟨D.polynomial.natDegree, hdeg⟩
  have hi : u i = 1 := by
    simp [u, i, K1_13_6_3_5_3.FreshCurve.coefficients, K1_13_6_3_5_3.coefficientTuple,
      Polynomial.coeff_natDegree, D.monic.leadingCoeff]
  have hu : K1_13_6_3_5_3.ratios u i = u := by funext j; simp [K1_13_6_3_5_3.ratios, hi]
  have hv₀ : v 0 ≠ 0 := K1_13_6_3_5_3.jet_zero_nonzero D 0 rfl
  have hgen : K1_13_6_3_5_3.ratioField GeoField u i = ⊤ := by
    rw [K1_13_6_3_5_3.ratioField, hu]
    exact D.generates
  obtain ⟨hpositive, hsource⟩ := hproj GeoField D.Fresh _ D.freshCurve hdivD u i (by simp [hi])
  have hpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u := by
    rw [← hu]
    exact hpositive.mp (by rw [hu]; exact D.nonconstant)
  have hs : (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) = affineDegree (extendIdeal R) := by
    have h := (hsource (by simpa only [hu] using hpos)).2
    rwa [hu, hgen, IntermediateField.finrank_top, Nat.cast_one, one_mul, ← hcone] at h
  have hjpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) := by
    change 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) at hcmp
    omega
  have himage : K1_13_6_3_5_3.coneIdeal GeoField v = freshImage R := by
    rw [freshImage, D.equation]
    change RingHom.ker (K1_13_6_3_5_3.coneEval GeoField v) =
      (RingHom.ker (K1_13_6_3_5_3.coneEval GeoField u)).comap freshJetMap
    rw [RingHom.comap_ker, K1_13_6_3_5_3.cone_eval_jets D]
  have hrank := K1_13_6_3_5_3_4.proof GeoField D.Fresh _ _ u i v 0 freshJetMap (by simp [hi])
    hv₀ hgen (K1_13_6_3_5_3.cone_eval_jets D)
  rw [← hcone] at hrank
  obtain ⟨hdim', ht⟩ := (hproj GeoField D.Fresh _ D.freshCurve hdivD v 0 hv₀).2 hjpos
  rw [himage, ← hrank] at ht
  refine ⟨himage ▸ hdim', ?_⟩
  have hcmp' : 2 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) ≤
      133671 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) : ℚ) := by
    exact_mod_cast hcmp
  rw [hs, ht] at hcmp'
  simpa only [mul_assoc] using hcmp'

private theorem surface_degree_bound_78 (A : CoeffIdeal) (hA : A.IsPrime)
    (hAe : (extendIdeal A).IsPrime) (hdim : dimension A = 2) (hbir : FreshBirational A) :
    2 * affineDegree A ≤ 133671 * affineDegree (freshImage A) := by
  classical
  have h1 := K1_13_6_3_5_1.of_children K1_13_6_3_5_1_1.proof K1_13_6_3_5_1_2.proof
  have h2 := K1_13_6_3_5_2.proof
  have h3 := surface_boundary_degree_78
  have h4 := K1_13_6_3_5_4.proof
  have h5 := K1_13_6_3_5_5.of_children K1_13_6_3_5_5_1.proof K1_13_6_3_5_5_2.proof
    K1_13_6_3_5_5_3.proof K1_13_6_3_5_5_4.proof
  let B := extendIdeal A
  let C := freshImage A
  let S := (K1_13_6_3_5.boundaryIdeal B).minimalPrimesFinset
  let T := (K1_13_6_3_5.boundaryIdeal C).minimalPrimesFinset
  let image (P : Ideal FreshCoeffRing) : JetIdeal := P.comap freshJetMap
  let weight (P : Ideal FreshCoeffRing) : ℕ :=
    K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal B) P
  let rank (P : Ideal FreshCoeffRing) : ℕ := K1_13_6_3_5.residueDegree freshJetMap P
  obtain ⟨hpoly, hdescend⟩ := h2 A hA
  have hdimB : dimension B = 2 := (congrArg Polynomial.natDegree hpoly).trans hdim
  have hdegree : affineDegree A = affineDegree B := by
    change affineDegree A = affineDegree (extendIdeal A)
    simp only [affineDegree, hpoly]
  have hbirB : K1_13_6_3_5.IsBirationalOn K1_13_6_3_5.freshProjection B := hbir
  obtain ⟨hdimC, hproject⟩ := h4 _ _ _ K1_13_6_3_5.freshProjection
    K1_13_6_3_5.freshProjection_linear B hAe hdimB hbirB
  have hC : C.IsPrime := by
    let _ : B.IsPrime := hAe
    exact Ideal.IsPrime.comap freshJetMap
  have hheight (P : Ideal FreshCoeffRing) (hP : P ∈ S) :
      dimension (image P) = 2 ∧
      2 * affineDegree P ≤ 133671 * (rank P : ℚ) * affineDegree (image P) := by
    have hp := Ideal.mem_minimalPrimesFinset.mp hP
    obtain ⟨R, hR, rfl⟩ := hdescend P hp
    obtain ⟨hd, hhom⟩ := (h1 _ _ A hA hdim).1 R hR
    exact h3 R hR.isPrime hp.isPrime hhom hd
  have hmaps (P : Ideal FreshCoeffRing) (hP : P ∈ S) : image P ∈ T :=
    Ideal.mem_minimalPrimesFinset.mpr
      (hproject P (Ideal.mem_minimalPrimesFinset.mp hP) (hheight P hP).1)
  have hfibre (Q : JetIdeal) (hQ : Q ∈ T) :
      (∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P) ≤
        K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q :=
    h5 _ _ _ K1_13_6_3_5.freshProjection K1_13_6_3_5.freshProjection_linear B hAe hbirB Q
      (Ideal.mem_minimalPrimesFinset.mp hQ)
  calc
    2 * affineDegree A = 2 * ∑ P ∈ S, (weight P : ℚ) * affineDegree P := by
      rw [hdegree, (h1 _ _ B hAe hdimB).2]
    _ ≤ ∑ P ∈ S, 133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun P hP => ?_
      push_cast
      calc
        2 * ((weight P : ℚ) * affineDegree P) = (weight P : ℚ) * (2 * affineDegree P) := by ring
        _ ≤ (weight P : ℚ) * (133671 * (rank P : ℚ) * affineDegree (image P)) :=
          mul_le_mul_of_nonneg_left (hheight P hP).2 (by positivity)
        _ = _ := by ring
    _ = ∑ Q ∈ T, ∑ P ∈ S.filter (fun P => image P = Q),
        133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ Q ∈ T, 133671 *
        (K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q : ℚ) * affineDegree Q := by
      refine Finset.sum_le_sum fun Q hQ => ?_
      calc
        _ = ∑ P ∈ S.filter (fun P => image P = Q),
            133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree Q :=
          Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
        _ = 133671 * ((∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P : ℕ) : ℚ) *
            affineDegree Q := by rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hfibre Q hQ) (by positivity))
          (affineDegree_nonneg Q)
    _ = 133671 * affineDegree C := by
      rw [(h1 _ _ C hC hdimC).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

/-! ### 6.4 `threefold_degree_bound_78` (`dim A = 3`, at `K1_13.taylorLength = 133,672`) -/

private def clearedJet78 (g : Row 4) (j : Fin taylorLength) : Row 4 :=
  MvPolynomial.C (Polynomial.C (↑j.val.factorial : Geom)⁻¹) *
    (separant g ^ (2 * (taylorLength - j.val)) * jetNumerator g j.val)

private def translatedCoeff78 (g : Row 4) (i : Fin taylorLength) : Row 4 :=
  (Polynomial.taylor (-MvPolynomial.C (Polynomial.X : Polynomial Geom))
    (∑ j : Fin taylorLength, Polynomial.monomial j.val (clearedJet78 g j))).coeff i.val

private theorem clearedJet78_degree (g : Row 4) (j : Fin taylorLength) :
    (clearedJet78 g j).totalDegree ≤ (chart (taylorLength + 4) (shape g).chamber).b := by
  let p := (shape g).chamber
  have hgb : g.totalDegree ≤ p.b := Nat.le_max_left _ _
  have hsep : (separant g).totalDegree ≤ p.b - 1 := by
    have h1 := MvPolynomial.weightedTotalDegree_pderiv_le_sub (1 : Fin 4 → ℕ) 3 g
    rw [MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, Pi.one_apply] at h1
    exact h1.trans (Nat.sub_le_sub_right hgb 1)
  have hjet := P0_9_6_3.jetNumerator_degree hgb j.val
  have hpow : (separant g ^ (2 * (taylorLength - j.val))).totalDegree ≤
      2 * (taylorLength - j.val) * (p.b - 1) :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hsep)
  have hcj : (clearedJet78 g j).totalDegree ≤ 1 + 2 * taylorLength * (p.b - 1) := by
    unfold clearedJet78
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hsum : 2 * (taylorLength - j.val) * (p.b - 1) + (1 + 2 * j.val * (p.b - 1)) =
        1 + 2 * taylorLength * (p.b - 1) := by
      have hj : j.val ≤ taylorLength := j.isLt.le
      calc
        _ = 1 + (2 * (taylorLength - j.val) + 2 * j.val) * (p.b - 1) := by ring
        _ = 1 + 2 * ((taylorLength - j.val) + j.val) * (p.b - 1) := by ring
        _ = 1 + 2 * taylorLength * (p.b - 1) := by rw [Nat.sub_add_cancel hj]
    omega
  have hch : 1 + 2 * taylorLength * (p.b - 1) ≤ (chart (taylorLength + 4) p).b := by
    refine le_trans ?_ (le_max_left _ _)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by decide))) 1
  exact hcj.trans hch

private theorem translatedCoeff78_degree (g : Row 4) (i : Fin taylorLength) :
    (translatedCoeff78 g i).totalDegree ≤ (chart (taylorLength + 4) (shape g).chamber).b := by
  let b := (chart (taylorLength + 4) (shape g).chamber).b
  let S := MvPolynomial.restrictTotalDegree (Fin 4) (Polynomial Geom) b
  have hcoeff_mem (P : Polynomial (Row 4)) (hP : ∀ n, P.coeff n ∈ S) (r : Polynomial Geom) (n : ℕ) :
      ((Polynomial.taylor (MvPolynomial.C r) P).coeff n) ∈ S := by
    rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range]
    apply Submodule.sum_mem
    intro k _
    rw [Polynomial.hasseDeriv_coeff, ← MvPolynomial.C_pow]
    have h1 : (((k + n).choose n : ℕ) : Row 4) * P.coeff (k + n) ∈ S := by
      rw [← map_natCast (MvPolynomial.C : Polynomial Geom →+* Row 4), ← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem S _ (hP (k + n))
    simpa only [MvPolynomial.smul_eq_C_mul, mul_comm] using
      Submodule.smul_mem S (r ^ k) h1
  have hsum_mem (n : ℕ) :
      (∑ j : Fin taylorLength, Polynomial.monomial j.val (clearedJet78 g j)).coeff n ∈ S := by
    rw [Polynomial.finsetSum_coeff]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j.val = n
    · simp only [Polynomial.coeff_monomial, hj, Finsupp.single_eq_same]
      exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (clearedJet78_degree g j)
    · change (Finsupp.single j.val (clearedJet78 g j)) n ∈ S
      rw [Finsupp.single_eq_of_ne (Ne.symm hj)]
      exact Submodule.zero_mem S
  have hmem := hcoeff_mem _ hsum_mem (-Polynomial.X) i.val
  rw [map_neg] at hmem
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hmem

private theorem translatedCoeff78_recovers (g : Row 4) {A : CoeffIdeal} (hA : A.IsPrime)
    (hg : toGeneric g ∈ freshImage A) (i : Fin taylorLength) :
    MvPolynomial.X i * freshJetMap (toGeneric (separant g ^ (2 * taylorLength))) -
      freshJetMap (toGeneric (translatedCoeff78 g i)) ∈ extendIdeal A := by
  let D := separant g ^ (2 * taylorLength)
  let U := translatedCoeff78 g i
  let T : Polynomial CoeffRing :=
    Polynomial.C (MvPolynomial.X i) * universalJets78 D - universalJets78 U
  have hEv : Polynomial.eval₂RingHom (MvPolynomial.map geomConstants)
      (MvPolynomial.C genericArgument) T =
      MvPolynomial.X i * freshJetMap (toGeneric D) - freshJetMap (toGeneric U) := by
    have hx : Polynomial.eval₂RingHom (MvPolynomial.map geomConstants)
        (MvPolynomial.C genericArgument) (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i := by
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.map_X]
    simp only [T, map_sub, map_mul, evaluateFresh_universalJets78, hx]
  rw [← hEv]
  apply fresh_mem_of_points_78 hA
  intro a ha
  change (Polynomial.mapRingHom (MvPolynomial.eval a)) T = 0
  simp only [T, map_sub, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C,
    MvPolynomial.eval_X, map_universalJets78]
  let S := pointPoly78 a
  have hSdeg : S.natDegree < taylorLength := pointPoly78_degree a
  have hSg : atJet g S = 0 := point_chart_78 hg ha
  have hcj (j : Fin taylorLength) :
      atJet (clearedJet78 g j) S = atJet D S * Polynomial.hasseDeriv j.val S := by
    have hOrd : (Polynomial.derivative (R := Geom))^[j.val] S =
        Polynomial.C (j.val.factorial : Geom) * Polynomial.hasseDeriv j.val S :=
      K1_13_7_1.ordinary_eq_hasse S j.val
    have hFact : (j.val.factorial : Geom) ≠ 0 :=
      K1_13_7_1.factorial_cast_ne_zero (j.isLt.trans (by decide : taylorLength < K1.p))
    have hinv : Polynomial.C (↑j.val.factorial : Geom)⁻¹ * Polynomial.C (↑j.val.factorial : Geom) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hFact, map_one]
    change MvPolynomial.eval (jet S) (clearedJet78 g j) = _
    unfold clearedJet78 D
    simp only [atJet, map_mul, map_pow, MvPolynomial.eval_C]
    change _ * (atJet (separant g) S ^ (2 * (taylorLength - j.val)) *
      atJet (jetNumerator g j.val) S) = _
    rw [eval_jetNumerator _ _ hSg, hOrd]
    calc
      _ = (Polynomial.C (↑j.val.factorial : Geom)⁻¹ * Polynomial.C (↑j.val.factorial : Geom)) *
          ((atJet (separant g) S ^ (2 * (taylorLength - j.val)) *
            atJet (separant g) S ^ (2 * j.val)) * Polynomial.hasseDeriv j.val S) := by ac_rfl
      _ = _ := by
        rw [hinv, one_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel j.isLt.le]; rfl
  have hU : atJet U S = Polynomial.C (S.coeff i.val) * atJet D S := by
    let E := MvPolynomial.eval (jet S : Fin 4 → Polynomial Geom)
    let Tay := Polynomial.taylor (Polynomial.X : Polynomial Geom)
      (S.map (Polynomial.C : Geom →+* Polynomial Geom))
    have hcoeff (n : ℕ) : Tay.coeff n = Polynomial.hasseDeriv n S := by
      change (Polynomial.taylor _ _).coeff n = _
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, Polynomial.eval_map,
        Polynomial.eval₂_C_X]
    have hTdeg : Tay.natDegree < taylorLength := by
      change (Polynomial.taylor _ _).natDegree < _
      rw [Polynomial.natDegree_taylor]
      exact Polynomial.natDegree_map_le.trans_lt hSdeg
    have hsum : (∑ j : Fin taylorLength, Polynomial.monomial j.val (Polynomial.hasseDeriv j.val S)) =
        Tay := by
      simp only [← hcoeff]
      rw [Fin.sum_univ_eq_sum_range (fun n => Polynomial.monomial n (Tay.coeff n))]
      exact (Tay.as_sum_range' _ hTdeg).symm
    have hmap : (∑ j : Fin taylorLength, Polynomial.monomial j.val (clearedJet78 g j)).map E =
        Polynomial.C (atJet D S) * Tay := by
      rw [← hsum, Finset.mul_sum, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        _ = Polynomial.monomial j.val (atJet (clearedJet78 g j) S) := Polynomial.map_monomial E
        _ = Polynomial.monomial j.val (atJet D S * Polynomial.hasseDeriv j.val S) :=
          congrArg (Polynomial.monomial j.val) (hcj j)
        _ = _ := Polynomial.C_mul_monomial.symm
    change E (translatedCoeff78 g i) = _
    rw [translatedCoeff78, ← Polynomial.coeff_map, Polynomial.map_taylor, map_neg,
      MvPolynomial.eval_C, hmap, Polynomial.taylor_mul, Polynomial.taylor_C]
    dsimp only [Tay]
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
  rw [hU, pointPoly78_coeff, sub_self]

private theorem two_slices_78 (A : CoeffIdeal) (hprime : (extendIdeal A).IsPrime)
    (hdim : dimension A = 3) (d : FreshCoeffRing) (hd : d ∉ extendIdeal A) :
    Nonempty (K1_13_7_2_5_4.TwoSlices A d) := by
  let : Algebra Geom GeoField := geomConstants.toAlgebra
  have hhilb (B : CoeffIdeal) :
      affineHilbertPolynomial (extendIdeal B) = affineHilbertPolynomial B :=
    K1_13_5_5_2.hilbertPolynomial_map (E := GeoField) B
  have hreg_prime {B : Ideal FreshCoeffRing} (hB : B.IsPrime) {p : FreshCoeffRing} (hp : p ∉ B) :
      IsLeftRegular (Ideal.Quotient.mk B p) := by
    let : B.IsPrime := hB
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hp)
  have hnext (B : CoeffIdeal) (hregd : IsLeftRegular (Ideal.Quotient.mk (extendIdeal B) d))
      (hB : 0 < dimension B) :
      ∃ H : K1_13_7_2_5_4.CoeffHyperplane,
        IsLeftRegular (Ideal.Quotient.mk (extendIdeal B) H.freshForm) ∧
        IsLeftRegular (Ideal.Quotient.mk (extendIdeal (K1_13_7_2_5_4.coefficientSurface B H)) d) ∧
        dimension (K1_13_7_2_5_4.coefficientSurface B H) = dimension B - 1 ∧
        affineDegree (extendIdeal (K1_13_7_2_5_4.coefficientSurface B H)) =
          affineDegree (extendIdeal B) := by
    let I := extendIdeal B
    obtain ⟨v, hp, hq, hb⟩ := K1_13_7_2_5_4_1.exists_parameters (k := Geom) I
      (K1_13_7_2_5_4.cut I d) (K1_13_6_3_4.boundaryIdeal I)
    let H : K1_13_7_2_5_4.CoeffHyperplane := ⟨v.1, v.2⟩
    let fs : FreshCoeffRing := ∑ i : Fin taylorLength, MvPolynomial.C (geomConstants (H.slope i)) * MvPolynomial.X i
    have hSlope : K1_13_7_2_5_4_1.slopeMap (k := Geom) v = fs := K1_13_7_2_5_4_1.slopeMap_apply v
    have hfs_hom : fs.IsHomogeneous 1 :=
      K1_13_7_2_5_4_1.linearForm_homogeneous (fun i : Fin taylorLength => geomConstants (H.slope i))
    have hForm_eq : H.freshForm = MvPolynomial.C (geomConstants H.offset) + fs := by
      simp only [fs, K1_13_7_2_5_4.CoeffHyperplane.freshForm, K1_13_7_2_5_4.CoeffHyperplane.form,
        map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    have hForm : K1_13_7_2_5_4_1.formMap (k := Geom) v = H.freshForm := by
      rw [K1_13_7_2_5_4_1.formMap_apply, hSlope, hForm_eq]; rfl
    have hf := K1_13_7_2_5_4_1.regular_of_avoids_associated I H.freshForm
      (fun P hP => hForm ▸ hp P hP)
    have hfd := K1_13_7_2_5_4_1.regular_of_avoids_associated (K1_13_7_2_5_4.cut I d) H.freshForm
      (fun P hP => hForm ▸ hq P hP)
    have he : extendIdeal (K1_13_7_2_5_4.coefficientSurface B H) = K1_13_7_2_5_4.cut I H.freshForm := by
      simp only [extendIdeal, K1_13_7_2_5_4.coefficientSurface, K1_13_7_2_5_4.cut,
        K1_13_7_2_5_4.CoeffHyperplane.freshForm, Ideal.map_sup, Ideal.map_span, Set.image_singleton, I]
    have hm := K1_13_7_2_5_4_1_1.proof (K1_13_6_3_4.boundaryIdeal I) fs
      (K1_13_7_2_5_4_1.boundary_homogeneous I) hfs_hom (fun P hP hi => hSlope ▸ hb P hP hi)
    have hform : IsLeftRegular (Ideal.Quotient.mk I (MvPolynomial.C (geomConstants H.offset) + fs)) := by
      rwa [← hForm_eq]
    have hpoly := K1_13_7_2_5_4_1_2.proof I _ _ hfs_hom hform hm
    rw [← hForm_eq, ← he] at hpoly
    have hBext : 0 < dimension I := by
      change 0 < (affineHilbertPolynomial (extendIdeal B)).natDegree
      rwa [hhilb]
    obtain ⟨hdim', hdeg'⟩ := K1_13_7_2_5_4_1.backwardDifference_degree I _ hBext hpoly
    refine ⟨H, hf, he.symm ▸ K1_13_7_2_5_4_1.denominator_regular_after_cut I d H.freshForm hregd hfd, ?_, hdeg'⟩
    change (affineHilbertPolynomial (extendIdeal (K1_13_7_2_5_4.coefficientSurface B H))).natDegree =
      (affineHilbertPolynomial (extendIdeal B)).natDegree - 1 at hdim'
    rwa [hhilb, hhilb] at hdim'
  obtain ⟨H, hH, hdH, hdimH, hdegH⟩ := hnext A (hreg_prime hprime hd) (by omega)
  let U := K1_13_7_2_5_4.coefficientSurface A H
  have hU : dimension U = 2 := by dsimp [U]; omega
  obtain ⟨G, hG, hdG, hdimG, hdegG⟩ := hnext U hdH (by omega)
  let V := K1_13_7_2_5_4.coefficientCurve A H G
  have hV : dimension V = 1 := by change dimension (K1_13_7_2_5_4.coefficientSurface U G) = 1; omega
  have hs := K1_13_7_2_5_4_1.saturate_eq_of_regular (extendIdeal U) d hdH
  have ht := K1_13_7_2_5_4_1.saturate_eq_of_regular (extendIdeal V) d hdG
  have hs' : K1_13_7_2_5_4.retainedSurface A d H = extendIdeal U := hs
  refine ⟨⟨H, G, ?_, hs'.symm ▸ hG, ?_, ?_, K1_13_7_2_5_4_1.boundary_charts_of_curve V hV⟩⟩
  · let : (extendIdeal A).IsPrime := hprime
    intro hh
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hh] at hH
    exact zero_ne_one (hH (by simp : (0 : FreshCoeffRing ⧸ extendIdeal A) * 0 = 0 * 1))
  · rw [show K1_13_7_2_5_4.retainedCurve A d H G = extendIdeal V from ht]
    change (affineHilbertPolynomial (extendIdeal V)).natDegree = 1
    rwa [hhilb]
  · rw [show K1_13_7_2_5_4.retainedCurve A d H G = extendIdeal V from ht]
    calc
      affineDegree (extendIdeal V) = affineDegree (extendIdeal U) := hdegG
      _ = affineDegree (extendIdeal A) := hdegH
      _ = affineDegree A := by rw [affineDegree, affineDegree, hhilb]

private theorem retained_value_reduction_78 {A : CoeffIdeal} {d : FreshCoeffRing}
    (S : K1_13_7_2_5_4.TwoSlices A d) :
    K1_13_6_3_4.ValueReduction (K1_13_7_2_5_4.retainedCurve A d S.first S.second)
      (jetLinear genericArgument 0) := by
  have hhom : (jetLinear genericArgument 0).IsHomogeneous 1 :=
    K1_13_6_3_4.linear_sum_homogeneous
      fun j : Fin taylorLength => (j.val.choose 0 : GeoField) * genericArgument ^ (j.val - 0)
  apply K1_13_6_3_4_3.value_reduction hhom
  intro x hx hval
  have hmono : K1_13_6_3_4.boundaryIdeal (extendIdeal (K1_13_7_2_5_4.coefficientCurve A S.first S.second)) ≤
      K1_13_6_3_4.boundaryIdeal (K1_13_7_2_5_4.retainedCurve A d S.first S.second) := by
    apply Ideal.span_mono
    rintro _ ⟨p, n, hp, hdeg, rfl⟩
    exact ⟨p, n, K1_13_7_2_5_4.le_saturate _ d hp, hdeg, rfl⟩
  have hx' : x ∈ zeroLocus GeoField
      (K1_13_6_3_4.boundaryIdeal (extendIdeal (K1_13_7_2_5_4.coefficientCurve A S.first S.second))) :=
    zeroLocus_anti_mono hmono hx
  let : Algebra Geom GeoField := geomConstants.toAlgebra
  funext i
  change x i = 0
  by_contra hi
  let C_crv := K1_13_7_2_5_4.coefficientCurve A S.first S.second
  let b : Fin taylorLength → GeoField := fun j => (x i)⁻¹ * x j
  have hb : b ∈ zeroLocus GeoField (K1_13_6_3_4.boundaryChart C_crv i) := by
    change K1_13_6_3_4.boundaryChart C_crv i ≤ RingHom.ker (MvPolynomial.eval₂Hom geomConstants b)
    apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨p, n, hp, hn, rfl⟩
      have he := hx' (MvPolynomial.map geomConstants (MvPolynomial.homogeneousComponent n p))
        (K1_13_6_3_4.map_boundary_generator geomConstants C_crv hp hn)
      change (MvPolynomial.map geomConstants (MvPolynomial.homogeneousComponent n p)).eval x = 0 at he
      rw [MvPolynomial.eval_map] at he
      change MvPolynomial.eval₂ geomConstants b (MvPolynomial.homogeneousComponent n p) = 0
      rw [K1_13_6_3_4.eval₂_scale geomConstants x ((x i)⁻¹)
        (MvPolynomial.homogeneousComponent_isHomogeneous ..), he, mul_zero]
    · apply Ideal.span_le.mpr
      rintro _ (rfl : _ = MvPolynomial.X i - 1)
      change MvPolynomial.eval₂ geomConstants b (MvPolynomial.X i - 1) = 0
      rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hi)
  choose a ha using fun j =>
    K1_13_6_3_4.finite_chart_coordinates (K1_13_6_3_4.boundaryChart C_crv i) (S.boundary_finite i) hb j
  have he : geomConstants ∘ a = b := funext ha
  have hai : a i ≠ 0 := by
    intro ha₀
    have hz := ha i
    change geomConstants (a i) = (x i)⁻¹ * x i at hz
    rw [ha₀, map_zero, inv_mul_cancel₀ hi] at hz
    exact zero_ne_one hz
  have hinj : Function.Injective genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  have hne := K1_13_6_3_4.polynomial_value_ne_zero genericCoeffs hinj Fin.val Fin.val_injective a hai
  apply hne
  have hscale := K1_13_6_3_4.eval_scale_zero x ((x i)⁻¹) hhom hval
  change MvPolynomial.eval b (jetLinear genericArgument 0) = 0 at hscale
  rw [← he] at hscale
  rw [← hscale]
  unfold jetLinear
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.sub_zero, Function.comp_apply, genericArgument, geomConstants,
    RingHom.comp_apply]

private theorem threefold_degree_bound_of_chart_78 (A : CoeffIdeal)
    (hAe : (extendIdeal A).IsPrime) (hdim : dimension A = 3)
    (hdim_eq : dimension (freshImage A) = dimension A)
    (D : GeoJets) (N : Fin taylorLength → GeoJets) (b : ℕ)
    (hD_deg : D.totalDegree ≤ b) (hN_deg : ∀ i, (N i).totalDegree ≤ b)
    (hD_not : freshJetMap D ∉ extendIdeal A)
    (hrec : ∀ i : Fin taylorLength, MvPolynomial.X i * freshJetMap D - freshJetMap (N i) ∈ extendIdeal A) :
    affineDegree A ≤ affineDegree (freshImage A) * (b : ℚ) ^ 2 := by
  let d : FreshCoeffRing := freshJetMap D
  obtain ⟨S⟩ := two_slices_78 A hAe hdim d hD_not
  let B := K1_13_7_2_5_4.retainedSurface A d S.first
  let C := K1_13_7_2_5_4.retainedCurve A d S.first S.second
  let Q := B.comap freshJetMap
  let R := C.comap freshJetMap
  let jetCut78 (H : K1_13_7_2_5_4.CoeffHyperplane) : GeoJets :=
    MvPolynomial.C (geomConstants H.offset) * D +
      ∑ i : Fin taylorLength, MvPolynomial.C (geomConstants (H.slope i)) * N i
  have hjetCut_deg (H : K1_13_7_2_5_4.CoeffHyperplane) : (jetCut78 H).totalDegree ≤ b := by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    apply Submodule.add_mem
    · rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hD_deg)
    · apply Submodule.sum_mem
      intro i _
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hN_deg i))
  have hjetCut_mk {I : Ideal FreshCoeffRing} (hAI : extendIdeal A ≤ I)
      (H : K1_13_7_2_5_4.CoeffHyperplane) :
      Ideal.Quotient.mk I (freshJetMap (jetCut78 H)) =
        Ideal.Quotient.mk I d * Ideal.Quotient.mk I H.freshForm := by
    let e := Ideal.Quotient.mk I
    have hC (a : GeoField) : freshJetMap (MvPolynomial.C a) = MvPolynomial.C a :=
      MvPolynomial.eval₂Hom_C _ _ a
    have hre (i : Fin taylorLength) :
        e (freshJetMap (N i)) = e d * e (MvPolynomial.X i) := by
      rw [← map_mul, mul_comm, eq_comm]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hAI (hrec i))
    change e (freshJetMap (jetCut78 H)) = e d * e H.freshForm
    simp only [jetCut78, K1_13_7_2_5_4.CoeffHyperplane.freshForm,
      K1_13_7_2_5_4.CoeffHyperplane.form, map_add, map_mul, map_sum,
      MvPolynomial.map_C, MvPolynomial.map_X, hC, hre, d]
    rw [mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => by ac_rfl)
  have hjetCut_mem {I : Ideal FreshCoeffRing} (hAI : extendIdeal A ≤ I)
      {H : K1_13_7_2_5_4.CoeffHyperplane} (hH : H.freshForm ∈ I) :
      jetCut78 H ∈ I.comap freshJetMap := by
    change freshJetMap (jetCut78 H) ∈ I
    rw [← Ideal.Quotient.eq_zero_iff_mem, hjetCut_mk hAI,
      Ideal.Quotient.eq_zero_iff_mem.mpr hH, mul_zero]
  have hjetCut_reg {I : Ideal FreshCoeffRing} (hAI : extendIdeal A ≤ I)
      {H : K1_13_7_2_5_4.CoeffHyperplane}
      (hDr : IsLeftRegular (Ideal.Quotient.mk I d))
      (hHr : IsLeftRegular (Ideal.Quotient.mk I H.freshForm)) :
      IsLeftRegular (Ideal.Quotient.mk (I.comap freshJetMap) (jetCut78 H)) := by
    let φ : (GeoJets ⧸ I.comap freshJetMap) →+* (FreshCoeffRing ⧸ I) :=
      Ideal.quotientMap I freshJetMap le_rfl
    have hφ : Function.Injective φ := Ideal.quotientMap_injective
    have hmap : φ (Ideal.Quotient.mk _ (jetCut78 H)) =
        Ideal.Quotient.mk I d * Ideal.Quotient.mk I H.freshForm := hjetCut_mk hAI H
    intro x y hxy
    exact hφ (hDr.mul hHr (by simpa only [map_mul, hmap] using congrArg φ hxy))
  have hAB : extendIdeal A ≤ B :=
    (Ideal.map_mono (K1_13_7_2_5_4.le_cut A S.first.form)).trans (K1_13_7_2_5_4.le_saturate _ d)
  have hBC : B ≤ C :=
    K1_13_7_2_5_4.saturate_mono (Ideal.map_mono (K1_13_7_2_5_4.le_cut _ S.second.form)) d
  have hfirst : S.first.freshForm ∈ B :=
    K1_13_7_2_5_4.le_saturate _ d (Ideal.mem_map_of_mem _ (K1_13_7_2_5_4.mem_cut A S.first.form))
  have hsecond : S.second.freshForm ∈ C :=
    K1_13_7_2_5_4.le_saturate _ d (Ideal.mem_map_of_mem _ (K1_13_7_2_5_4.mem_cut _ S.second.form))
  have hJQ : K1_13_7_2_5_4.cut (freshImage A) (jetCut78 S.first) ≤ Q :=
    sup_le (Ideal.comap_mono hAB)
      ((Ideal.span_singleton_le_iff_mem _).mpr (hjetCut_mem hAB hfirst))
  have hQR : K1_13_7_2_5_4.cut Q (jetCut78 S.second) ≤ R :=
    sup_le (Ideal.comap_mono hBC)
      ((Ideal.span_singleton_le_iff_mem _).mpr (hjetCut_mem (hAB.trans hBC) hsecond))
  have hreg_prime {I : Ideal FreshCoeffRing} (hI : I.IsPrime) {p : FreshCoeffRing} (hp : p ∉ I) :
      IsLeftRegular (Ideal.Quotient.mk I p) := by
    let : I.IsPrime := hI
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hp)
  have hU := K1_13_7_2_5_4.regular_cut_bound hJQ
    (hjetCut_reg le_rfl (hreg_prime hAe hD_not) (hreg_prime hAe S.first_proper))
    (hjetCut_deg S.first)
  have hV := K1_13_7_2_5_4.regular_cut_bound hQR
    (hjetCut_reg hAB (K1_13_7_2_5_4.regular_saturate _ d) S.second_regular)
    (hjetCut_deg S.second)
  have hR_bound : dimension R = dimension C ∧ affineDegree C ≤ affineDegree R := by
    let jetAlg : GeoJets →ₐ[GeoField] FreshCoeffRing :=
      MvPolynomial.aeval (fun i : Fin 4 => jetLinear genericArgument i.val)
    let jetQuot : (GeoJets ⧸ R) →ₐ[GeoField] (FreshCoeffRing ⧸ C) :=
      Ideal.quotientMapₐ C jetAlg (fun _ hp => hp)
    have hgen (i : Fin taylorLength) :
        ∃ a, jetQuot (Ideal.Quotient.mk R D) * Ideal.Quotient.mk C (MvPolynomial.X i) = jetQuot a := by
      refine ⟨Ideal.Quotient.mk R (N i), ?_⟩
      change Ideal.Quotient.mk C d * Ideal.Quotient.mk C (MvPolynomial.X i) =
        Ideal.Quotient.mk C (freshJetMap (N i))
      rw [mul_comm, ← map_mul]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ((hAB.trans hBC) (hrec i))
    have hv : jetQuot (Ideal.Quotient.mk R (MvPolynomial.X (0 : Fin 4))) =
        Ideal.Quotient.mk C (jetLinear genericArgument 0) :=
      congrArg (Ideal.Quotient.mk C) (MvPolynomial.eval₂Hom_X' _ _ _)
    have hinj : Function.Injective jetQuot :=
      Ideal.quotientMap_injective' (H := show R ≤ C.comap jetAlg.toRingHom from le_rfl) le_rfl
    obtain ⟨M, hM⟩ := K1_13_7_2_5_4_2.hilbert_le_shift jetQuot (Ideal.Quotient.mk R D)
      (K1_13_7_2_5_4.regular_saturate _ d) hgen 0 hv (retained_value_reduction_78 S)
    exact K1_13_7_2_5_4_2.degree_le_of_shift jetQuot hinj hM
  have hRdim : dimension R = 1 := hR_bound.1.trans S.curve_dimension
  have hthree : dimension (freshImage A) = 3 := hdim_eq.trans hdim
  have htwo : dimension Q = 2 := by
    have hu := hU.1; have hv := hV.1; omega
  have hfirstDeg := hU.2 (by omega)
  have hsecondDeg := hV.2 (by omega)
  calc
    affineDegree A = affineDegree C := S.curve_degree.symm
    _ ≤ affineDegree R := hR_bound.2
    _ ≤ (b : ℚ) * affineDegree Q := hsecondDeg
    _ ≤ (b : ℚ) * ((b : ℚ) * affineDegree (freshImage A)) :=
      mul_le_mul_of_nonneg_left hfirstDeg (by positivity)
    _ = affineDegree (freshImage A) * (b : ℚ) ^ 2 := by ring

private theorem toGeneric_pow_not_mem {P : JetIdeal} (hP : P.IsPrime) {g : Row 4}
    (hg : toGeneric g ∉ P) (n : ℕ) : toGeneric (g ^ n) ∉ P := by
  rw [toGeneric, map_pow]
  intro hmem
  exact hg (hP.mem_of_pow_mem n hmem)

private theorem threefold_degree_bound_78 (f : Row 4) (A : CoeffIdeal) (hA : A.IsPrime)
    (hAe : (extendIdeal A).IsPrime) (hdim : dimension A = 3)
    (hdim_eq : dimension (freshImage A) = dimension A)
    (hfA : toGeneric f ∈ freshImage A) (hsepA : toGeneric (separant f) ∉ freshImage A) :
    affineDegree A ≤ affineDegree (freshImage A) *
      ((chart (taylorLength + 4) (shape f).chamber).b : ℚ) ^ 2 := by
  let b := (chart (taylorLength + 4) (shape f).chamber).b
  have hD_deg : (toGeneric (separant f ^ (2 * taylorLength))).totalDegree ≤ b := by
    have hgb : f.totalDegree ≤ (shape f).chamber.b := Nat.le_max_left _ _
    have hsep : (separant f).totalDegree ≤ (shape f).chamber.b - 1 := by
      have h1 := MvPolynomial.weightedTotalDegree_pderiv_le_sub (1 : Fin 4 → ℕ) 3 f
      rw [MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, Pi.one_apply] at h1
      exact h1.trans (Nat.sub_le_sub_right hgb 1)
    have hpow : (separant f ^ (2 * taylorLength)).totalDegree ≤
        2 * taylorLength * ((shape f).chamber.b - 1) :=
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hsep)
    have hch : 2 * taylorLength * ((shape f).chamber.b - 1) ≤ b := by
      refine le_trans ?_ (le_max_left _ _)
      have : 2 * taylorLength ≤ 2 * (taylorLength + 4) := by decide
      have := Nat.mul_le_mul_right ((shape f).chamber.b - 1) this
      omega
    exact (generic_degree_le_78 _).trans (hpow.trans hch)
  exact threefold_degree_bound_of_chart_78 A hAe hdim hdim_eq
    (toGeneric (separant f ^ (2 * taylorLength)))
    (fun i => toGeneric (translatedCoeff78 f i)) b
    hD_deg (fun i => (generic_degree_le_78 _).trans (translatedCoeff78_degree f i))
    (toGeneric_pow_not_mem (P0_9_6_3.fresh_prime hAe) hsepA (2 * taylorLength))
    (translatedCoeff78_recovers f hA hfA)

/-! ### 6.5 `continued_bound_78` & `divisors_bound_78` -/

def continuedPrice78 (x db : Shape) : ℕ :=
  let p := x.chamber
  let h1 := chart (taylorLength + 1) p
  let h4 := chart (taylorLength + 4) p
  2 * h1.b * p.b * db.b + 4 * ceilDiv (133671 * h1.b * p.b) 2 + 8 * p.b * h4.b ^ 2

private theorem eq_of_le_of_dim_78 {P Q : JetIdeal} (hp : P.IsPrime) (hq : Q.IsPrime)
    (hle : P ≤ Q) (hdim : dimension P ≤ dimension Q) : P = Q := by
  by_contra hne
  have hlt := P0_9_6_3.dim_lt_of_prime_lt hp hq (lt_of_le_of_ne hle hne)
  omega

private theorem sum_biUnion_le_78 {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℚ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

private theorem surface_dim_two_78 {f : Row 4} (hf : Irreducible f) {q : Row 3}
    (hproper : IsRelPrime (toGeneric f) (toGeneric (liftLower q)))
    {S : JetIdeal} (hSmin : (intersectionIdeal f (liftLower q)).IsMinimalPrime S) :
    dimension S = 2 := by
  let _ : S.IsPrime := hSmin.isPrime
  have hfS : Ideal.span {toGeneric f} ≤ S :=
    Ideal.span_le.mpr (by simpa using hSmin.le (Ideal.subset_span (by simp)))
  obtain ⟨W, hW, hWS⟩ := Ideal.exists_minimalPrimes_le hfS
  let _ : W.IsPrime := hW.isPrime
  have hWne : W ≠ ⊥ := fun h => generic_ne_zero_78 hf
    (Ideal.mem_bot.mp (h ▸ hW.le (Ideal.subset_span (Set.mem_singleton _))))
  have hWh : W.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ W hW)
    (Order.one_le_iff_ne_zero.mpr fun h => hWne (Ideal.height_eq_zero_iff_eq_bot.mp h))
  obtain ⟨r, hrW, hr⟩ := hW.isPrime.exists_mem_prime_of_ne_bot hWne
  have hWeq := W.eq_span_singleton_of_height_eq_one hWh hrW hr
  have hrf : r ∣ toGeneric f := Ideal.mem_span_singleton.mp
    (hWeq ▸ hW.le (Ideal.subset_span (Set.mem_singleton _)))
  have hnot_in : toGeneric (liftLower q) ∉ W := fun hqW =>
    hr.not_isUnit (hproper hrf (Ideal.mem_span_singleton.mp (hWeq ▸ hqW)))
  have hcut : divisorIdeal W (liftLower q) ≤ S :=
    sup_le hWS (Ideal.span_le.mpr (by simpa using hSmin.le (Ideal.subset_span (by simp))))
  obtain ⟨S', hS', hS'le⟩ := Ideal.exists_minimalPrimes_le hcut
  have hIS' : intersectionIdeal f (liftLower q) ≤ S' := by
    rw [intersectionIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact hS'.le (Ideal.mem_sup_left (hW.le (Ideal.subset_span (Set.mem_singleton _))))
    · exact hS'.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hSeq : S = S' := le_antisymm (hSmin.2 ⟨hS'.isPrime, hIS'⟩ hS'le) hS'le
  have hdW := whole_dimension_78 hf hW
  have hdS' := principalCut_natDegree_affineHilbertPolynomial_add_one hnot_in hS'
  change dimension S' + 1 = dimension W at hdS'
  rw [hSeq]
  omega

private theorem surface_sum_78 {f : Row 4} (hf : Irreducible f) {q : Row 3} {db : Shape}
    (hproper : IsRelPrime (toGeneric f) (toGeneric (liftLower q)))
    (hqcap : LowerCaps q db.b db.j) (T : Finset JetIdeal)
    (hT : ∀ S ∈ T, (intersectionIdeal f (liftLower q)).IsMinimalPrime S) :
    ∑ S ∈ T, affineDegree S ≤ ((shape f).chamber.b * db.b : ℚ) := by
  classical
  have hqb : (toGeneric (liftLower q)).totalDegree ≤ db.b :=
    (generic_degree_le_78 _).trans (liftLower_box_78 hqcap).1
  have hnot_in (W : JetIdeal) (hW : W ∈ wholeComponents f) :
      toGeneric (liftLower q) ∉ W := by
    have hWmin := Ideal.mem_minimalPrimesFinset.mp hW
    let _ : W.IsPrime := hWmin.isPrime
    have hWne : W ≠ ⊥ := fun h => generic_ne_zero_78 hf
      (Ideal.mem_bot.mp (h ▸ hWmin.le (Ideal.subset_span (Set.mem_singleton _))))
    have hWh : W.height = 1 := le_antisymm
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ W hWmin)
      (Order.one_le_iff_ne_zero.mpr fun h => hWne (Ideal.height_eq_zero_iff_eq_bot.mp h))
    obtain ⟨r, hrW, hr⟩ := hWmin.isPrime.exists_mem_prime_of_ne_bot hWne
    have hWeq := W.eq_span_singleton_of_height_eq_one hWh hrW hr
    have hrf : r ∣ toGeneric f := Ideal.mem_span_singleton.mp
      (hWeq ▸ hWmin.le (Ideal.subset_span (Set.mem_singleton _)))
    intro hqW
    have hrq : r ∣ toGeneric (liftLower q) := Ideal.mem_span_singleton.mp (hWeq ▸ hqW)
    exact hr.not_isUnit (hproper hrf hrq)
  let V := (wholeComponents f).biUnion fun W => (divisorIdeal W (liftLower q)).minimalPrimesFinset
  have hTsub : T ⊆ V := by
    intro S hS
    have hSmin := hT S hS
    let _ := hSmin.isPrime
    have hfS : Ideal.span {toGeneric f} ≤ S :=
      Ideal.span_le.mpr (by simpa using hSmin.le (Ideal.subset_span (by simp)))
    obtain ⟨W, hW, hWS⟩ := Ideal.exists_minimalPrimes_le hfS
    have hcut : divisorIdeal W (liftLower q) ≤ S :=
      sup_le hWS (Ideal.span_le.mpr (by simpa using hSmin.le (Ideal.subset_span (by simp))))
    obtain ⟨S', hS', hS'le⟩ := Ideal.exists_minimalPrimes_le hcut
    have hIS' : intersectionIdeal f (liftLower q) ≤ S' := by
      rw [intersectionIdeal, Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact hS'.le (Ideal.mem_sup_left (hW.le (Ideal.subset_span (Set.mem_singleton _))))
      · exact hS'.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hSeq : S = S' := le_antisymm (hSmin.2 ⟨hS'.isPrime, hIS'⟩ hS'le) hS'le
    exact Finset.mem_biUnion.mpr ⟨W, Ideal.mem_minimalPrimesFinset.mpr hW,
      hSeq ▸ Ideal.mem_minimalPrimesFinset.mpr hS'⟩
  calc
    ∑ S ∈ T, affineDegree S ≤ ∑ S ∈ V, affineDegree S :=
      Finset.sum_le_sum_of_subset_of_nonneg hTsub fun _ _ _ => affineDegree_nonneg _
    _ ≤ ∑ W ∈ wholeComponents f,
        ∑ S ∈ (divisorIdeal W (liftLower q)).minimalPrimesFinset, affineDegree S :=
      sum_biUnion_le_78 _ _ _ affineDegree_nonneg
    _ ≤ ∑ W ∈ wholeComponents f, (db.b : ℚ) * affineDegree W := by
      refine Finset.sum_le_sum fun W hW => ?_
      have hWp := (Ideal.mem_minimalPrimesFinset.mp hW).isPrime
      exact principalCut_sum_affineDegree_minimalPrimes_le (P := W) (hnot_in W hW) hqb
    _ = (db.b : ℚ) * ∑ W ∈ wholeComponents f, affineDegree W := (Finset.mul_sum ..).symm
    _ ≤ (db.b : ℚ) * ((shape f).chamber.b : ℚ) :=
      mul_le_mul_of_nonneg_left (whole_sum_78 hf) (by positivity)
    _ = _ := by ring

theorem continued_bound_78 {w Γ s} (hm : Messages6978 w Γ s) (f : Row 4)
    (hf : Irreducible f) (hpers : IsPersistentPR714 f)
    {db : Shape} {D q : Row 3} (hq : ReducedCut78 f D q db)
    (hmarks : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)))
    (hcont : ∀ γ ∈ Γ, ∃ surface P : JetIdeal,
      LiftedSurface f q surface ∧ surface ≤ markIdeal (extend (s γ)) ∧
      toGeneric (lowerFlow q) ∈ surface ∧
      (P = surface ∨ SimpleCut f surface P) ∧
      toGeneric (membershipTest f) ∈ P ∧ P ≤ markIdeal (extend (s γ))) :
    Γ.card ≤ continuedPrice78 (shape f) db := by
  classical
  let p := (shape f).chamber
  let h1 := chart (taylorLength + 1) p
  let h4 := chart (taylorLength + 4) p
  have hdegΓ : ∀ γ ∈ Γ, (s γ).natDegree < taylorLength := fun γ hγ =>
    (hm.degree γ hγ).trans_lt (by decide : 133458 < taylorLength)
  have hinjPt : Set.InjOn (markPoint s) (Γ : Set K) :=
    P0_9_6_3.markPoint_inj hm.distinct hdegΓ
  have hmemDeg : (toGeneric (membershipTest f)).totalDegree ≤ h1.b := by
    have h1' := (generic_degree_le_78 _).trans
      (P0_9_6_3.jetNumerator_degree (Nat.le_max_left _ _ : f.totalDegree ≤ p.b) taylorLength)
    have h2' : 1 + 2 * taylorLength * (p.b - 1) ≤ h1.b := by
      refine le_trans ?_ (le_max_left _ _)
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by decide))) 1
    exact h1'.trans h2'
  -- Step 1: For each γ ∈ Γ, construct a canonical CoeffIdeal A classifying γ into dim 1, 2, or 3
  have hclassify (γ : Γ) :
      ∃ A : CoeffIdeal, A.IsPrime ∧ (extendIdeal A).IsPrime ∧ FreshBirational A ∧
        dimension (freshImage A) = dimension A ∧
        toGeneric f ∈ freshImage A ∧ toGeneric (separant f) ∉ freshImage A ∧
        γ.val ∈ marksOn Γ s A ∧
        ((dimension A = 1 ∧ ∃ surface : JetIdeal, LiftedSurface f q surface ∧
            SimpleCut f surface (freshImage A)) ∨
         (dimension A = 2 ∧ freshImage A ∈ properComponents f (membershipTest f)) ∨
         (dimension A = 3 ∧ freshImage A ∈ wholeComponents f)) := by
    obtain ⟨surface, P, hZ, hsurfS, hflZ, hPcase, hmemP, hPS⟩ := hcont γ.val γ.property
    have hPprime : P.IsPrime := by
      rcases hPcase with rfl | hcut
      · exact hZ.minimal.isPrime
      · exact hcut.minimal.isPrime
    have hsurf_le_P : surface ≤ P := by
      rcases hPcase with rfl | hcut
      · exact le_rfl
      · exact le_sup_left.trans hcut.minimal.le
    have hfP : toGeneric f ∈ P := hsurf_le_P (hZ.minimal.le (Ideal.subset_span (by simp)))
    have hsepP : toGeneric (separant f) ∉ P := fun h =>
      (hmarks γ.val γ.property).2 (K1_13_6_1.mem_markIdeal.mp (hPS h))
    have hsepS : toGeneric (separant f) ∉ surface := fun h => hsepP (hsurf_le_P h)
    have hinvS : Invariant f surface := hq.invariant surface hZ hflZ
    have hinvP : Invariant f P := by
      rcases hPcase with rfl | hcut
      · exact hinvS
      · have hlen := (hq.simple surface hZ).2
        exact simpleCut_invariant_78 hZ.minimal (by rw [hlen]; decide) hsepS hinvS hcut
    obtain ⟨A, hAp, hAe, hAbir, hAdim_eq, hAfresh_le, hfA, hsepA, hmemA, hAspec⟩ :=
      integrate_f_78 hpers hPprime hfP hsepP hmemP hinvP
    have hγA : γ.val ∈ marksOn Γ s A := by
      refine mem_marksOn.mpr ⟨γ.property, ?_⟩
      exact hAspec (extend (s γ.val)) (by rw [Polynomial.natDegree_map]; exact hdegΓ γ.val γ.property)
        hPS (hmarks γ.val γ.property).2
    have hsurf_dim : dimension surface = 2 := surface_dim_two_78 hf hq.proper hZ.minimal
    have hP_dim_ge : 1 ≤ dimension P := by
      rcases hPcase with rfl | hcut
      · omega
      · let _ : surface.IsPrime := hZ.minimal.isPrime
        have hd := principalCut_natDegree_affineHilbertPolynomial_add_one hcut.proper hcut.minimal
        change dimension P + 1 = dimension surface at hd
        omega
    have hAdim_ge : 1 ≤ dimension A := by
      rw [← hAdim_eq]
      exact hP_dim_ge.trans (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hAfresh_le)
    by_cases hdim1 : dimension A = 1
    · rcases hPcase with rfl | hcut
      · have h2 : 2 ≤ dimension (freshImage A) :=
          hsurf_dim ▸ MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hAfresh_le
        omega
      · have hPdim1 : dimension P = 1 := by
          have : dimension P ≤ dimension (freshImage A) :=
            MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hAfresh_le
          omega
        have hPeq : freshImage A = P :=
          eq_of_le_of_dim_78 (P0_9_6_3.fresh_prime hAe) hPprime hAfresh_le (by omega)
        exact ⟨A, hAp, hAe, hAbir, hAdim_eq, hfA, hsepA, hγA,
          Or.inl ⟨hdim1, surface, hZ, hPeq.symm ▸ hcut⟩⟩
    · have hAdim2 : 2 ≤ dimension A := by omega
      have hspan : Ideal.span {toGeneric f} ≤ freshImage A :=
        Ideal.span_le.mpr (by simpa using hfA)
      let _ : (freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
      obtain ⟨comp, hcomp, hcomp_le⟩ := Ideal.exists_minimalPrimes_le hspan
      have hcomp_dim := whole_dimension_78 hf hcomp
      have hsepC : toGeneric (separant f) ∉ comp := fun h => hsepA (hcomp_le h)
      by_cases hmemC : toGeneric (membershipTest f) ∈ comp
      · have hfC : toGeneric f ∈ comp := hcomp.le (Ideal.subset_span (Set.mem_singleton _))
        have hinvC := whole_invariant_78 hf hcomp
        obtain ⟨B, hBp, hBe, hBbir, hBdim_eq, hBfresh_le, hfB, hsepB, _, _⟩ :=
          integrate_f_78 hpers hcomp.isPrime hfC hsepC hmemC hinvC
        have hBeq : freshImage B = comp :=
          le_antisymm hBfresh_le (hcomp.2 ⟨P0_9_6_3.fresh_prime hBe,
            Ideal.span_le.mpr (by simpa using hfB)⟩ hBfresh_le)
        have hBA : B ≤ A :=
          le_of_freshImage_le_78 hAp hAe hBp hBe hfB hsepB hfA hsepA (hBeq.symm ▸ hcomp_le)
        have hγB : γ.val ∈ marksOn Γ s B := mem_marksOn.mpr
          ⟨γ.property, fun g hg => (mem_marksOn.mp hγA).2 g (hBA hg)⟩
        have hBdim : dimension B = 3 := by rw [← hBdim_eq, hBeq, hcomp_dim]
        exact ⟨B, hBp, hBe, hBbir, hBdim_eq, hfB, hsepB, hγB,
          Or.inr (Or.inr ⟨hBdim, hBeq ▸ Ideal.mem_minimalPrimesFinset.mpr hcomp⟩)⟩
      · let _ : comp.IsPrime := hcomp.isPrime
        have hcut : divisorIdeal comp (membershipTest f) ≤ freshImage A :=
          sup_le hcomp_le (Ideal.span_le.mpr (by simpa using hmemA))
        obtain ⟨Q', hQ', hQ'le⟩ := Ideal.exists_minimalPrimes_le hcut
        have hdQ' := principalCut_natDegree_affineHilbertPolynomial_add_one hmemC hQ'
        change dimension Q' + 1 = dimension comp at hdQ'
        have hQ'dim : dimension Q' = 2 := by omega
        have hQ'eq : Q' = freshImage A :=
          eq_of_le_of_dim_78 hQ'.isPrime (P0_9_6_3.fresh_prime hAe) hQ'le (by omega)
        have hAdim2' : dimension A = 2 := by rw [← hAdim_eq, ← hQ'eq, hQ'dim]
        have hmemProp : freshImage A ∈ properComponents f (membershipTest f) := by
          rw [← hQ'eq]
          exact Finset.mem_biUnion.mpr ⟨comp,
            Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hcomp, hmemC⟩,
            Ideal.mem_minimalPrimesFinset.mpr hQ'⟩
        exact ⟨A, hAp, hAe, hAbir, hAdim_eq, hfA, hsepA, hγA,
          Or.inr (Or.inl ⟨hAdim2', hmemProp⟩)⟩
  choose fA hAp hAe hAbir hAdim_eq hfA hsepA hγA hcaseA using hclassify
  let U := Γ.attach.image fA
  let U₁ := U.filter fun A => dimension A = 1
  let U₂ := U.filter fun A => dimension A = 2
  let U₃ := U.filter fun A => dimension A = 3
  have hUinfo (A : CoeffIdeal) (hA : A ∈ U) :
      A.IsPrime ∧ (extendIdeal A).IsPrime ∧ FreshBirational A ∧
        dimension (freshImage A) = dimension A ∧
        toGeneric f ∈ freshImage A ∧ toGeneric (separant f) ∉ freshImage A ∧
        (marksOn Γ s A).Nonempty ∧
        ((dimension A = 1 ∧ ∃ surface : JetIdeal, LiftedSurface f q surface ∧
            SimpleCut f surface (freshImage A)) ∨
         (dimension A = 2 ∧ freshImage A ∈ properComponents f (membershipTest f)) ∨
         (dimension A = 3 ∧ freshImage A ∈ wholeComponents f)) := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hAp γ, hAe γ, hAbir γ, hAdim_eq γ, hfA γ, hsepA γ, ⟨γ.val, hγA γ⟩, hcaseA γ⟩
  have hinjU : Set.InjOn freshImage (U : Set CoeffIdeal) := by
    intro A hA B hB heq
    have hAi := hUinfo A hA
    have hBi := hUinfo B hB
    exact P0_9_6_3.freshImage_injective f
      ⟨hAi.1, 0, hAi.2.2.2.2.1, hAi.2.2.2.2.2.1⟩
      ⟨hBi.1, 0, hBi.2.2.2.2.1, hBi.2.2.2.2.2.1⟩ heq
  -- Piece 1: dim A = 1 curves
  let C₁ := piecesOf U₁ (marksOn Γ s) (fun _ _ _ h => (mem_marksOn.mp h).1)
  have hC₁_cap : C₁.union.card ≤ 2 * h1.b * p.b * db.b := by
    have hcurves : C₁.curves s := by
      intro i
      let A := U₁.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd1 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact curveSections_of_prime hAi.1 hd1
        (fun γ hγ => hdegΓ γ (mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (mem_marksOn.mp hγ).1)
        (fun γ hγ => (mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₁.degree i := fun i =>
      let A := U₁.equivFin.symm i
      degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.2.1
    have htotQ : (C₁.total : ℚ) ≤ (h1.b * p.b * db.b : ℚ) := by
      have h1_le : (C₁.total : ℚ) ≤ ∑ A ∈ U₁, affineDegree A := piecesOf_le_degree
      have hdeg_eq : ∑ A ∈ U₁, affineDegree A = ∑ A ∈ U₁, affineDegree (freshImage A) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        exact P0_9_6_3.curve_degree A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2 hAi.2.2.1
      have hsurf_of (A : U₁) : ∃ surface : JetIdeal, LiftedSurface f q surface ∧
          SimpleCut f surface (freshImage A.val) := by
        have hAi := hUinfo A.val (Finset.mem_filter.mp A.property).1
        have hd1 := (Finset.mem_filter.mp A.property).2
        rcases hAi.2.2.2.2.2.2.2 with ⟨_, srf, hsrf, hcut⟩ | ⟨hd2, _⟩ | ⟨hd3, _⟩
        · exact ⟨srf, hsrf, hcut⟩
        · omega
        · omega
      choose surfOf hSurfOf hCutOf using hsurf_of
      let surfs := U₁.attach.image surfOf
      let allCurves := surfs.biUnion fun S => (divisorIdeal S (membershipTest f)).minimalPrimesFinset
      have himg_sub : U₁.image freshImage ⊆ allCurves := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        let A' : U₁ := ⟨A, hA⟩
        exact Finset.mem_biUnion.mpr ⟨surfOf A', Finset.mem_image.mpr ⟨A', Finset.mem_attach _ _, rfl⟩,
          Ideal.mem_minimalPrimesFinset.mpr (hCutOf A').minimal⟩
      have hnot_surf (S : JetIdeal) (hS : S ∈ surfs) : toGeneric (membershipTest f) ∉ S := by
        obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
        exact (hCutOf A').proper
      calc
        (C₁.total : ℚ) ≤ ∑ A ∈ U₁, affineDegree (freshImage A) := hdeg_eq ▸ h1_le
        _ = ∑ P ∈ U₁.image freshImage, affineDegree P :=
          (Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))).symm
        _ ≤ ∑ P ∈ allCurves, affineDegree P :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => affineDegree_nonneg _
        _ ≤ ∑ S ∈ surfs, ∑ P ∈ (divisorIdeal S (membershipTest f)).minimalPrimesFinset,
            affineDegree P :=
          sum_biUnion_le_78 _ _ _ affineDegree_nonneg
        _ ≤ ∑ S ∈ surfs, (h1.b : ℚ) * affineDegree S := by
          refine Finset.sum_le_sum fun S hS => ?_
          obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
          let _ := (hSurfOf A').minimal.isPrime
          exact principalCut_sum_affineDegree_minimalPrimes_le (hnot_surf _ hS) hmemDeg
        _ = (h1.b : ℚ) * ∑ S ∈ surfs, affineDegree S := (Finset.mul_sum ..).symm
        _ ≤ (h1.b : ℚ) * (p.b * db.b : ℚ) :=
          mul_le_mul_of_nonneg_left (surface_sum_78 hf hq.proper hq.caps surfs fun S hS => by
            obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
            exact (hSurfOf A').minimal) (by positivity)
        _ = (h1.b * p.b * db.b : ℚ) := by ring
    have htotN : C₁.total ≤ h1.b * p.b * db.b := by
      exact_mod_cast htotQ
    calc
      C₁.union.card ≤ 2 * C₁.total := pieces_curve_capacity_integral_78 C₁ hm hcurves hpos
      _ ≤ 2 * (h1.b * p.b * db.b) := Nat.mul_le_mul_left 2 htotN
      _ = 2 * h1.b * p.b * db.b := by ring
  -- Piece 2: dim A = 2 surfaces
  let C₂ := piecesOf U₂ (marksOn Γ s) (fun _ _ _ h => (mem_marksOn.mp h).1)
  have hC₂_cap : C₂.union.card ≤ 4 * ceilDiv (133671 * h1.b * p.b) 2 := by
    have hsurfs : C₂.surfaces s := by
      intro i
      let A := U₂.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd2 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact surfaceSections_of_prime hAi.1 hd2
        (fun γ hγ => hdegΓ γ (mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (mem_marksOn.mp hγ).1)
        (fun γ hγ => (mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₂.degree i := fun i =>
      let A := U₂.equivFin.symm i
      degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.2.1
    have htotQ : 2 * (C₂.total : ℚ) ≤ (133671 * h1.b * p.b : ℚ) := by
      have h1_le : (C₂.total : ℚ) ≤ ∑ A ∈ U₂, affineDegree A := piecesOf_le_degree
      have himg_sub : U₂.image freshImage ⊆ properComponents f (membershipTest f) := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        have hd2 := (Finset.mem_filter.mp hA).2
        rcases hAi.2.2.2.2.2.2.2 with ⟨hd1, _⟩ | ⟨_, hprop⟩ | ⟨hd3, _⟩
        · omega
        · exact hprop
        · omega
      have hprop_sum : ∑ P ∈ properComponents f (membershipTest f), affineDegree P ≤
          (h1.b * p.b : ℚ) := by
        unfold properComponents
        calc
          _ ≤ ∑ W ∈ (wholeComponents f).filter (fun W => toGeneric (membershipTest f) ∉ W),
              ∑ P ∈ (divisorIdeal W (membershipTest f)).minimalPrimesFinset, affineDegree P :=
            sum_biUnion_le_78 _ _ _ affineDegree_nonneg
          _ ≤ ∑ W ∈ (wholeComponents f).filter (fun W => toGeneric (membershipTest f) ∉ W),
              (h1.b : ℚ) * affineDegree W := by
            refine Finset.sum_le_sum fun W hW => ?_
            obtain ⟨hWmin, hnot⟩ := Finset.mem_filter.mp hW
            let _ := (Ideal.mem_minimalPrimesFinset.mp hWmin).isPrime
            exact principalCut_sum_affineDegree_minimalPrimes_le hnot hmemDeg
          _ = (h1.b : ℚ) * ∑ W ∈ (wholeComponents f).filter
              (fun W => toGeneric (membershipTest f) ∉ W), affineDegree W := (Finset.mul_sum ..).symm
          _ ≤ (h1.b : ℚ) * ∑ W ∈ wholeComponents f, affineDegree W :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => affineDegree_nonneg _) (by positivity)
          _ ≤ (h1.b : ℚ) * (p.b : ℚ) := mul_le_mul_of_nonneg_left (whole_sum_78 hf) (by positivity)
      calc
        2 * (C₂.total : ℚ) ≤ 2 * ∑ A ∈ U₂, affineDegree A :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = ∑ A ∈ U₂, 2 * affineDegree A := Finset.mul_sum ..
        _ ≤ ∑ A ∈ U₂, 133671 * affineDegree (freshImage A) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAi := hUinfo A (Finset.mem_filter.mp hA).1
          exact surface_degree_bound_78 A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2 hAi.2.2.1
        _ = 133671 * ∑ A ∈ U₂, affineDegree (freshImage A) := (Finset.mul_sum ..).symm
        _ = 133671 * ∑ P ∈ U₂.image freshImage, affineDegree P := by
          rw [Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))]
        _ ≤ 133671 * ∑ P ∈ properComponents f (membershipTest f), affineDegree P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
            fun _ _ _ => affineDegree_nonneg _) (by positivity)
        _ ≤ 133671 * ((h1.b : ℚ) * (p.b : ℚ)) :=
          mul_le_mul_of_nonneg_left hprop_sum (by positivity)
        _ = (133671 * h1.b * p.b : ℚ) := by ring
    have htotN : 2 * C₂.total ≤ 133671 * h1.b * p.b := by exact_mod_cast htotQ
    have htot_ceil : C₂.total ≤ ceilDiv (133671 * h1.b * p.b) 2 := by
      unfold ceilDiv; omega
    exact (pieces_surface_capacity_78 C₂ hm hsurfs hpos).trans (Nat.mul_le_mul_left 4 htot_ceil)
  -- Piece 3: dim A = 3 threefolds
  let C₃ := piecesOf U₃ (marksOn Γ s) (fun _ _ _ h => (mem_marksOn.mp h).1)
  have hC₃_cap : C₃.union.card ≤ 8 * p.b * h4.b ^ 2 := by
    have hthrees : ThreefoldPieces C₃ s := by
      intro i
      let A := U₃.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd3 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact threefoldSections_of_prime_78 hAi.1 hd3
        (fun γ hγ => hdegΓ γ (mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (mem_marksOn.mp hγ).1)
        (fun γ hγ => (mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₃.degree i := fun i =>
      let A := U₃.equivFin.symm i
      degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.2.1
    have htotQ : (C₃.total : ℚ) ≤ (p.b * h4.b ^ 2 : ℚ) := by
      have h1_le : (C₃.total : ℚ) ≤ ∑ A ∈ U₃, affineDegree A := piecesOf_le_degree
      have himg_sub : U₃.image freshImage ⊆ wholeComponents f := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        have hd3 := (Finset.mem_filter.mp hA).2
        rcases hAi.2.2.2.2.2.2.2 with ⟨hd1, _⟩ | ⟨hd2, _⟩ | ⟨_, hwh⟩
        · omega
        · omega
        · exact hwh
      calc
        (C₃.total : ℚ) ≤ ∑ A ∈ U₃, affineDegree A := h1_le
        _ ≤ ∑ A ∈ U₃, affineDegree (freshImage A) * (h4.b : ℚ) ^ 2 := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAi := hUinfo A (Finset.mem_filter.mp hA).1
          exact threefold_degree_bound_78 f A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2
            hAi.2.2.2.1 hAi.2.2.2.2.1 hAi.2.2.2.2.2.1
        _ = (∑ A ∈ U₃, affineDegree (freshImage A)) * (h4.b : ℚ) ^ 2 := (Finset.sum_mul ..).symm
        _ = (∑ P ∈ U₃.image freshImage, affineDegree P) * (h4.b : ℚ) ^ 2 := by
          rw [Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))]
        _ ≤ (∑ P ∈ wholeComponents f, affineDegree P) * (h4.b : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
            fun _ _ _ => affineDegree_nonneg _) (by positivity)
        _ ≤ (p.b : ℚ) * (h4.b : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right (whole_sum_78 hf) (by positivity)
    have htotN : C₃.total ≤ p.b * h4.b ^ 2 := by exact_mod_cast htotQ
    calc
      C₃.union.card ≤ 8 * C₃.total := threefold_pieces_capacity_78 C₃ hm hthrees hpos
      _ ≤ 8 * (p.b * h4.b ^ 2) := Nat.mul_le_mul_left 8 htotN
      _ = 8 * p.b * h4.b ^ 2 := by ring
  -- Combine all 3 pieces
  have hcover : Γ ⊆ C₁.union ∪ (C₂.union ∪ C₃.union) := by
    intro γ hγ
    let α : Γ := ⟨γ, hγ⟩
    have hAU : fA α ∈ U := Finset.mem_image.mpr ⟨α, Finset.mem_attach _ _, rfl⟩
    rcases hcaseA α with ⟨hd1, _⟩ | ⟨hd2, _⟩ | ⟨hd3, _⟩
    · exact Finset.mem_union_left _ (mem_piecesOf.mpr ⟨fA α, Finset.mem_filter.mpr ⟨hAU, hd1⟩, hγA α⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (mem_piecesOf.mpr ⟨fA α, Finset.mem_filter.mpr ⟨hAU, hd2⟩, hγA α⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (mem_piecesOf.mpr ⟨fA α, Finset.mem_filter.mpr ⟨hAU, hd3⟩, hγA α⟩))
  have hcard : Γ.card ≤ C₁.union.card + C₂.union.card + C₃.union.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le C₁.union (C₂.union ∪ C₃.union)
    have h3 := Finset.card_union_le C₂.union C₃.union
    omega
  change Γ.card ≤ 2 * h1.b * p.b * db.b + 4 * ceilDiv (133671 * h1.b * p.b) 2 + 8 * p.b * h4.b ^ 2
  omega

theorem divisors_bound_78 {w Γ s} (hm : Messages6978 w Γ s) (f : Row 4)
    (hf : Irreducible f) (hpers : IsPersistentPR714 f)
    {db : Shape} (hdbCh : K1_13_7_1.Chamber db)
    (hdbFl : K1_13_7_1.Chamber ⟨db.b, db.j + 1, 1⟩)
    (hdbB : 1 ≤ db.b) (hdbJ : 2 ≤ db.j) (hdbP : db.b < K1.p)
    (D : Row 3) (hD : D ≠ 0) (hDcap : LowerCaps D db.b db.j)
    (hmarks : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)) ∧
      atJet D (extend (s γ)) = 0) :
    Γ.card ≤ nonInvPrice78 (shape f) db + terminalPrice78 (shape f) db +
      continuedPrice78 (shape f) db := by
  classical
  have htpos : 0 < (shape f).t := hpers.1
  obtain ⟨q, hq⟩ := reduce_78 f hf htpos hdbB hdbJ hdbP D hD hDcap
  let Γ_ni := Γ.filter fun γ =>
    ∃ surface : JetIdeal, LiftedSurface f q surface ∧
      surface ≤ markIdeal (extend (s γ)) ∧ toGeneric (lowerFlow q) ∉ surface
  let Γ_term := Γ.filter fun γ =>
    ∃ b : K1_13_6_2.Branch f (liftLower q) 1,
      b.r = 0 ∧ b.Contains (K1_13_6_2.actualPoint (extend (s γ)))
  let Γ_cont := Γ.filter fun γ =>
    ∃ surface P : JetIdeal, LiftedSurface f q surface ∧
      surface ≤ markIdeal (extend (s γ)) ∧ toGeneric (lowerFlow q) ∈ surface ∧
      (P = surface ∨ SimpleCut f surface P) ∧
      toGeneric (membershipTest f) ∈ P ∧ P ≤ markIdeal (extend (s γ))
  have hcover : Γ ⊆ Γ_ni ∪ (Γ_term ∪ Γ_cont) := by
    intro γ hγ
    have hγm := hmarks γ hγ
    have hqS : atJet q (extend (s γ)) = 0 := hq.roots _ hγm.2.2
    have hI : intersectionIdeal f (liftLower q) ≤ markIdeal (extend (s γ)) := by
      rw [intersectionIdeal, Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact K1_13_6_1.mem_markIdeal.mpr hγm.1.1
      · exact K1_13_6_1.mem_markIdeal.mpr (by rw [eval_liftLower]; exact hqS)
    let _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
    obtain ⟨surface, hmin, hsurfS⟩ := Ideal.exists_minimalPrimes_le hI
    have hleadS : toGeneric (liftLower (K1_13_1.anchorLead f)) ∉ surface := fun h => by
      have hm := K1_13_6_1.mem_markIdeal.mp (hsurfS h)
      rw [eval_liftLower, K1_13_1.eval_anchorLead] at hm
      exact hγm.1.2 hm
    have hsepS : toGeneric (separant f) ∉ surface := fun h =>
      hγm.2.1 (K1_13_6_1.mem_markIdeal.mp (hsurfS h))
    have hZ : LiftedSurface f q surface := ⟨hmin, hleadS, hsepS⟩
    by_cases hfl : toGeneric (lowerFlow q) ∈ surface
    · by_cases hmem : toGeneric (membershipTest f) ∈ surface
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hγ, surface, surface, hZ, hsurfS, hfl, Or.inl rfl, hmem, hsurfS⟩))
      · have hdegLt : (extend (s γ)).natDegree < taylorLength := by
          rw [Polynomial.natDegree_map]
          exact (hm.degree γ hγ).trans_lt (by decide)
        have hmemS : atJet (membershipTest f) (extend (s γ)) = 0 := by
          rw [membershipTest, eval_jetNumerator _ _ hγm.1.1,
            Polynomial.iterate_derivative_eq_zero hdegLt, mul_zero]
        have hdiv : divisorIdeal surface (membershipTest f) ≤ markIdeal (extend (s γ)) :=
          sup_le hsurfS (Ideal.span_le.mpr (by simpa using K1_13_6_1.mem_markIdeal.mpr hmemS))
        obtain ⟨P, hPmin, hPS⟩ := Ideal.exists_minimalPrimes_le hdiv
        by_cases hsimp : cycleLength (divisorIdeal surface (membershipTest f)) P hPmin.isPrime = 1 ∧
            toGeneric (nextTest f) ∈ P
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hγ, surface, P, hZ, hsurfS, hfl,
              Or.inr ⟨hmem, hPmin, hsimp.1, hsimp.2⟩,
              hPmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)), hPS⟩))
        · have hterm_disj : cycleLength (divisorIdeal surface (membershipTest f)) P hPmin.isPrime ≠ 1 ∨
              toGeneric (nextTest f) ∉ P := not_and_or.mp hsimp
          have hsepP : toGeneric (separant f) ∉ P := fun h =>
            hγm.2.1 (K1_13_6_1.mem_markIdeal.mp (hPS h))
          have hchart : CanonicalChart f surface 0 :=
            ⟨htpos, fun i hi => by
              have : i = 0 := by omega
              subst this; exact hmin.le (Ideal.subset_span (by simp)), hsepS⟩
          have hlen1 : (1 : ℕ∞) ≤ cycleLength (intersectionIdeal f (liftLower q)) surface hmin.isPrime := by
            rw [(hq.simple surface hZ).2]
          let br : K1_13_6_2.Branch f (liftLower q) 1 :=
            ⟨surface, 0, hmin, hlen1, hchart, hq.invariant surface hZ hfl, hmem, P, hPmin, hsepP, hterm_disj⟩
          have hcont_br : br.Contains (K1_13_6_2.actualPoint (extend (s γ))) :=
            ⟨hPS, fun h => hγm.2.1 (K1_13_6_1.mem_markIdeal.mp h)⟩
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hγ, br, rfl, hcont_br⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, surface, hZ, hsurfS, hfl⟩)
  have h1 := nonInv_bound_78 (hm.mono (Finset.filter_subset _ Γ)) f htpos hdbCh hdbFl hq
    (fun γ hγ => let hm := hmarks γ (Finset.mem_filter.mp hγ).1; ⟨hm.1, hm.2.1⟩)
    (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have h2 := terminal_bound_78 (hm.mono (Finset.filter_subset _ Γ)) f hf htpos hdbCh hq
    (fun γ hγ => let hm := hmarks γ (Finset.mem_filter.mp hγ).1; ⟨hm.1, hm.2.1⟩)
    (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have h3 := continued_bound_78 (hm.mono (Finset.filter_subset _ Γ)) f hf hpers hq
    (fun γ hγ => let hm := hmarks γ (Finset.mem_filter.mp hγ).1; ⟨hm.1, hm.2.1⟩)
    (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hcard : Γ.card ≤ Γ_ni.card + Γ_term.card + Γ_cont.card := by
    have ha := Finset.card_le_card hcover
    have hb := Finset.card_union_le Γ_ni (Γ_term ∪ Γ_cont)
    have hc := Finset.card_union_le Γ_term Γ_cont
    omega
  change Γ_ni.card ≤ _ at h1
  change Γ_term.card ≤ _ at h2
  change Γ_cont.card ≤ _ at h3
  omega

end DivisorsPart2

/-! ## Section 7: `Main78` — Pure-`Nat` Kernel Budget Check & Frozen `case2C_persistent_R_bound` -/

section Main78

open Polynomial Finset MvPolynomial
open P3 (K I node)
open K1_13 (Geom Row Shape shape extend atJet OnFactor OrderAt)
open K1_13_7 (RegularAt)
open Koala6978.Jet4 (Messages6978)

private def bjhIE : List BJHCap → ℤ → BJHCap → ℤ
  | [], sgn, acc => sgn * bjhVolNumZ acc.1 acc.2.1 acc.2.2
  | c :: cs, sgn, acc => bjhIE cs (-sgn) acc + bjhIE cs sgn (bjhAdd acc c)

private theorem bjhIE_eq_sum (caps : Fin 5 → BJHCap) :
    ∀ (l : List (Fin 5)), l.Nodup → ∀ (sgn : ℤ) (acc : BJHCap),
      bjhIE (l.map caps) sgn acc =
        ∑ J ∈ l.toFinset.powerset, sgn * (-1 : ℤ) ^ (l.toFinset.card - J.card) *
          (let p := bjhAdd acc (bjhSum J caps); bjhVolNumZ p.1 p.2.1 p.2.2) := by
  intro l
  induction l with
  | nil =>
    intro _ sgn acc
    simp [bjhIE, bjhSum, bjhAdd]
  | cons a l ih =>
    intro hnd sgn acc
    rw [List.nodup_cons] at hnd
    have ha_not : a ∉ l.toFinset := by simpa using hnd.1
    rw [List.map_cons, bjhIE, ih hnd.2 (-sgn) acc, ih hnd.2 sgn (bjhAdd acc (caps a))]
    rw [List.toFinset_cons, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · rw [Finset.card_insert_of_notMem ha_not]
      congr 1
      · refine Finset.sum_congr rfl fun J hJ => ?_
        have hle : J.card ≤ l.toFinset.card := Finset.card_le_card (Finset.mem_powerset.mp hJ)
        have hsub : l.toFinset.card + 1 - J.card = (l.toFinset.card - J.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun J hJ => ?_
        have haJ : a ∉ J := fun h => ha_not (Finset.mem_powerset.mp hJ h)
        rw [Finset.card_insert_of_notMem haJ, Nat.add_sub_add_right]
        have hsum : bjhAdd (bjhAdd acc (caps a)) (bjhSum J caps) =
            bjhAdd acc (bjhSum (insert a J) caps) := by
          unfold bjhSum bjhAdd
          rw [Finset.sum_insert haJ, Finset.sum_insert haJ, Finset.sum_insert haJ]
          ext <;> dsimp <;> omega
        rw [hsum]
    · intro J₁ hJ₁ J₂ hJ₂ heq
      have h1 : a ∉ J₁ := fun h => ha_not (Finset.mem_powerset.mp hJ₁ h)
      have h2 : a ∉ J₂ := fun h => ha_not (Finset.mem_powerset.mp hJ₂ h)
      have := congrArg (fun S => S.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro S hS hIm
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hIm
      exact ha_not (Finset.mem_powerset.mp hS (Finset.mem_insert_self a J))

private theorem bjhMixZ_eq_ie (caps : Fin 5 → BJHCap) :
    bjhMixZ caps = bjhIE [caps 0, caps 1, caps 2, caps 3, caps 4] 1 (0, 0, 0) := by
  have hl : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup := by decide
  have hto : ([0, 1, 2, 3, 4] : List (Fin 5)).toFinset = Finset.univ := by decide
  have h := bjhIE_eq_sum caps [0, 1, 2, 3, 4] hl 1 (0, 0, 0)
  rw [hto] at h
  change bjhMixZ caps = bjhIE (([0, 1, 2, 3, 4] : List (Fin 5)).map caps) 1 (0, 0, 0)
  rw [h]
  unfold bjhMixZ
  refine Finset.sum_congr rfl fun J _ => ?_
  simp [bjhAdd]

private def terminalPrice78Fast (x db : Shape) : ℕ :=
  let p := x.chamber
  let c0 : BJHCap := (p.b, p.j, 0)
  let c1 : BJHCap := (db.b, db.j, 0)
  let c2 : BJHCap := bjhGraphCap p
  let c3 : BJHCap := bjhLiftedCap p (K1_13.taylorLength - 4)
  let c4m : BJHCap := bjhLiftedCap p (K1_13.taylorLength - 3)
  K1_13.ceilDiv (bjhIE [c0, c1, c2, c3, c4m] 1 (0, 0, 0)).toNat 13824 +
    K1_13.ceilDiv (bjhIE [c0, c1, c2, c3, c2] 1 (0, 0, 0)).toNat 13824

private theorem terminalPrice78_eq_fast (x db : Shape) :
    terminalPrice78 x db = terminalPrice78Fast x db := by
  unfold terminalPrice78 terminalPrice78Fast bjhMix
  dsimp only
  rw [bjhMixZ_eq_ie, bjhMixZ_eq_ie]
  rfl

def totalPrice78 (k : Fin 4) (b j t : ℕ) : ℕ :=
  let x : Shape := ⟨b, j, t⟩
  let db := (bucketBox78 k).1
  let pb := (bucketBox78 k).2
  singularPrice78 x + nonInvPrice78 x db + terminalPrice78 x db +
    continuedPrice78 x db + highCurvePrice78 x pb + isolatedPrice78

private def totalPrice78Fast (k : Fin 4) (b j t : ℕ) : ℕ :=
  let x : Shape := ⟨b, j, t⟩
  let db := (bucketBox78 k).1
  let pb := (bucketBox78 k).2
  singularPrice78 x + nonInvPrice78 x db + terminalPrice78Fast x db +
    continuedPrice78 x db + highCurvePrice78 x pb + isolatedPrice78

private theorem totalPrice78_eq_fast (k : Fin 4) (b j t : ℕ) :
    totalPrice78 k b j t = totalPrice78Fast k b j t := by
  unfold totalPrice78 totalPrice78Fast
  dsimp only
  rw [terminalPrice78_eq_fast]

private def checkAllBuckets78 : Bool :=
  ([0, 1, 2, 3] : List (Fin 4)).all fun k =>
    ([1, 2, 3] : List ℕ).all fun t =>
      (List.range' (3 * t) (11 - 3 * t)).all fun j =>
        (List.range' 1 (maxPersistentB j)).all fun b =>
          decide (totalPrice78Fast k b j t ≤ 194000000000000000)

private theorem checkAllBuckets78_true : checkAllBuckets78 = true := by
  decide +kernel

private theorem totalPrice78_le_budget (k : Fin 4) {b j t : ℕ}
    (ht1 : 1 ≤ t) (ht3 : t ≤ 3) (hj1 : 3 * t ≤ j) (hj2 : j ≤ 10)
    (hb1 : 1 ≤ b) (hb2 : b ≤ maxPersistentB j) :
    totalPrice78 k b j t ≤ 194000000000000000 := by
  rw [totalPrice78_eq_fast]
  have hall := checkAllBuckets78_true
  unfold checkAllBuckets78 at hall
  have hk : k ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases k <;> decide
  have ht : t ∈ ([1, 2, 3] : List ℕ) := by
    have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hj : j ∈ List.range' (3 * t) (11 - 3 * t) :=
    List.mem_range'.mpr ⟨j - 3 * t, by omega, by omega⟩
  have hb : b ∈ List.range' 1 (maxPersistentB j) :=
    List.mem_range'.mpr ⟨b - 1, by omega, by omega⟩
  have h1 := List.all_eq_true.mp hall k hk
  have h2 := List.all_eq_true.mp h1 t ht
  have h3 := List.all_eq_true.mp h2 j hj
  have h4 := List.all_eq_true.mp h3 b hb
  exact of_decide_eq_true h4

private theorem bucketBox78_props (k : Fin 4) :
    let db := (bucketBox78 k).1
    let pb := (bucketBox78 k).2
    K1_13_7_1.Chamber db ∧ K1_13_7_1.Chamber ⟨db.b, db.j + 1, 1⟩ ∧
      1 ≤ db.b ∧ 2 ≤ db.j ∧ db.b < K1.p ∧ K1_13_7_1.Chamber pb := by
  fin_cases k <;> exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    by decide, by decide, by decide, ⟨by decide, by decide⟩⟩

/-- **Frozen Module Group 3 Export #2 (`GATE05_BUILD_SPEC.md` §4):**
    Sharp Case 2C bound for any persistent irreducible `Row 4` factor `R` from unmodified PR #714
    at `A = 179,652`, `h_low = 2,387`, `fatOrder = 18,873`. -/
theorem case2C_persistent_R_bound
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Koala6978.Jet4.Messages6978 w Γ s)
    (R : K1_13.Row 4) (hR : Irreducible R) (ht : 0 < (K1_13.shape R).t)
    (hpers : IsPersistentPR714 R)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor R (K1_13.extend (s γ)))
    (E : Low6969Fat.FatEquations)
    (hE : ∀ γ ∈ Γ, K1_13.atJet E.common (K1_13.extend (s γ)) = 0 ∨
      K1_13.OrderAt E.residual (K1_13.extend (s γ)) 18873) :
    Γ.card ≤ 194000000000000000 := by
  classical
  obtain ⟨k, D, P, Q, hDne, hDcap, hPpb, hQpb, hPres, hQres, hPQ, hsplit⟩ := buy_divisors_78 E
  obtain ⟨R₃, hR₃cap, hstrata⟩ := residual_strata_78 P Q hPQ hPres hQres
  obtain ⟨hdbCh, hdbFl, hdbB, hdbJ, hdbP, hpbCh⟩ := bucketBox78_props k
  let Γ_sing := Γ.filter fun γ => ¬ RegularAt R (extend (s γ))
  let Γ_div := Γ.filter fun γ => RegularAt R (extend (s γ)) ∧ atJet D (extend (s γ)) = 0
  let Γ_high := Γ.filter fun γ => RegularAt R (extend (s γ)) ∧
    HighCurve78 P Q (K1_13_7.lowerPoint (extend (s γ)))
  let Γ_iso := Γ.filter fun γ => RegularAt R (extend (s γ)) ∧
    IsolatedFat78 P Q R₃ (K1_13_7.lowerPoint (extend (s γ)))
  have hcover : Γ ⊆ Γ_sing ∪ (Γ_div ∪ (Γ_high ∪ Γ_iso)) := by
    intro γ hγ
    by_cases hreg : RegularAt R (extend (s γ))
    · rcases hsplit (extend (s γ)) (hE γ hγ) with hD0 | ⟨hPord, hQord⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hγ, hreg, hD0⟩))
      · rcases hstrata (extend (s γ)) hPord hQord with hhc | hiso
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hγ, hreg, hhc⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hγ, hreg, hiso⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hreg⟩)
  have hsing_sub : Γ_sing ⊆ Γ := Finset.filter_subset _ Γ
  have h1 := singular_bound_78 (hm.mono hsing_sub) R hR ht hpers.2.1
    (fun γ (hγ : γ ∈ Γ_sing) => by
      have hf := Finset.mem_filter.mp hγ
      exact ⟨hon γ hf.1, hf.2⟩)
  have hdiv_sub : Γ_div ⊆ Γ := Finset.filter_subset _ Γ
  have h2 := divisors_bound_78 (hm.mono hdiv_sub) R hR hpers
    hdbCh hdbFl hdbB hdbJ hdbP D hDne hDcap
    (fun γ (hγ : γ ∈ Γ_div) => by
      have hf := Finset.mem_filter.mp hγ
      exact ⟨hon γ hf.1, hf.2.1, hf.2.2⟩)
  have hhigh_sub : Γ_high ⊆ Γ := Finset.filter_subset _ Γ
  have h3 := highCurve_bound_78 (hm.mono hhigh_sub) R ht
    (fun γ (hγ : γ ∈ Γ_high) => by
      have hf := Finset.mem_filter.mp hγ
      exact ⟨hon γ hf.1, hf.2.1⟩)
    hpbCh P Q hPpb hQpb (fun γ (hγ : γ ∈ Γ_high) => (Finset.mem_filter.mp hγ).2.2)
  have h4 : Γ_iso.card ≤ isolatedPrice78 := by
    let pts := Γ_iso.image fun γ => K1_13_7.lowerPoint (extend (s γ))
    have hinj : Set.InjOn (fun γ => K1_13_7.lowerPoint (extend (s γ))) (Γ_iso : Set K) := by
      intro γ₁ hγ₁ γ₂ hγ₂ heq
      have h0 : K1_13_7.genericCoeff (extend (s γ₁)) = K1_13_7.genericCoeff (extend (s γ₂)) := by
        have := congrFun heq (0 : Fin 3)
        simpa only [K1_13_7.lowerPoint, K1_13.jet, Fin.val_zero, Polynomial.hasseDeriv_zero'] using this
      have hinjC : Function.Injective K1_13_7.genericCoeff :=
        (algebraMap K1_13_7.GenericX K1_13_7.GeometricX).injective.comp
          (IsFractionRing.injective (Polynomial Geom) K1_13_7.GenericX)
      exact hm.distinct (Finset.filter_subset _ Γ hγ₁) (Finset.filter_subset _ Γ hγ₂)
        (Polynomial.map_injective K1_13.embed K1_13.embed.injective (hinjC h0))
    have hcard : pts.card = Γ_iso.card := Finset.card_image_of_injOn hinj
    rw [← hcard]
    exact isolated_bound_78 P Q R₃ hPres hQres hR₃cap pts fun y hy => by
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hγ).2.2
  have hcard : Γ.card ≤ Γ_sing.card + Γ_div.card + Γ_high.card + Γ_iso.card := by
    have ha := Finset.card_le_card hcover
    have hb := Finset.card_union_le Γ_sing (Γ_div ∪ (Γ_high ∪ Γ_iso))
    have hc := Finset.card_union_le Γ_div (Γ_high ∪ Γ_iso)
    have hd := Finset.card_union_le Γ_high Γ_iso
    omega
  have hb1 : 1 ≤ (shape R).b := by
    have htb : (shape R).t ≤ (shape R).b := by
      change R.degreeOf 3 ≤ R.totalDegree
      exact MvPolynomial.degreeOf_le_totalDegree R 3
    omega
  have hbud := totalPrice78_le_budget k hpers.1 hpers.2.1 hpers.2.2.1 hpers.2.2.2.1
    hb1 hpers.2.2.2.2.1
  have hsum_eq :
      singularPrice78 (shape R) +
      (nonInvPrice78 (shape R) (bucketBox78 k).1 + terminalPrice78 (shape R) (bucketBox78 k).1 +
        continuedPrice78 (shape R) (bucketBox78 k).1) +
      highCurvePrice78 (shape R) (bucketBox78 k).2 + isolatedPrice78 =
      totalPrice78 k (shape R).b (shape R).j (shape R).t := by
    change singularPrice78 (shape R) +
      (nonInvPrice78 (shape R) (bucketBox78 k).1 + terminalPrice78 (shape R) (bucketBox78 k).1 +
        continuedPrice78 (shape R) (bucketBox78 k).1) +
      highCurvePrice78 (shape R) (bucketBox78 k).2 + isolatedPrice78 =
      singularPrice78 (shape R) + nonInvPrice78 (shape R) (bucketBox78 k).1 +
        terminalPrice78 (shape R) (bucketBox78 k).1 +
        continuedPrice78 (shape R) (bucketBox78 k).1 +
        highCurvePrice78 (shape R) (bucketBox78 k).2 + isolatedPrice78
    omega
  omega

end Main78

end

end Koala6978.Jet4.Case2C
