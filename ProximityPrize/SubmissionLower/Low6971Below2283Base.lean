import ProximityPrize.SubmissionLower.Z6969Pack0837
import ProximityPrize.SubmissionLower.Z6970H2307SlopeShape
import ProximityPrize.SubmissionLower.Z6970H2307Inventory
import ProximityPrize.SubmissionLower.Z6969Pack0850
import ProximityPrize.SubmissionLower.Z6970H2307LeadingBase
import ProximityPrize.SubmissionLower.Z6970ExpandedHceilH2307Actual

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Low-Window Base Incidence, Primary Bank, and Layer Budget for `A = 179,720`, `M.overhead ≤ 2283`

Establishes:
1. `Messages2283`: `degree ≤ 133,354`, `hits ≥ 179,720`, and exact PR #714 incidence
   `46352 * Γ.card ≤ 82414 * d + 46352` (via `46366 * Γ.card ≤ 82424 * d + 46366` and
   `82424 * 46352 < 82414 * 46366`).
2. `PrimaryRank71`: invokes PR #714's verified `ExpandedWidePrimary6970.primary_family 179720 133365`,
   deriving `46358 * (Low6969Prices.layerNeed - 1) < sourceRank71` directly from
   `ExpandedOrderH2307.actual_hceil`.
3. `layer_budget_71` (matching PR #714's exact `Height2307Inventory.LayerBudget`) and
   `bank_layers_71` (matching PR #714's exact `Low6969SharedShapeRank.bank_layers` range).
-/

namespace Koala6971.Low2283Base

noncomputable section

open Polynomial Finset
open P3 (I K node)
open K1_13 (Geom embed extend Row Shape shape InBox Contact atJet OrderAt indexDegree)
open K1_13_2_2 (JetExp oldWeight)
open K1_13_3 (Symbol symbolAt)
open K1_13_3_1 (line eval_line line_contacts_zero order_of_locator_lines)
open K1_13_6 (GeoJets GenericField CurveSections SurfaceSections Pieces)
open K1_14_6 (occupancy)
open P0_10 (incidence_arithmetic)
open P0_9_3 (exists_fresh sum_by_layer jetEval jetEval_apply dvd_smul_poly symbolLinear
  linearFactor linearFactor_ne linearFactor_degree divide_specialization support_linear_mul)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators Polynomial

abbrev agreement71 : ℕ := 179720
abbrev physicalDegree2283 : ℕ := 133354
abbrev bankDegree71 : ℕ := 133365
abbrev primaryCutoff71 : ℕ := 3000 * agreement71 - 1
abbrev sourceRank71 : ℕ := ExpandedWidePrimary6970.sourceRank agreement71 bankDegree71
abbrev layerWidth71 : ℕ := agreement71 - bankDegree71 + 3
abbrev layerCount71 : ℕ := 1 + primaryCutoff71 / layerWidth71

abbrev TrueWeightLE71 {n : ℕ} (P : Row n) (T : ℕ) :=
  ExpandedPrimary6970.TrueWeightLE bankDegree71 P T

structure Messages2283 (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree2283
  hits : ∀ γ ∈ Γ, ∃ T : Finset I, agreement71 ≤ T.card ∧
    ∀ i ∈ T, (s γ).eval (node i) = w i

theorem Messages2283.mono {w Γ s} (h : Messages2283 w Γ s) {C : Finset K} (sub : C ⊆ Γ) :
    Messages2283 w C s :=
  ⟨h.distinct.mono sub, fun γ hγ => h.degree γ (sub hγ), fun γ hγ => h.hits γ (sub hγ)⟩

theorem Messages2283.degree_le_bank {w Γ s} (h : Messages2283 w Γ s) {γ} (hγ : γ ∈ Γ) :
    (s γ).natDegree ≤ bankDegree71 :=
  (h.degree γ hγ).trans (by decide)

theorem Messages2283.degree_le_70 {w Γ s} (h : Messages2283 w Γ s) {γ} (hγ : γ ∈ Γ) :
    (s γ).natDegree ≤ Low6969Prices.physicalDegree :=
  (h.degree γ hγ).trans (by decide)

theorem messages_of_family {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179720 M Γ) (hi : M.overhead ≤ 2283) :
    Messages2283 M.word Γ F.scalar := by
  refine ⟨F.distinct, ?_, ?_⟩
  · intro γ hγ
    rcases (F.mark γ hγ).scalar_degree with z | h
    · simp [z]
    · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at h
      dsimp only [physicalDegree2283]
      omega
  · intro γ hγ
    exact ⟨(F.mark γ hγ).bad.support, (F.mark γ hγ).bad.agreement, (F.mark γ hγ).scalar_hits⟩

/-! ### Exact Incidence Capacity (`46352 * card ≤ 82414 * d + 46352`) -/

theorem section_capacity_raw {w Γ s} (h : Messages2283 w Γ s) (d : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    46366 * Γ.card ≤ 82424 * d + 46366 := by
  classical
  by_cases hm : Γ.card ≤ 1
  · omega
  let hits (γ : K) : Finset I := univ.filter fun i => (s γ).eval (node i) = w i
  let common : Finset I := univ.filter fun i => ∀ γ ∈ Γ, (s γ).eval (node i) = w i
  let nodes : Finset I := univ \ common
  have common_le (γ : K) (hγ : γ ∈ Γ) : common ⊆ hits γ := fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2 γ hγ⟩
  have hit_count (γ : K) (hγ : γ ∈ Γ) : 179720 ≤ (hits γ).card := by
    obtain ⟨T, hT, ht⟩ := h.hits γ hγ
    exact hT.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ht i hi⟩)
  have pair_count (a : K) (ha : a ∈ Γ) (b : K) (hb : b ∈ Γ) (hab : a ≠ b) :
      (hits a ∩ hits b).card ≤ 133354 := by
    let P := s a - s b
    have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (h.distinct ha hb eq)
    refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective
      P hp _ ?_).trans ((natDegree_sub_le _ _).trans (max_le (h.degree a ha) (h.degree b hb)))
    intro i hi
    rw [eval_sub, (mem_filter.mp (mem_inter.mp hi).1).2, (mem_filter.mp (mem_inter.mp hi).2).2,
      sub_self]
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < Γ.card)
  have hcommon : common.card ≤ 133354 :=
    (card_le_card (subset_inter (common_le a ha) (common_le b hb))).trans
      (pair_count a ha b hb hab)
  let x := 179720 - common.card
  let t := 133354 - common.card
  have ht : t = x - 46366 := by dsimp [t, x]; omega
  have hx : 46366 ≤ x := by dsimp [x]; omega
  have hnodes : nodes.card = x + 82424 := by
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
  have into_nodes (γ : K) (hγ : γ ∈ Γ) : T γ ⊆ nodes := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp ((hT γ hγ).1 hi)).2⟩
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
  exact incidence_arithmetic 82424 _ _ 46366 _ (by omega) (by decide) hx (by decide) sec first

theorem section_capacity {w Γ s} (h : Messages2283 w Γ s) (d : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    46352 * Γ.card ≤ 82414 * d + 46352 := by
  have hraw := section_capacity_raw h d hsection
  omega

theorem curve_capacity {w Γ s d} (h : Messages2283 w Γ s) (hc : CurveSections Γ s d) :
    46352 * Γ.card ≤ 82414 * d + 46352 :=
  section_capacity h d (fun i => hc (node i) (w i))

theorem curve_capacity_integral {w Γ s d} (h : Messages2283 w Γ s)
    (hc : CurveSections Γ s d) (hd : 0 < d) : Γ.card ≤ 2 * d := by
  have := curve_capacity h hc
  omega

theorem pieces_curve_capacity {w Γ s} (C : Pieces Γ) (h : Messages2283 w Γ s)
    (hc : C.curves s) : 46352 * C.union.card ≤ 82414 * C.total + 46352 * C.n := by
  classical
  have hc' (i : Fin C.n) := curve_capacity (h.mono (C.subset i)) (hc i)
  calc
    _ ≤ 46352 * ∑ i, (C.piece i).card :=
      Nat.mul_le_mul_left _ (by exact card_biUnion_le)
    _ = ∑ i, 46352 * (C.piece i).card := by rw [mul_sum]
    _ ≤ ∑ i : Fin C.n, (82414 * C.degree i + 46352) := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, sum_add_distrib, mul_sum, Nat.mul_comm]

theorem pieces_curve_capacity_integral {w Γ s} (C : Pieces Γ) (h : Messages2283 w Γ s)
    (hc : C.curves s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 2 * C.total := by
  classical
  have hc' (i : Fin C.n) := curve_capacity_integral (h.mono (C.subset i)) (hc i) (hd i)
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i : Fin C.n, 2 * C.degree i := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, mul_sum]

theorem surface_capacity {w Γ s d} (h : Messages2283 w Γ s)
    (hs : SurfaceSections Γ s d) (hd : 0 < d) : Γ.card ≤ 4 * d := by
  classical
  have hsection (i : I) (hi : ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) :
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ 2 * d := by
    obtain ⟨C, hC, hc, hpos, hdeg⟩ := hs (node i) (w i) hi
    have hH := h.mono (filter_subset (fun γ => (s γ).eval (node i) = w i) Γ)
    exact (card_le_card hC).trans ((pieces_curve_capacity_integral C hH hc hpos).trans
      (Nat.mul_le_mul_left 2 hdeg))
  have := section_capacity h (2 * d) hsection
  omega

theorem pieces_surface_capacity {w Γ s} (C : Pieces Γ) (h : Messages2283 w Γ s)
    (hc : C.surfaces s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 4 * C.total := by
  classical
  have hc' (i : Fin C.n) := surface_capacity (h.mono (C.subset i)) (hc i) (hd i)
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i : Fin C.n, 4 * C.degree i := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, mul_sum]

theorem nodeCapacity_count {w Γ s d} (h : Messages2283 w Γ s)
    (hc : K1_13_5.NodeCapacity w Γ s d) :
    46352 * Γ.card ≤ 82414 * d + 46352 := by
  classical
  obtain ⟨persistent, hp, hd⟩ := hc
  apply section_capacity h d
  intro i ⟨γ, hγ, hne⟩
  have hi : i ∉ persistent := fun hip => hne (hp i hip γ hγ)
  exact hd i hi

/-! ### Primary Bank at `(A = 179,720, D_bank = 133,365)` -/

def PrimaryRank71 (w : I → K) : Prop :=
  ∃ e : Fin sourceRank71 → Row 4, LinearIndependent Geom e ∧
    ∀ i, InBox (shape (e i)) ExpandedPrimary6970.primaryBox ∧
      TrueWeightLE71 (e i) primaryCutoff71 ∧
      ExpandedPrimary6970.JetsBounded (e i) ∧ Contact w (e i)

theorem primary_rank_71 (w : I → K) : PrimaryRank71 w :=
  ExpandedWidePrimary6970.primary_family agreement71 bankDegree71
    (by decide) (by decide) (by decide) w le_rfl

theorem hceil_71 : layerWidth71 * (Low6969Prices.layerNeed - 1) < sourceRank71 := by
  have hr : (∑ i : ExpandedTaper6970.BlockIndex, ExpandedTaper6970.debit i) ≤ 358677469259814 :=
    ExpandedTaper6970.rank_budget_of_certificates
      ExpandedPlateauSum6970.certified_plateau ExpandedTaper6970.exact_remainder_le
  let R := ExpandedWidePrimary6970.rankCharge
  have hR : R ≤ 358677469259814 := by simpa only [R, ExpandedWidePrimary6970.rankCharge_eq] using hr
  change 46358 * (21230822871131 - 1) < 95009677818887599340 - 262144 * R
  omega

def requiredOrder71 (T : ℕ) : ℕ :=
  (primaryCutoff71 - T) / layerWidth71 + 1

def BankRow71 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) ExpandedPrimary6970.primaryBox ∧ TrueWeightLE71 P T ∧
    ExpandedPrimary6970.JetsBounded P ∧ Contact w P

private def Bounded71 (Q : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (Q.coeff j).natDegree ≤ b + layerWidth71 * j

private theorem bounded71_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded71 F a) (hG : Bounded71 G b) : Bounded71 (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega

private theorem bounded71_C (f : Polynomial Geom) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded71 (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]

private theorem bounded71_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded71 (f i) (b i)) :
    Bounded71 (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded71_C (1 : Polynomial Geom) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded71_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded71_pow {f : Polynomial (Polynomial Geom)} {b : ℕ}
    (hf : Bounded71 f b) (n : ℕ) : Bounded71 (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded71_C (1 : Polynomial Geom) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded71_mul ih hf

private theorem line_degree_71 (P : Row 4) (S U : Polynomial Geom) (T : ℕ)
    (hP : TrueWeightLE71 P T) (hS : S.natDegree ≤ bankDegree71)
    (hU : U.natDegree ≤ agreement71 + 3) (j : ℕ) :
    ((line P S U).coeff j).natDegree ≤ T + layerWidth71 * j := by
  let b (i : Fin 4) : ℕ := bankDegree71 - i.val
  let F (i : Fin 4) : Polynomial (Polynomial Geom) :=
    Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i : Fin 4) : Bounded71 (F i) (b i) := by
    intro k
    have hs : (K1_13.jet S i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hS _)
    have hu : (K1_13.jet U i).natDegree ≤ b i + layerWidth71 := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi : i.val ≤ bankDegree71 := (Nat.le_of_lt_succ i.isLt).trans (by decide)
      have hwidth : agreement71 + 3 = layerWidth71 + bankDegree71 := by decide
      change agreement71 + 3 - i.val ≤ (bankDegree71 - i.val) + layerWidth71
      rw [hwidth, Nat.add_sub_assoc hi, Nat.add_comm layerWidth71]
    change ((Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) *
      Polynomial.X).coeff k).natDegree ≤ b i + layerWidth71 * k
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    by_cases h0 : k = 0
    · simpa [h0] using hs
    · by_cases h1 : k = 1
      · simpa [h1] using hu
      · simp [h0, h1]
  unfold line
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hterm := bounded71_mul (bounded71_C (P.coeff m) le_rfl)
    (bounded71_prod m.support (fun i => F i ^ m i) (fun i => b i * m i)
      (fun i _ => bounded71_pow (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)

theorem order_of_contact_71 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ primaryCutoff71)
    (hw : TrueWeightLE71 P T) (hc : Contact w P) {S : Polynomial Geom} (hS : S.natDegree ≤ bankDegree71)
    {H : Finset I} (hH : agreement71 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (requiredOrder71 T) := by
  classical
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  apply order_of_locator_lines P S (locator x A) (locator_monic x A).ne_zero
  intro V hV j hj
  let L := locator x A
  let U := L * V
  have hU : U.natDegree ≤ agreement71 + 3 :=
    natDegree_mul_le.trans (by rw [locator_natDegree, hA]; exact Nat.add_le_add_left hV _)
  let Q := line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - C (x i)) ^ 3000 ∣ Q.eval (C c) := by
    rw [show Q = line P S U from rfl, eval_line]
    apply hc
    have hL : L.eval (x i) = 0 := locator_eval_zero x A i hi
    have hU0 : U.eval (x i) = 0 := by simp [U, hL]
    simpa [x, eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp IRSProfile.domain.injective
  have hj' : j ≤ (primaryCutoff71 - T) / layerWidth71 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (primaryCutoff71 - T) layerWidth71
  rw [Nat.mul_comm _ layerWidth71] at hq
  have hjle : T + layerWidth71 * j ≤ primaryCutoff71 := by
    calc
      T + layerWidth71 * j ≤ T + layerWidth71 * ((primaryCutoff71 - T) / layerWidth71) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth71 hj') T
      _ ≤ T + (primaryCutoff71 - T) := Nat.add_le_add_left hq T
      _ = primaryCutoff71 := Nat.add_sub_of_le hT
  have hb := (line_degree_71 P S U T hw hS hU j).trans hjle
  have hdegree : (Q.coeff j).natDegree < 3000 * A.card := by
    rw [hA]
    exact hb.trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact line_contacts_zero Q A x hx 3000 hcontact j hdegree

private def jetWeight71 (m : JetExp) : ℕ :=
  m.sum (fun i a => (bankDegree71 - i.val) * a)

private theorem bankRow71_iff {w : I → K} {T : ℕ} {P : Row 4} :
    BankRow71 w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 4024 ∧
        m.sum (fun i a => i.val * a) ≤ 1679 ∧ m 3 ≤ 500 ∧
        (P.coeff m).natDegree + jetWeight71 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents) ∧
      Contact w P := by
  simp only [BankRow71, InBox, shape, indexDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_le_iff, Finset.sup_le_iff, TrueWeightLE71, ExpandedPrimary6970.JetsBounded,
    ExpandedPrimary6970.TrueWeightLE, jetWeight71]
  constructor
  · rintro ⟨⟨hb, hj, ht⟩, hT, hs, hc⟩
    exact ⟨fun m hm => ⟨hb m hm, hj m hm, ht m hm, hT m hm, hs m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2.1⟩,
      fun m hm => (h m hm).2.2.2.1, fun m hm => (h m hm).2.2.2.2, hc⟩

private def bankSub71 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | BankRow71 w T P}
  zero_mem' := by
    apply bankRow71_iff.mpr
    simp [Contact, atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow71_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow71_iff.mp hQ
    apply bankRow71_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds :
          m.sum (fun _ a => a) ≤ 4024 ∧ m.sum (fun i a => i.val * a) ≤ 1679 ∧
            m 3 ≤ 500 ∧ jetWeight71 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hQ m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
      obtain ⟨hb, hj, ht, hw, hjets⟩ := bounds
      refine ⟨hb, hj, ht, ?_, hjets⟩
      have hsum : ((P + Q).coeff m).natDegree ≤
          max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change ((P.coeff m) + (Q.coeff m)).natDegree ≤ _
        exact natDegree_add_le _ _
      have hdegree (R : Row 4) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight71 m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight71 m := by
        by_cases h : m ∈ R.support
        · have := hR h; omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz
            exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, natDegree_zero]
          exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2.1)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2.1)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval_apply, map_add, jetEval_apply, jetEval_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow71_iff.mp hP
    apply bankRow71_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_, hjets⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval S (c • P) = c • jetEval S P := (jetEval S).map_smul c P
      rw [jetEval_apply, jetEval_apply] at h
      rw [h]
      exact dvd_smul_poly _ _ c (hp i S hS)

private def wideCoeffArray71 (T : ℕ) :
    Row 4 →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row 4 →ₗ[Polynomial Geom] Polynomial Geom).restrictScalars Geom)

private instance finiteBank71 (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub71 w T) := by
  classical
  let f : bankSub71 w T →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
    (wideCoeffArray71 T).comp (bankSub71 w T).subtype
  have hzero (Q : bankSub71 w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    change BankRow71 w T P at hP
    apply Subtype.ext
    change P = 0
    apply MvPolynomial.ext
    intro m
    change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    let u : Fin 4 → Fin 4025 := fun i => ⟨m i, Nat.lt_succ_of_le <|
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
        (P.degreeOf_le_totalDegree i).trans hP.1.1⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h
  apply sub_eq_zero.mp
  have hz := f.map_sub P Q
  rw [h, sub_self] at hz
  exact hzero (P - Q) hz

private def bankEval71 (w : I → K) (x : Geom) (T : ℕ) : bankSub71 w T →ₗ[Geom] Symbol :=
  (symbolLinear x).comp (bankSub71 w T).subtype

private theorem mul_cutoff_iff_71 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) (P : Row 4) :
    BankRow71 w (T + 1) (MvPolynomial.C (linearFactor x) * P) ↔ BankRow71 w T P := by
  rw [bankRow71_iff, bankRow71_iff, support_linear_mul]
  apply and_congr
  · refine forall_congr' fun m => forall_congr' fun hm => ?_
    rw [MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x)
      (MvPolynomial.mem_support_iff.mp hm), linearFactor_degree]
    constructor <;> rintro ⟨hb, hj, ht, hw, hJets⟩ <;>
      exact ⟨hb, hj, ht, by omega, hJets⟩
  · simp only [Contact, atJet, map_mul, MvPolynomial.eval_C]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro S
    apply forall_congr'
    intro hS
    generalize (3000 : ℕ) = m
    have hc : IsCoprime (linearFactor (embed (node i))) (linearFactor x) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx i).symm).isUnit
    have hd : IsCoprime (linearFactor (embed (node i)) ^ m) (linearFactor x) := hc.pow_left
    exact hd.dvd_mul_left_iff

private theorem zero_cutoff_kernel_71 (w : I → K) (x : Geom) :
    LinearMap.ker (bankEval71 w x 0) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro P hP
  change symbolAt x P.val = 0 at hP
  obtain ⟨Q, hQ⟩ := divide_specialization P.val x hP
  have hp : TrueWeightLE71 P.val 0 := P.property.2.1
  apply Subtype.ext
  change P.val = 0
  rw [← hQ]
  suffices Q = 0 by simp [this]
  apply MvPolynomial.ext
  intro m
  change _ = 0
  by_contra hnz
  have hm : m ∈ P.val.support := by
    rw [← hQ, support_linear_mul]
    exact MvPolynomial.mem_support_iff.mpr hnz
  have h := hp m hm
  rw [← hQ, MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x) hnz,
    linearFactor_degree] at h
  omega

private theorem kernel_finrank_71 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval71 w x (T + 1))) =
      Module.finrank Geom (bankSub71 w T) := by
  let L : bankSub71 w T →ₗ[Geom] (LinearMap.ker (bankEval71 w x (T + 1))) :=
    LinearMap.codRestrict _ (LinearMap.codRestrict (bankSub71 w (T + 1))
      ((LinearMap.mulLeft Geom (MvPolynomial.C (linearFactor x))).comp (bankSub71 w T).subtype)
      (fun P => (mul_cutoff_iff_71 w x hx T P.val).mpr P.property)) (fun P => by
        rw [LinearMap.mem_ker]
        simp only [bankEval71, LinearMap.comp_apply, Submodule.subtype_apply,
          LinearMap.codRestrict_apply, LinearMap.mulLeft_apply]
        change symbolAt x (MvPolynomial.C (linearFactor x) * P.val) = 0
        have h0 : symbolAt x (MvPolynomial.C (linearFactor x)) = 0 := by
          simp only [symbolAt, linearFactor, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
        rw [RingHom.map_mul, h0, zero_mul])
  have hL : Function.Bijective L := by
    have hnz : (MvPolynomial.C (linearFactor x) : Row 4) ≠ 0 := by
      simpa only [ne_eq, MvPolynomial.C_eq_zero] using linearFactor_ne x
    constructor
    · intro P Q h
      apply Subtype.ext
      have heq := congrArg (fun V : LinearMap.ker (bankEval71 w x (T + 1)) => V.val.val) h
      change MvPolynomial.C (linearFactor x) * P.val = MvPolynomial.C (linearFactor x) * Q.val at heq
      exact mul_left_cancel₀ hnz heq
    · intro P
      have h : symbolAt x P.val.val = 0 := LinearMap.mem_ker.mp P.property
      obtain ⟨Q, hQ⟩ := divide_specialization P.val.val x h
      have hmem : BankRow71 w (T + 1) (MvPolynomial.C (linearFactor x) * Q) := by
        rw [hQ]
        exact P.val.property
      refine ⟨⟨Q, (mul_cutoff_iff_71 w x hx T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm

theorem symbol_families_71 (w : I → K) (x : Geom) (hr : PrimaryRank71 w)
    (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, sourceRank71 ≤ ∑ T ∈ Finset.range (primaryCutoff71 + 1), r T ∧
      ∀ T ≤ primaryCutoff71, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow71 w T (e i)) ∧
        LinearIndependent Geom (fun i => symbolAt x (e i)) := by
  classical
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval71 w x T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub71 w T) =
        ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub71 w 0) (V₂ := Symbol) (bankEval71 w x 0)
        rw [zero_cutoff_kernel_71, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub71 w (T + 1)) (V₂ := Symbol) (bankEval71 w x (T + 1))
        rw [kernel_finrank_71 w x hx, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]
        exact h.symm
    obtain ⟨e, he, hmem⟩ := hr
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub71 w primaryCutoff71)) :=
      LinearIndependent.of_comp (bankSub71 w primaryCutoff71).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval71 w x T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval71 w x T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

/-! ### Bank Availability, `LayerBudget`, and `bank_layers_71` -/

theorem cap_active_71 {P : Row 4} (h : ExpandedPrimary6970.JetsBounded P) :
    Final50Price.ActiveFits P 5192 := by
  intro m hm
  obtain ⟨hB, _, _, hD⟩ := h m hm
  change m.weight K1_13_2_2.gradeWeight ≤ 4024 at hB
  change m 1 + m 2 + m 3 ≤ ExpandedTaper6970.cap (m.weight K1_13_2_2.gradeWeight) at hD
  rw [TaperColumns.sumGrade] at hB hD
  unfold ExpandedTaper6970.cap at hD
  split at hD <;> omega

theorem trueWeight71_to_70 {P : Row 4} {T : ℕ} (hb : InBox (shape P) ExpandedPrimary6970.primaryBox)
    (hw : TrueWeightLE71 P T) (hT : T ≤ 539137687) :
    Low6969Prices.TrueWeightLE P Low6969Prices.primaryCutoff := by
  intro m hm
  have h1 := hw m hm
  have hdeg : m.sum (fun _ a => a) ≤ 4024 := by
    have := hb.1
    change P.totalDegree ≤ 4024 at this
    exact (Finset.le_sup hm).trans this
  have hdiff : m.sum (fun i a => (Low6969Prices.physicalDegree - i.val) * a) ≤
      m.sum (fun i a => (bankDegree71 - i.val) * a) + 13 * m.sum (fun _ a => a) := by
    rw [Finsupp.mul_sum, ← Finsupp.sum_add]
    apply Finsupp.sum_le_sum
    intro i _
    have hi : i.val < 4 := i.isLt
    change (133378 - i.val) * m i ≤ (133365 - i.val) * m i + 13 * m i
    have : 133378 - i.val = (133365 - i.val) + 13 := by omega
    rw [this, Nat.add_mul]
  change (P.coeff m).natDegree + m.sum (fun i a => (Low6969Prices.physicalDegree - i.val) * a) ≤
    3000 * 179730 - 1
  change (P.coeff m).natDegree + m.sum (fun i a => (bankDegree71 - i.val) * a) ≤ T at h1
  omega

/-- Availability of a factor `f` in the `A = 179,720, D_bank = 133,365` primary bank. -/
def availability71 (w : I → K) (f : Row 4) : ℕ :=
  sSup {l : ℕ | ∃ T ≤ primaryCutoff71, ∃ P, BankRow71 w T P ∧ l ≤ requiredOrder71 T ∧
    ¬ f ^ (requiredOrder71 T + 1 - l) ∣ P}

private theorem avail_bdd (w : I → K) (f : Row 4) :
    BddAbove {l : ℕ | ∃ T ≤ primaryCutoff71, ∃ P, BankRow71 w T P ∧ l ≤ requiredOrder71 T ∧
      ¬ f ^ (requiredOrder71 T + 1 - l) ∣ P} := by
  refine ⟨primaryCutoff71 / layerWidth71 + 1, ?_⟩
  rintro l ⟨T, hT, _, _, hl, _⟩
  exact hl.trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le primaryCutoff71 T)) 1)

theorem available71 {w : I → K} (f : Row 4) {T : ℕ} (hT : T ≤ primaryCutoff71)
    (P : Row 4) (hP : BankRow71 w T P) :
    f ^ (requiredOrder71 T - availability71 w f) ∣ P := by
  by_cases h : requiredOrder71 T ≤ availability71 w f
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]; exact one_dvd P
  · by_contra hnd
    let l := availability71 w f + 1
    have hl : l ≤ requiredOrder71 T := by omega
    have hmem : l ∈ {l : ℕ | ∃ T ≤ primaryCutoff71, ∃ P, BankRow71 w T P ∧
        l ≤ requiredOrder71 T ∧ ¬ f ^ (requiredOrder71 T + 1 - l) ∣ P} :=
      ⟨T, hT, P, hP, hl, by simpa [l, Nat.add_sub_add_right] using hnd⟩
    have hle : availability71 w f + 1 ≤ availability71 w f := le_csSup (avail_bdd w f) hmem
    omega

theorem extremal71 {w : I → K} {f : Row 4} (hpos : 0 < availability71 w f) :
    ∃ T ≤ primaryCutoff71, ∃ P, BankRow71 w T P ∧ availability71 w f ≤ requiredOrder71 T ∧
      ∃ a ≤ requiredOrder71 T - availability71 w f, f ^ a ∣ P ∧ ¬ f ^ (a + 1) ∣ P := by
  classical
  have hne : {l : ℕ | ∃ T ≤ primaryCutoff71, ∃ P, BankRow71 w T P ∧ l ≤ requiredOrder71 T ∧
      ¬ f ^ (requiredOrder71 T + 1 - l) ∣ P}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [availability71, hemp] at hpos
  have hmem := Nat.sSup_mem hne (avail_bdd w f)
  obtain ⟨T, hT, P, hP, hl, hnd⟩ := hmem
  have hex : ∃ n, ¬ f ^ n ∣ P := ⟨requiredOrder71 T + 1 - availability71 w f, hnd⟩
  let n := Nat.find hex
  have hn_nd : ¬ f ^ n ∣ P := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra hz
    have : n = 0 := by omega
    rw [this, pow_zero] at hn_nd
    exact hn_nd (one_dvd P)
  have hn_le : n ≤ requiredOrder71 T + 1 - availability71 w f := Nat.find_min' hex hnd
  let a := n - 1
  have ha_dvd : f ^ a ∣ P := by
    by_contra hbad
    exact Nat.find_min hex (by omega : a < n) hbad
  refine ⟨T, hT, P, hP, hl, a, by omega, ha_dvd, ?_⟩
  rwa [show a + 1 = n by omega]

theorem layer_budget_71 {w Γ s} (hm : Messages2283 w Γ s)
    {n : ℕ} (f : Fin n → Row 4)
    (hirr : ∀ i, Irreducible (f i)) (hdiff : ∀ i j, i ≠ j → ¬ Associated (f i) (f j)) :
    Height2307Inventory.LayerBudget (fun i => shape (f i)) (fun i => availability71 w (f i)) := by
  classical
  let l (i : Fin n) := availability71 w (f i)
  obtain ⟨x, hx, hsup⟩ := exists_fresh f
  obtain ⟨r, hrank, hfamilies⟩ := symbol_families_71 w x (primary_rank_71 w) hx
  have hnz : ∀ i, symbolAt x (f i) ≠ 0 := by
    intro i hz
    have hzero := hsup i
    rw [hz, MvPolynomial.support_zero, eq_comm, MvPolynomial.support_eq_empty] at hzero
    exact (hirr i).ne_zero hzero
  let cost (k : ℕ) := Height2307Cofactor.remaining (∑ i, (k + 1 - l i) * (shape (f i)).b)
    (∑ i, (k + 1 - l i) * (shape (f i)).j)
  have hcost (T : ℕ) (hT : T ≤ primaryCutoff71) : r T ≤ cost ((primaryCutoff71 - T) / layerWidth71) := by
    obtain ⟨e, he, hei⟩ := hfamilies T hT
    let a (i : Fin n) := requiredOrder71 T - l i
    let product := ∏ i, symbolAt x (f i) ^ a i
    have hproduct : product ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hnz i)
    have hdiv (i : Fin (r T)) : (∏ j, f j ^ a j) ∣ e i := by
      apply Fintype.prod_dvd_of_isRelPrime
      · intro j k hjk
        exact ((hirr j).isRelPrime_iff_not_dvd.mpr
          (fun h => hdiff j k hjk ((hirr j).associated_of_dvd (hirr k) h))).pow
      · intro j
        exact available71 (f j) hT _ (he i)
    have weight_pow (wgt : Fin 4 → ℕ) (i : Fin n) (k : ℕ) :
        MvPolynomial.weightedTotalDegree wgt (symbolAt x (f i) ^ k) =
          k * MvPolynomial.weightedTotalDegree wgt (symbolAt x (f i)) := by
      induction k with
      | zero => rw [pow_zero, zero_mul, ← MvPolynomial.C_1, MvPolynomial.weightedTotalDegree_C]
      | succ k ih =>
        rw [pow_succ, MvPolynomial.weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (hnz i)) (hnz i),
          ih, Nat.succ_mul]
    have wd (wgt : Fin 4 → ℕ) : MvPolynomial.weightedTotalDegree wgt product =
        ∑ i, a i * MvPolynomial.weightedTotalDegree wgt (symbolAt x (f i)) := by
      unfold product
      rw [MvPolynomial.weightedTotalDegree_prod wgt Finset.univ _ fun i _ => pow_ne_zero _ (hnz i)]
      exact Finset.sum_congr rfl fun i _ => weight_pow wgt i (a i)
    have hb (i : Fin n) : (symbolAt x (f i)).totalDegree = (shape (f i)).b := by
      change (symbolAt x (f i)).totalDegree = (f i).totalDegree
      unfold MvPolynomial.totalDegree
      rw [hsup]
    have hj (i : Fin n) : MvPolynomial.weightedTotalDegree oldWeight (symbolAt x (f i)) =
        (shape (f i)).j := by
      change MvPolynomial.weightedTotalDegree Fin.val (symbolAt x (f i)) = indexDegree (f i)
      rw [K1_13_1.indexDegree_eq]
      unfold MvPolynomial.weightedTotalDegree
      rw [hsup]
    have hbP : product.totalDegree = ∑ i, a i * (shape (f i)).b := by
      simpa only [MvPolynomial.weightedTotalDegree_one, hb] using wd (1 : Fin 4 → ℕ)
    have hjP : MvPolynomial.weightedTotalDegree oldWeight product =
        ∑ i, a i * (shape (f i)).j := by rw [wd]; simp only [hj]
    have hsupport (i : Fin (r T)) (m : JetExp) (hm : m ∈ (symbolAt x (e i)).support) :
        m ∈ ExpandedColumns6970.jetExponents := (he i).2.2.1 m (MvPolynomial.support_map_subset _ _ hm)
    exact Height2307Cofactor.rank product hproduct hbP hjP (fun i => symbolAt x (e i)) hei
      hsupport (fun i => by simpa only [product, map_prod, map_pow] using map_dvd (symbolAt x) (hdiv i))
  have hsum := hrank.trans ((Finset.sum_le_sum fun T hT =>
    hcost T (Nat.le_of_lt_succ (Finset.mem_range.mp hT))).trans
    (sum_by_layer primaryCutoff71 layerWidth71 (by decide) cost))
  have hsub : Finset.range layerCount71 ⊆ Finset.range Height2307Inventory.layerCount :=
    Finset.range_mono (by decide : layerCount71 ≤ Height2307Inventory.layerCount)
  have hmono : ∑ k ∈ Finset.range layerCount71, cost k ≤
      ∑ k ∈ Finset.range Height2307Inventory.layerCount, cost k :=
    Finset.sum_le_sum_of_subset hsub
  change Low6969Prices.layerNeed ≤ ∑ k ∈ Finset.range Height2307Inventory.layerCount, cost k
  by_contra! small
  have cap : (∑ k ∈ Finset.range layerCount71, cost k) ≤ Low6969Prices.layerNeed - 1 := by omega
  exact (not_lt_of_ge (hsum.trans (Nat.mul_le_mul_left layerWidth71 cap))) hceil_71

theorem bank_layers_71 {w Γ s} (hm : Messages2283 w Γ s)
    (surfaces : Finset (Ideal GeoJets))
    (hp : ∀ P ∈ surfaces, Low6969SharedPersistent.Persistent Γ s P) :
    Low6969Prices.layerNeed ≤
      ∑ i ∈ Finset.range (1 + Low6969Prices.primaryCutoff / Low6969Prices.layerWidth),
        Module.finrank GenericField (Low6969SharedShapeRank.contactSpace surfaces (i + 1)) := by
  obtain ⟨x, hx, _⟩ := exists_fresh (fun _ : Fin 0 => (0 : Row 4))
  obtain ⟨r, hr, hbank⟩ := symbol_families_71 w x (primary_rank_71 w) hx
  let cost (i : ℕ) :=
    Module.finrank GenericField (Low6969SharedShapeRank.contactSpace surfaces (i + 1))
  have hcost : ∀ T ≤ primaryCutoff71, r T ≤ cost ((primaryCutoff71 - T) / layerWidth71) := by
    intro T hT
    obtain ⟨e, he, hli⟩ := hbank T hT
    let V := Low6969SharedShapeRank.contactSpace surfaces (requiredOrder71 T)
    letI : Module.Finite GenericField V :=
      @FiniteDimensional.finiteDimensional_submodule GenericField ↥Low6969SharedShapeRank.ambient
        inferInstance inferInstance inferInstance inferInstance V
    let u (i : Fin (r T)) : V := ⟨
      ⟨Low6969SharedRational.toFraction (e i),
        fun m hm => (he i).2.2.1 m (Low6969SharedRational.support_fraction (e i) ▸ hm)⟩,
      fun P hP a ha => by
        rw [Low6969SharedRational.fraction_geometric]
        apply Low6969SharedPersistent.derivative_mem (hp P hP) (he i).1 _ a ha
        intro γ hγ
        obtain ⟨H, hH, hhits⟩ := hm.hits γ hγ
        exact order_of_contact_71 w (e i) hT (he i).2.1 (he i).2.2.2
          (Polynomial.natDegree_map_le.trans (hm.degree_le_bank hγ)) hH
          (fun i hi => by rw [Polynomial.eval_map, Polynomial.eval₂_hom, hhits i hi])⟩
    have hu : LinearIndependent GenericField u :=
      (Low6969SharedRational.independent_fraction x e hli).of_comp
        (Low6969SharedShapeRank.ambient.subtype.comp V.subtype)
    have hcard := hu.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact hcard
  have hsum : sourceRank71 ≤ layerWidth71 * ∑ i ∈ Finset.range layerCount71, cost i :=
    hr.trans ((Finset.sum_le_sum fun i hi => hcost i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
      (sum_by_layer primaryCutoff71 layerWidth71 (by decide) cost))
  have hsub : Finset.range layerCount71 ⊆
      Finset.range (1 + Low6969Prices.primaryCutoff / Low6969Prices.layerWidth) :=
    Finset.range_mono (by decide)
  have hmono : ∑ i ∈ Finset.range layerCount71, cost i ≤
      ∑ i ∈ Finset.range (1 + Low6969Prices.primaryCutoff / Low6969Prices.layerWidth), cost i :=
    Finset.sum_le_sum_of_subset hsub
  by_contra! hsmall
  have hcap : (∑ i ∈ Finset.range layerCount71, cost i) ≤ Low6969Prices.layerNeed - 1 := by
    dsimp only [cost] at hmono ⊢
    omega
  exact (not_le_of_gt hceil_71) (hsum.trans (Nat.mul_le_mul_left _ hcap))

end
end Koala6971.Low2283Base
