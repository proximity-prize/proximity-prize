import ProximityPrize.SubmissionLower.Z6969Pack0837
import ProximityPrize.SubmissionLower.Z6970H2307SlopeShape
import ProximityPrize.SubmissionLower.Z6970H2307Inventory
import ProximityPrize.SubmissionLower.Z6969Pack0850
import ProximityPrize.SubmissionLower.Z6970H2307LeadingBase
import ProximityPrize.SubmissionLower.Z6970ExpandedHceilH2307Actual
import ProximityPrize.SubmissionLower.Low6974Below2255Anchor

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Low-Window Base Incidence, Primary Bank, Scaling, and `SmallFactor74` for `A = 179,691`, `M.overhead ≤ 2255`

Establishes:
1. `Messages2255` (`degree ≤ 133,326`, `hits ≥ 179,691`), raw incidence
   `46365 * Γ.card ≤ 82453 * d + 46365`, and exact scaled incidence
   `scaleDen * Γ.card ≤ 82453 * (82414 * d + 46352)` where
   `scaleDen = 46365 * 82414 = 3,820,713,040` and `scaleNum = 82453 * 46352 = 3,821,397,936`.
2. `PrimaryRank74`: invokes PR #714's `ExpandedWidePrimary6970.primary_family 179691 133326`,
   deriving `46368 * (Low6969Prices.layerNeed - 1) < sourceRank74` (`+211.6T` slack).
3. `SmallFactor74` (`anchorCutoff74 = 19,233,357`), `CutInput2255` (`weightCutoff74 = 539,251,887`),
   `lower_of_anchor_2255`, `fat_smallFactor_of_div`, `layer_budget_74`, and `bank_layers_2255`.
-/

namespace Koala6974.Low2255Base

noncomputable section

open Polynomial Finset
open P3 (I K node)
open K1_13 (Geom embed extend Row Shape shape InBox Contact atJet OrderAt indexDegree OnFactor ceilDiv)
open K1_13_2_2 (JetExp oldWeight)
open K1_13_3 (Symbol symbolAt)
open K1_13_3_1 (line eval_line line_contacts_zero order_of_locator_lines)
open K1_13_6 (GeoJets GenericField CurveSections SurfaceSections Pieces)
open K1_14_6 (occupancy)
open P0_10 (incidence_arithmetic)
open P0_9_3 (exists_fresh sum_by_layer jetEval jetEval_apply dvd_smul_poly symbolLinear
  linearFactor linearFactor_ne linearFactor_degree divide_specialization support_linear_mul)
open Low6969Prices (TrueWeightLE primaryBox primaryCutoff physicalDegree fullCap ActiveFits)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators Polynomial

abbrev agreement74 : ℕ := 179691
abbrev bankDegree74 : ℕ := 133326
abbrev primaryCutoff74 : ℕ := 3000 * agreement74 - 1
abbrev sourceRank74 : ℕ := ExpandedWidePrimary6970.sourceRank agreement74 bankDegree74
abbrev layerWidth74 : ℕ := agreement74 - bankDegree74 + 3
abbrev layerCount74 : ℕ := 1 + primaryCutoff74 / layerWidth74
abbrev TrueWeightLE74 {n : ℕ} (P : Row n) (T : ℕ) :=
  ExpandedPrimary6970.TrueWeightLE bankDegree74 P T

abbrev physicalDegree2255 : ℕ := 133326
abbrev anchorCutoff74 : ℕ := 19234432
abbrev weightCutoff74 : ℕ := 539282247
abbrev scaleDen : ℕ := 46365 * 82414
abbrev scaleNum : ℕ := 82453 * 46352

def SmallFactor74 (f : Row 4) : Prop :=
  Irreducible f ∧ 0 < (shape f).t ∧ InBox (shape f) (fullCap 16) ∧ TrueWeightLE f anchorCutoff74

structure CutInput2255 (Γ : Finset K) (s : K → Polynomial K) (f Q : Row 4) (l : ℕ) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree
  small : SmallFactor74 f
  onFactor : ∀ γ ∈ Γ, OnFactor f (extend (s γ))
  positive : 0 < l
  proper : ¬ f ∣ Q
  box : InBox (shape Q) primaryBox
  weight : TrueWeightLE Q weightCutoff74
  order : ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) l

/-- Case-A proper cut with the widened old-weight cutoff `weightCutoff74` (WS3 refactor:
replaces `Low6969Prices.ProperCut`, whose `primaryCutoff = 539,189,999` is unreachable at
`A = 179,691`). -/
abbrev ProperCut74 (f : Row 4) (Γ : Finset K) (s : K → Polynomial K) (l : ℕ) : Prop :=
  ∃ Q : Row 4, (¬ f ∣ Q) ∧ InBox (shape Q) primaryBox ∧
    TrueWeightLE Q weightCutoff74 ∧ ActiveFits Q 5192 ∧
    ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) l

structure Messages2255 (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree2255
  hits : ∀ γ ∈ Γ, ∃ T : Finset I, agreement74 ≤ T.card ∧
    ∀ i ∈ T, (s γ).eval (node i) = w i

theorem Messages2255.mono {w Γ s} (h : Messages2255 w Γ s) {C : Finset K} (sub : C ⊆ Γ) :
    Messages2255 w C s :=
  ⟨h.distinct.mono sub, fun γ hγ => h.degree γ (sub hγ), fun γ hγ => h.hits γ (sub hγ)⟩

theorem Messages2255.degree_le_bank {w Γ s} (h : Messages2255 w Γ s) {γ} (hγ : γ ∈ Γ) :
    (s γ).natDegree ≤ bankDegree74 :=
  h.degree γ hγ

theorem Messages2255.degree_le_70 {w Γ s} (h : Messages2255 w Γ s) {γ} (hγ : γ ∈ Γ) :
    (s γ).natDegree ≤ physicalDegree :=
  (h.degree γ hγ).trans (by decide)

theorem messages_of_family {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179691 M Γ) (hi : M.overhead ≤ 2255) :
    Messages2255 M.word Γ F.scalar := by
  refine ⟨F.distinct, ?_, ?_⟩
  · intro γ hγ
    rcases (F.mark γ hγ).scalar_degree with z | h
    · simp [z]
    · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at h
      dsimp only [physicalDegree2255]
      omega
  · intro γ hγ
    exact ⟨(F.mark γ hγ).bad.support, (F.mark γ hγ).bad.agreement, (F.mark γ hγ).scalar_hits⟩

/-! ### Exact Incidence and `scaleDen / scaleNum` Transfer Lemmas -/

theorem section_capacity_raw {w Γ s} (h : Messages2255 w Γ s) (d : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    46365 * Γ.card ≤ 82453 * d + 46365 := by
  classical
  by_cases hm : Γ.card ≤ 1
  · omega
  let hits (γ : K) : Finset I := univ.filter fun i => (s γ).eval (node i) = w i
  let common : Finset I := univ.filter fun i => ∀ γ ∈ Γ, (s γ).eval (node i) = w i
  let nodes : Finset I := univ \ common
  have common_le (γ : K) (hγ : γ ∈ Γ) : common ⊆ hits γ := fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2 γ hγ⟩
  have hit_count (γ : K) (hγ : γ ∈ Γ) : 179691 ≤ (hits γ).card := by
    obtain ⟨T, hT, ht⟩ := h.hits γ hγ
    exact hT.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ht i hi⟩)
  have pair_count (a : K) (ha : a ∈ Γ) (b : K) (hb : b ∈ Γ) (hab : a ≠ b) :
      (hits a ∩ hits b).card ≤ 133326 := by
    let P := s a - s b
    have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (h.distinct ha hb eq)
    refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective
      P hp _ ?_).trans ((natDegree_sub_le _ _).trans (max_le (h.degree a ha) (h.degree b hb)))
    intro i hi
    rw [eval_sub, (mem_filter.mp (mem_inter.mp hi).1).2, (mem_filter.mp (mem_inter.mp hi).2).2,
      sub_self]
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < Γ.card)
  have hcommon : common.card ≤ 133326 :=
    (card_le_card (subset_inter (common_le a ha) (common_le b hb))).trans
      (pair_count a ha b hb hab)
  let x := 179691 - common.card
  let t := 133326 - common.card
  have ht : t = x - 46365 := by dsimp [t, x]; omega
  have hx : 46365 ≤ x := by dsimp [x]; omega
  have hnodes : nodes.card = x + 82453 := by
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
  exact incidence_arithmetic 82453 _ _ 46365 _ (by omega) (by decide) hx (by decide) sec first

theorem section_capacity_scaled {w Γ s} (h : Messages2255 w Γ s) (d : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    scaleDen * Γ.card ≤ 82453 * (82414 * d + 46352) := by
  have hraw := section_capacity_raw h d hsection
  dsimp only [scaleDen]
  omega

theorem curve_capacity_scaled {w Γ s d} (h : Messages2255 w Γ s) (hc : CurveSections Γ s d) :
    scaleDen * Γ.card ≤ 82453 * (82414 * d + 46352) :=
  section_capacity_scaled h d (fun i => hc (node i) (w i))

theorem curve_capacity_integral {w Γ s d} (h : Messages2255 w Γ s)
    (hc : CurveSections Γ s d) (hd : 0 < d) : Γ.card ≤ 2 * d := by
  have := section_capacity_raw h d (fun i => hc (node i) (w i))
  omega

theorem pieces_curve_capacity_scaled {w Γ s} (C : Pieces Γ) (h : Messages2255 w Γ s)
    (hc : C.curves s) : scaleDen * C.union.card ≤ 82453 * (82414 * C.total + 46352 * C.n) := by
  classical
  have hc' (i : Fin C.n) := curve_capacity_scaled (h.mono (C.subset i)) (hc i)
  calc
    scaleDen * C.union.card ≤ scaleDen * ∑ i, (C.piece i).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i, scaleDen * (C.piece i).card := by rw [mul_sum]
    _ ≤ ∑ i : Fin C.n, 82453 * (82414 * C.degree i + 46352) := sum_le_sum fun i _ => hc' i
    _ = 82453 * ∑ i : Fin C.n, (82414 * C.degree i + 46352) := by rw [← mul_sum]
    _ = _ := by simp [Pieces.total, sum_add_distrib, mul_sum, Nat.mul_comm]

theorem pieces_curve_capacity_integral {w Γ s} (C : Pieces Γ) (h : Messages2255 w Γ s)
    (hc : C.curves s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 2 * C.total := by
  classical
  have hc' (i : Fin C.n) := curve_capacity_integral (h.mono (C.subset i)) (hc i) (hd i)
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i : Fin C.n, 2 * C.degree i := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, mul_sum]

theorem surface_capacity {w Γ s d} (h : Messages2255 w Γ s)
    (hs : SurfaceSections Γ s d) (hd : 0 < d) : Γ.card ≤ 4 * d := by
  classical
  have hsection (i : I) (hi : ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) :
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ 2 * d := by
    obtain ⟨C, hC, hc, hpos, hdeg⟩ := hs (node i) (w i) hi
    have hH := h.mono (filter_subset (fun γ => (s γ).eval (node i) = w i) Γ)
    exact (card_le_card hC).trans ((pieces_curve_capacity_integral C hH hc hpos).trans
      (Nat.mul_le_mul_left 2 hdeg))
  have := section_capacity_raw h (2 * d) hsection
  omega

theorem pieces_surface_capacity {w Γ s} (C : Pieces Γ) (h : Messages2255 w Γ s)
    (hc : C.surfaces s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 4 * C.total := by
  classical
  have hc' (i : Fin C.n) := surface_capacity (h.mono (C.subset i)) (hc i) (hd i)
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i : Fin C.n, 4 * C.degree i := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, mul_sum]

theorem nodeCapacity_count_scaled {w Γ s d} (h : Messages2255 w Γ s)
    (hc : K1_13_5.NodeCapacity w Γ s d) :
    scaleDen * Γ.card ≤ 82453 * (82414 * d + 46352) := by
  classical
  obtain ⟨persistent, hp, hd⟩ := hc
  apply section_capacity_scaled h d
  intro i ⟨γ, hγ, hne⟩
  have hi : i ∉ persistent := fun hip => hne (hp i hip γ hγ)
  exact hd i hi

theorem scale_le_of_le {a b : ℕ} (h : a ≤ b) : scaleDen * a ≤ scaleNum * b := by
  have hdn : scaleDen ≤ scaleNum := by decide
  exact Nat.mul_le_mul hdn h

theorem scale_of_mul_46352 {a b : ℕ} (h : scaleDen * a ≤ 82453 * b) :
    ∀ c, b ≤ 46352 * c → scaleDen * a ≤ scaleNum * c := by
  intro c hc
  calc
    scaleDen * a ≤ 82453 * b := h
    _ ≤ 82453 * (46352 * c) := Nat.mul_le_mul_left 82453 hc
    _ = scaleNum * c := by dsimp only [scaleNum]; ring

theorem scale_ceilDiv {k a R : ℕ} (hk : 0 < k) (h : k * (scaleDen * a) ≤ 82453 * R) :
    scaleDen * a ≤ scaleNum * ceilDiv R (k * 46352) := by
  have hden : 0 < k * 46352 := Nat.mul_pos hk (by decide)
  have hceil : R ≤ (k * 46352) * ceilDiv R (k * 46352) := by
    unfold ceilDiv
    have hq := Nat.div_add_mod (R + k * 46352 - 1) (k * 46352)
    have hm := Nat.mod_lt (R + k * 46352 - 1) hden
    omega
  have hmul : k * (scaleDen * a) ≤ k * (scaleNum * ceilDiv R (k * 46352)) := by
    calc
      k * (scaleDen * a) ≤ 82453 * R := h
      _ ≤ 82453 * ((k * 46352) * ceilDiv R (k * 46352)) := Nat.mul_le_mul_left 82453 hceil
      _ = k * (scaleNum * ceilDiv R (k * 46352)) := by dsimp only [scaleNum]; ring
  exact Nat.le_of_mul_le_mul_left hmul hk

theorem scale_ceilDiv_plain {k a R : ℕ} (hk : 0 < k) (h : k * (scaleDen * a) ≤ scaleNum * R) :
    scaleDen * a ≤ scaleNum * ceilDiv R k := by
  have hceil : R ≤ k * ceilDiv R k := by
    unfold ceilDiv
    have hq := Nat.div_add_mod (R + k - 1) k
    have hm := Nat.mod_lt (R + k - 1) hk
    omega
  have hmul : k * (scaleDen * a) ≤ k * (scaleNum * ceilDiv R k) := by
    calc
      k * (scaleDen * a) ≤ scaleNum * R := h
      _ ≤ scaleNum * (k * ceilDiv R k) := Nat.mul_le_mul_left scaleNum hceil
      _ = k * (scaleNum * ceilDiv R k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hk

/-! ### `SmallFactor74`, `LowerRow71`, and `SmallFactor` Upgrade for Fat Factors (`b ≤ 60`) -/

theorem factor_small_74 {P f : Row 4} (hP : P ≠ 0) (hbox : InBox (shape P) ⟨143, 60, 16⟩)
    (hw : TrueWeightLE P anchorCutoff74) (hf : Irreducible f) (ht : 0 < (shape f).t)
    (hd : f ∣ P) : SmallFactor74 f := by
  refine ⟨hf, ht, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h := MvPolynomial.weightedTotalDegree_le_of_dvd (1 : Fin 4 → ℕ) hd hP
    rw [MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one] at h
    exact h.trans hbox.1
  · have h := MvPolynomial.weightedTotalDegree_le_of_dvd (fun i => i.val) hd hP
    rw [← K1_13_1.indexDegree_eq, ← K1_13_1.indexDegree_eq] at h
    exact h.trans hbox.2.1
  · have h := MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (3 : Fin 4) 1) hd hP
    simp only [MvPolynomial.weightedTotalDegree_piSingle] at h
    exact h.trans hbox.2.2
  · let e := MvPolynomial.optionEquivRight Geom (Fin 4)
    have hd' : e.symm f ∣ e.symm P := _root_.map_dvd e.symm hd
    have hP' : e.symm P ≠ 0 := fun h => hP (e.symm.injective (h.trans (map_zero _).symm))
    exact (LowProfile6969.trueWeight_iff f).mpr
      ((MvPolynomial.weightedTotalDegree_le_of_dvd _ hd' hP').trans
        ((LowProfile6969.trueWeight_iff P).mp hw))

private theorem anchorLead_term_exact (P : Row 4) (m : Fin 3 →₀ ℕ)
    (hm : m ∈ (K1_13_1.anchorLead P).support) :
    ∃ u ∈ P.support, P.coeff u = (K1_13_1.anchorLead P).coeff m ∧
      ∀ w : Fin 4 → ℕ, u.weight w = (shape P).t * w 3 + m.weight (fun i => w i.castSucc) := by
  classical
  let k := (K1_13_1.topView P).natDegree
  have hk : k = (shape P).t := K1_13_1.topView_degree P
  let c := MvPolynomial.rename finSuccEquivLast P
  have hc : c.coeff (m.optionElim k) = (K1_13_1.anchorLead P).coeff m :=
    (MvPolynomial.optionEquivLeft_coeff_coeff _ _ _ _).symm
  have hs : m.optionElim k ∈ c.support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact MvPolynomial.mem_support_iff.mp hm)
  rw [show c = MvPolynomial.rename finSuccEquivLast P from rfl,
    MvPolynomial.support_rename_of_injective finSuccEquivLast.injective] at hs
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hs
  refine ⟨u, hu, ?_, fun w => ?_⟩
  · rw [← hc, ← he, MvPolynomial.coeff_rename_mapDomain _ finSuccEquivLast.injective]
  · let w' : Option (Fin 3) → ℕ := fun v => v.elim (w 3) (fun i => w i.castSucc)
    have hlast : finSuccEquivLast (3 : Fin 4) = none := finSuccEquivLast_last
    have hw : ∀ i : Fin 4, w' (finSuccEquivLast i) = w i := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [w', hlast, show Fin.last 3 = (3 : Fin 4) by rfl]
      · simp [w']
    have hweight : (m.optionElim k).weight w' = u.weight w := by
      rw [← he]
      simp only [Finsupp.weight_apply, smul_eq_mul]
      rw [Finsupp.sum_mapDomain_index (by simp) (by intros; rw [Nat.add_mul])]
      simp only [hw]
    rw [← hweight, Finsupp.weight_optionElim, hk]
    simp [w', Nat.mul_comm]

theorem lower_of_anchor_2255 (P : Row 4) (hP : P ≠ 0) (hbox : InBox (shape P) ⟨143, 60, 16⟩)
    (hP53 : ∀ m ∈ P.support, (P.coeff m).natDegree +
      m.sum (fun i a => (133326 - i.val) * a) ≤ 107 * 179691 - 1 + 60)
    (hP0 : (shape P).t = 0 → TrueWeightLE P Low6969Prices.anchorCutoff) :
    Height2307Leading.LowerRow (shape P).t (K1_13_1.anchorLead P) := by
  have hdeg : (K1_13_1.anchorLead P).totalDegree ≤ Height2307Leading.lowerWidth (shape P).t := by
    have hb := (Euler50GeoLead.lead_degree P hP).trans hbox.1
    change (K1_13_1.anchorLead P).totalDegree + (shape P).t ≤ 143 at hb
    dsimp only [Height2307Leading.lowerWidth]
    omega
  have hidx : indexDegree (K1_13_1.anchorLead P) ≤ Height2307Leading.lowerIndex (shape P).t := by
    have hj := (Euler50GeoLead.lead_index P hP).trans hbox.2.1
    change indexDegree (K1_13_1.anchorLead P) + 3 * (shape P).t ≤ 60 at hj
    dsimp only [Height2307Leading.lowerIndex]
    omega
  refine ⟨K1_13_1.anchorLead_ne hP, hdeg, hidx, ?_⟩
  by_cases ht0 : (shape P).t = 0
  · have hw := hP0 ht0
    intro m hm
    obtain ⟨u, hu, hc, h⟩ := K1_13_1.anchorLead_term P m hm
    have hle := h (fun i => physicalDegree - i.val)
    rw [← hc]
    apply (Nat.add_le_add_left _ _).trans (hw u hu)
    simpa only [Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm, Fin.val_castSucc] using hle
  · intro m hm
    obtain ⟨u, hu, hc, hex⟩ := anchorLead_term_exact P m hm
    have hPwt := hP53 u hu
    rw [hc] at hPwt
    have hex53 := hex (fun i => 133326 - i.val)
    have hu53 : u.sum (fun i a => (133326 - i.val) * a) = u.weight (fun i => 133326 - i.val) := by
      simp [Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm]
    have hm53 : m.weight (fun i : Fin 3 => 133326 - i.castSucc.val) =
        m.sum (fun i a => (133326 - i.val) * a) := by
      simp [Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm]
    rw [hu53, hex53, hm53] at hPwt
    have hdm : m.sum (fun _ a => a) ≤ 143 - (shape P).t :=
      (MvPolynomial.le_totalDegree hm).trans hdeg
    have hdiff : m.sum (fun i a => (133378 - i.val) * a) =
        m.sum (fun i a => (133326 - i.val) * a) + 52 * m.sum (fun _ a => a) := by
      unfold Finsupp.sum
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hi := i.isLt
      show (133378 - i.val) * m i = (133326 - i.val) * m i + 52 * m i
      rw [show 133378 - i.val = (133326 - i.val) + 52 by omega, Nat.add_mul]
    change ((K1_13_1.anchorLead P).coeff m).natDegree +
      m.sum (fun i a => (133378 - i.val) * a) ≤ 107 * 179730 - 1 + 60 + 2331
    change ((K1_13_1.anchorLead P).coeff m).natDegree +
      ((shape P).t * (133326 - 3) + m.sum (fun i a => (133326 - i.val) * a)) ≤
      107 * 179691 - 1 + 60 at hPwt
    omega

/-- Any `FatEligible` factor (`b ≤ 60`) dividing an anchor `P` with `TrueWeightLE P 19234432`
satisfies `SmallFactor` (`TrueWeightLE f 19231169`), provided we track `f`'s own `TrueWeightLE_133353`
- or even simpler: `P` has `u0 + 133326 * jdeg ≤ 19230039 + 2 * jidx`, and `TrueWeightLE_133353`
is subadditive on divisors (`19230039 + 2*60 + 13*60 = 19230939 < 19231169`). -/
theorem fat_smallFactor_of_div {P f : Row 4} (hP : P ≠ 0)
    (hw : TrueWeightLE P anchorCutoff74)
    (hP53 : ∀ m ∈ P.support, (P.coeff m).natDegree +
      m.sum (fun i a => (133326 - i.val) * a) ≤ 107 * 179691 - 1 + 60)
    (hf : SmallFactor74 f) (helig : K1_13.FatEligible (shape f)) (hd : f ∣ P) :
    Low6969Prices.SmallFactor f := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_⟩
  obtain ⟨Q, rfl⟩ := hd
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
  have hdegf : ∀ m ∈ f.support, m.sum (fun _ a => a) ≤ 60 := fun m hm =>
    (MvPolynomial.le_totalDegree hm).trans helig.1
  have hwt53 : ∀ m ∈ f.support, (f.coeff m).natDegree +
      m.sum (fun i a => (133326 - i.val) * a) ≤ 107 * 179691 - 1 + 60 := by
    let w53 : Option (Fin 4) → ℕ := fun v => v.elim 1 (fun i => 133326 - i.val)
    have hPflat : ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm (f * Q)).weightedTotalDegree w53 ≤
        107 * 179691 - 1 + 60 := by
      rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro u hu
      have hc : ((f * Q).coeff u.some).coeff (u none) ≠ 0 := by
        rw [← K1_13_1.coeff_flatten, Finsupp.optionElim_some]
        exact MvPolynomial.mem_support_iff.mp hu
      have hms : u.some ∈ (f * Q).support := MvPolynomial.mem_support_iff.mpr fun hz => by
        rw [hz, Polynomial.coeff_zero] at hc; exact hc rfl
      have hdu : u none ≤ ((f * Q).coeff u.some).natDegree := Polynomial.le_natDegree_of_ne_zero hc
      have hwu : u.weight w53 = u none + u.some.sum (fun i a => (133326 - i.val) * a) := by
        rw [← Finsupp.optionElim_some u, Finsupp.weight_optionElim, one_mul]
        simp [w53, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm]
      rw [hwu]
      exact (Nat.add_le_add_right hdu _).trans (hP53 u.some hms)
    let e := MvPolynomial.optionEquivRight Geom (Fin 4)
    have hd' : e.symm f ∣ e.symm (f * Q) := _root_.map_dvd e.symm ⟨Q, rfl⟩
    have hP' : e.symm (f * Q) ≠ 0 := fun h => hP (e.symm.injective (h.trans (map_zero _).symm))
    have hfflat := (MvPolynomial.weightedTotalDegree_le_of_dvd w53 hd' hP').trans hPflat
    intro m hm
    have hne : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    let d := (f.coeff m).natDegree
    have hdc : (f.coeff m).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    let u : Option (Fin 4) →₀ ℕ := m.optionElim d
    have hu : u ∈ ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm f).support := by
      rw [MvPolynomial.mem_support_iff, K1_13_1.coeff_flatten]
      simpa [u] using hdc
    have hle := (Finset.le_sup hu).trans hfflat
    have hwu : u.weight w53 = d + m.sum (fun i a => (133326 - i.val) * a) := by
      dsimp only [u]
      rw [Finsupp.weight_optionElim]
      simp [w53, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm]
    rwa [hwu] at hle
  intro m hm
  have h1 := hwt53 m hm
  have h2 := hdegf m hm
  have hdiff : m.sum (fun i a => (133378 - i.val) * a) =
      m.sum (fun i a => (133326 - i.val) * a) + 52 * m.sum (fun _ a => a) := by
    unfold Finsupp.sum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    show (133378 - i.val) * m i = (133326 - i.val) * m i + 52 * m i
    rw [show 133378 - i.val = (133326 - i.val) + 52 by omega, Nat.add_mul]
  change (f.coeff m).natDegree + m.sum (fun i a => (133378 - i.val) * a) ≤ 107 * 179730 - 1 + 60 + 2331
  omega

/-! ### Primary Bank at `(A = 179,691, D_bank = 133,326)` -/

def PrimaryRank74 (w : I → K) : Prop :=
  ∃ e : Fin sourceRank74 → Row 4, LinearIndependent Geom e ∧
    ∀ i, InBox (shape (e i)) ExpandedPrimary6970.primaryBox ∧
      TrueWeightLE74 (e i) primaryCutoff74 ∧
      ExpandedPrimary6970.JetsBounded (e i) ∧ Contact w (e i)

theorem primary_rank_74 (w : I → K) : PrimaryRank74 w :=
  ExpandedWidePrimary6970.primary_family agreement74 bankDegree74
    (by decide) (by decide) (by decide) w le_rfl

theorem hceil_74 : layerWidth74 * (Low6969Prices.layerNeed - 1) < sourceRank74 := by
  have hr : (∑ i : ExpandedTaper6970.BlockIndex, ExpandedTaper6970.debit i) ≤ 358677469259814 :=
    ExpandedTaper6970.rank_budget_of_certificates
      ExpandedPlateauSum6970.certified_plateau ExpandedTaper6970.exact_remainder_le
  let R := ExpandedWidePrimary6970.rankCharge
  have hR : R ≤ 358677469259814 := by simpa only [R, ExpandedWidePrimary6970.rankCharge_eq] using hr
  change 46368 * (21230822871131 - 1) < 95012089248142709726 - 262144 * R
  omega

def requiredOrder74 (T : ℕ) : ℕ :=
  (primaryCutoff74 - T) / layerWidth74 + 1

def BankRow74 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) ExpandedPrimary6970.primaryBox ∧ TrueWeightLE74 P T ∧
    ExpandedPrimary6970.JetsBounded P ∧ Contact w P

private def Bounded74 (Q : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (Q.coeff j).natDegree ≤ b + layerWidth74 * j

private theorem bounded74_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded74 F a) (hG : Bounded74 G b) : Bounded74 (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega

private theorem bounded74_C (f : Polynomial Geom) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded74 (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]

private theorem bounded74_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded74 (f i) (b i)) :
    Bounded74 (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded74_C (1 : Polynomial Geom) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded74_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded74_pow {f : Polynomial (Polynomial Geom)} {b : ℕ}
    (hf : Bounded74 f b) (n : ℕ) : Bounded74 (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded74_C (1 : Polynomial Geom) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded74_mul ih hf

private theorem line_degree_74 (P : Row 4) (S U : Polynomial Geom) (T : ℕ)
    (hP : TrueWeightLE74 P T) (hS : S.natDegree ≤ bankDegree74)
    (hU : U.natDegree ≤ agreement74 + 3) (j : ℕ) :
    ((line P S U).coeff j).natDegree ≤ T + layerWidth74 * j := by
  let b (i : Fin 4) : ℕ := bankDegree74 - i.val
  let F (i : Fin 4) : Polynomial (Polynomial Geom) :=
    Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i : Fin 4) : Bounded74 (F i) (b i) := by
    intro k
    have hs : (K1_13.jet S i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hS _)
    have hu : (K1_13.jet U i).natDegree ≤ b i + layerWidth74 := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi : i.val ≤ bankDegree74 := (Nat.le_of_lt_succ i.isLt).trans (by decide)
      have hwidth : agreement74 + 3 = layerWidth74 + bankDegree74 := by decide
      change agreement74 + 3 - i.val ≤ (bankDegree74 - i.val) + layerWidth74
      rw [hwidth, Nat.add_sub_assoc hi, Nat.add_comm layerWidth74]
    change ((Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) *
      Polynomial.X).coeff k).natDegree ≤ b i + layerWidth74 * k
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
  have hterm := bounded74_mul (bounded74_C (P.coeff m) le_rfl)
    (bounded74_prod m.support (fun i => F i ^ m i) (fun i => b i * m i)
      (fun i _ => bounded74_pow (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)

theorem order_of_contact_74 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ primaryCutoff74)
    (hw : TrueWeightLE74 P T) (hc : Contact w P) {S : Polynomial Geom} (hS : S.natDegree ≤ bankDegree74)
    {H : Finset I} (hH : agreement74 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (requiredOrder74 T) := by
  classical
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  apply order_of_locator_lines P S (locator x A) (locator_monic x A).ne_zero
  intro V hV j hj
  let L := locator x A
  let U := L * V
  have hU : U.natDegree ≤ agreement74 + 3 :=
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
  have hj' : j ≤ (primaryCutoff74 - T) / layerWidth74 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (primaryCutoff74 - T) layerWidth74
  rw [Nat.mul_comm _ layerWidth74] at hq
  have hjle : T + layerWidth74 * j ≤ primaryCutoff74 := by
    calc
      T + layerWidth74 * j ≤ T + layerWidth74 * ((primaryCutoff74 - T) / layerWidth74) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth74 hj') T
      _ ≤ T + (primaryCutoff74 - T) := Nat.add_le_add_left hq T
      _ = primaryCutoff74 := Nat.add_sub_of_le hT
  have hb := (line_degree_74 P S U T hw hS hU j).trans hjle
  have hdegree : (Q.coeff j).natDegree < 3000 * A.card := by
    rw [hA]
    exact hb.trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact line_contacts_zero Q A x hx 3000 hcontact j hdegree

private def jetWeight74 (m : JetExp) : ℕ :=
  m.sum (fun i a => (bankDegree74 - i.val) * a)

private theorem bankRow74_iff {w : I → K} {T : ℕ} {P : Row 4} :
    BankRow74 w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 4024 ∧
        m.sum (fun i a => i.val * a) ≤ 1679 ∧ m 3 ≤ 500 ∧
        (P.coeff m).natDegree + jetWeight74 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents) ∧
      Contact w P := by
  simp only [BankRow74, InBox, shape, indexDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_le_iff, Finset.sup_le_iff, TrueWeightLE74, ExpandedPrimary6970.JetsBounded,
    ExpandedPrimary6970.TrueWeightLE, jetWeight74]
  constructor
  · rintro ⟨⟨hb, hj, ht⟩, hT, hs, hc⟩
    exact ⟨fun m hm => ⟨hb m hm, hj m hm, ht m hm, hT m hm, hs m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2.1⟩,
      fun m hm => (h m hm).2.2.2.1, fun m hm => (h m hm).2.2.2.2, hc⟩

private def bankSub74 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | BankRow74 w T P}
  zero_mem' := by
    apply bankRow74_iff.mpr
    simp [Contact, atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow74_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow74_iff.mp hQ
    apply bankRow74_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds :
          m.sum (fun _ a => a) ≤ 4024 ∧ m.sum (fun i a => i.val * a) ≤ 1679 ∧
            m 3 ≤ 500 ∧ jetWeight74 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents := by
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
      have hdegree (R : Row 4) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight74 m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight74 m := by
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
    obtain ⟨hP, hp⟩ := bankRow74_iff.mp hP
    apply bankRow74_iff.mpr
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

private def wideCoeffArray74 (T : ℕ) :
    Row 4 →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row 4 →ₗ[Polynomial Geom] Polynomial Geom).restrictScalars Geom)

private instance finiteBank71 (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub74 w T) := by
  classical
  let f : bankSub74 w T →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
    (wideCoeffArray74 T).comp (bankSub74 w T).subtype
  have hzero (Q : bankSub74 w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    change BankRow74 w T P at hP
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

private def bankEval74 (w : I → K) (x : Geom) (T : ℕ) : bankSub74 w T →ₗ[Geom] Symbol :=
  (symbolLinear x).comp (bankSub74 w T).subtype

private theorem mul_cutoff_iff_74 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) (P : Row 4) :
    BankRow74 w (T + 1) (MvPolynomial.C (linearFactor x) * P) ↔ BankRow74 w T P := by
  rw [bankRow74_iff, bankRow74_iff, support_linear_mul]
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

private theorem zero_cutoff_kernel_74 (w : I → K) (x : Geom) :
    LinearMap.ker (bankEval74 w x 0) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro P hP
  change symbolAt x P.val = 0 at hP
  obtain ⟨Q, hQ⟩ := divide_specialization P.val x hP
  have hp : TrueWeightLE74 P.val 0 := P.property.2.1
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

private theorem kernel_finrank_74 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval74 w x (T + 1))) =
      Module.finrank Geom (bankSub74 w T) := by
  let L : bankSub74 w T →ₗ[Geom] (LinearMap.ker (bankEval74 w x (T + 1))) :=
    LinearMap.codRestrict _ (LinearMap.codRestrict (bankSub74 w (T + 1))
      ((LinearMap.mulLeft Geom (MvPolynomial.C (linearFactor x))).comp (bankSub74 w T).subtype)
      (fun P => (mul_cutoff_iff_74 w x hx T P.val).mpr P.property)) (fun P => by
        rw [LinearMap.mem_ker]
        simp only [bankEval74, LinearMap.comp_apply, Submodule.subtype_apply,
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
      have heq := congrArg (fun V : LinearMap.ker (bankEval74 w x (T + 1)) => V.val.val) h
      change MvPolynomial.C (linearFactor x) * P.val = MvPolynomial.C (linearFactor x) * Q.val at heq
      exact mul_left_cancel₀ hnz heq
    · intro P
      have h : symbolAt x P.val.val = 0 := LinearMap.mem_ker.mp P.property
      obtain ⟨Q, hQ⟩ := divide_specialization P.val.val x h
      have hmem : BankRow74 w (T + 1) (MvPolynomial.C (linearFactor x) * Q) := by
        rw [hQ]
        exact P.val.property
      refine ⟨⟨Q, (mul_cutoff_iff_74 w x hx T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm

theorem symbol_families_74 (w : I → K) (x : Geom) (hr : PrimaryRank74 w)
    (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, sourceRank74 ≤ ∑ T ∈ Finset.range (primaryCutoff74 + 1), r T ∧
      ∀ T ≤ primaryCutoff74, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow74 w T (e i)) ∧
        LinearIndependent Geom (fun i => symbolAt x (e i)) := by
  classical
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval74 w x T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub74 w T) =
        ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub74 w 0) (V₂ := Symbol) (bankEval74 w x 0)
        rw [zero_cutoff_kernel_74, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub74 w (T + 1)) (V₂ := Symbol) (bankEval74 w x (T + 1))
        rw [kernel_finrank_74 w x hx, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]
        exact h.symm
    obtain ⟨e, he, hmem⟩ := hr
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub74 w primaryCutoff74)) :=
      LinearIndependent.of_comp (bankSub74 w primaryCutoff74).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval74 w x T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval74 w x T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

/-! ### Bank Availability, `LayerBudget`, and `bank_layers_71` -/

theorem cap_active_74 {P : Row 4} (h : ExpandedPrimary6970.JetsBounded P) :
    Final50Price.ActiveFits P 5192 := by
  intro m hm
  obtain ⟨hB, _, _, hD⟩ := h m hm
  change m.weight K1_13_2_2.gradeWeight ≤ 4024 at hB
  change m 1 + m 2 + m 3 ≤ ExpandedTaper6970.cap (m.weight K1_13_2_2.gradeWeight) at hD
  rw [TaperColumns.sumGrade] at hB hD
  unfold ExpandedTaper6970.cap at hD
  split at hD <;> omega

theorem trueWeight74_to_cut {P : Row 4} {T : ℕ} (hb : InBox (shape P) ExpandedPrimary6970.primaryBox)
    (hw : TrueWeightLE74 P T) (hT : T ≤ 539026631) :
    Low6969Prices.TrueWeightLE P weightCutoff74 := by
  intro m hm
  have h1 := hw m hm
  have hdeg : m.sum (fun _ a => a) ≤ 4024 := by
    have := hb.1
    change P.totalDegree ≤ 4024 at this
    exact (Finset.le_sup hm).trans this
  have hdiff : m.sum (fun i a => (Low6969Prices.physicalDegree - i.val) * a) ≤
      m.sum (fun i a => (bankDegree74 - i.val) * a) + 52 * m.sum (fun _ a => a) := by
    rw [Finsupp.mul_sum, ← Finsupp.sum_add]
    apply Finsupp.sum_le_sum
    intro i _
    have hi : i.val < 4 := i.isLt
    change (133378 - i.val) * m i ≤ (133326 - i.val) * m i + 52 * m i
    have : 133378 - i.val = (133326 - i.val) + 52 := by omega
    rw [this, Nat.add_mul]
  change (P.coeff m).natDegree + m.sum (fun i a => (Low6969Prices.physicalDegree - i.val) * a) ≤
    539282247
  change (P.coeff m).natDegree + m.sum (fun i a => (bankDegree74 - i.val) * a) ≤ T at h1
  omega

/-- Availability of a factor `f` in the `A = 179,691, D_bank = 133,326` primary bank. -/
def availability74 (w : I → K) (f : Row 4) : ℕ :=
  sSup {l : ℕ | ∃ T ≤ primaryCutoff74, ∃ P, BankRow74 w T P ∧ l ≤ requiredOrder74 T ∧
    ¬ f ^ (requiredOrder74 T + 1 - l) ∣ P}

private theorem avail_bdd (w : I → K) (f : Row 4) :
    BddAbove {l : ℕ | ∃ T ≤ primaryCutoff74, ∃ P, BankRow74 w T P ∧ l ≤ requiredOrder74 T ∧
      ¬ f ^ (requiredOrder74 T + 1 - l) ∣ P} := by
  refine ⟨primaryCutoff74 / layerWidth74 + 1, ?_⟩
  rintro l ⟨T, hT, _, _, hl, _⟩
  exact hl.trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le primaryCutoff74 T)) 1)

theorem available74 {w : I → K} (f : Row 4) {T : ℕ} (hT : T ≤ primaryCutoff74)
    (P : Row 4) (hP : BankRow74 w T P) :
    f ^ (requiredOrder74 T - availability74 w f) ∣ P := by
  by_cases h : requiredOrder74 T ≤ availability74 w f
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]; exact one_dvd P
  · by_contra hnd
    let l := availability74 w f + 1
    have hl : l ≤ requiredOrder74 T := by omega
    have hmem : l ∈ {l : ℕ | ∃ T ≤ primaryCutoff74, ∃ P, BankRow74 w T P ∧
        l ≤ requiredOrder74 T ∧ ¬ f ^ (requiredOrder74 T + 1 - l) ∣ P} :=
      ⟨T, hT, P, hP, hl, by simpa [l, Nat.add_sub_add_right] using hnd⟩
    have hle : availability74 w f + 1 ≤ availability74 w f := le_csSup (avail_bdd w f) hmem
    omega

theorem extremal74 {w : I → K} {f : Row 4} (hpos : 0 < availability74 w f) :
    ∃ T ≤ primaryCutoff74, ∃ P, BankRow74 w T P ∧ availability74 w f ≤ requiredOrder74 T ∧
      ∃ a ≤ requiredOrder74 T - availability74 w f, f ^ a ∣ P ∧ ¬ f ^ (a + 1) ∣ P := by
  classical
  have hne : {l : ℕ | ∃ T ≤ primaryCutoff74, ∃ P, BankRow74 w T P ∧ l ≤ requiredOrder74 T ∧
      ¬ f ^ (requiredOrder74 T + 1 - l) ∣ P}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [availability74, hemp] at hpos
  have hmem := Nat.sSup_mem hne (avail_bdd w f)
  obtain ⟨T, hT, P, hP, hl, hnd⟩ := hmem
  have hex : ∃ n, ¬ f ^ n ∣ P := ⟨requiredOrder74 T + 1 - availability74 w f, hnd⟩
  let n := Nat.find hex
  have hn_nd : ¬ f ^ n ∣ P := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra hz
    have : n = 0 := by omega
    rw [this, pow_zero] at hn_nd
    exact hn_nd (one_dvd P)
  have hn_le : n ≤ requiredOrder74 T + 1 - availability74 w f := Nat.find_min' hex hnd
  let a := n - 1
  have ha_dvd : f ^ a ∣ P := by
    by_contra hbad
    exact Nat.find_min hex (by omega : a < n) hbad
  refine ⟨T, hT, P, hP, hl, a, by omega, ha_dvd, ?_⟩
  rwa [show a + 1 = n by omega]

theorem layer_budget_74 {w : I → K}
    {n : ℕ} (f : Fin n → Row 4)
    (hirr : ∀ i, Irreducible (f i)) (hdiff : ∀ i j, i ≠ j → ¬ Associated (f i) (f j)) :
    Height2307Inventory.LayerBudget (fun i => shape (f i)) (fun i => availability74 w (f i)) := by
  classical
  let l (i : Fin n) := availability74 w (f i)
  obtain ⟨x, hx, hsup⟩ := exists_fresh f
  obtain ⟨r, hrank, hfamilies⟩ := symbol_families_74 w x (primary_rank_74 w) hx
  have hnz : ∀ i, symbolAt x (f i) ≠ 0 := by
    intro i hz
    have hzero := hsup i
    rw [hz, MvPolynomial.support_zero, eq_comm, MvPolynomial.support_eq_empty] at hzero
    exact (hirr i).ne_zero hzero
  let cost (k : ℕ) := Height2307Cofactor.remaining (∑ i, (k + 1 - l i) * (shape (f i)).b)
    (∑ i, (k + 1 - l i) * (shape (f i)).j)
  have hcost (T : ℕ) (hT : T ≤ primaryCutoff74) : r T ≤ cost ((primaryCutoff74 - T) / layerWidth74) := by
    obtain ⟨e, he, hei⟩ := hfamilies T hT
    let a (i : Fin n) := requiredOrder74 T - l i
    let product := ∏ i, symbolAt x (f i) ^ a i
    have hproduct : product ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hnz i)
    have hdiv (i : Fin (r T)) : (∏ j, f j ^ a j) ∣ e i := by
      apply Fintype.prod_dvd_of_isRelPrime
      · intro j k hjk
        exact ((hirr j).isRelPrime_iff_not_dvd.mpr
          (fun h => hdiff j k hjk ((hirr j).associated_of_dvd (hirr k) h))).pow
      · intro j
        exact available74 (f j) hT _ (he i)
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
    (sum_by_layer primaryCutoff74 layerWidth74 (by decide) cost))
  have hsub : Finset.range layerCount74 ⊆ Finset.range Height2307Inventory.layerCount :=
    Finset.range_mono (by decide : layerCount74 ≤ Height2307Inventory.layerCount)
  have hmono : ∑ k ∈ Finset.range layerCount74, cost k ≤
      ∑ k ∈ Finset.range Height2307Inventory.layerCount, cost k :=
    Finset.sum_le_sum_of_subset hsub
  change Low6969Prices.layerNeed ≤ ∑ k ∈ Finset.range Height2307Inventory.layerCount, cost k
  by_contra! small
  have cap : (∑ k ∈ Finset.range layerCount74, cost k) ≤ Low6969Prices.layerNeed - 1 := by omega
  exact (not_lt_of_ge (hsum.trans (Nat.mul_le_mul_left layerWidth74 cap))) hceil_74

theorem bank_layers_2255 {w Γ s} (hm : Messages2255 w Γ s)
    (surfaces : Finset (Ideal GeoJets))
    (hp : ∀ P ∈ surfaces, Low6969SharedPersistent.Persistent Γ s P) :
    Low6969Prices.layerNeed ≤
      ∑ i ∈ Finset.range (1 + Low6969Prices.primaryCutoff / Low6969Prices.layerWidth),
        Module.finrank GenericField (Low6969SharedShapeRank.contactSpace surfaces (i + 1)) := by
  obtain ⟨x, hx, _⟩ := exists_fresh (fun _ : Fin 0 => (0 : Row 4))
  obtain ⟨r, hr, hbank⟩ := symbol_families_74 w x (primary_rank_74 w) hx
  let cost (i : ℕ) :=
    Module.finrank GenericField (Low6969SharedShapeRank.contactSpace surfaces (i + 1))
  have hcost : ∀ T ≤ primaryCutoff74, r T ≤ cost ((primaryCutoff74 - T) / layerWidth74) := by
    intro T hT
    obtain ⟨e, he, hli⟩ := hbank T hT
    let V := Low6969SharedShapeRank.contactSpace surfaces (requiredOrder74 T)
    let _ : Module.Finite GenericField V :=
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
        exact order_of_contact_74 w (e i) hT (he i).2.1 (he i).2.2.2
          (Polynomial.natDegree_map_le.trans (hm.degree_le_bank hγ)) hH
          (fun i hi => by rw [Polynomial.eval_map, Polynomial.eval₂_hom, hhits i hi])⟩
    have hu : LinearIndependent GenericField u :=
      (Low6969SharedRational.independent_fraction x e hli).of_comp
        (Low6969SharedShapeRank.ambient.subtype.comp V.subtype)
    have hcard := hu.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact hcard
  have hsum : sourceRank74 ≤ layerWidth74 * ∑ i ∈ Finset.range layerCount74, cost i :=
    hr.trans ((Finset.sum_le_sum fun i hi => hcost i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
      (sum_by_layer primaryCutoff74 layerWidth74 (by decide) cost))
  have hsub : Finset.range layerCount74 ⊆
      Finset.range (1 + Low6969Prices.primaryCutoff / Low6969Prices.layerWidth) :=
    Finset.range_mono (by decide)
  have hmono : ∑ i ∈ Finset.range layerCount74, cost i ≤
      ∑ i ∈ Finset.range (1 + Low6969Prices.primaryCutoff / Low6969Prices.layerWidth), cost i :=
    Finset.sum_le_sum_of_subset hsub
  by_contra! hsmall
  have hcap : (∑ i ∈ Finset.range layerCount74, cost i) ≤ Low6969Prices.layerNeed - 1 := by
    dsimp only [cost] at hmono ⊢
    omega
  exact (not_le_of_gt hceil_74) (hsum.trans (Nat.mul_le_mul_left _ hcap))

end
end Koala6974.Low2255Base
