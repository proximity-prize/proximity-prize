import ProximityPrize.SubmissionLower.Low6971Below2283Base
import ProximityPrize.SubmissionLower.Low6971Below2294Anchor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 25000

/-!
# Low-Window Base Incidence, Scaling, and `SmallFactor71` for `A = 179,720`, `M.overhead ≤ 2294`

Establishes:
1. `Messages2294` (`degree ≤ 133,365`, `hits ≥ 179,720`), raw incidence
   `46355 * Γ.card ≤ 82424 * d + 46355`, and exact scaled incidence
   `scaleDen * Γ.card ≤ 82424 * (82414 * d + 46352)` where
   `scaleDen = 46355 * 82414 = 3,820,300,970` and `scaleNum = 82424 * 46352 = 3,820,517,248`.
2. `SmallFactor71` and `LowerRow71` relaxing PR #714's `anchorCutoff = 19,231,169` to
   `anchorCutoff71 = 19,231,958` (still satisfying `2 * anchorCutoff71 + 3 < K1.p`),
   plus `CutInput2294` (combining `SmallFactor71 f` and `TrueWeightLE Q 539212311`).
3. `bank_layers_2294`, reusing `Low2283Base.{primary_rank_71, hceil_71, order_of_contact_71,
   symbol_families_71, layer_budget_71}` directly.
-/

namespace Koala6971.Low2294Base

noncomputable section

open Polynomial Finset
open P3 (I K node)
open K1_13 (Geom embed extend Row Shape shape InBox Contact atJet OrderAt indexDegree OnFactor ceilDiv)
open K1_13_6 (GeoJets GenericField CurveSections SurfaceSections Pieces)
open K1_14_6 (occupancy)
open P0_10 (incidence_arithmetic)
open P0_9_3 (exists_fresh sum_by_layer)
open Low6969Prices (TrueWeightLE primaryBox primaryCutoff physicalDegree fullCap ActiveFits)
open Koala6971.Low2283Base (agreement71 bankDegree71 primaryCutoff71 sourceRank71 layerWidth71
  layerCount71 hceil_71 requiredOrder71 BankRow71 order_of_contact_71 symbol_families_71
  primary_rank_71)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators Polynomial

abbrev physicalDegree2294 : ℕ := 133365
abbrev anchorCutoff71 : ℕ := 19231958
abbrev weightCutoff71 : ℕ := 539212311
abbrev scaleDen : ℕ := 46355 * 82414
abbrev scaleNum : ℕ := 82424 * 46352

def SmallFactor71 (f : Row 4) : Prop :=
  Irreducible f ∧ 0 < (shape f).t ∧ InBox (shape f) (fullCap 16) ∧ TrueWeightLE f anchorCutoff71

structure CutInput2294 (Γ : Finset K) (s : K → Polynomial K) (f Q : Row 4) (l : ℕ) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree
  small : SmallFactor71 f
  onFactor : ∀ γ ∈ Γ, OnFactor f (extend (s γ))
  positive : 0 < l
  proper : ¬ f ∣ Q
  box : InBox (shape Q) primaryBox
  weight : TrueWeightLE Q weightCutoff71
  order : ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) l

structure Messages2294 (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree2294
  hits : ∀ γ ∈ Γ, ∃ T : Finset I, agreement71 ≤ T.card ∧
    ∀ i ∈ T, (s γ).eval (node i) = w i

theorem Messages2294.mono {w Γ s} (h : Messages2294 w Γ s) {C : Finset K} (sub : C ⊆ Γ) :
    Messages2294 w C s :=
  ⟨h.distinct.mono sub, fun γ hγ => h.degree γ (sub hγ), fun γ hγ => h.hits γ (sub hγ)⟩

theorem Messages2294.degree_le_bank {w Γ s} (h : Messages2294 w Γ s) {γ} (hγ : γ ∈ Γ) :
    (s γ).natDegree ≤ bankDegree71 :=
  h.degree γ hγ

theorem Messages2294.degree_le_70 {w Γ s} (h : Messages2294 w Γ s) {γ} (hγ : γ ∈ Γ) :
    (s γ).natDegree ≤ physicalDegree :=
  (h.degree γ hγ).trans (by decide)

theorem messages_of_family {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179720 M Γ) (hi : M.overhead ≤ 2294) :
    Messages2294 M.word Γ F.scalar := by
  refine ⟨F.distinct, ?_, ?_⟩
  · intro γ hγ
    rcases (F.mark γ hγ).scalar_degree with z | h
    · simp [z]
    · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at h
      dsimp only [physicalDegree2294]
      omega
  · intro γ hγ
    exact ⟨(F.mark γ hγ).bad.support, (F.mark γ hγ).bad.agreement, (F.mark γ hγ).scalar_hits⟩

/-! ### Exact Incidence and `scaleDen / scaleNum` Transfer Lemmas -/

theorem section_capacity_raw {w Γ s} (h : Messages2294 w Γ s) (d : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    46355 * Γ.card ≤ 82424 * d + 46355 := by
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
      (hits a ∩ hits b).card ≤ 133365 := by
    let P := s a - s b
    have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (h.distinct ha hb eq)
    refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective
      P hp _ ?_).trans ((natDegree_sub_le _ _).trans (max_le (h.degree a ha) (h.degree b hb)))
    intro i hi
    rw [eval_sub, (mem_filter.mp (mem_inter.mp hi).1).2, (mem_filter.mp (mem_inter.mp hi).2).2,
      sub_self]
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < Γ.card)
  have hcommon : common.card ≤ 133365 :=
    (card_le_card (subset_inter (common_le a ha) (common_le b hb))).trans
      (pair_count a ha b hb hab)
  let x := 179720 - common.card
  let t := 133365 - common.card
  have ht : t = x - 46355 := by dsimp [t, x]; omega
  have hx : 46355 ≤ x := by dsimp [x]; omega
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
  exact incidence_arithmetic 82424 _ _ 46355 _ (by omega) (by decide) hx (by decide) sec first

theorem section_capacity_scaled {w Γ s} (h : Messages2294 w Γ s) (d : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    scaleDen * Γ.card ≤ 82424 * (82414 * d + 46352) := by
  have hraw := section_capacity_raw h d hsection
  dsimp only [scaleDen]
  omega

theorem curve_capacity_scaled {w Γ s d} (h : Messages2294 w Γ s) (hc : CurveSections Γ s d) :
    scaleDen * Γ.card ≤ 82424 * (82414 * d + 46352) :=
  section_capacity_scaled h d (fun i => hc (node i) (w i))

theorem curve_capacity_integral {w Γ s d} (h : Messages2294 w Γ s)
    (hc : CurveSections Γ s d) (hd : 0 < d) : Γ.card ≤ 2 * d := by
  have := section_capacity_raw h d (fun i => hc (node i) (w i))
  omega

theorem pieces_curve_capacity_scaled {w Γ s} (C : Pieces Γ) (h : Messages2294 w Γ s)
    (hc : C.curves s) : scaleDen * C.union.card ≤ 82424 * (82414 * C.total + 46352 * C.n) := by
  classical
  have hc' (i : Fin C.n) := curve_capacity_scaled (h.mono (C.subset i)) (hc i)
  calc
    scaleDen * C.union.card ≤ scaleDen * ∑ i, (C.piece i).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i, scaleDen * (C.piece i).card := by rw [mul_sum]
    _ ≤ ∑ i : Fin C.n, 82424 * (82414 * C.degree i + 46352) := sum_le_sum fun i _ => hc' i
    _ = 82424 * ∑ i : Fin C.n, (82414 * C.degree i + 46352) := by rw [← mul_sum]
    _ = _ := by simp [Pieces.total, sum_add_distrib, mul_sum, Nat.mul_comm]

theorem pieces_curve_capacity_integral {w Γ s} (C : Pieces Γ) (h : Messages2294 w Γ s)
    (hc : C.curves s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 2 * C.total := by
  classical
  have hc' (i : Fin C.n) := curve_capacity_integral (h.mono (C.subset i)) (hc i) (hd i)
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i : Fin C.n, 2 * C.degree i := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, mul_sum]

theorem surface_capacity {w Γ s d} (h : Messages2294 w Γ s)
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

theorem pieces_surface_capacity {w Γ s} (C : Pieces Γ) (h : Messages2294 w Γ s)
    (hc : C.surfaces s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 4 * C.total := by
  classical
  have hc' (i : Fin C.n) := surface_capacity (h.mono (C.subset i)) (hc i) (hd i)
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i : Fin C.n, 4 * C.degree i := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, mul_sum]

theorem nodeCapacity_count_scaled {w Γ s d} (h : Messages2294 w Γ s)
    (hc : K1_13_5.NodeCapacity w Γ s d) :
    scaleDen * Γ.card ≤ 82424 * (82414 * d + 46352) := by
  classical
  obtain ⟨persistent, hp, hd⟩ := hc
  apply section_capacity_scaled h d
  intro i ⟨γ, hγ, hne⟩
  have hi : i ∉ persistent := fun hip => hne (hp i hip γ hγ)
  exact hd i hi

theorem scale_le_of_le {a b : ℕ} (h : a ≤ b) : scaleDen * a ≤ scaleNum * b := by
  have hdn : scaleDen ≤ scaleNum := by decide
  exact Nat.mul_le_mul hdn h

theorem scale_of_mul_46352 {a b : ℕ} (h : scaleDen * a ≤ 82424 * b) :
    ∀ c, b ≤ 46352 * c → scaleDen * a ≤ scaleNum * c := by
  intro c hc
  calc
    scaleDen * a ≤ 82424 * b := h
    _ ≤ 82424 * (46352 * c) := Nat.mul_le_mul_left 82424 hc
    _ = scaleNum * c := by dsimp only [scaleNum]; ring

theorem scale_ceilDiv {k a R : ℕ} (hk : 0 < k) (h : k * (scaleDen * a) ≤ 82424 * R) :
    scaleDen * a ≤ scaleNum * ceilDiv R (k * 46352) := by
  have hden : 0 < k * 46352 := Nat.mul_pos hk (by decide)
  have hceil : R ≤ (k * 46352) * ceilDiv R (k * 46352) := by
    unfold ceilDiv
    have hq := Nat.div_add_mod (R + k * 46352 - 1) (k * 46352)
    have hm := Nat.mod_lt (R + k * 46352 - 1) hden
    omega
  have hmul : k * (scaleDen * a) ≤ k * (scaleNum * ceilDiv R (k * 46352)) := by
    calc
      k * (scaleDen * a) ≤ 82424 * R := h
      _ ≤ 82424 * ((k * 46352) * ceilDiv R (k * 46352)) := Nat.mul_le_mul_left 82424 hceil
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

/-! ### `SmallFactor71`, `LowerRow71`, and `SmallFactor` Upgrade for Fat Factors (`b ≤ 60`) -/

theorem factor_small_71 {P f : Row 4} (hP : P ≠ 0) (hbox : InBox (shape P) ⟨143, 60, 16⟩)
    (hw : TrueWeightLE P anchorCutoff71) (hf : Irreducible f) (ht : 0 < (shape f).t)
    (hd : f ∣ P) : SmallFactor71 f := by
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

theorem lower_of_anchor_2294 (P : Row 4) (hP : P ≠ 0) (hbox : InBox (shape P) ⟨143, 60, 16⟩)
    (hP65 : ∀ m ∈ P.support, (P.coeff m).natDegree +
      m.sum (fun i a => (133365 - i.val) * a) ≤ 107 * 179720 - 1 + 60)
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
    have hPwt := hP65 u hu
    rw [hc] at hPwt
    have hex65 := hex (fun i => 133365 - i.val)
    have hu65 : u.sum (fun i a => (133365 - i.val) * a) = u.weight (fun i => 133365 - i.val) := by
      simp [Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm]
    have hm65 : m.weight (fun i : Fin 3 => 133365 - i.castSucc.val) =
        m.sum (fun i a => (133365 - i.val) * a) := by
      simp [Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm]
    rw [hu65, hex65, hm65] at hPwt
    have hdm : m.sum (fun _ a => a) ≤ 143 - (shape P).t :=
      (MvPolynomial.le_totalDegree hm).trans hdeg
    have hdiff : m.sum (fun i a => (133378 - i.val) * a) =
        m.sum (fun i a => (133365 - i.val) * a) + 13 * m.sum (fun _ a => a) := by
      unfold Finsupp.sum
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hi := i.isLt
      show (133378 - i.val) * m i = (133365 - i.val) * m i + 13 * m i
      rw [show 133378 - i.val = (133365 - i.val) + 13 by omega, Nat.add_mul]
    change ((K1_13_1.anchorLead P).coeff m).natDegree +
      m.sum (fun i a => (133378 - i.val) * a) ≤ 107 * 179730 - 1 + 60
    change ((K1_13_1.anchorLead P).coeff m).natDegree +
      ((shape P).t * (133365 - 3) + m.sum (fun i a => (133365 - i.val) * a)) ≤
      107 * 179720 - 1 + 60 at hPwt
    omega

/-- Any `FatEligible` factor (`b ≤ 60`) dividing an anchor `P` with `TrueWeightLE P 19231958`
satisfies `SmallFactor` (`TrueWeightLE f 19231169`), provided we track `f`'s own `TrueWeightLE_133365`
— or even simpler: `P` has `u0 + 133365 * jdeg ≤ 19230039 + 2 * jidx`, and `TrueWeightLE_133365`
is subadditive on divisors (`19230039 + 2*60 + 13*60 = 19230939 < 19231169`). -/
theorem fat_smallFactor_of_div {P f : Row 4} (hP : P ≠ 0)
    (hw : TrueWeightLE P anchorCutoff71)
    (hP65 : ∀ m ∈ P.support, (P.coeff m).natDegree +
      m.sum (fun i a => (133365 - i.val) * a) ≤ 107 * 179720 - 1 + 60)
    (hf : SmallFactor71 f) (helig : K1_13.FatEligible (shape f)) (hd : f ∣ P) :
    Low6969Prices.SmallFactor f := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_⟩
  obtain ⟨Q, rfl⟩ := hd
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
  have hdegf : ∀ m ∈ f.support, m.sum (fun _ a => a) ≤ 60 := fun m hm =>
    (MvPolynomial.le_totalDegree hm).trans helig.1
  have hwt65 : ∀ m ∈ f.support, (f.coeff m).natDegree +
      m.sum (fun i a => (133365 - i.val) * a) ≤ 107 * 179720 - 1 + 60 := by
    let w65 : Option (Fin 4) → ℕ := fun v => v.elim 1 (fun i => 133365 - i.val)
    have hPflat : ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm (f * Q)).weightedTotalDegree w65 ≤
        107 * 179720 - 1 + 60 := by
      rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro u hu
      have hc : ((f * Q).coeff u.some).coeff (u none) ≠ 0 := by
        rw [← K1_13_1.coeff_flatten, Finsupp.optionElim_some]
        exact MvPolynomial.mem_support_iff.mp hu
      have hms : u.some ∈ (f * Q).support := MvPolynomial.mem_support_iff.mpr fun hz => by
        rw [hz, Polynomial.coeff_zero] at hc; exact hc rfl
      have hdu : u none ≤ ((f * Q).coeff u.some).natDegree := Polynomial.le_natDegree_of_ne_zero hc
      have hwu : u.weight w65 = u none + u.some.sum (fun i a => (133365 - i.val) * a) := by
        rw [← Finsupp.optionElim_some u, Finsupp.weight_optionElim, one_mul]
        simp [w65, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm]
      rw [hwu]
      exact (Nat.add_le_add_right hdu _).trans (hP65 u.some hms)
    let e := MvPolynomial.optionEquivRight Geom (Fin 4)
    have hd' : e.symm f ∣ e.symm (f * Q) := _root_.map_dvd e.symm ⟨Q, rfl⟩
    have hP' : e.symm (f * Q) ≠ 0 := fun h => hP (e.symm.injective (h.trans (map_zero _).symm))
    have hfflat := (MvPolynomial.weightedTotalDegree_le_of_dvd w65 hd' hP').trans hPflat
    intro m hm
    have hne : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    let d := (f.coeff m).natDegree
    have hdc : (f.coeff m).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    let u : Option (Fin 4) →₀ ℕ := m.optionElim d
    have hu : u ∈ ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm f).support := by
      rw [MvPolynomial.mem_support_iff, K1_13_1.coeff_flatten]
      simpa [u] using hdc
    have hle := (Finset.le_sup hu).trans hfflat
    have hwu : u.weight w65 = d + m.sum (fun i a => (133365 - i.val) * a) := by
      dsimp only [u]
      rw [Finsupp.weight_optionElim]
      simp [w65, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm]
    rwa [hwu] at hle
  intro m hm
  have h1 := hwt65 m hm
  have h2 := hdegf m hm
  have hdiff : m.sum (fun i a => (133378 - i.val) * a) =
      m.sum (fun i a => (133365 - i.val) * a) + 13 * m.sum (fun _ a => a) := by
    unfold Finsupp.sum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    show (133378 - i.val) * m i = (133365 - i.val) * m i + 13 * m i
    rw [show 133378 - i.val = (133365 - i.val) + 13 by omega, Nat.add_mul]
  change (f.coeff m).natDegree + m.sum (fun i a => (133378 - i.val) * a) ≤ 107 * 179730 - 1 + 60
  omega

theorem bank_layers_2294 {w Γ s} (hm : Messages2294 w Γ s)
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
end Koala6971.Low2294Base
