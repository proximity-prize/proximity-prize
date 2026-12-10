import ProximityPrize.SubmissionLower.Low6974Below2255Base
import ProximityPrize.SubmissionLower.Shave1A1C
import ProximityPrize.SubmissionLower.Left2276Anchor
import ProximityPrize.SubmissionLower.Left2276Bank12072Family

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-!
# LeftBank 2256-2276 Base Incidence, Dual Primary Banks (`B = 4024` and `B = 12072`), and Cuts

Unscaled base layer for `A = 179,691`, `M.overhead ≤ 2276` (`D = 133,347`, `GAP = 46,344`,
`ERR = 82,453`, `L = 133,379`):
1. `Messages2276` and exact unscaled incidence (`46344 * Γ.card ≤ 82453 * d + 46344`,
   `curve_capacity_integral_2276`, `surface_capacity_2276`, `nodeCapacity_count_2276`).
2. `SmallFactor2276` (`⟨146, 61, 16⟩`, `anchorCutoff2276 = 19,590,905`), `LowerRow2276`,
   `lower_of_anchor_2276`, and polymorphic `CutInput2276 Γ s f Q qBox W l` covering BOTH
   `B = 4024` (`W = 539,197,743`) and `B = 12072` (`W = 1,616,515,085`) with zero Case A/B split.
3. Bank 4 (`B = 4024, J = 1679, T = 500`, `layerNeed4 = 20,834,736,792,125`):
   `primary_rank_4`, `hceil_4`, `symbol_families_4`, `availability4`, `layer_budget_4`,
   `bank_layers_4`, and `bank_layers_box_4`.
4. Bank 12 (`B = 12072, J = 5179, T = 1726`, `layerNeed12 = 5,732,943,858,731,562`):
   `primary_rank_12`, `hceil_12`, `symbol_families_12`, `availability12`, `layer_budget_12`,
   `ambient12`, `contactSpace12`, `vanishingBox12`, `PersistentBox12`, `bank_layers_box_12`.
-/

namespace Koala6974.Left2276Base

noncomputable section

open Polynomial Finset
open P3 (I K node)
open K1_13 (Geom embed extend Row Shape shape InBox Contact atJet OrderAt indexDegree OnFactor ceilDiv)
open K1_13_2_2 (JetExp oldWeight)
open K1_13_3 (Symbol symbolAt)
open K1_13_3_1 (line eval_line line_contacts_zero order_of_locator_lines)
open K1_13_6 (GeoJets GenericField CurveSections SurfaceSections Pieces toGeneric)
open K1_13_6_1_2 (hassePartial VanishesTo)
open K1_14_6 (occupancy)
open P0_10 (incidence_arithmetic)
open P0_9_3 (exists_fresh sum_by_layer jetEval jetEval_apply dvd_smul_poly symbolLinear
  linearFactor linearFactor_ne linearFactor_degree divide_specialization support_linear_mul)
open Low6969Prices (TrueWeightLE primaryBox physicalDegree)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators Polynomial

/-! ### Exact LeftBank 2256-2276 Constants -/

abbrev agreement2276 : ℕ := 179691
abbrev bankDegree2276 : ℕ := 133347
abbrev gap2276 : ℕ := 46344
abbrev err2276 : ℕ := 82453
abbrev layerWidth2276 : ℕ := agreement2276 - bankDegree2276 + 3

abbrev anchorBox2276 : Shape := ⟨146, 61, 16⟩
abbrev anchorCutoff2276 : ℕ := Koala6974.Left2276Anchor.anchorCutoff2276

-- Bank 4 (`B = 4024, J = 1679, T = 500`)
abbrev primaryBox4 : Shape := ExpandedPrimary6970.primaryBox
abbrev primaryCutoff4 : ℕ := 3000 * agreement2276 - 1
abbrev layerCount4 : ℕ := 1 + primaryCutoff4 / layerWidth2276
abbrev layerNeed4 : ℕ := 20834736792125
abbrev weightCutoff4 : ℕ := primaryCutoff4 + 31 * 4024
abbrev sourceRank4 : ℕ := ExpandedWidePrimary6970.sourceRank agreement2276 bankDegree2276

-- Bank 12 (`B = 12072, J = 5179, T = 1726`)
abbrev primaryBox12 : Shape := Left2276Bank12072.primaryBox12
abbrev primaryCutoff12 : ℕ := 8994 * agreement2276 - 1
abbrev layerCount12 : ℕ := 1 + primaryCutoff12 / layerWidth2276
abbrev layerNeed12 : ℕ := 5732943858731562
abbrev weightCutoff12 : ℕ := primaryCutoff12 + 31 * 12072
abbrev sourceRank12Const : ℕ := 265704749020631690435

abbrev TrueWeightLE2276 {n : ℕ} (P : Row n) (T : ℕ) :=
  ExpandedPrimary6970.TrueWeightLE bankDegree2276 P T

/-! ### Messages, Small Factors, Polymorphic Cuts, and Lower Rows -/

structure Messages2276 (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ bankDegree2276
  hits : ∀ γ ∈ Γ, ∃ T : Finset I, agreement2276 ≤ T.card ∧
    ∀ i ∈ T, (s γ).eval (node i) = w i

theorem Messages2276.mono {w Γ s} (h : Messages2276 w Γ s) {C : Finset K} (sub : C ⊆ Γ) :
    Messages2276 w C s :=
  ⟨h.distinct.mono sub, fun γ hγ => h.degree γ (sub hγ), fun γ hγ => h.hits γ (sub hγ)⟩

theorem Messages2276.degree_le_70 {w Γ s} (h : Messages2276 w Γ s) {γ} (hγ : γ ∈ Γ) :
    (s γ).natDegree ≤ physicalDegree :=
  (h.degree γ hγ).trans (by decide)

theorem messages_of_family_2276 {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179691 M Γ) (hi : M.overhead ≤ 2276) :
    Messages2276 M.word Γ F.scalar := by
  refine ⟨F.distinct, ?_, ?_⟩
  · intro γ hγ
    rcases (F.mark γ hγ).scalar_degree with z | h
    · simp [z]
    · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at h
      dsimp only [bankDegree2276]
      omega
  · intro γ hγ
    exact ⟨(F.mark γ hγ).bad.support, (F.mark γ hγ).bad.agreement, (F.mark γ hγ).scalar_hits⟩

def SmallFactor2276 (f : Row 4) : Prop :=
  Irreducible f ∧ 0 < (shape f).t ∧ InBox (shape f) anchorBox2276 ∧
    TrueWeightLE f anchorCutoff2276

structure CutInput2276 (Γ : Finset K) (s : K → Polynomial K) (f Q : Row 4)
    (qBox : Shape) (W l : ℕ) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree
  small : SmallFactor2276 f
  onFactor : ∀ γ ∈ Γ, OnFactor f (extend (s γ))
  positive : 0 < l
  proper : ¬ f ∣ Q
  box : InBox (shape Q) qBox
  weight : TrueWeightLE Q W
  guard : W + 293 * qBox.b + 3 < K1.p
  order : ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) l

abbrev ProperCut4 (f : Row 4) (Γ : Finset K) (s : K → Polynomial K) (l : ℕ) : Prop :=
  ∃ Q : Row 4, (¬ f ∣ Q) ∧ InBox (shape Q) primaryBox4 ∧
    TrueWeightLE Q weightCutoff4 ∧ ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) l

abbrev ProperCut12 (f : Row 4) (Γ : Finset K) (s : K → Polynomial K) (l : ℕ) : Prop :=
  ∃ Q : Row 4, (¬ f ∣ Q) ∧ InBox (shape Q) primaryBox12 ∧
    TrueWeightLE Q weightCutoff12 ∧ ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) l

def lowerWidth2276 (top : ℕ) : ℕ := 146 - top
def lowerIndex2276 (top : ℕ) : ℕ := 61 - 3 * top
def lowerTop2276 (top : ℕ) : ℕ := lowerIndex2276 top / 2

def LowerRow2276 (top : ℕ) (g : Row 3) : Prop :=
  g ≠ 0 ∧ g.totalDegree ≤ lowerWidth2276 top ∧ indexDegree g ≤ lowerIndex2276 top ∧
    TrueWeightLE g anchorCutoff2276

/-! ### Exact Unscaled Incidence (`GAP = 46,344`, `ERR = 82,453`) -/

theorem section_capacity_2276 {w Γ s} (h : Messages2276 w Γ s) (d : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    gap2276 * Γ.card ≤ err2276 * d + gap2276 := by
  classical
  by_cases hm : Γ.card ≤ 1
  · dsimp only [gap2276, err2276]; omega
  let hits (γ : K) : Finset I := univ.filter fun i => (s γ).eval (node i) = w i
  let common : Finset I := univ.filter fun i => ∀ γ ∈ Γ, (s γ).eval (node i) = w i
  let nodes : Finset I := univ \ common
  have common_le (γ : K) (hγ : γ ∈ Γ) : common ⊆ hits γ := fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2 γ hγ⟩
  have hit_count (γ : K) (hγ : γ ∈ Γ) : 179691 ≤ (hits γ).card := by
    obtain ⟨T, hT, ht⟩ := h.hits γ hγ
    exact hT.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ht i hi⟩)
  have pair_count (a : K) (ha : a ∈ Γ) (b : K) (hb : b ∈ Γ) (hab : a ≠ b) :
      (hits a ∩ hits b).card ≤ 133347 := by
    let P := s a - s b
    have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (h.distinct ha hb eq)
    refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective
      P hp _ ?_).trans ((natDegree_sub_le _ _).trans (max_le (h.degree a ha) (h.degree b hb)))
    intro i hi
    rw [eval_sub, (mem_filter.mp (mem_inter.mp hi).1).2, (mem_filter.mp (mem_inter.mp hi).2).2,
      sub_self]
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < Γ.card)
  have hcommon : common.card ≤ 133347 :=
    (card_le_card (subset_inter (common_le a ha) (common_le b hb))).trans
      (pair_count a ha b hb hab)
  let x := 179691 - common.card
  let t := 133347 - common.card
  have ht : t = x - gap2276 := by
    change 133347 - common.card = (179691 - common.card) - 46344
    omega
  have hx : gap2276 ≤ x := by
    change 46344 ≤ 179691 - common.card
    omega
  have hnodes : nodes.card = x + err2276 := by
    rw [card_sdiff_of_subset (subset_univ common), card_univ, IRSProfile.card_index]
    change 262144 - common.card = (179691 - common.card) + 82453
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
  exact incidence_arithmetic err2276 _ _ gap2276 _ (by omega) (by decide) hx (by decide) sec first

theorem curve_capacity_2276 {w Γ s d} (h : Messages2276 w Γ s) (hc : CurveSections Γ s d) :
    gap2276 * Γ.card ≤ err2276 * d + gap2276 :=
  section_capacity_2276 h d (fun i => hc (node i) (w i))

theorem curve_capacity_integral_2276 {w Γ s d} (h : Messages2276 w Γ s)
    (hc : CurveSections Γ s d) (hd : 0 < d) : Γ.card ≤ 2 * d := by
  have := curve_capacity_2276 h hc
  dsimp only [gap2276, err2276] at this
  omega

theorem pieces_curve_capacity_2276 {w Γ s} (C : Pieces Γ) (h : Messages2276 w Γ s)
    (hc : C.curves s) : gap2276 * C.union.card ≤ err2276 * C.total + gap2276 * C.n := by
  classical
  have hc' (i : Fin C.n) := curve_capacity_2276 (h.mono (C.subset i)) (hc i)
  calc
    gap2276 * C.union.card ≤ gap2276 * ∑ i, (C.piece i).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i, gap2276 * (C.piece i).card := by rw [mul_sum]
    _ ≤ ∑ i : Fin C.n, (err2276 * C.degree i + gap2276) := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, sum_add_distrib, mul_sum, Nat.mul_comm]

theorem pieces_curve_capacity_integral_2276 {w Γ s} (C : Pieces Γ) (h : Messages2276 w Γ s)
    (hc : C.curves s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 2 * C.total := by
  classical
  have hc' (i : Fin C.n) := curve_capacity_integral_2276 (h.mono (C.subset i)) (hc i) (hd i)
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i : Fin C.n, 2 * C.degree i := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, mul_sum]

theorem surface_capacity_2276 {w Γ s d} (h : Messages2276 w Γ s)
    (hs : SurfaceSections Γ s d) (hd : 0 < d) : Γ.card ≤ 4 * d := by
  classical
  have hsection (i : I) (hi : ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) :
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ 2 * d := by
    obtain ⟨C, hC, hc, hpos, hdeg⟩ := hs (node i) (w i) hi
    have hH := h.mono (filter_subset (fun γ => (s γ).eval (node i) = w i) Γ)
    exact (card_le_card hC).trans ((pieces_curve_capacity_integral_2276 C hH hc hpos).trans
      (Nat.mul_le_mul_left 2 hdeg))
  have := section_capacity_2276 h (2 * d) hsection
  dsimp only [gap2276, err2276] at this
  omega

theorem pieces_surface_capacity_2276 {w Γ s} (C : Pieces Γ) (h : Messages2276 w Γ s)
    (hc : C.surfaces s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 4 * C.total := by
  classical
  have hc' (i : Fin C.n) := surface_capacity_2276 (h.mono (C.subset i)) (hc i) (hd i)
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i : Fin C.n, 4 * C.degree i := sum_le_sum fun i _ => hc' i
    _ = _ := by simp [Pieces.total, mul_sum]

theorem nodeCapacity_count_2276 {w Γ s d} (h : Messages2276 w Γ s)
    (hc : K1_13_5.NodeCapacity w Γ s d) :
    gap2276 * Γ.card ≤ err2276 * d + gap2276 := by
  classical
  obtain ⟨persistent, hp, hd⟩ := hc
  apply section_capacity_2276 h d
  intro i ⟨γ, hγ, hne⟩
  have hi : i ∉ persistent := fun hip => hne (hp i hip γ hγ)
  exact hd i hi

theorem le_ceilDiv_of_mul_le {k a R : ℕ} (hk : 0 < k) (h : k * a ≤ R) :
    a ≤ ceilDiv R k := by
  unfold ceilDiv
  have h1 : k * a ≤ R + k - 1 := by omega
  have h2 : a * k ≤ R + k - 1 := by simpa only [Nat.mul_comm] using h1
  exact (Nat.le_div_iff_mul_le hk).mpr h2

/-! ### `SmallFactor2276` and `LowerRow2276` from the `⟨146, 61, 16⟩` Anchor -/

theorem factor_small_2276 {P f : Row 4} (hP : P ≠ 0) (hbox : InBox (shape P) anchorBox2276)
    (hw : TrueWeightLE P anchorCutoff2276) (hf : Irreducible f) (ht : 0 < (shape f).t)
    (hd : f ∣ P) : SmallFactor2276 f := by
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

theorem lower_of_anchor_2276 (P : Row 4) (hP : P ≠ 0) (hbox : InBox (shape P) anchorBox2276)
    (hw : TrueWeightLE P anchorCutoff2276) :
    LowerRow2276 (shape P).t (K1_13_1.anchorLead P) := by
  have hdeg : (K1_13_1.anchorLead P).totalDegree ≤ lowerWidth2276 (shape P).t := by
    have hb := (Euler50GeoLead.lead_degree P hP).trans hbox.1
    change (K1_13_1.anchorLead P).totalDegree + (shape P).t ≤ 146 at hb
    dsimp only [lowerWidth2276]
    omega
  have hidx : indexDegree (K1_13_1.anchorLead P) ≤ lowerIndex2276 (shape P).t := by
    have hj := (Euler50GeoLead.lead_index P hP).trans hbox.2.1
    change indexDegree (K1_13_1.anchorLead P) + 3 * (shape P).t ≤ 61 at hj
    dsimp only [lowerIndex2276]
    omega
  refine ⟨K1_13_1.anchorLead_ne hP, hdeg, hidx, ?_⟩
  intro m hm
  obtain ⟨u, hu, hc, h⟩ := K1_13_1.anchorLead_term P m hm
  have hle := h (fun i => physicalDegree - i.val)
  rw [← hc]
  apply (Nat.add_le_add_left _ _).trans (hw u hu)
  simpa only [Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm, Fin.val_castSucc] using hle

/-! ### Shared Line-Degree and Contact Helper for Both Banks (`D = 133,347`, `A = 179,691`) -/

private def Bounded2276 (Q : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (Q.coeff j).natDegree ≤ b + layerWidth2276 * j

private theorem bounded2276_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded2276 F a) (hG : Bounded2276 G b) : Bounded2276 (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega

private theorem bounded2276_C (f : Polynomial Geom) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded2276 (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]

private theorem bounded2276_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded2276 (f i) (b i)) :
    Bounded2276 (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded2276_C (1 : Polynomial Geom) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded2276_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded2276_pow {f : Polynomial (Polynomial Geom)} {b : ℕ}
    (hf : Bounded2276 f b) (n : ℕ) : Bounded2276 (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded2276_C (1 : Polynomial Geom) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded2276_mul ih hf

private theorem line_degree_2276 (P : Row 4) (S U : Polynomial Geom) (T : ℕ)
    (hP : TrueWeightLE2276 P T) (hS : S.natDegree ≤ bankDegree2276)
    (hU : U.natDegree ≤ agreement2276 + 3) (j : ℕ) :
    ((line P S U).coeff j).natDegree ≤ T + layerWidth2276 * j := by
  let b (i : Fin 4) : ℕ := bankDegree2276 - i.val
  let F (i : Fin 4) : Polynomial (Polynomial Geom) :=
    Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i : Fin 4) : Bounded2276 (F i) (b i) := by
    intro k
    have hs : (K1_13.jet S i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hS _)
    have hu : (K1_13.jet U i).natDegree ≤ b i + layerWidth2276 := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi : i.val ≤ bankDegree2276 := (Nat.le_of_lt_succ i.isLt).trans (by decide)
      have hwidth : agreement2276 + 3 = layerWidth2276 + bankDegree2276 := by decide
      change agreement2276 + 3 - i.val ≤ (bankDegree2276 - i.val) + layerWidth2276
      rw [hwidth, Nat.add_sub_assoc hi, Nat.add_comm layerWidth2276]
    change ((Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) *
      Polynomial.X).coeff k).natDegree ≤ b i + layerWidth2276 * k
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
  have hterm := bounded2276_mul (bounded2276_C (P.coeff m) le_rfl)
    (bounded2276_prod m.support (fun i => F i ^ m i) (fun i => b i * m i)
      (fun i _ => bounded2276_pow (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)

private theorem order_of_contact_gen (mult : ℕ) (hmult : 0 < mult) (w : I → K) (P : Row 4)
    {T : ℕ} (hT : T ≤ mult * agreement2276 - 1)
    (hw : TrueWeightLE2276 P T)
    (hc : ∀ (i : I) (S : Polynomial Geom), S.eval (embed (node i)) = embed (w i) →
      (Polynomial.X - C (embed (node i))) ^ mult ∣ atJet P S)
    {S : Polynomial Geom} (hS : S.natDegree ≤ bankDegree2276)
    {H : Finset I} (hH : agreement2276 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S ((mult * agreement2276 - 1 - T) / layerWidth2276 + 1) := by
  classical
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  apply order_of_locator_lines P S (locator x A) (locator_monic x A).ne_zero
  intro V hV j hj
  let L := locator x A
  let U := L * V
  have hU : U.natDegree ≤ agreement2276 + 3 :=
    natDegree_mul_le.trans (by rw [locator_natDegree, hA]; exact Nat.add_le_add_left hV _)
  let Q := line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - C (x i)) ^ mult ∣ Q.eval (C c) := by
    rw [show Q = line P S U from rfl, eval_line]
    apply hc
    have hL : L.eval (x i) = 0 := locator_eval_zero x A i hi
    have hU0 : U.eval (x i) = 0 := by simp [U, hL]
    simpa [x, eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp IRSProfile.domain.injective
  have hj' : j ≤ (mult * agreement2276 - 1 - T) / layerWidth2276 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (mult * agreement2276 - 1 - T) layerWidth2276
  rw [Nat.mul_comm _ layerWidth2276] at hq
  have hjle : T + layerWidth2276 * j ≤ mult * agreement2276 - 1 := by
    calc
      T + layerWidth2276 * j ≤ T + layerWidth2276 * ((mult * agreement2276 - 1 - T) / layerWidth2276) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth2276 hj') T
      _ ≤ T + (mult * agreement2276 - 1 - T) := Nat.add_le_add_left hq T
      _ = mult * agreement2276 - 1 := Nat.add_sub_of_le hT
  have hb := (line_degree_2276 P S U T hw hS hU j).trans hjle
  have hdegree : (Q.coeff j).natDegree < mult * A.card := by
    rw [hA]
    exact hb.trans_lt (Nat.sub_lt (Nat.mul_pos hmult (by decide)) (by decide))
  exact line_contacts_zero Q A x hx mult hcontact j hdegree

theorem trueWeight2276_to_70 {P : Row 4} {B T : ℕ} (hdeg : P.totalDegree ≤ B)
    (hw : TrueWeightLE2276 P T) : TrueWeightLE P (T + 31 * B) := by
  intro m hm
  have h1 := hw m hm
  have hdm : m.sum (fun _ a => a) ≤ B := (Finset.le_sup hm).trans hdeg
  have hdiff : m.sum (fun i a => (physicalDegree - i.val) * a) ≤
      m.sum (fun i a => (bankDegree2276 - i.val) * a) + 31 * m.sum (fun _ a => a) := by
    rw [Finsupp.mul_sum, ← Finsupp.sum_add]
    apply Finsupp.sum_le_sum
    intro i _
    have hi : i.val < 4 := i.isLt
    change (133378 - i.val) * m i ≤ (133347 - i.val) * m i + 31 * m i
    have : 133378 - i.val = (133347 - i.val) + 31 := by omega
    rw [this, Nat.add_mul]
  change (P.coeff m).natDegree + m.sum (fun i a => (physicalDegree - i.val) * a) ≤ T + 31 * B
  change (P.coeff m).natDegree + m.sum (fun i a => (bankDegree2276 - i.val) * a) ≤ T at h1
  have : 31 * m.sum (fun _ a => a) ≤ 31 * B := Nat.mul_le_mul_left 31 hdm
  omega

private def jetWeight2276 (m : JetExp) : ℕ :=
  m.sum (fun i a => (bankDegree2276 - i.val) * a)

/-! ### Bank 4 (`B = 4024, J = 1679, T = 500`, `layerNeed4 = 20,834,736,792,125`) -/

def PrimaryRank4 (w : I → K) : Prop :=
  ∃ e : Fin sourceRank4 → Row 4, LinearIndependent Geom e ∧
    ∀ i, InBox (shape (e i)) primaryBox4 ∧ TrueWeightLE2276 (e i) primaryCutoff4 ∧
      ExpandedPrimary6970.JetsBounded (e i) ∧ Contact w (e i)

theorem primary_rank_4 (w : I → K) : PrimaryRank4 w :=
  ExpandedWidePrimary6970.primary_family agreement2276 bankDegree2276
    (by decide) (by decide) (by decide) w le_rfl

private theorem hceil_4_of_charge (A D r0 target : ℕ)
    (hr : ExpandedWidePrimary6970.rankCharge ≤ r0)
    (h : target < (3000 * A * 427286700047 + 528262870825850 - D * 1015009542543574) -
      262144 * r0) :
    target < ExpandedWidePrimary6970.sourceRank A D :=
  lt_of_lt_of_le h (Nat.sub_le_sub_left (Nat.mul_le_mul_left 262144 hr) _)

theorem hceil_4 : layerWidth2276 * (layerNeed4 - 1) < sourceRank4 := by
  have hr : ExpandedWidePrimary6970.rankCharge ≤ 358677469259814 := by
    rw [ExpandedWidePrimary6970.rankCharge_eq]
    exact ExpandedTaper6970.rank_budget_of_certificates
      ExpandedPlateauSum6970.certified_plateau ExpandedTaper6970.exact_remainder_le
  exact hceil_4_of_charge agreement2276 bankDegree2276 358677469259814
    (layerWidth2276 * (layerNeed4 - 1)) hr (by decide)

def requiredOrder4 (T : ℕ) : ℕ :=
  (primaryCutoff4 - T) / layerWidth2276 + 1

def BankRow4 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox4 ∧ TrueWeightLE2276 P T ∧
    ExpandedPrimary6970.JetsBounded P ∧ Contact w P

theorem order_of_contact_4 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ primaryCutoff4)
    (hw : TrueWeightLE2276 P T) (hc : Contact w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree2276) {H : Finset I} (hH : agreement2276 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (requiredOrder4 T) :=
  order_of_contact_gen 3000 (by decide) w P hT hw hc hS hH hits

private theorem bankRow4_iff {w : I → K} {T : ℕ} {P : Row 4} :
    BankRow4 w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 4024 ∧
        m.sum (fun i a => i.val * a) ≤ 1679 ∧ m 3 ≤ 500 ∧
        (P.coeff m).natDegree + jetWeight2276 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents) ∧
      Contact w P := by
  simp only [BankRow4, InBox, shape, indexDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_le_iff, Finset.sup_le_iff, TrueWeightLE2276,
    ExpandedPrimary6970.JetsBounded, ExpandedPrimary6970.TrueWeightLE, jetWeight2276]
  constructor
  · rintro ⟨⟨hb, hj, ht⟩, hT, hs, hc⟩
    exact ⟨fun m hm => ⟨hb m hm, hj m hm, ht m hm, hT m hm, hs m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2.1⟩,
      fun m hm => (h m hm).2.2.2.1, fun m hm => (h m hm).2.2.2.2, hc⟩

private def bankSub4 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | BankRow4 w T P}
  zero_mem' := by
    apply bankRow4_iff.mpr; simp [Contact, atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow4_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow4_iff.mp hQ
    apply bankRow4_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds :
          m.sum (fun _ a => a) ≤ 4024 ∧ m.sum (fun i a => i.val * a) ≤ 1679 ∧
            m 3 ≤ 500 ∧ jetWeight2276 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m h; exact ⟨hb, hj, ht, by omega, hjets⟩
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hQ m h; exact ⟨hb, hj, ht, by omega, hjets⟩
      obtain ⟨hb, hj, ht, hw, hjets⟩ := bounds
      refine ⟨hb, hj, ht, ?_, hjets⟩
      have hsum : ((P + Q).coeff m).natDegree ≤ max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change ((P.coeff m) + (Q.coeff m)).natDegree ≤ _; exact natDegree_add_le _ _
      have hdegree (R : Row 4) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight2276 m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight2276 m := by
        by_cases h : m ∈ R.support
        · have := hR h; omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz; exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, natDegree_zero]; exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2.1)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2.1)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval_apply, map_add, jetEval_apply, jetEval_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow4_iff.mp hP
    apply bankRow4_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_, hjets⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval S (c • P) = c • jetEval S P := (jetEval S).map_smul c P
      rw [jetEval_apply, jetEval_apply] at h; rw [h]
      exact dvd_smul_poly _ _ c (hp i S hS)

private def coeffArrayGen (B T : ℕ) :
    Row 4 →ₗ[Geom] (((Fin 4 → Fin (B + 1)) × Fin (T + 1)) → Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row 4 →ₗ[Polynomial Geom] Polynomial Geom).restrictScalars Geom)

private instance finiteBank4 (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub4 w T) := by
  classical
  let f := (coeffArrayGen 4024 T).comp (bankSub4 w T).subtype
  have hzero (Q : bankSub4 w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    apply Subtype.ext; change P = 0; apply MvPolynomial.ext; intro m; change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    let u : Fin 4 → Fin 4025 := fun i => ⟨m i, Nat.lt_succ_of_le <|
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
        (P.degreeOf_le_totalDegree i).trans hP.1.1⟩
    apply hnz; ext k; rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h; apply sub_eq_zero.mp
  have hz := f.map_sub P Q; rw [h, sub_self] at hz; exact hzero (P - Q) hz

private def bankEval4 (w : I → K) (x : Geom) (T : ℕ) : bankSub4 w T →ₗ[Geom] Symbol :=
  (symbolLinear x).comp (bankSub4 w T).subtype

private theorem mul_cutoff_iff_4 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) (P : Row 4) :
    BankRow4 w (T + 1) (MvPolynomial.C (linearFactor x) * P) ↔ BankRow4 w T P := by
  rw [bankRow4_iff, bankRow4_iff, support_linear_mul]
  apply and_congr
  · refine forall_congr' fun m => forall_congr' fun hm => ?_
    rw [MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x)
      (MvPolynomial.mem_support_iff.mp hm), linearFactor_degree]
    constructor <;> rintro ⟨hb, hj, ht, hw, hJets⟩ <;> exact ⟨hb, hj, ht, by omega, hJets⟩
  · simp only [Contact, atJet, map_mul, MvPolynomial.eval_C]
    refine forall_congr' fun i => forall_congr' fun S => forall_congr' fun _ => ?_
    generalize (3000 : ℕ) = m
    have hc : IsCoprime (linearFactor (embed (node i))) (linearFactor x) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx i).symm).isUnit
    exact hc.pow_left.dvd_mul_left_iff

private theorem zero_cutoff_kernel_4 (w : I → K) (x : Geom) :
    LinearMap.ker (bankEval4 w x 0) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro P hP
  change symbolAt x P.val = 0 at hP
  obtain ⟨Q, hQ⟩ := divide_specialization P.val x hP
  have hp : TrueWeightLE2276 P.val 0 := P.property.2.1
  apply Subtype.ext; change P.val = 0; rw [← hQ]
  suffices Q = 0 by simp [this]
  apply MvPolynomial.ext; intro m; change _ = 0
  by_contra hnz
  have hm : m ∈ P.val.support := by
    rw [← hQ, support_linear_mul]; exact MvPolynomial.mem_support_iff.mpr hnz
  have h := hp m hm
  rw [← hQ, MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x) hnz,
    linearFactor_degree] at h
  omega

private theorem kernel_finrank_4 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval4 w x (T + 1))) =
      Module.finrank Geom (bankSub4 w T) := by
  let L : bankSub4 w T →ₗ[Geom] (LinearMap.ker (bankEval4 w x (T + 1))) :=
    LinearMap.codRestrict _ (LinearMap.codRestrict (bankSub4 w (T + 1))
      ((LinearMap.mulLeft Geom (MvPolynomial.C (linearFactor x))).comp (bankSub4 w T).subtype)
      (fun P => (mul_cutoff_iff_4 w x hx T P.val).mpr P.property)) (fun P => by
        rw [LinearMap.mem_ker]
        simp only [bankEval4, LinearMap.comp_apply, Submodule.subtype_apply,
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
      have heq := congrArg (fun V : LinearMap.ker (bankEval4 w x (T + 1)) => V.val.val) h
      change MvPolynomial.C (linearFactor x) * P.val = MvPolynomial.C (linearFactor x) * Q.val at heq
      exact mul_left_cancel₀ hnz heq
    · intro P
      have h : symbolAt x P.val.val = 0 := LinearMap.mem_ker.mp P.property
      obtain ⟨Q, hQ⟩ := divide_specialization P.val.val x h
      have hmem : BankRow4 w (T + 1) (MvPolynomial.C (linearFactor x) * Q) := by
        rw [hQ]; exact P.val.property
      refine ⟨⟨Q, (mul_cutoff_iff_4 w x hx T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm

theorem symbol_families_4 (w : I → K) (x : Geom) (hr : PrimaryRank4 w)
    (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, sourceRank4 ≤ ∑ T ∈ Finset.range (primaryCutoff4 + 1), r T ∧
      ∀ T ≤ primaryCutoff4, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow4 w T (e i)) ∧ LinearIndependent Geom (fun i => symbolAt x (e i)) := by
  classical
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval4 w x T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub4 w T) = ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub4 w 0) (V₂ := Symbol) (bankEval4 w x 0)
        rw [zero_cutoff_kernel_4, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub4 w (T + 1)) (V₂ := Symbol) (bankEval4 w x (T + 1))
        rw [kernel_finrank_4 w x hx, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]; exact h.symm
    obtain ⟨e, he, hmem⟩ := hr
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub4 w primaryCutoff4)) :=
      LinearIndependent.of_comp (bankSub4 w primaryCutoff4).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval4 w x T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval4 w x T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

def availability4 (w : I → K) (f : Row 4) : ℕ :=
  sSup {l : ℕ | ∃ T ≤ primaryCutoff4, ∃ P, BankRow4 w T P ∧ l ≤ requiredOrder4 T ∧
    ¬ f ^ (requiredOrder4 T + 1 - l) ∣ P}

private theorem avail4_bdd (w : I → K) (f : Row 4) :
    BddAbove {l : ℕ | ∃ T ≤ primaryCutoff4, ∃ P, BankRow4 w T P ∧ l ≤ requiredOrder4 T ∧
      ¬ f ^ (requiredOrder4 T + 1 - l) ∣ P} := by
  refine ⟨primaryCutoff4 / layerWidth2276 + 1, ?_⟩
  rintro l ⟨T, _, _, _, hl, _⟩
  exact hl.trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le primaryCutoff4 T)) 1)

theorem available4 {w : I → K} (f : Row 4) {T : ℕ} (hT : T ≤ primaryCutoff4)
    (P : Row 4) (hP : BankRow4 w T P) :
    f ^ (requiredOrder4 T - availability4 w f) ∣ P := by
  by_cases h : requiredOrder4 T ≤ availability4 w f
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]; exact one_dvd P
  · by_contra hnd
    let l := availability4 w f + 1
    have hl : l ≤ requiredOrder4 T := by omega
    have hmem : l ∈ {l : ℕ | ∃ T ≤ primaryCutoff4, ∃ P, BankRow4 w T P ∧
        l ≤ requiredOrder4 T ∧ ¬ f ^ (requiredOrder4 T + 1 - l) ∣ P} :=
      ⟨T, hT, P, hP, hl, by simpa [l, Nat.add_sub_add_right] using hnd⟩
    have hle : availability4 w f + 1 ≤ availability4 w f := le_csSup (avail4_bdd w f) hmem
    omega

theorem extremal4 {w : I → K} {f : Row 4} (hpos : 0 < availability4 w f) :
    ∃ T ≤ primaryCutoff4, ∃ P, BankRow4 w T P ∧ availability4 w f ≤ requiredOrder4 T ∧
      ∃ a ≤ requiredOrder4 T - availability4 w f, f ^ a ∣ P ∧ ¬ f ^ (a + 1) ∣ P := by
  classical
  have hne : {l : ℕ | ∃ T ≤ primaryCutoff4, ∃ P, BankRow4 w T P ∧ l ≤ requiredOrder4 T ∧
      ¬ f ^ (requiredOrder4 T + 1 - l) ∣ P}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [availability4, hemp] at hpos
  obtain ⟨T, hT, P, hP, hl, hnd⟩ := Nat.sSup_mem hne (avail4_bdd w f)
  have hex : ∃ n, ¬ f ^ n ∣ P := ⟨requiredOrder4 T + 1 - availability4 w f, hnd⟩
  let n := Nat.find hex
  have hn_nd : ¬ f ^ n ∣ P := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra hz
    have : n = 0 := by omega
    rw [this, pow_zero] at hn_nd; exact hn_nd (one_dvd P)
  have hn_le : n ≤ requiredOrder4 T + 1 - availability4 w f := Nat.find_min' hex hnd
  let a := n - 1
  have ha_dvd : f ^ a ∣ P := by
    by_contra hbad; exact Nat.find_min hex (by omega : a < n) hbad
  refine ⟨T, hT, P, hP, hl, a, by omega, ha_dvd, ?_⟩
  rwa [show a + 1 = n by omega]

def LayerBudget4 {n : ℕ} (s : Fin n → Shape) (l : Fin n → ℕ) : Prop :=
  layerNeed4 ≤ ∑ k ∈ Finset.range layerCount4,
    Height2307Cofactor.remaining (∑ i, (k + 1 - l i) * (s i).b) (∑ i, (k + 1 - l i) * (s i).j)

theorem layer_budget_4 {w : I → K} {n : ℕ} (f : Fin n → Row 4)
    (hirr : ∀ i, Irreducible (f i)) (hdiff : ∀ i j, i ≠ j → ¬ Associated (f i) (f j)) :
    LayerBudget4 (fun i => shape (f i)) (fun i => availability4 w (f i)) := by
  classical
  let l (i : Fin n) := availability4 w (f i)
  obtain ⟨x, hx, hsup⟩ := exists_fresh f
  obtain ⟨r, hrank, hfamilies⟩ := symbol_families_4 w x (primary_rank_4 w) hx
  have hnz : ∀ i, symbolAt x (f i) ≠ 0 := by
    intro i hz
    have hzero := hsup i
    rw [hz, MvPolynomial.support_zero, eq_comm, MvPolynomial.support_eq_empty] at hzero
    exact (hirr i).ne_zero hzero
  let cost (k : ℕ) := Height2307Cofactor.remaining (∑ i, (k + 1 - l i) * (shape (f i)).b)
    (∑ i, (k + 1 - l i) * (shape (f i)).j)
  have hcost (T : ℕ) (hT : T ≤ primaryCutoff4) : r T ≤ cost ((primaryCutoff4 - T) / layerWidth2276) := by
    obtain ⟨e, he, hei⟩ := hfamilies T hT
    let a (i : Fin n) := requiredOrder4 T - l i
    let product := ∏ i, symbolAt x (f i) ^ a i
    have hproduct : product ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hnz i)
    have hdiv (i : Fin (r T)) : (∏ j, f j ^ a j) ∣ e i := by
      apply Fintype.prod_dvd_of_isRelPrime
      · intro j k hjk
        exact ((hirr j).isRelPrime_iff_not_dvd.mpr
          (fun h => hdiff j k hjk ((hirr j).associated_of_dvd (hirr k) h))).pow
      · intro j; exact available4 (f j) hT _ (he i)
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
      unfold MvPolynomial.totalDegree; rw [hsup]
    have hj (i : Fin n) : MvPolynomial.weightedTotalDegree oldWeight (symbolAt x (f i)) =
        (shape (f i)).j := by
      change MvPolynomial.weightedTotalDegree Fin.val (symbolAt x (f i)) = indexDegree (f i)
      rw [K1_13_1.indexDegree_eq]; unfold MvPolynomial.weightedTotalDegree; rw [hsup]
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
    (sum_by_layer primaryCutoff4 layerWidth2276 (by decide) cost))
  change layerNeed4 ≤ ∑ k ∈ Finset.range layerCount4, cost k
  by_contra! small
  have cap : (∑ k ∈ Finset.range layerCount4, cost k) ≤ layerNeed4 - 1 := by omega
  have hsum' : sourceRank4 ≤ layerWidth2276 * ∑ k ∈ Finset.range layerCount4, cost k := hsum
  exact (not_lt_of_ge (hsum'.trans (Nat.mul_le_mul_left layerWidth2276 cap))) hceil_4

theorem bank_layers_box_4 {w Γ s} (hm : Messages2276 w Γ s)
    (surfaces : Finset (Ideal GeoJets))
    (hp : ∀ P ∈ surfaces, Koala6974.Shave1C.PersistentBox Γ s P) :
    layerNeed4 ≤ ∑ i ∈ Finset.range layerCount4,
      Module.finrank GenericField (Low6969SharedShapeRank.contactSpace surfaces (i + 1)) := by
  obtain ⟨x, hx, _⟩ := exists_fresh (fun _ : Fin 0 => (0 : Row 4))
  obtain ⟨r, hr, hbank⟩ := symbol_families_4 w x (primary_rank_4 w) hx
  let cost (i : ℕ) :=
    Module.finrank GenericField (Low6969SharedShapeRank.contactSpace surfaces (i + 1))
  have hcost : ∀ T ≤ primaryCutoff4, r T ≤ cost ((primaryCutoff4 - T) / layerWidth2276) := by
    intro T hT
    obtain ⟨e, he, hli⟩ := hbank T hT
    let V := Low6969SharedShapeRank.contactSpace surfaces (requiredOrder4 T)
    let _ : Module.Finite GenericField V :=
      @FiniteDimensional.finiteDimensional_submodule GenericField ↥Low6969SharedShapeRank.ambient
        inferInstance inferInstance inferInstance inferInstance V
    let u (i : Fin (r T)) : V := ⟨
      ⟨Low6969SharedRational.toFraction (e i),
        fun m hm => (he i).2.2.1 m (Low6969SharedRational.support_fraction (e i) ▸ hm)⟩,
      fun P hP a ha => by
        rw [Low6969SharedRational.fraction_geometric]
        apply Koala6974.Shave1C.derivative_mem_box (hp P hP) (he i).1 _ a ha
        intro γ hγ
        obtain ⟨H, hH, hhits⟩ := hm.hits γ hγ
        exact order_of_contact_4 w (e i) hT (he i).2.1 (he i).2.2.2
          (Polynomial.natDegree_map_le.trans (hm.degree γ hγ)) hH
          (fun j hj => by rw [Polynomial.eval_map, Polynomial.eval₂_hom, hhits j hj])⟩
    have hu : LinearIndependent GenericField u :=
      (Low6969SharedRational.independent_fraction x e hli).of_comp
        (Low6969SharedShapeRank.ambient.subtype.comp V.subtype)
    have hcard := hu.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact hcard
  have hsum : sourceRank4 ≤ layerWidth2276 * ∑ i ∈ Finset.range layerCount4, cost i :=
    hr.trans ((Finset.sum_le_sum fun i hi => hcost i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
      (sum_by_layer primaryCutoff4 layerWidth2276 (by decide) cost))
  change layerNeed4 ≤ ∑ i ∈ Finset.range layerCount4, cost i
  by_contra! hsmall
  have hcap : (∑ i ∈ Finset.range layerCount4, cost i) ≤ layerNeed4 - 1 := by omega
  exact (not_le_of_gt hceil_4) (hsum.trans (Nat.mul_le_mul_left _ hcap))

/-! ### Bank 12 (`B = 12072, J = 5179, T = 1726`, `layerNeed12 = 5,732,943,858,731,562`) -/

def PrimaryRank12 (w : I → K) : Prop :=
  ∃ e : Fin sourceRank12Const → Row 4, LinearIndependent Geom e ∧
    ∀ i, InBox (shape (e i)) primaryBox12 ∧ TrueWeightLE2276 (e i) primaryCutoff12 ∧
      Left2276Bank12072.JetsBounded12 (e i) ∧ Left2276Bank12072.Contact8994 w (e i)

theorem primary_rank_12 (w : I → K) : PrimaryRank12 w :=
  Left2276Bank12072.primary_family_12072_2276 w

theorem hceil_12 : layerWidth2276 * (layerNeed12 - 1) < sourceRank12Const := by decide

def requiredOrder12 (T : ℕ) : ℕ :=
  (primaryCutoff12 - T) / layerWidth2276 + 1

def BankRow12 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox12 ∧ TrueWeightLE2276 P T ∧
    Left2276Bank12072.JetsBounded12 P ∧ Left2276Bank12072.Contact8994 w P

theorem order_of_contact_12 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ primaryCutoff12)
    (hw : TrueWeightLE2276 P T) (hc : Left2276Bank12072.Contact8994 w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree2276) {H : Finset I} (hH : agreement2276 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (requiredOrder12 T) :=
  order_of_contact_gen 8994 (by decide) w P hT hw hc hS hH hits

private theorem bankRow12_iff {w : I → K} {T : ℕ} {P : Row 4} :
    BankRow12 w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 12072 ∧
        m.sum (fun i a => i.val * a) ≤ 5179 ∧ m 3 ≤ 1726 ∧
        (P.coeff m).natDegree + jetWeight2276 m ≤ T ∧ m ∈ Left2276Bank12072.jetExponents12) ∧
      Left2276Bank12072.Contact8994 w P := by
  simp only [BankRow12, InBox, shape, indexDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_le_iff, Finset.sup_le_iff, TrueWeightLE2276,
    Left2276Bank12072.JetsBounded12, ExpandedPrimary6970.TrueWeightLE, jetWeight2276]
  constructor
  · rintro ⟨⟨hb, hj, ht⟩, hT, hs, hc⟩
    exact ⟨fun m hm => ⟨hb m hm, hj m hm, ht m hm, hT m hm, hs m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2.1⟩,
      fun m hm => (h m hm).2.2.2.1, fun m hm => (h m hm).2.2.2.2, hc⟩

private def bankSub12 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | BankRow12 w T P}
  zero_mem' := by
    apply bankRow12_iff.mpr; simp [Left2276Bank12072.Contact8994, atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow12_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow12_iff.mp hQ
    apply bankRow12_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds :
          m.sum (fun _ a => a) ≤ 12072 ∧ m.sum (fun i a => i.val * a) ≤ 5179 ∧
            m 3 ≤ 1726 ∧ jetWeight2276 m ≤ T ∧ m ∈ Left2276Bank12072.jetExponents12 := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m h; exact ⟨hb, hj, ht, by omega, hjets⟩
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hQ m h; exact ⟨hb, hj, ht, by omega, hjets⟩
      obtain ⟨hb, hj, ht, hw, hjets⟩ := bounds
      refine ⟨hb, hj, ht, ?_, hjets⟩
      have hsum : ((P + Q).coeff m).natDegree ≤ max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change ((P.coeff m) + (Q.coeff m)).natDegree ≤ _; exact natDegree_add_le _ _
      have hdegree (R : Row 4) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight2276 m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight2276 m := by
        by_cases h : m ∈ R.support
        · have := hR h; omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz; exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, natDegree_zero]; exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2.1)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2.1)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval_apply, map_add, jetEval_apply, jetEval_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow12_iff.mp hP
    apply bankRow12_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_, hjets⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval S (c • P) = c • jetEval S P := (jetEval S).map_smul c P
      rw [jetEval_apply, jetEval_apply] at h; rw [h]
      exact dvd_smul_poly _ _ c (hp i S hS)

private instance finiteBank12 (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub12 w T) := by
  classical
  let f := (coeffArrayGen 12072 T).comp (bankSub12 w T).subtype
  have hzero (Q : bankSub12 w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    apply Subtype.ext; change P = 0; apply MvPolynomial.ext; intro m; change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    let u : Fin 4 → Fin 12073 := fun i => ⟨m i, Nat.lt_succ_of_le <|
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
        (P.degreeOf_le_totalDegree i).trans hP.1.1⟩
    apply hnz; ext k; rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h; apply sub_eq_zero.mp
  have hz := f.map_sub P Q; rw [h, sub_self] at hz; exact hzero (P - Q) hz

private def bankEval12 (w : I → K) (x : Geom) (T : ℕ) : bankSub12 w T →ₗ[Geom] Symbol :=
  (symbolLinear x).comp (bankSub12 w T).subtype

private theorem mul_cutoff_iff_12 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) (P : Row 4) :
    BankRow12 w (T + 1) (MvPolynomial.C (linearFactor x) * P) ↔ BankRow12 w T P := by
  rw [bankRow12_iff, bankRow12_iff, support_linear_mul]
  apply and_congr
  · refine forall_congr' fun m => forall_congr' fun hm => ?_
    rw [MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x)
      (MvPolynomial.mem_support_iff.mp hm), linearFactor_degree]
    constructor <;> rintro ⟨hb, hj, ht, hw, hJets⟩ <;> exact ⟨hb, hj, ht, by omega, hJets⟩
  · simp only [Left2276Bank12072.Contact8994, atJet, map_mul, MvPolynomial.eval_C]
    refine forall_congr' fun i => forall_congr' fun S => forall_congr' fun _ => ?_
    generalize (8994 : ℕ) = m
    have hc : IsCoprime (linearFactor (embed (node i))) (linearFactor x) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx i).symm).isUnit
    exact hc.pow_left.dvd_mul_left_iff

private theorem zero_cutoff_kernel_12 (w : I → K) (x : Geom) :
    LinearMap.ker (bankEval12 w x 0) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro P hP
  change symbolAt x P.val = 0 at hP
  obtain ⟨Q, hQ⟩ := divide_specialization P.val x hP
  have hp : TrueWeightLE2276 P.val 0 := P.property.2.1
  apply Subtype.ext; change P.val = 0; rw [← hQ]
  suffices Q = 0 by simp [this]
  apply MvPolynomial.ext; intro m; change _ = 0
  by_contra hnz
  have hm : m ∈ P.val.support := by
    rw [← hQ, support_linear_mul]; exact MvPolynomial.mem_support_iff.mpr hnz
  have h := hp m hm
  rw [← hQ, MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x) hnz,
    linearFactor_degree] at h
  omega

private theorem kernel_finrank_12 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval12 w x (T + 1))) =
      Module.finrank Geom (bankSub12 w T) := by
  let L : bankSub12 w T →ₗ[Geom] (LinearMap.ker (bankEval12 w x (T + 1))) :=
    LinearMap.codRestrict _ (LinearMap.codRestrict (bankSub12 w (T + 1))
      ((LinearMap.mulLeft Geom (MvPolynomial.C (linearFactor x))).comp (bankSub12 w T).subtype)
      (fun P => (mul_cutoff_iff_12 w x hx T P.val).mpr P.property)) (fun P => by
        rw [LinearMap.mem_ker]
        simp only [bankEval12, LinearMap.comp_apply, Submodule.subtype_apply,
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
      have heq := congrArg (fun V : LinearMap.ker (bankEval12 w x (T + 1)) => V.val.val) h
      change MvPolynomial.C (linearFactor x) * P.val = MvPolynomial.C (linearFactor x) * Q.val at heq
      exact mul_left_cancel₀ hnz heq
    · intro P
      have h : symbolAt x P.val.val = 0 := LinearMap.mem_ker.mp P.property
      obtain ⟨Q, hQ⟩ := divide_specialization P.val.val x h
      have hmem : BankRow12 w (T + 1) (MvPolynomial.C (linearFactor x) * Q) := by
        rw [hQ]; exact P.val.property
      refine ⟨⟨Q, (mul_cutoff_iff_12 w x hx T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm

theorem symbol_families_12 (w : I → K) (x : Geom) (hr : PrimaryRank12 w)
    (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, sourceRank12Const ≤ ∑ T ∈ Finset.range (primaryCutoff12 + 1), r T ∧
      ∀ T ≤ primaryCutoff12, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow12 w T (e i)) ∧ LinearIndependent Geom (fun i => symbolAt x (e i)) := by
  classical
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval12 w x T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub12 w T) = ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub12 w 0) (V₂ := Symbol) (bankEval12 w x 0)
        rw [zero_cutoff_kernel_12, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub12 w (T + 1)) (V₂ := Symbol) (bankEval12 w x (T + 1))
        rw [kernel_finrank_12 w x hx, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]; exact h.symm
    obtain ⟨e, he, hmem⟩ := hr
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub12 w primaryCutoff12)) :=
      LinearIndependent.of_comp (bankSub12 w primaryCutoff12).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval12 w x T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval12 w x T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

def availability12 (w : I → K) (f : Row 4) : ℕ :=
  sSup {l : ℕ | ∃ T ≤ primaryCutoff12, ∃ P, BankRow12 w T P ∧ l ≤ requiredOrder12 T ∧
    ¬ f ^ (requiredOrder12 T + 1 - l) ∣ P}

private theorem avail12_bdd (w : I → K) (f : Row 4) :
    BddAbove {l : ℕ | ∃ T ≤ primaryCutoff12, ∃ P, BankRow12 w T P ∧ l ≤ requiredOrder12 T ∧
      ¬ f ^ (requiredOrder12 T + 1 - l) ∣ P} := by
  refine ⟨primaryCutoff12 / layerWidth2276 + 1, ?_⟩
  rintro l ⟨T, _, _, _, hl, _⟩
  exact hl.trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le primaryCutoff12 T)) 1)

theorem available12 {w : I → K} (f : Row 4) {T : ℕ} (hT : T ≤ primaryCutoff12)
    (P : Row 4) (hP : BankRow12 w T P) :
    f ^ (requiredOrder12 T - availability12 w f) ∣ P := by
  by_cases h : requiredOrder12 T ≤ availability12 w f
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]; exact one_dvd P
  · by_contra hnd
    let l := availability12 w f + 1
    have hl : l ≤ requiredOrder12 T := by omega
    have hmem : l ∈ {l : ℕ | ∃ T ≤ primaryCutoff12, ∃ P, BankRow12 w T P ∧
        l ≤ requiredOrder12 T ∧ ¬ f ^ (requiredOrder12 T + 1 - l) ∣ P} :=
      ⟨T, hT, P, hP, hl, by simpa [l, Nat.add_sub_add_right] using hnd⟩
    have hle : availability12 w f + 1 ≤ availability12 w f := le_csSup (avail12_bdd w f) hmem
    omega

theorem extremal12 {w : I → K} {f : Row 4} (hpos : 0 < availability12 w f) :
    ∃ T ≤ primaryCutoff12, ∃ P, BankRow12 w T P ∧ availability12 w f ≤ requiredOrder12 T ∧
      ∃ a ≤ requiredOrder12 T - availability12 w f, f ^ a ∣ P ∧ ¬ f ^ (a + 1) ∣ P := by
  classical
  have hne : {l : ℕ | ∃ T ≤ primaryCutoff12, ∃ P, BankRow12 w T P ∧ l ≤ requiredOrder12 T ∧
      ¬ f ^ (requiredOrder12 T + 1 - l) ∣ P}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [availability12, hemp] at hpos
  obtain ⟨T, hT, P, hP, hl, hnd⟩ := Nat.sSup_mem hne (avail12_bdd w f)
  have hex : ∃ n, ¬ f ^ n ∣ P := ⟨requiredOrder12 T + 1 - availability12 w f, hnd⟩
  let n := Nat.find hex
  have hn_nd : ¬ f ^ n ∣ P := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra hz
    have : n = 0 := by omega
    rw [this, pow_zero] at hn_nd; exact hn_nd (one_dvd P)
  have hn_le : n ≤ requiredOrder12 T + 1 - availability12 w f := Nat.find_min' hex hnd
  let a := n - 1
  have ha_dvd : f ^ a ∣ P := by
    by_contra hbad; exact Nat.find_min hex (by omega : a < n) hbad
  refine ⟨T, hT, P, hP, hl, a, by omega, ha_dvd, ?_⟩
  rwa [show a + 1 = n by omega]

def LayerBudget12 {n : ℕ} (s : Fin n → Shape) (l : Fin n → ℕ) : Prop :=
  layerNeed12 ≤ ∑ k ∈ Finset.range layerCount12,
    Left2276Bank12072.remaining12 (∑ i, (k + 1 - l i) * (s i).b) (∑ i, (k + 1 - l i) * (s i).j)

theorem layer_budget_12 {w : I → K} {n : ℕ} (f : Fin n → Row 4)
    (hirr : ∀ i, Irreducible (f i)) (hdiff : ∀ i j, i ≠ j → ¬ Associated (f i) (f j)) :
    LayerBudget12 (fun i => shape (f i)) (fun i => availability12 w (f i)) := by
  classical
  let l (i : Fin n) := availability12 w (f i)
  obtain ⟨x, hx, hsup⟩ := exists_fresh f
  obtain ⟨r, hrank, hfamilies⟩ := symbol_families_12 w x (primary_rank_12 w) hx
  have hnz : ∀ i, symbolAt x (f i) ≠ 0 := by
    intro i hz
    have hzero := hsup i
    rw [hz, MvPolynomial.support_zero, eq_comm, MvPolynomial.support_eq_empty] at hzero
    exact (hirr i).ne_zero hzero
  let cost (k : ℕ) := Left2276Bank12072.remaining12 (∑ i, (k + 1 - l i) * (shape (f i)).b)
    (∑ i, (k + 1 - l i) * (shape (f i)).j)
  have hcost (T : ℕ) (hT : T ≤ primaryCutoff12) :
      r T ≤ cost ((primaryCutoff12 - T) / layerWidth2276) := by
    obtain ⟨e, he, hei⟩ := hfamilies T hT
    let a (i : Fin n) := requiredOrder12 T - l i
    let product := ∏ i, symbolAt x (f i) ^ a i
    have hproduct : product ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hnz i)
    have hdiv (i : Fin (r T)) : (∏ j, f j ^ a j) ∣ e i := by
      apply Fintype.prod_dvd_of_isRelPrime
      · intro j k hjk
        exact ((hirr j).isRelPrime_iff_not_dvd.mpr
          (fun h => hdiff j k hjk ((hirr j).associated_of_dvd (hirr k) h))).pow
      · intro j; exact available12 (f j) hT _ (he i)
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
      unfold MvPolynomial.totalDegree; rw [hsup]
    have hj (i : Fin n) : MvPolynomial.weightedTotalDegree oldWeight (symbolAt x (f i)) =
        (shape (f i)).j := by
      change MvPolynomial.weightedTotalDegree Fin.val (symbolAt x (f i)) = indexDegree (f i)
      rw [K1_13_1.indexDegree_eq]; unfold MvPolynomial.weightedTotalDegree; rw [hsup]
    have hbP : product.totalDegree = ∑ i, a i * (shape (f i)).b := by
      simpa only [MvPolynomial.weightedTotalDegree_one, hb] using wd (1 : Fin 4 → ℕ)
    have hjP : MvPolynomial.weightedTotalDegree oldWeight product =
        ∑ i, a i * (shape (f i)).j := by rw [wd]; simp only [hj]
    have hsupport (i : Fin (r T)) (m : JetExp) (hm : m ∈ (symbolAt x (e i)).support) :
        m ∈ Left2276Bank12072.jetExponents12 := (he i).2.2.1 m (MvPolynomial.support_map_subset _ _ hm)
    exact Left2276Bank12072.cofactor_rank12 product hproduct hbP hjP (fun i => symbolAt x (e i)) hei
      hsupport (fun i => by simpa only [product, map_prod, map_pow] using map_dvd (symbolAt x) (hdiv i))
  have hsum := hrank.trans ((Finset.sum_le_sum fun T hT =>
    hcost T (Nat.le_of_lt_succ (Finset.mem_range.mp hT))).trans
    (sum_by_layer primaryCutoff12 layerWidth2276 (by decide) cost))
  change layerNeed12 ≤ ∑ k ∈ Finset.range layerCount12, cost k
  by_contra! small
  have cap : (∑ k ∈ Finset.range layerCount12, cost k) ≤ layerNeed12 - 1 := by omega
  have hsum' : sourceRank12Const ≤ layerWidth2276 * ∑ k ∈ Finset.range layerCount12, cost k := hsum
  exact (not_lt_of_ge (hsum'.trans (Nat.mul_le_mul_left layerWidth2276 cap))) hceil_12

/-! ### Bank 12 `ambCount12` Exact Formula, `ambient12`, `contactSpace12`, `vanishingBox12`, and `bank_layers_box_12` -/

private theorem mem_capped12 {d u t : ℕ} {e : JetExp} :
    e ∈ K1_13_2_2_3.cappedColumns (d : ℤ) (u : ℤ) (t : ℤ) ↔
      e.weight K1_13_2_2.gradeWeight = d ∧ e.weight oldWeight ≤ u ∧ e 3 ≤ t := by
  rw [K1_13_2_2_3.mem_cappedColumns, K1_13_2_2.mem_cumulativeColumns]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, by exact_mod_cast h3⟩

theorem ambCount12_eq (b j t : ℕ) (hb : b ≤ 12072) (hj : j ≤ 5179) (ht : t ≤ 1726) :
    (Left2276Bank12072.ambCount12 b j t : ℤ) =
      ∑ q ∈ Finset.range (b + 1),
        K1_13_2.cappedCount (Left2276Bank12072.gradeCap12 q : ℤ) (j : ℤ) (t : ℤ) := by
  classical
  let set0 (m : JetExp) (v : ℕ) : JetExp := m.erase 0 + Finsupp.single 0 v
  have hset0_0 (m : JetExp) (v : ℕ) : set0 m v 0 = v := by simp [set0]
  have hset0_ne (m : JetExp) (v : ℕ) {i : Fin 4} (hi : i ≠ 0) : set0 m v i = m i := by
    dsimp only [set0]
    rw [Finsupp.add_apply, Finsupp.erase_ne hi, Finsupp.single_eq_of_ne hi, add_zero]
  have hset0_g (m : JetExp) (v : ℕ) :
      (set0 m v).weight K1_13_2_2.gradeWeight = v + m 1 + m 2 + m 3 := by
    rw [ExpandedColumns6970.sumGrade, hset0_0,
      hset0_ne m v (by decide), hset0_ne m v (by decide), hset0_ne m v (by decide)]
  have hset0_o (m : JetExp) (v : ℕ) : (set0 m v).weight oldWeight = m.weight oldWeight := by
    rw [ExpandedColumns6970.sumOld, ExpandedColumns6970.sumOld,
      hset0_ne m v (by decide), hset0_ne m v (by decide), hset0_ne m v (by decide)]
  have hset0_id (m : JetExp) : set0 m (m 0) = m := by
    ext i; by_cases hi : i = 0
    · subst hi; exact hset0_0 m (m 0)
    · exact hset0_ne m (m 0) hi
  have hset0_set0 (m : JetExp) (v w : ℕ) : set0 (set0 m v) w = set0 m w := by
    ext i; by_cases hi : i = 0
    · subst hi; simp [set0]
    · rw [hset0_ne _ _ hi, hset0_ne _ _ hi, hset0_ne _ _ hi]
  let S := (Finset.range (b + 1)).sigma fun q =>
    K1_13_2_2_3.cappedColumns (Left2276Bank12072.gradeCap12 q : ℤ) (j : ℤ) (t : ℤ)
  have hcard : Left2276Bank12072.ambCount12 b j t = S.card := by
    unfold Left2276Bank12072.ambCount12
    refine Finset.card_bij'
      (fun m _ => ⟨m.weight K1_13_2_2.gradeWeight,
        set0 m (Left2276Bank12072.gradeCap12 (m.weight K1_13_2_2.gradeWeight) - (m 1 + m 2 + m 3))⟩)
      (fun u _ => set0 u.2 (u.1 - (u.2 1 + u.2 2 + u.2 3)))
      ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hcol, hfb, hfj, hft⟩ := Finset.mem_filter.mp hm
      have hexp := Left2276Bank12072.jetExponents12_finite.mem_toFinset.mp hcol
      have hq : m.weight K1_13_2_2.gradeWeight ∈ Finset.range (b + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hfb)
      have hsum : m.weight K1_13_2_2.gradeWeight = m 0 + m 1 + m 2 + m 3 := ExpandedColumns6970.sumGrade m
      have hcap : m 1 + m 2 + m 3 ≤ Left2276Bank12072.cap12 (m.weight K1_13_2_2.gradeWeight) := hexp.2.2.2
      have hgc : m 1 + m 2 + m 3 ≤ Left2276Bank12072.gradeCap12 (m.weight K1_13_2_2.gradeWeight) := by
        dsimp [Left2276Bank12072.gradeCap12]; omega
      refine Finset.mem_sigma.mpr ⟨hq, mem_capped12.mpr ⟨?_, ?_, ?_⟩⟩
      · dsimp only; rw [hset0_g]; omega
      · dsimp only; rw [hset0_o]; exact hfj
      · dsimp only; rw [hset0_ne _ _ (by decide)]; exact hft
    · rintro ⟨q, r⟩ hu
      obtain ⟨hq, hr⟩ := Finset.mem_sigma.mp hu
      have hqb : q ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      obtain ⟨hrg, hro, hrt⟩ := mem_capped12.mp hr
      dsimp only at hrg hro hrt
      have hrsum : r.weight K1_13_2_2.gradeWeight = r 0 + r 1 + r 2 + r 3 := ExpandedColumns6970.sumGrade r
      have hr123_le : r 1 + r 2 + r 3 ≤ Left2276Bank12072.gradeCap12 q := by omega
      have hr123_q : r 1 + r 2 + r 3 ≤ q := hr123_le.trans (Nat.min_le_left _ _)
      have hr123_c : r 1 + r 2 + r 3 ≤ Left2276Bank12072.cap12 q := hr123_le.trans (Nat.min_le_right _ _)
      refine Finset.mem_filter.mpr ⟨Left2276Bank12072.jetExponents12_finite.mem_toFinset.mpr
        ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · change (set0 r (q - (r 1 + r 2 + r 3))).weight K1_13_2_2.gradeWeight ≤ 12072
        rw [hset0_g]; omega
      · change (set0 r (q - (r 1 + r 2 + r 3))).weight oldWeight ≤ 5179
        rw [hset0_o]; omega
      · change set0 r (q - (r 1 + r 2 + r 3)) 3 ≤ 1726
        rw [hset0_ne _ _ (by decide)]; omega
      · change set0 r (q - (r 1 + r 2 + r 3)) 1 + set0 r (q - (r 1 + r 2 + r 3)) 2 +
            set0 r (q - (r 1 + r 2 + r 3)) 3 ≤
          Left2276Bank12072.cap12 ((set0 r (q - (r 1 + r 2 + r 3))).weight K1_13_2_2.gradeWeight)
        rw [hset0_ne _ _ (by decide), hset0_ne _ _ (by decide), hset0_ne _ _ (by decide), hset0_g]
        have hqeq : q - (r 1 + r 2 + r 3) + r 1 + r 2 + r 3 = q := by omega
        rw [hqeq]; exact hr123_c
      · change (set0 r (q - (r 1 + r 2 + r 3))).weight K1_13_2_2.gradeWeight ≤ b
        rw [hset0_g]; omega
      · change (set0 r (q - (r 1 + r 2 + r 3))).weight oldWeight ≤ j
        rw [hset0_o]; exact hro
      · change set0 r (q - (r 1 + r 2 + r 3)) 3 ≤ t
        rw [hset0_ne _ _ (by decide)]; exact hrt
    · intro m _
      have hsum : m.weight K1_13_2_2.gradeWeight = m 0 + m 1 + m 2 + m 3 := ExpandedColumns6970.sumGrade m
      rw [hset0_ne _ _ (by decide), hset0_ne _ _ (by decide), hset0_ne _ _ (by decide), hset0_set0]
      have h0 : m.weight K1_13_2_2.gradeWeight - (m 1 + m 2 + m 3) = m 0 := by omega
      rw [h0, hset0_id]
    · rintro ⟨q, r⟩ hu
      obtain ⟨_, hr⟩ := Finset.mem_sigma.mp hu
      obtain ⟨hrg, _, _⟩ := mem_capped12.mp hr
      dsimp only at hrg
      have hrsum : r.weight K1_13_2_2.gradeWeight = r 0 + r 1 + r 2 + r 3 := ExpandedColumns6970.sumGrade r
      have hr123_q : r 1 + r 2 + r 3 ≤ q := (show r 1 + r 2 + r 3 ≤ Left2276Bank12072.gradeCap12 q by omega).trans (Nat.min_le_left _ _)
      have hwg : (set0 r (q - (r 1 + r 2 + r 3))).weight K1_13_2_2.gradeWeight = q := by
        rw [hset0_g]; omega
      ext
      · exact hwg
      · rw [heq_eq_eq, hwg, hset0_ne _ _ (by decide), hset0_ne _ _ (by decide),
          hset0_ne _ _ (by decide), hset0_set0]
        have hr0 : Left2276Bank12072.gradeCap12 q - (r 1 + r 2 + r 3) = r 0 := by omega
        rw [hr0, hset0_id]
  rw [hcard]
  simp only [S, Finset.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact K1_13_2_2_3.capped_card K1_13_2_2_2.proof (Left2276Bank12072.gradeCap12 q : ℤ) (j : ℤ) (t : ℤ)

theorem jetColumns12_card_eq : Left2276Bank12072.jetColumns12.card = 37092968269485 := by
  have hflt : Left2276Bank12072.jetColumns12.filter (Left2276Bank12072.fitsBox12 12072 5179 1726) =
      Left2276Bank12072.jetColumns12 := by
    apply Finset.filter_true_of_mem
    intro m hm
    have h := Left2276Bank12072.jetExponents12_finite.mem_toFinset.mp hm
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have h1 : (Left2276Bank12072.jetColumns12.card : ℤ) = Left2276Bank12072.sourceCount12 := by
    rw [← hflt]
    exact ambCount12_eq 12072 5179 1726 le_rfl le_rfl le_rfl
  have h2 : Left2276Bank12072.sourceCount12 = 37092968269485 :=
    (Prod.mk.inj Left2276Bank12072.exact_moments12).1
  exact_mod_cast h1.trans h2

def ambient12 : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
  MvPolynomial.restrictSupport GenericField Left2276Bank12072.jetExponents12

instance ambient12_finite : Module.Finite GenericField ambient12 :=
  MvPolynomial.restrictSupport_finite Left2276Bank12072.jetExponents12_finite

theorem ambient12_dim : Module.finrank GenericField ambient12 = 37092968269485 := by
  have heq : (Left2276Bank12072.jetExponents12 : Set JetExp) =
      (Left2276Bank12072.jetColumns12 : Set JetExp) := by
    ext m; exact Left2276Bank12072.jetExponents12_finite.mem_toFinset.symm
  unfold ambient12
  rw [heq, MvPolynomial.finrank_restrictSupport_finset]
  exact jetColumns12_card_eq

def contactSpace12 (surfaces : Finset (Ideal GeoJets)) (n : ℕ) :
    Submodule GenericField ambient12 where
  carrier := {Q : ambient12 | ∀ P ∈ surfaces, ∀ a : Fin 4 →₀ ℕ,
    K1_13_6_1_2.multiOrder a < n →
      hassePartial a (Low6969SharedRational.toGeometric Q.1) ∈ P}
  zero_mem' := by
    intro P _ a _
    change hassePartial a (Low6969SharedRational.toGeometric (0 : MvPolynomial (Fin 4) GenericField)) ∈ P
    rw [map_zero, ← K1_13_6_1_2.taylor_coeff, map_zero]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact P.zero_mem
  add_mem' {u v} hu hv := by
    intro P hP a ha
    change hassePartial a (Low6969SharedRational.toGeometric (u.1 + v.1)) ∈ P
    rw [map_add, ← K1_13_6_1_2.taylor_coeff, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, K1_13_6_1_2.taylor_coeff]
    exact P.add_mem (hu P hP a ha) (hv P hP a ha)
  smul_mem' c u hu := by
    intro P hP a ha
    change hassePartial a (Low6969SharedRational.toGeometric (c • u.1)) ∈ P
    rw [← MvPolynomial.C_mul', map_mul, Low6969SharedRational.toGeometric, MvPolynomial.map_C,
      Low6969SharedShapeRank.hasse_C_mul]
    exact P.mul_mem_left _ (hu P hP a ha)

private theorem indexDegree_add_le2276 (P Q : Row 4) :
    indexDegree (P + Q) ≤ max (indexDegree P) (indexDegree Q) := by
  rw [K1_13_1.indexDegree_eq, K1_13_1.indexDegree_eq, K1_13_1.indexDegree_eq]
  rw [MvPolynomial.weightedTotalDegree]
  refine Finset.sup_le fun m hm => ?_
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact (MvPolynomial.le_weightedTotalDegree (fun i : Fin 4 => i.val) h).trans (le_max_left _ _)
  · exact (MvPolynomial.le_weightedTotalDegree (fun i : Fin 4 => i.val) h).trans (le_max_right _ _)

private theorem indexDegree_smul_le2276 (c : Geom) (P : Row 4) :
    indexDegree (c • P) ≤ indexDegree P := by
  rw [K1_13_1.indexDegree_eq, K1_13_1.indexDegree_eq, MvPolynomial.weightedTotalDegree]
  refine Finset.sup_le fun m hm =>
    MvPolynomial.le_weightedTotalDegree (fun i : Fin 4 => i.val) (MvPolynomial.support_smul hm)

def vanishingBox12 (Γ : Finset K) (s : K → Polynomial K) : Submodule Geom (Row 4) where
  carrier := {R : Row 4 | InBox (shape R) primaryBox12 ∧ ∀ γ ∈ Γ, atJet R (extend (s γ)) = 0}
  zero_mem' := ⟨⟨by change (0 : Row 4).totalDegree ≤ 12072; rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le _,
    by change indexDegree (0 : Row 4) ≤ 5179; rw [K1_13_1.indexDegree_eq]; simp [MvPolynomial.weightedTotalDegree],
    by change (0 : Row 4).degreeOf 3 ≤ 1726; rw [MvPolynomial.degreeOf_zero]; exact Nat.zero_le _⟩,
    fun _ _ => by simp [atJet]⟩
  add_mem' {P Q} hP hQ := by
    refine ⟨⟨(MvPolynomial.totalDegree_add P Q).trans (max_le hP.1.1 hQ.1.1),
      (indexDegree_add_le2276 P Q).trans (max_le hP.1.2.1 hQ.1.2.1),
      (MvPolynomial.degreeOf_add_le 3 P Q).trans (max_le hP.1.2.2 hQ.1.2.2)⟩, fun γ hγ => ?_⟩
    simp only [atJet, map_add]
    change atJet P (extend (s γ)) + atJet Q (extend (s γ)) = 0
    rw [hP.2 γ hγ, hQ.2 γ hγ, add_zero]
  smul_mem' c P hP := by
    refine ⟨⟨(MvPolynomial.totalDegree_smul_le c P).trans hP.1.1,
      (indexDegree_smul_le2276 c P).trans hP.1.2.1, ?_⟩, fun γ hγ => ?_⟩
    · change (c • P).degreeOf 3 ≤ primaryBox12.t
      rw [MvPolynomial.degreeOf_le_iff]
      intro m hm
      exact (MvPolynomial.le_degreeOf_of_mem_support 3 (MvPolynomial.support_smul hm)).trans hP.1.2.2
    · have h : jetEval (extend (s γ)) (c • P) = c • jetEval (extend (s γ)) P :=
        (jetEval (extend (s γ))).map_smul c P
      rw [jetEval_apply, jetEval_apply] at h
      rw [h, hP.2 γ hγ, smul_zero]

def PersistentBox12 (Γ : Finset K) (s : K → Polynomial K) (P : Ideal GeoJets) : Prop :=
  ∀ R ∈ vanishingBox12 Γ s, toGeneric R ∈ P

theorem common_avoider_box12 (Γ : Finset K) (s : K → Polynomial K)
    (surfaces : Finset (Ideal GeoJets))
    (hnot : ∀ P ∈ surfaces, ¬ PersistentBox12 Γ s P) :
    ∃ R ∈ vanishingBox12 Γ s, ∀ P ∈ surfaces, toGeneric R ∉ P := by
  classical
  let M := vanishingBox12 Γ s
  let forbidden (P : surfaces) : Submodule Geom M :=
    ((P.val.comap (MvPolynomial.map K1_13_6.genericCoeffs) : Ideal (Row 4)).restrictScalars Geom).comap
      M.subtype
  have hproper (P : surfaces) : forbidden P ≠ ⊤ := by
    intro h
    apply hnot P.val P.property
    intro R hR
    have hmem : (⟨R, hR⟩ : M) ∈ forbidden P := h ▸ Submodule.mem_top
    exact hmem
  obtain ⟨R, hR⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (ι := ↥surfaces) (K := Geom) (M := M) forbidden hproper
  exact ⟨R.val, R.property, fun P hP => hR ⟨P, hP⟩⟩

theorem derivative_mem_box12 {Γ s P R n} (hp : PersistentBox12 Γ s P)
    (hb : InBox (shape R) primaryBox12)
    (ho : ∀ γ ∈ Γ, OrderAt R (extend (s γ)) n) :
    ∀ a : Fin 4 →₀ ℕ, K1_13_6_1_2.multiOrder a < n →
      hassePartial a (toGeneric R) ∈ P := by
  intro a ha
  unfold toGeneric
  rw [← K1_13_6_1_2.map_hassePartial]
  exact hp _ ⟨K1_13_6_1_2.hasse_inBox a hb, fun γ hγ => K1_13_6_1_2.hasse_atJet_eq_zero ha (ho γ hγ)⟩

theorem local_order_box12 {Γ s R n} {P : Ideal GeoJets} [P.IsPrime]
    (hp : PersistentBox12 Γ s P) (hb : InBox (shape R) primaryBox12)
    (ho : ∀ γ ∈ Γ, OrderAt R (extend (s γ)) n) : VanishesTo P (toGeneric R) n :=
  K1_13_6_1_2_2.vanishesTo_of_hasse _ P n (fun a ha => derivative_mem_box12 hp hb ho a ha)

theorem bank_layers_box_12 {w Γ s} (hm : Messages2276 w Γ s)
    (surfaces : Finset (Ideal GeoJets))
    (hp : ∀ P ∈ surfaces, PersistentBox12 Γ s P) :
    layerNeed12 ≤ ∑ i ∈ Finset.range layerCount12,
      Module.finrank GenericField (contactSpace12 surfaces (i + 1)) := by
  obtain ⟨x, hx, _⟩ := exists_fresh (fun _ : Fin 0 => (0 : Row 4))
  obtain ⟨r, hr, hbank⟩ := symbol_families_12 w x (primary_rank_12 w) hx
  let cost (i : ℕ) :=
    Module.finrank GenericField (contactSpace12 surfaces (i + 1))
  have hcost : ∀ T ≤ primaryCutoff12, r T ≤ cost ((primaryCutoff12 - T) / layerWidth2276) := by
    intro T hT
    obtain ⟨e, he, hli⟩ := hbank T hT
    let V := contactSpace12 surfaces (requiredOrder12 T)
    let _ : Module.Finite GenericField V :=
      @FiniteDimensional.finiteDimensional_submodule GenericField ↥ambient12
        inferInstance inferInstance inferInstance inferInstance V
    let u (i : Fin (r T)) : V := ⟨
      ⟨Low6969SharedRational.toFraction (e i),
        fun m hm => (he i).2.2.1 m (Low6969SharedRational.support_fraction (e i) ▸ hm)⟩,
      fun P hP a ha => by
        rw [Low6969SharedRational.fraction_geometric]
        apply derivative_mem_box12 (hp P hP) (he i).1 _ a ha
        intro γ hγ
        obtain ⟨H, hH, hhits⟩ := hm.hits γ hγ
        exact order_of_contact_12 w (e i) hT (he i).2.1 (he i).2.2.2
          (Polynomial.natDegree_map_le.trans (hm.degree γ hγ)) hH
          (fun j hj => by rw [Polynomial.eval_map, Polynomial.eval₂_hom, hhits j hj])⟩
    have hu : LinearIndependent GenericField u :=
      (Low6969SharedRational.independent_fraction x e hli).of_comp
        (ambient12.subtype.comp V.subtype)
    have hcard := hu.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact hcard
  have hsum : sourceRank12Const ≤ layerWidth2276 * ∑ i ∈ Finset.range layerCount12, cost i :=
    hr.trans ((Finset.sum_le_sum fun i hi => hcost i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
      (sum_by_layer primaryCutoff12 layerWidth2276 (by decide) cost))
  change layerNeed12 ≤ ∑ i ∈ Finset.range layerCount12, cost i
  by_contra! hsmall
  have hcap : (∑ i ∈ Finset.range layerCount12, cost i) ≤ layerNeed12 - 1 := by omega
  exact (not_le_of_gt hceil_12) (hsum.trans (Nat.mul_le_mul_left _ hcap))

end
end Koala6974.Left2276Base
