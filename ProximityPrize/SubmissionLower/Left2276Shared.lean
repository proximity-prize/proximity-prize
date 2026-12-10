import ProximityPrize.SubmissionLower.Left2276Geo
import ProximityPrize.SubmissionLower.Left2276ExactAmb
import ProximityPrize.SubmissionLower.Z6970H2307PreciseOrdinary

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

/-!
# LeftBank 2256-2276 Polymorphic Shared Tally, Bank-12 Slope `(62, 28, 7)` Cutoff, Third-Cut Cover, and Dual-Bank Gate Dichotomy
-/

namespace Koala6974.Left2276Shared

namespace Tally2276
noncomputable section
open P3 (K)
open K1_13 (Row extend embed chart liftedChart shape)
open K1_13_6 (GeoJets Pieces CurveSections toGeneric)
open K1_13_6_2 (JetPoint actualPoint actualPoint_injective Demand maximal_demand Box4 Box5 graphBox)
open Low6969GeometryCut_2 (Branch Chart4 Chart5 Slice4 Slice5)
open Low6969ActiveCycle (Chart Section Slice)
open Low6969Prices (taylorLength)
open Low6969SharedTally (Data hasBranch)
open Koala6974.Left2276Base (SmallFactor2276 CutInput2276)
open Koala6974.Left2276Geo.Cut2 (chart4_2276)
open Koala6974.Left2276Geo.Cut21 (h5chart_2276)
open scoped Polynomial BigOperators
variable {Γ : Finset K} {s : K → Polynomial K} {f Q : Row 4} {qBox : K1_13.Shape} {W l : ℕ} {S : Set (Ideal GeoJets)}
theorem data_points_card (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l) (b : Branch f Q l) : (D.points b).card = (D.demanded b).card := by
  classical
  unfold Data.points
  apply Finset.card_image_of_injOn
  intro γ hγ δ hδ heq
  exact input.distinct (D.label_sub b (D.demand_sub b hγ)) (D.label_sub b (D.demand_sub b hδ))
    (Polynomial.map_injective embed embed.injective (actualPoint_injective heq))

theorem data_points_on (D : Data Γ s f Q l S) (_input : CutInput2276 Γ s f Q qBox W l) (b : Branch f Q l) (p : JetPoint) (hp : p ∈ D.points b) : b.Contains p := by
  classical
  unfold Data.points at hp
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
  exact D.label_on b γ (D.demand_sub b hγ)

theorem data_points_next (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l) (b : Branch f Q l) (p : JetPoint) (hp : p ∈ D.points b) :
    MvPolynomial.eval p b.next = 0 := by
  classical
  unfold Data.points at hp
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
  apply b.next_actual (D.label_on b γ (D.demand_sub b hγ))
  simpa only [Polynomial.natDegree_map] using input.degree γ (D.label_sub b (D.demand_sub b hγ))


theorem data_four (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l) :
    ∀ b∈D.branches, Box4 (chart (taylorLength+1) (shape f).chamber) b.member ∧
      (∀ p∈D.points b, b.Contains p) ∧ Slice4 b (D.points b) := by
  let points := D.points
  let points_card := data_points_card D input
  let points_on := data_points_on D input
  let points_next := data_points_next D input
  let contains_label := D.label_on
  let label_sub := D.label_sub
  let demand_sub := D.demand_sub
  let demand_multiple := D.demand_multiple
  intro b hb
  obtain ⟨hmember, hnext, hvalue⟩ := chart4_2276 input.small b
  refine ⟨hmember, points_on b, ?_⟩
  by_cases hs : b.Simple
  · exact Or.inr ⟨b.next, hnext, b.next_proper hs, points_next b⟩
  rcases (demand_multiple b hb hs).2.2 with hone | ⟨x, a, hwit, heq⟩
  · exact Or.inl (by rw [points_card, hone])
  obtain ⟨D, hD, hEval⟩ := hvalue x a
  obtain ⟨δ, hδ, hδvalue⟩ := hwit
  have hδon := contains_label b δ hδ
  have hproper : D ∉ b.curve := fun hmem =>
    hδvalue ((hEval _ (input.degree δ (label_sub b hδ)) hδon).mp (hδon.1 hmem))
  refine Or.inr ⟨D, hD, hproper, ?_⟩
  intro p hp
  classical
  unfold Data.points at hp
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
  have hvalueγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
  exact (hEval _ (input.degree γ (label_sub b (demand_sub b hγ)))
    (contains_label b γ (demand_sub b hγ))).mpr hvalueγ

theorem data_five (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l) :
    ∀ b∈D.branches, Box5 (graphBox (shape f).chamber) 1 b.graph ∧
      (∃ E, Box5 (liftedChart (taylorLength+1) (shape f).chamber) (taylorLength+1) E ∧
        Associated (b.onGraph E) (b.localMap b.member)) ∧
      (∀ p∈D.points b, b.Contains p) ∧ Slice5 b (D.points b) := by
  let points := D.points
  let points_card := data_points_card D input
  let points_on := data_points_on D input
  let points_next := data_points_next D input
  let contains_label := D.label_on
  let label_sub := D.label_sub
  let demand_sub := D.demand_sub
  let demand_multiple := D.demand_multiple
  intro b hb
  obtain ⟨hgraph, E, H, hE, hEeq, hH, hHeq, hvalue⟩ := h5chart_2276 f Q l input.small b
  refine ⟨hgraph, ⟨E, hE, hEeq⟩, points_on b, ?_⟩
  by_cases hs : b.Simple
  · exact Or.inr ⟨H, hH, b.lifted_proper_of_associated hHeq (b.next_proper hs),
      fun p hp hon => b.lifted_zero_of_associated hHeq hon (points_next b p hp)⟩
  rcases (demand_multiple b hb hs).2.2 with hone | ⟨x, a, hwit, heq⟩
  · exact Or.inl (by rw [points_card, hone])
  obtain ⟨D, hD, hEval⟩ := hvalue x a
  obtain ⟨δ, hδ, hδvalue⟩ := hwit
  have hδon := contains_label b δ hδ
  refine Or.inr ⟨D, hD, b.lifted_proper_of_nonzero (actualPoint (extend (s δ))) hδon ?_, ?_⟩
  · exact fun hzero => hδvalue ((hEval _ (input.degree δ (label_sub b hδ)) hδon).mp hzero)
  · intro p hp hon
    classical
  unfold Data.points at hp
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
    have hvalueγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
    exact (hEval _ (input.degree γ (label_sub b (demand_sub b hγ))) hon).mpr hvalueγ

theorem data_bent {R : Low48BentCycle.Family} (D : Data Γ s f Q l S)
    (input : CutInput2276 Γ s f Q qBox W l) (hchart : ∀ b : Branch f Q l, Chart R b) :
    ∀ b∈D.branches, Section R 2 b.graph ∧
      (∃ E, Section R 3 E ∧ Associated (b.onGraph E) (b.localMap b.member)) ∧
      (∀ p∈D.points b,b.Contains p) ∧ Slice R b (D.points b) := by
  let points := D.points
  let points_card := data_points_card D input
  let points_on := data_points_on D input
  let points_next := data_points_next D input
  let contains_label := D.label_on
  let label_sub := D.label_sub
  let demand_sub := D.demand_sub
  let demand_multiple := D.demand_multiple
  intro b hb
  obtain ⟨hgraph, E, H, hE, hEeq, hH, hHeq, hvalue⟩ := hchart b
  refine ⟨hgraph, ⟨E, hE, hEeq⟩, points_on b, ?_⟩
  by_cases hs : b.Simple
  · exact Or.inr ⟨H, hH, b.lifted_proper_of_associated hHeq (b.next_proper hs),
      fun p hp hon => b.lifted_zero_of_associated hHeq hon (points_next b p hp)⟩
  rcases (demand_multiple b hb hs).2.2 with hone | ⟨x, a, hwit, heq⟩
  · exact Or.inl (by rw [points_card, hone])
  obtain ⟨D, hD, hEval⟩ := hvalue x a
  obtain ⟨δ, hδ, hδvalue⟩ := hwit
  have hδon := contains_label b δ hδ
  refine Or.inr ⟨D, hD, b.lifted_proper_of_nonzero (actualPoint (extend (s δ))) hδon ?_, ?_⟩
  · exact fun hzero => hδvalue ((hEval _ (input.degree δ (label_sub b hδ)) hδon).mp hzero)
  · intro p hp hon
    classical
  unfold Data.points at hp
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
    have hvalueγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
    exact (hEval _ (input.degree γ (label_sub b (demand_sub b hγ))) hon).mpr hvalueγ

theorem data_pieces (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l) :
    ∃ (C : Pieces Γ) (B : Finset K), C.curves s ∧ (∀ i, 0<C.degree i) ∧
      (∀ γ∈Γ, hasBranch f Q l S (extend (s γ)) → γ ∈ C.union ∪ B) ∧
      2*C.total+B.card ≤ ∑ b∈D.branches, b.weight*(D.points b).card := by
  classical
  let branches := D.branches
  let labels := D.labels
  let demanded := D.demanded
  let demand_simple := D.demand_simple
  let points := D.points
  let points_card := data_points_card D input
  let points_on := data_points_on D input
  let points_next := data_points_next D input
  let contains_label := D.label_on
  let label_sub := D.label_sub
  let demand_sub := D.demand_sub
  let demand_multiple := D.demand_multiple
  let simple := branches.filter Branch.Simple
  let multiple := branches.filter (fun b => ¬ b.Simple)
  let e := multiple.equivFin
  let C : Pieces Γ :=
    { n := multiple.card
      piece := fun i => labels (e.symm i).val
      subset := fun i => label_sub (e.symm i).val
      degree := fun i => (demanded (e.symm i).val).card }
  let B := simple.biUnion labels
  have hmultiple (i : Fin C.n) := Finset.mem_filter.mp (e.symm i).property
  refine ⟨C, B,
    fun i => (demand_multiple _ (hmultiple i).1 (hmultiple i).2).2.1,
    fun i => (demand_multiple _ (hmultiple i).1 (hmultiple i).2).1, ?_, ?_⟩
  · intro γ hγ hm
    obtain ⟨b,hb,hlabel⟩ := D.covered γ hγ hm
    by_cases hs : b.Simple
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨b, Finset.mem_filter.mpr ⟨hb, hs⟩, hlabel⟩)
    have hbm : b ∈ multiple := Finset.mem_filter.mpr ⟨hb, hs⟩
    apply Finset.mem_union_left _
    refine Finset.mem_biUnion.mpr ⟨e ⟨b, hbm⟩, Finset.mem_univ _, ?_⟩
    change γ ∈ labels (e.symm (e ⟨b, hbm⟩)).val
    simpa only [Equiv.symm_apply_apply] using hlabel
  · have htotal : C.total = ∑ b ∈ multiple, (demanded b).card := by
      calc
        C.total = ∑ b : multiple, (demanded b.val).card :=
          Equiv.sum_comp e.symm (fun b : multiple => (demanded b.val).card)
        _ = _ := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_attach multiple (fun b => (demanded b).card)
    have hsimple : (∑ b ∈ simple, b.weight * (points b).card) =
        ∑ b ∈ simple, (labels b).card := by
      apply Finset.sum_congr rfl
      intro b hb
      have hs := (Finset.mem_filter.mp hb).2
      rw [points_card, demand_simple b hs, Branch.weight, ite_eq_left hs, one_mul]
    have hmult : (∑ b ∈ multiple, b.weight * (points b).card) = 2 * C.total := by
      rw [htotal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hs := (Finset.mem_filter.mp hb).2
      rw [points_card, Branch.weight, ite_eq_right hs]
    have hpart : (∑ b ∈ simple, b.weight * (points b).card) +
        (∑ b ∈ multiple, b.weight * (points b).card) =
        ∑ b ∈ branches, b.weight * (points b).card :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hB : B.card ≤ ∑ b ∈ simple, (labels b).card := Finset.card_biUnion_le
    have hpay : 2 * C.total + B.card ≤ ∑ b ∈ branches, b.weight * (points b).card := by
      rw [← hpart, hsimple, hmult, Nat.add_comm (∑ b ∈ simple, (labels b).card)]
      exact Nat.add_le_add_left hB _
    exact hpay

end
end Tally2276

namespace TallyOld2276
noncomputable section
open P3 (K)
open K1_13 (Row Shape shape InBox ceilDiv mixed32 chart)
open K1_13_6 (GeoJets toGeneric intersectionIdeal cycleLength)
open K1_13_6_2_4 (oldEmbedding)
open Low6969GeometryCut_2 (Branch)
open Low6969Prices (taylorLength tiltedSurface)
open Low6969SharedTally (Data)
open Low6969SharedTallyOld (orderCost)
open Koala6974.Left2276Base (SmallFactor2276 CutInput2276)
open Koala6974.Left2276Geo.Cut23 (budget5Gen)
open scoped BigOperators Polynomial
variable {Γ : Finset K} {s : K → Polynomial K} {f Q : Row 4} {qBox : Shape} {W l : ℕ} {S : Set (Ideal GeoJets)}

def surfaceNumerator32Gen (p q : Shape) : ℕ :=
  min (mixed32 p q (chart (taylorLength + 1) p) (chart (taylorLength + 2) p)) (budget5Gen p q)

theorem four_budget_gen (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (hq : K1_13_6_2_3.ChamberBox qBox)
    (weight : Ideal GeoJets → ℕ)
    (hcut : ∀ b ∈ D.branches, (weight b.surface : ℕ∞) ≤
      cycleLength (intersectionIdeal f Q) b.surface b.base.isPrime) :
    32 * orderCost D weight ≤
      mixed32 (shape f).chamber qBox (chart (taylorLength + 1) (shape f).chamber)
        (chart (taylorLength + 2) (shape f).chamber) := by
  have h := Koala6974.Left2276Geo.SharedCycleFour2276.bound_with_cut_2276 K1_13_6_2_3_1.proof
    (K1_13_6_2_3_2.of_children
      K1_13_6_2_3_2_1.proof K1_13_6_2_3_2_2.proof K1_13_6_2_3_2_3.proof
      K1_13_6_2_3_2_4.proof K1_13_6_2_3_2_5.proof K1_13_6_2_3_2_6.proof)
    (K1_13_6_2_3_3.of_children K1_13_6_2_3_3_1.proof
      (K1_13_6_2_3_3_2.of_children K1_13_6_2_3_3_2_1.proof K1_13_6_2_3_3_2_2.proof))
    f Q Q l input.small input.proper qBox hq input.box weight
    D.branches D.points (Koala6974.Left2276Shared.Tally2276.data_four D input) (fun b hb => ⟨b.base, hcut b hb⟩)
  have hh := (le_div_iff₀ (by norm_num : (0 : ℚ) < 32)).mp h
  apply (Nat.cast_le (α := ℚ)).mp
  simp only [orderCost, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, mul_comm (32 : ℚ)]
  simpa only [Nat.cast_mul] using hh

theorem legacy_budget_gen (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (hq : K1_13_6_2_4.Chamber qBox)
    (weight : Ideal GeoJets → ℕ)
    (hcut : ∀ b ∈ D.branches, (weight b.surface : ℕ∞) ≤
      cycleLength (intersectionIdeal f Q) b.surface b.base.isPrime) :
    32 * orderCost D weight ≤ budget5Gen (shape f).chamber qBox := by
  have h := Koala6974.Left2276Geo.SharedCycleLegacy2276.bound_with_weights_gen_2276
    f Q l input.small input.proper qBox hq input.box
    weight D.branches D.points (Koala6974.Left2276Shared.Tally2276.data_five D input) hcut
  apply (Nat.cast_le (α := ℚ)).mp
  simpa only [orderCost, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using h

theorem surface_budget_gen (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (hq : K1_13_6_2_3.ChamberBox qBox)
    (weight : Ideal GeoJets → ℕ)
    (hcut : ∀ b ∈ D.branches, (weight b.surface : ℕ∞) ≤
      cycleLength (intersectionIdeal f Q) b.surface b.base.isPrime) :
    32 * orderCost D weight ≤ surfaceNumerator32Gen (shape f).chamber qBox :=
  le_min (four_budget_gen D input hq weight hcut)
    (legacy_budget_gen D input ⟨hq.1, hq.2.1⟩ weight hcut)

theorem bent_budget_gen (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (hq : Low48BentLattice.Chamber (qBox, 0))
    (weight : Ideal GeoJets → ℕ)
    (hcut : ∀ b ∈ D.branches, (weight b.surface : ℕ∞) ≤
      cycleLength (intersectionIdeal f Q) b.surface b.base.isPrime)
    (hguard : Low6969Prices.tiltedFits (shape f)) :
    (60 * 32) * orderCost D weight ≤ tiltedSurface (shape f).chamber qBox := by
  let p := (shape f).chamber
  have ht : 1 ≤ p.t := input.small.2.1
  have hfamily := Low6969SharedBentCaps.caps_chamber (K1_13_7_1.shape_chamber f).1 ht hguard.1 hq
  let R := Low48BentCycle.rawFamily (Low6969SharedBentCaps.caps p qBox)
  let B := Low48BentCycle.capFamily (Low6969SharedBentCaps.caps p qBox)
  have h := Koala6974.Left2276Geo.SharedCycleBound2276.bound_with_cut_2276 (R := R) (B := B)
    Low6969SharedBentCaps.ordinary_doubled f Q Q l input.small input.proper weight
    (Low48BentCycle.old_section ⟨le_max_left _ _, le_rfl, le_rfl⟩)
    (Low48BentCycle.old_section input.box)
    D.branches D.points (Koala6974.Left2276Shared.Tally2276.data_bent D input (Low6969SharedBentCaps.chart qBox ht))
    (fun b hb => ⟨b.base, hcut b hb⟩)
  have hh := (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℚ) ≤ 60 * 32)).trans
    (Low6969SharedBentCaps.ordinary_budget hfamily)
  apply (Nat.cast_le (α := ℚ)).mp
  simpa only [orderCost, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using hh

end
end TallyOld2276

namespace Slope12
open K1_13 (Shape)
open Low6969Prices (tiltedFits)
open Low6969SharedPrice (Surface Rate coord weights surfaceScale expression)

def slope12 : Shape := ⟨62, 28, 7⟩

def deficit12 (r a : ℕ) (f : Shape) : Shape :=
  ⟨r * slope12.b - a * f.b, r * slope12.j - a * f.j, r * slope12.t - a * f.t⟩

def RateFits12 (f : Shape) (u : Rate) : Prop :=
  let p := coord slope12 u.pivot
  let q := coord f u.pivot
  let w := weights u.kind f
  let target := 3 * surfaceScale u.kind * u.amount
  (u.kind = .tilted → tiltedFits f) ∧
  0 < u.split ∧ u.split * p < q ∧
  (∀ i, p * coord f i ≤ q * coord slope12 i) ∧
  (∀ useIndex : Bool, expression w slope12 useIndex u.topIndex ≤ target) ∧
  (∀ useIndex : Bool, expression w (deficit12 q p f) useIndex u.topIndex ≤ target * (q - u.split * p))

instance (f : Shape) (u : Rate) : Decidable (RateFits12 f u) := by
  unfold RateFits12
  infer_instance

private theorem expression_line_12 (w f : Shape) (r a : ℕ) (u t : Bool)
    (hb : a * f.b ≤ r * slope12.b) (hj : a * f.j ≤ r * slope12.j) (ht : a * f.t ≤ r * slope12.t) :
    expression w (deficit12 r a f) u t + a * expression w f u t = r * expression w slope12 u t := by
  have b := Nat.sub_add_cancel hb
  have j := Nat.sub_add_cancel hj
  have h := Nat.sub_add_cancel ht
  cases u <;> cases t <;> simp only [expression, deficit12, Bool.false_eq_true, ↓reduceIte]
  all_goals
    rw [mul_add, mul_add]
    simp only [mul_assoc, ← mul_add]
    ring_nf at b j h ⊢
    nlinarith only [congrArg (fun z => w.b * z) b, congrArg (fun z => w.b * z) j,
      congrArg (fun z => w.j * z) j, congrArg (fun z => w.t * z) j, congrArg (fun z => w.t * z) h]

private theorem affine_of_endpoints_12 (p q s x y W r a : ℕ)
    (hp : 0 < p) (hb : a * q ≤ r * p)
    (h₀ : x ≤ W) (h₁ : (q : ℤ) * x - p * y ≤ (q - (s : ℤ) * p) * W) :
    (r : ℤ) * x - a * y ≤ (r - (s : ℤ) * a) * W := by
  have hq : (0 : ℤ) < p := by exact_mod_cast hp
  have hr : (a : ℤ) * q ≤ (r : ℤ) * p := by exact_mod_cast hb
  have hzero : (0 : ℤ) ≤ (W : ℤ) - x := sub_nonneg.mpr (by exact_mod_cast h₀)
  have hA := mul_nonneg (sub_nonneg.mpr hr) hzero
  have hB := mul_nonneg (Int.natCast_nonneg a)
    (show 0 ≤ (p : ℤ) * ((y : ℤ) - s * W) - q * ((x : ℤ) - W) by linarith)
  apply sub_nonneg.mp
  refine nonneg_of_mul_nonneg_left ?_ hq
  have ident : (p : ℤ) * (((r : ℤ) - s * a) * W - ((r : ℤ) * x - a * y)) =
      ((r : ℤ) * p - a * q) * ((W : ℤ) - x) + a * (p * ((y : ℤ) - s * W) - q * ((x : ℤ) - W)) := by ring
  rw [mul_comm, ident]
  exact add_nonneg hA hB

private theorem pivot_pos_12 (i : Fin 3) : 0 < coord slope12 i := by fin_cases i <;> decide

theorem rate_bound_12 {f : Shape} {u : Rate} (hu : RateFits12 f u) (r a : ℕ)
    (hfit : ∀ i, a * coord f i ≤ r * coord slope12 i) (chooseWidth : Bool) :
    expression (weights u.kind f) (deficit12 r a f) chooseWidth u.topIndex ≤
      (3 * surfaceScale u.kind * u.amount) * (r - u.split * a) := by
  let p := coord slope12 u.pivot
  let q := coord f u.pivot
  let W := 3 * surfaceScale u.kind * u.amount
  let w := weights u.kind f
  obtain ⟨_, hs, hpos, hcoord, h₀, h₁⟩ := hu
  have hp : 0 < p := pivot_pos_12 u.pivot
  have hfitPivot : a * q ≤ r * p := hfit u.pivot
  have har : u.split * a ≤ r := by
    by_contra! hbad
    have hleft := Nat.mul_lt_mul_of_pos_right hbad hp
    have hright := Nat.mul_le_mul_left a (Nat.le_of_lt hpos)
    exact (not_lt_of_ge (hfitPivot.trans' (by
      simpa only [mul_left_comm, mul_assoc, mul_comm] using hright : u.split * a * p ≤ a * q))) hleft
  have f0 := expression_line_12 w f q p chooseWidth u.topIndex (hcoord 0) (hcoord 1) (hcoord 2)
  have f1 := expression_line_12 w f r a chooseWidth u.topIndex (hfit 0) (hfit 1) (hfit 2)
  have hend : ((q : ℤ) * expression w slope12 chooseWidth u.topIndex -
      p * expression w f chooseWidth u.topIndex) ≤ (q - (u.split : ℤ) * p) * W := by
    have hnum : expression w (deficit12 q p f) chooseWidth u.topIndex ≤ W * (q - u.split * p) := h₁ chooseWidth
    have hnum' : (expression w (deficit12 q p f) chooseWidth u.topIndex : ℤ) ≤
        (W : ℤ) * (q - (u.split : ℤ) * p) := by
      have hh : (expression w (deficit12 q p f) chooseWidth u.topIndex : ℤ) ≤
          (W : ℤ) * ((q - u.split * p : ℕ) : ℤ) := by exact_mod_cast hnum
      change u.split * p < q at hpos
      rwa [Int.ofNat_sub (Nat.le_of_lt hpos)] at hh
    have hline : (expression w (deficit12 q p f) chooseWidth u.topIndex : ℤ) +
        p * expression w f chooseWidth u.topIndex = q * expression w slope12 chooseWidth u.topIndex := by
      exact_mod_cast f0
    nlinarith
  have haff := affine_of_endpoints_12 p q u.split _ _ W r a hp hfitPivot (h₀ chooseWidth) hend
  have hline : (expression w (deficit12 r a f) chooseWidth u.topIndex : ℤ) +
      a * expression w f chooseWidth u.topIndex = r * expression w slope12 chooseWidth u.topIndex := by
    exact_mod_cast f1
  have hgoal : (expression w (deficit12 r a f) chooseWidth u.topIndex : ℤ) ≤
      (W : ℤ) * (r - (u.split : ℤ) * a) := by nlinarith
  rw [← Nat.cast_mul, ← Nat.cast_sub har, ← Nat.cast_mul] at hgoal
  exact_mod_cast hgoal

theorem chamber_bound_12 {f : Shape} {u : Rate} (hu : RateFits12 f u) (r a : ℕ)
    (hfit : ∀ i, a * coord f i ≤ r * coord slope12 i) (g : Shape)
    (hg : K1_13.InBox g (deficit12 r a f)) (hgt : 3 * g.t ≤ g.j) :
    3 * ((weights u.kind f).b * g.chamber.b + (weights u.kind f).j * g.j + (weights u.kind f).t * g.t) ≤
      (3 * surfaceScale u.kind * u.amount) * (r - u.split * a) := by
  let w := weights u.kind f
  let d := deficit12 r a f
  have hgB : g.b ≤ d.b := hg.1
  have hgJ : g.j ≤ d.j := hg.2.1
  have hgT : g.t ≤ d.t := hg.2.2
  have hTop : 3 * g.t ≤ (if u.topIndex then d.j else 3 * d.t) := by
    split
    · exact hgt.trans hgJ
    · exact Nat.mul_le_mul_left _ hgT
  have component (i : Bool)
      (hB : max g.b g.j ≤ (if i then d.j else d.b)) :
      3 * (w.b * g.chamber.b + w.j * g.j + w.t * g.t) ≤ expression w d i u.topIndex := by
    change 3 * (w.b * max g.b g.j + w.j * g.j + w.t * g.t) ≤ _
    unfold expression
    calc
      _ = 3 * w.b * max g.b g.j + 3 * w.j * g.j + w.t * (3 * g.t) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ hB) (Nat.mul_le_mul_left _ hgJ)) (Nat.mul_le_mul_left _ hTop)
  rcases le_total d.b d.j with h | h
  · exact (component true (max_le (hgB.trans h) hgJ)).trans (rate_bound_12 hu r a hfit true)
  · exact (component false (max_le hgB (hgJ.trans h))).trans (rate_bound_12 hu r a hfit false)

end Slope12

namespace TallyNew2276
noncomputable section
open P3 (K)
open K1_13 (Row Shape shape InBox chart)
open K1_13_6 (GeoJets toGeneric cycleLength intersectionIdeal)
open K1_13_6_2_4 (oldEmbedding)
open K1_13_6_1_2 (VanishesTo cycleLength_ge_order pair_height)
open Low6969GeometryCut_2 (Branch)
open Low6969Prices (taylorLength)
open Low6969SharedPrice (Rate coord weights surface surfaceScale)
open Low6969SharedTally (Data)
open Low6969SharedTallyNew (tally)
open MvPolynomial Finset
open scoped Polynomial BigOperators
open Low6969SharedChooseCut (minimal_pair mem_of_order)
open Koala6974.Left2276Base (SmallFactor2276 CutInput2276)
open Slope12 (slope12 deficit12 RateFits12 chamber_bound_12)
variable {Γ : Finset K} {s : K → Polynomial K} {f Q : Row 4} {qBox : Shape} {W l : ℕ} {S : Set (Ideal GeoJets)}

private theorem scale_limit {x y e : ℕ} (h : ∀ N > 0, N * x ≤ N * y + e) : x ≤ y := by
  by_contra! hh
  have hb := h (e + 1) (by omega)
  have hc := Nat.mul_le_mul_left (e + 1) (show y + 1 ≤ x by omega)
  rw [Nat.mul_add, Nat.mul_one] at hc
  omega

private theorem power_box (G : Row 4) (N : ℕ) :
    InBox (shape (G ^ N)) ⟨N * (shape G).chamber.b + 3, N * (shape G).j + 3, N * (shape G).t + 1⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · have h := weightedTotalDegree_pow_le (1 : Fin 4 → ℕ) G N
    rw [weightedTotalDegree_one, weightedTotalDegree_one] at h
    exact (h.trans (Nat.mul_le_mul_left _ (le_max_left _ _))).trans (Nat.le_add_right _ _)
  · have h := weightedTotalDegree_pow_le (Fin.val : Fin 4 → ℕ) G N
    rw [← K1_13_1.indexDegree_eq, ← K1_13_1.indexDegree_eq] at h
    exact h.trans (Nat.le_add_right _ _)
  · have h := weightedTotalDegree_pow_le (Pi.single (3 : Fin 4) 1) G N
    simp only [weightedTotalDegree_piSingle] at h
    exact h.trans (Nat.le_add_right _ _)

private theorem power_order {P : Ideal GeoJets} [P.IsPrime] {G : Row 4} {n : ℕ}
    (h : VanishesTo P (toGeneric G) n) (N : ℕ) : VanishesTo P (toGeneric (G ^ N)) (N * n) := by
  let L := Localization.AtPrime P
  change algebraMap GeoJets L (toGeneric (G ^ N)) ∈ IsLocalRing.maximalIdeal L ^ (N * n)
  unfold toGeneric
  rw [map_pow, map_pow, Nat.mul_comm N n, pow_mul]
  exact Ideal.pow_mem_pow h _

theorem four_count_2276 (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (G : Row 4) (hproper : ¬ f ∣ G)
    (n amount : ℕ) (hn : 0 < n) (hv : K1_13_8.Valid (shape f))
    (hcut : ∀ b ∈ F, ∃ h : (intersectionIdeal f G).IsMinimalPrime b.surface,
      @VanishesTo _ _ b.surface h.isPrime (toGeneric G) n)
    (hrate : surface .ordinary (shape f) (shape G).chamber ≤ 32 * amount * n) :
    tally D F ≤ amount := by
  let Wgt := weights .ordinary (shape f)
  have hbase : Wgt.b * (shape G).chamber.b + Wgt.j * (shape G).j + Wgt.t * (shape G).t ≤ 32 * amount * n := by
    rw [Low6969SharedPrice.surface_ordinary_eq_weights hv] at hrate
    change _ ≤ _ at hrate
    exact hrate
  have hall (N : ℕ) (hN : 0 < N) :
      N * (32 * n * tally D F) ≤ N * (32 * n * amount) + (Wgt.b * 3 + Wgt.j * 3 + Wgt.t) := by
    let q : Shape := ⟨N * (shape G).chamber.b + 3, N * (shape G).j + 3, N * (shape G).t + 1⟩
    have hCh : K1_13_6_2_3.ChamberBox q := by
      have ht := (K1_13_7_1.shape_chamber G).2
      have hj := Nat.mul_le_mul_left N ht
      have hb := Nat.mul_le_mul_left N (le_max_right (shape G).b (shape G).j)
      refine ⟨?_, ?_, ?_⟩
      · change N * (shape G).j + 3 ≤ N * max (shape G).b (shape G).j + 3
        exact Nat.add_le_add_right hb _
      · change 3 * (N * (shape G).t + 1) ≤ N * (shape G).j + 3
        rw [show 3 * (N * (shape G).t + 1) = N * (3 * (shape G).t) + 3 by ring]
        exact Nat.add_le_add_right hj _
      · dsimp [q]; omega
    have hp' : ¬ f ∣ G ^ N := fun h => hproper (input.small.1.prime.dvd_of_dvd_pow h)
    have hdata (b : Branch f Q l) (hb : b ∈ F) :
        ∃ h : (intersectionIdeal f (G ^ N)).IsMinimalPrime b.surface,
          ((N * n : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal f (G ^ N)) b.surface h.isPrime := by
      obtain ⟨hP, horder⟩ := hcut b hb
      let _ := hP.isPrime
      have hheight := pair_height (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
        (K1_13_7_1.proper_generic f G input.small.1 hproper) hP
      have hmem : toGeneric f ∈ b.surface := hP.le (Ideal.subset_span (by simp))
      have ho := power_order horder N
      have hmin := minimal_pair input.small.1 hp' hheight hmem
        (mem_of_order (Nat.mul_pos hN hn) ho)
      exact ⟨hmin, cycleLength_ge_order hheight hmem ho⟩
    have hbound := Koala6974.Left2276Geo.SharedCycleFour2276.bound_with_cut_2276 K1_13_6_2_3_1.proof
      (K1_13_6_2_3_2.of_children
        K1_13_6_2_3_2_1.proof K1_13_6_2_3_2_2.proof K1_13_6_2_3_2_3.proof
        K1_13_6_2_3_2_4.proof K1_13_6_2_3_2_5.proof K1_13_6_2_3_2_6.proof)
      (K1_13_6_2_3_3.of_children K1_13_6_2_3_3_1.proof
        (K1_13_6_2_3_3_2.of_children K1_13_6_2_3_3_2_1.proof K1_13_6_2_3_3_2_2.proof))
      f Q (G ^ N) l input.small hp' q hCh (power_box G N) (fun _ => N * n) F D.points
      (fun b hb => Koala6974.Left2276Shared.Tally2276.data_four D input b (hF hb)) hdata
    have hnum : N * (32 * n * tally D F) ≤ surface .ordinary (shape f) q := by
      have h := (le_div_iff₀ (by norm_num : (0 : ℚ) < 32)).mp hbound
      apply (Nat.cast_le (α := ℚ)).mp
      simpa only [tally, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, ← Finset.mul_sum,
        mul_comm, mul_left_comm, mul_assoc, surface] using h
    have hlin : surface .ordinary (shape f) q =
        N * (Wgt.b * (shape G).chamber.b + Wgt.j * (shape G).j + Wgt.t * (shape G).t) + (Wgt.b * 3 + Wgt.j * 3 + Wgt.t) := by
      rw [Low6969SharedPrice.surface_ordinary_eq_weights hv]
      unfold q Wgt
      ring
    rw [hlin] at hnum
    exact hnum.trans (by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.add_le_add_right (Nat.mul_le_mul_left N hbase) (Wgt.b * 3 + Wgt.j * 3 + Wgt.t))
  have hh := scale_limit hall
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 32) hn)
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh

theorem tilted_count_2276 (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (G : Row 4) (hproper : ¬ f ∣ G)
    (n amount : ℕ) (hn : 0 < n) (htilt : Low6969Prices.tiltedFits (shape f))
    (hcut : ∀ b ∈ F, ∃ h : (intersectionIdeal f G).IsMinimalPrime b.surface,
      (n : ℕ∞) ≤ cycleLength (intersectionIdeal f G) b.surface h.isPrime)
    (hrate : surface .tilted (shape f) (shape G).chamber ≤ 1920 * amount * n) :
    tally D F ≤ amount := by
  let p := (shape f).chamber
  let q := (shape G).chamber
  have ht : 1 ≤ p.t := input.small.2.1
  have hq : Low48BentLattice.Chamber (q, 0) :=
    ⟨(K1_13_7_1.shape_chamber G).1, (K1_13_7_1.shape_chamber G).2, Nat.zero_le _⟩
  have hfamily := Low6969SharedBentCaps.caps_chamber (K1_13_7_1.shape_chamber f).1 ht htilt.1 hq
  let R := Low48BentCycle.rawFamily (Low6969SharedBentCaps.caps p q)
  let B := Low48BentCycle.capFamily (Low6969SharedBentCaps.caps p q)
  have h := Koala6974.Left2276Geo.SharedCycleBound2276.bound_with_cut_2276 (R := R) (B := B)
    Low6969SharedBentCaps.ordinary_doubled f Q G l input.small hproper (fun _ => n)
    (Low48BentCycle.old_section ⟨le_max_left _ _, le_rfl, le_rfl⟩)
    (Low48BentCycle.old_section ⟨le_max_left _ _, le_rfl, le_rfl⟩)
    F D.points (fun b hb => Koala6974.Left2276Shared.Tally2276.data_bent D input (Low6969SharedBentCaps.chart q ht) b (hF hb)) hcut
  have hh := (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℚ) ≤ 60 * 32)).trans
    (Low6969SharedBentCaps.ordinary_budget hfamily)
  have hnum : 1920 * n * tally D F ≤ surface .tilted (shape f) (shape G).chamber := by
    norm_num only [show (60 : ℚ) * 32 = 1920 by norm_num] at hh
    apply (Nat.cast_le (α := ℚ)).mp
    simpa only [tally, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, ← Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc, surface] using hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 1920) hn)
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hnum.trans hrate

theorem count_slope12_2276 (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (G : Row 4) (hproper : ¬ f ∣ G)
    (u : Rate) (hu : RateFits12 (shape f) u) (r a : ℕ) (hn : 0 < r - u.split * a)
    (hv : K1_13_8.Valid (shape f))
    (hbound : ∀ i, a * coord (shape f) i + coord (shape G) i ≤ r * coord slope12 i)
    (hcut : ∀ b ∈ F, ∃ h : (intersectionIdeal f G).IsMinimalPrime b.surface,
      @VanishesTo _ _ b.surface h.isPrime (toGeneric G) (r - u.split * a) ∧
      ((r - u.split * a : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal f G) b.surface h.isPrime) :
    tally D F ≤ u.amount := by
  have hfit i := (Nat.le_add_right _ _).trans (hbound i)
  have hb (i : Fin 3) : coord (shape G) i ≤ r * coord slope12 i - a * coord (shape f) i :=
    Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hbound i)
  have hbox : InBox (shape G) (deficit12 r a (shape f)) := ⟨hb 0, hb 1, hb 2⟩
  have hc := chamber_bound_12 hu r a hfit (shape G) hbox (K1_13_7_1.shape_chamber G).2
  have hcap : (weights u.kind (shape f)).b * (shape G).chamber.b +
      (weights u.kind (shape f)).j * (shape G).j + (weights u.kind (shape f)).t * (shape G).t ≤
      surfaceScale u.kind * u.amount * (r - u.split * a) :=
    Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using hc) (by decide : 0 < 3)
  cases hkind : u.kind
  · apply four_count_2276 D input F hF G hproper _ _ hn hv
    · intro b hb
      obtain ⟨h, ho, _⟩ := hcut b hb
      exact ⟨h, ho⟩
    · rw [Low6969SharedPrice.surface_ordinary_eq_weights hv]
      rw [hkind] at hcap
      exact hcap
  · have ht := hu.1 hkind
    apply tilted_count_2276 D input F hF G hproper _ _ hn ht
    · intro b hb
      obtain ⟨h, _, hl⟩ := hcut b hb
      exact ⟨h, hl⟩
    · rw [Low6969SharedPrice.surface_tilted_eq_weights hv ht]
      rw [hkind] at hcap
      exact hcap

end
end TallyNew2276

namespace ThirdCut2276
noncomputable section
open Finset Polynomial MvPolynomial
open P3 (I K)
open scoped Classical BigOperators ENat Polynomial
open K1_13 (Row Geom Shape shape InBox chart atJet extend embed)
open K1_13_6 (GeoJets GeoField HighChart markIdeal evalGeneric toGeneric intersectionIdeal
  cycleLength divisorIdeal separant CurveSections Pieces)
open K1_13_6_1 (mem_markIdeal mark_curve)
open K1_13_6_2 (JetPoint actualPoint actualPoint_injective)
open K1_13_6_3 (dimension cycleWeight)
open K1_13_7_1 (derivative_in_box shape_chamber)
open P0_9_6_1_2 (exists_value_cut)
open Low6969Prices (taylorLength)
open Low6969SharedThirdCut (Marked chartWidth)
open P0_9_6_3 (canonical_unique)
open K1_14_6 (curve_degree_nat)
open Koala6974.Left2276Base (SmallFactor2276 CutInput2276)
open Koala6974.Left2276Geo.Cut3 (cutCycle_gen_2276)

private theorem points_of_value {Γ : Finset K} {s : K → Polynomial K} {C : Ideal GeoJets}
    (prime : C.IsPrime) (hdim : dimension C = 1)
    (hinj : Set.InjOn s (Γ : Set K))
    (hC : ∀ γ ∈ Γ, C ≤ markIdeal (extend (s γ)))
    (d : ℕ) (cuts : ∀ x a : K, ∃ D : GeoJets, D.totalDegree ≤ d ∧
      ∀ γ ∈ Γ, (evalGeneric (extend (s γ)) D = 0 ↔ (s γ).eval x = a)) :
    CurveSections Γ s ⌊(d : ℚ) * affineDegree C⌋₊ := by
  classical
  let _ := prime
  intro x a hmiss
  obtain ⟨D, hD, hvalue⟩ := cuts x a
  have hproper : D ∉ C := by
    obtain ⟨γ, hγ, hne⟩ := hmiss
    exact fun hm => hne ((hvalue γ hγ).mp (hC γ hγ hm))
  let J := C ⊔ Ideal.span {D}
  obtain ⟨hJdim, hJdeg⟩ :=
    principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime prime hproper hD
  have hJzero : (affineHilbertPolynomial J).natDegree = 0 := by
    change (affineHilbertPolynomial J).natDegree ≤ dimension C - 1 at hJdim
    omega
  have hdeg : affineDegree J ≤ (d : ℚ) * affineDegree C := by
    have hd : (affineHilbertPolynomial C).natDegree = 1 := hdim
    simpa [J, affineDegree, hd, hJzero, Polynomial.leadingCoeff] using hJdeg
  let T := Γ.filter fun γ => (s γ).eval x = a
  let point (γ : K) := actualPoint (extend (s γ))
  have hpoint : Set.InjOn point (Γ : Set K) := fun _ hγ _ hη he =>
    hinj hγ hη (Polynomial.map_injective embed embed.injective (actualPoint_injective he))
  have hinto : (T.image point : Set JetPoint) ⊆ zeroLocus GeoField J := by
    intro y hy
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hy
    obtain ⟨hΓ, hv⟩ := mem_filter.mp hγ
    exact mem_zeroLocus_sup_span_singleton_iff.mpr ⟨hC γ hΓ, (hvalue γ hΓ).mpr hv⟩
  obtain ⟨hfinite, hcount⟩ := finite_zeroLocus_and_ncard_le_affineDegree (K := GeoField) J hJzero
  have hcard := Set.ncard_le_ncard hinto hfinite
  rw [Set.ncard_coe_finset, card_image_of_injOn (hpoint.mono (filter_subset _ _))] at hcard
  exact Nat.le_floor ((Nat.cast_le.mpr hcard).trans (hcount.trans hdeg))

private theorem curve_family_gen {Γ : Finset K} {s : K → Polynomial K} {f Q R : Row 4} {qBox : Shape} {W l : ℕ}
    (input : CutInput2276 Γ s f Q qBox W l) {P C : Ideal GeoJets}
    (hP : (intersectionIdeal f Q).IsMinimalPrime P) (hR : toGeneric R ∉ P)
    (hC : (divisorIdeal P R).IsMinimalPrime C) :
    let part := Γ.filter fun γ => C ≤ markIdeal (extend (s γ)) ∧
      ∃ r, HighChart f Q l (extend (s γ)) P r
    CurveSections part s ⌊(chartWidth f : ℚ) * affineDegree C⌋₊ ∧
      0 < ⌊(chartWidth f : ℚ) * affineDegree C⌋₊ := by
  classical
  let _ := hP.isPrime
  have hd := principalCut_natDegree_affineHilbertPolynomial_add_one hR hC
  change dimension C + 1 = dimension P at hd
  rw [((cutCycle_gen_2276 input.small input.proper qBox input.box).1 P hP).1] at hd
  have hdim : dimension C = 1 := by omega
  let part := Γ.filter fun γ => C ≤ markIdeal (extend (s γ)) ∧
    ∃ r, HighChart f Q l (extend (s γ)) P r
  have hsub : part ⊆ Γ := filter_subset _ _
  have hposW : 1 ≤ chartWidth f := le_max_of_le_left (Nat.le_add_right 1 _)
  obtain ⟨δ, hδ, hδeq⟩ := K1_14_6.curve_degree_nat C hC.isPrime hdim
  have hdpos : 0 < ⌊(chartWidth f : ℚ) * affineDegree C⌋₊ := by
    change 1 ≤ _
    apply Nat.le_floor
    rw [hδeq]
    exact_mod_cast (Nat.mul_le_mul hposW (Nat.succ_le_of_lt hδ))
  refine ⟨?_, hdpos⟩
  change CurveSections part s _
  by_cases hempty : part = ∅
  · rw [hempty]
    intro x a h
    simp at h
  obtain ⟨γ₀, hγ₀⟩ := nonempty_iff_ne_empty.mpr hempty
  obtain ⟨r, hγchart⟩ := (mem_filter.mp hγ₀).2.2
  let p := (shape f).chamber
  let g := (separant^[r]) f
  have hgbox : InBox (shape g) p :=
    let hb := derivative_in_box f r
    ⟨hb.1.trans (le_max_left _ _), hb.2.1, hb.2.2⟩
  apply points_of_value hC.isPrime hdim (input.distinct.mono hsub)
    (fun γ hγ => (mem_filter.mp hγ).2.1)
  intro x a
  obtain ⟨D, hD, hv⟩ := exists_value_cut (by decide : taylorLength + 2 ≤ K1.p) hgbox
    (shape_chamber f) input.small.2.1 x a
  refine ⟨D, hD.1, fun γ hγ => ?_⟩
  obtain ⟨r', hh⟩ := (mem_filter.mp hγ).2.2
  have heq := P0_9_6_3.canonical_unique hh.chart hγchart.chart
  subst r'
  have hvan := mem_markIdeal.mp (hh.point (hh.chart.2.1 r le_rfl))
  exact hv (s γ) ((input.degree γ (hsub hγ)).trans_lt (by decide)) hvan hh.regular

private theorem cut_degree_gen {f Q R : Row 4} {qBox : Shape} {W l rB : ℕ} {Γ : Finset K} {s : K → Polynomial K}
    (input : CutInput2276 Γ s f Q qBox W l) (surfaces : Finset (Ideal GeoJets))
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hR : ∀ P ∈ surfaces, toGeneric R ∉ P) (hwidth : (shape R).b ≤ rB) :
    (l : ℚ) * (∑ P ∈ surfaces, ∑ C ∈ (divisorIdeal P R).minimalPrimesFinset, affineDegree C) ≤
      ((shape f).b * qBox.b * rB : ℕ) := by
  let pair := intersectionIdeal f Q
  let w := cycleWeight pair
  have hc := cutCycle_gen_2276 input.small input.proper qBox input.box
  have sub : surfaces ⊆ pair.minimalPrimesFinset := fun P hP =>
    Ideal.mem_minimalPrimesFinset.mpr (origin P hP).choose
  have hwidth' : (toGeneric R).totalDegree ≤ rB :=
    (K1_13_6_3_6.totalDegree_toGeneric R).le.trans hwidth
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ P ∈ surfaces, (rB : ℚ) * ((w P : ℚ) * affineDegree P) := by
      apply sum_le_sum
      intro P hP
      obtain ⟨hp, hl⟩ := origin P hP
      let _ := hp.isPrime
      have hfin : cycleLength pair P hp.isPrime ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hc.1 P hp).2.2
      have hweq : (w P : ℕ∞) = cycleLength pair P hp.isPrime := by
        simp only [w, cycleWeight, dite_eq_left hp.isPrime]
        exact ENat.natCast_toNat hfin
      have hl' : (l : ℚ) ≤ w P := by
        have : l ≤ w P := ENat.natCast_le_natCast.mp (hweq ▸ hl)
        exact_mod_cast this
      have hdeg := principalCut_sum_affineDegree_minimalPrimes_le (hR P hP) hwidth'
      exact (mul_le_mul_of_nonneg_left hdeg (by positivity)).trans (by
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hl' (affineDegree_nonneg P))
    _ = (rB : ℚ) * ∑ P ∈ surfaces, (w P : ℚ) * affineDegree P := (Finset.mul_sum ..).symm
    _ ≤ (rB : ℚ) * (((shape f).b * qBox.b : ℕ) : ℚ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg sub
        (fun P _ _ => mul_nonneg (by positivity) (affineDegree_nonneg P))).trans hc.2
    _ = _ := by push_cast; ring

theorem cover_precise_gen_2276 {Γ : Finset K} {s : K → Polynomial K} {f Q : Row 4} {qBox : Shape} {W l rB : ℕ}
    (input : CutInput2276 Γ s f Q qBox W l) (surfaces : Finset (Ideal GeoJets)) (R : Row 4)
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hwidth : (shape R).b ≤ rB)
    (hproper : ∀ P ∈ surfaces, toGeneric R ∉ P)
    (hzero : ∀ γ ∈ Γ, atJet R (extend (s γ)) = 0) :
    ∃ C : Pieces Γ, C.curves s ∧ (∀ i, 0 < C.degree i) ∧
      (∀ γ ∈ Γ, Marked f Q l surfaces (extend (s γ)) → γ ∈ C.union) ∧
      l * C.total ≤ (shape f).b * qBox.b * rB * chartWidth f ∧
      l * C.n ≤ (shape f).b * qBox.b * rB := by
  classical
  let T := surfaces.sigma fun P => (divisorIdeal P R).minimalPrimesFinset
  let e := T.equivFin.symm
  let marks (P C : Ideal GeoJets) := Γ.filter fun γ => C ≤ markIdeal (extend (s γ)) ∧
    ∃ r, HighChart f Q l (extend (s γ)) P r
  let d (C : Ideal GeoJets) := ⌊(chartWidth f : ℚ) * affineDegree C⌋₊
  let blocks : Pieces Γ := ⟨T.card, fun i => marks (e i).val.1 (e i).val.2,
    fun _ => filter_subset _ _, fun i => d (e i).val.2⟩
  have square (i : Fin T.card) : CurveSections (blocks.piece i) s (blocks.degree i) ∧
      0 < blocks.degree i := by
    let a := e i
    obtain ⟨hP, hC⟩ := mem_sigma.mp a.property
    exact curve_family_gen input (origin a.val.1 hP).choose (hproper a.val.1 hP)
      (Ideal.mem_minimalPrimesFinset.mp hC)
  refine ⟨blocks, fun i => (square i).1, fun i => (square i).2, ?_, ?_, ?_⟩
  · intro γ hγ hm
    obtain ⟨P, hP, r, hh⟩ := hm
    obtain ⟨C, hC, hγC⟩ := mark_curve hh.point (hzero γ hγ)
    let a : T := ⟨⟨P, C⟩, mem_sigma.mpr ⟨hP, Ideal.mem_minimalPrimesFinset.mpr hC⟩⟩
    apply mem_biUnion.mpr
    refine ⟨T.equivFin a, mem_univ _, ?_⟩
    change γ ∈ marks (e (T.equivFin a)).val.1 (e (T.equivFin a)).val.2
    rw [show e (T.equivFin a) = a from T.equivFin.symm_apply_apply a]
    exact mem_filter.mpr ⟨hγ, hγC, ⟨r, hh⟩⟩
  · have htotal : ((blocks.total : ℕ) : ℚ) ≤
        (chartWidth f : ℚ) * ∑ P ∈ surfaces, ∑ C ∈ (divisorIdeal P R).minimalPrimesFinset,
          affineDegree C := by
      unfold Pieces.total
      rw [Nat.cast_sum]
      change (∑ i : Fin T.card, ((d (e i).val.2 : ℕ) : ℚ)) ≤ _
      let value (a : Σ _ : Ideal GeoJets, Ideal GeoJets) : ℚ := (d a.2 : ℚ)
      have eq : (∑ i : Fin T.card, ((d (e i).val.2 : ℕ) : ℚ)) = ∑ a ∈ T, value a := by
        calc
          _ = ∑ a : T, value a.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
          _ = _ := Finset.sum_attach T value
      rw [eq, show T = surfaces.sigma (fun P => (divisorIdeal P R).minimalPrimesFinset) from rfl,
        Finset.sum_sigma, Finset.mul_sum]
      refine sum_le_sum fun P _ => ?_
      rw [Finset.mul_sum]
      exact sum_le_sum fun C _ => Nat.floor_le (mul_nonneg (by positivity) (affineDegree_nonneg C))
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    calc
      _ ≤ (l : ℚ) * ((chartWidth f : ℚ) * ∑ P ∈ surfaces,
          ∑ C ∈ (divisorIdeal P R).minimalPrimesFinset, affineDegree C) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
      _ ≤ _ := by
        rw [mul_left_comm]
        have hc := mul_le_mul_of_nonneg_left
          (cut_degree_gen input surfaces origin hproper hwidth) (by positivity : 0 ≤ (chartWidth f : ℚ))
        push_cast at hc
        exact hc.trans_eq (by ring)
  · have degOne (a : Σ _ : Ideal GeoJets, Ideal GeoJets) (ha : a ∈ T) :
        (1 : ℚ) ≤ affineDegree a.2 := by
      obtain ⟨hP, hC⟩ := mem_sigma.mp ha
      have hp := (origin a.1 hP).choose
      let _ := hp.isPrime
      have hc := Ideal.mem_minimalPrimesFinset.mp hC
      have hd := principalCut_natDegree_affineHilbertPolynomial_add_one (hproper a.1 hP) hc
      change dimension a.2 + 1 = dimension a.1 at hd
      rw [((cutCycle_gen_2276 input.small input.proper qBox input.box).1 a.1 hp).1] at hd
      have hdim : dimension a.2 = 1 := by omega
      obtain ⟨d, positive, defEq⟩ := curve_degree_nat a.2 hc.isPrime hdim
      rw [defEq]
      exact_mod_cast Nat.succ_le_of_lt positive
    have hnum : (T.card : ℚ) ≤ ∑ a ∈ T, affineDegree a.2 := by
      calc
        _ = ∑ _a ∈ T, (1 : ℚ) := by simp
        _ ≤ _ := Finset.sum_le_sum degOne
    rw [show T = surfaces.sigma (fun P => (divisorIdeal P R).minimalPrimesFinset) from rfl,
      Finset.sum_sigma] at hnum
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    have hdeg := cut_degree_gen input surfaces origin hproper hwidth
    push_cast at hdeg
    exact (mul_le_mul_of_nonneg_left hnum (by positivity)).trans hdeg

end
end ThirdCut2276

namespace Gate2276
noncomputable section

open Low6969Prices (primaryBox taylorLength)
open Koala6974.Left2276Base (SmallFactor2276)
open Low6969GeometryCut (membershipTest)
open Low6969GeometryCut_2 (Branch Slice4 budget4)
open K1_13 (Row Shape shape InBox chart mixed32 volume32 difference)
open K1_13_6 (GeoJets GeoField toGeneric divisorIdeal cycleLength intersectionIdeal separant)
open K1_13_6_2 (JetPoint Box4)
open K1_13_6_2_3 (ChamberBox dimension capCoeff polarize mixedDegree localWeight pointIdeal
  chart_box generic_box regular_cut cut_dimension dimension_bot pair_regular intersection_eq
  surface_dimension weight_cast weight_pos point_injective point_prime point_degree point_proper_section)
open scoped BigOperators
open Low6969GeometryCut_2_2 (surface_slice_sum ambient_degree)

theorem ordinary_bound_with_cut₂_2276 (h1 : K1_13_6_2_3.c1)
    (h2 : K1_13_6_2_3.c2) (h3 : K1_13_6_2_3.c3)
    (f Q G₁ G₂ : Row 4) (l : ℕ) (_hf : SmallFactor2276 f) (hG₁ : G₁ ≠ 0)
    (hrel : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (q₁ q₂ : Shape) (hq₁ : ChamberBox q₁) (hq₂ : ChamberBox q₂)
    (hQ₁ : InBox (shape G₁) q₁) (hQ₂ : InBox (shape G₂) q₂)
    (weight : Ideal GeoJets → ℕ)
    (F : Finset (Branch f Q l)) (T : Branch f Q l → Finset JetPoint)
    (hT : ∀ b ∈ F, Box4 (chart (taylorLength + 1) (shape f).chamber) b.member ∧
      (∀ p ∈ T b, b.Contains p) ∧ Slice4 b (T b))
    (hcut : ∀ b ∈ F, ∃ h : (intersectionIdeal G₁ G₂).IsMinimalPrime b.surface,
       (weight b.surface : ℕ∞) ≤ cycleLength (intersectionIdeal G₁ G₂) b.surface h.isPrime) :
    (∑ b ∈ F, (weight b.surface : ℚ) * ((b.weight * (T b).card : ℕ) : ℚ)) ≤
      (mixed32 q₁ q₂ (chart (taylorLength + 1) (shape f).chamber)
        (chart (taylorLength + 2) (shape f).chamber) : ℚ) / 32 := by
  classical
  let p := (shape f).chamber
  let r := chart (taylorLength + 1) p
  let s := chart (taylorLength + 2) p
  have hr : ChamberBox r := chart_box _ _ (Nat.zero_lt_succ _)
  have hs : ChamberBox s := chart_box _ _ (Nat.zero_lt_succ _)
  have hboxes : ∀ q ∈ [r,s], ChamberBox q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    exact hq.elim (fun h => h ▸ hr) (fun h => h ▸ hs)
  let J := intersectionIdeal G₁ G₂
  let H : Ideal GeoJets := Ideal.span {toGeneric G₁}
  have hf0 : toGeneric G₁ ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hG₁
  have hregF : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets) (toGeneric G₁)) :=
    regular_cut (by infer_instance) (by simpa using hf0)
  have hregQ := pair_regular G₁ G₂ hrel
  have hH : dimension H ≤ 3 := by
    simpa [H, dimension_bot] using cut_dimension hregF
  have hJ : dimension J ≤ 2 := by
    rw [show J = H ⊔ Ideal.span {toGeneric G₂} from intersection_eq G₁ G₂]
    have hdrop : dimension (H ⊔ Ideal.span {toGeneric G₂}) ≤ dimension H - 1 := cut_dimension hregQ
    exact hdrop.trans (by omega)
  let surfaces := F.image Branch.surface
  let fiber (P : Ideal GeoJets) := F.filter (fun b => b.surface = P)
  let cost (b : Branch f Q l) : ℚ := ((b.weight * (T b).card : ℕ) : ℚ)
  have hsurface (P : Ideal GeoJets) (hP : P ∈ surfaces) :
      J.IsMinimalPrime P ∧ weight P ≤ localWeight J P ∧
      (∑ b ∈ fiber P, cost b) ≤ mixedDegree P [r,s] := by
    obtain ⟨ref, href, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hmin, hlen⟩ := hcut ref href
    have hl : (weight ref.surface : ℕ∞) ≤ (localWeight J ref.surface : ℕ∞) := by
      rw [weight_cast hmin]
      exact hlen
    refine ⟨hmin, ENat.natCast_le_natCast.mp hl, ?_⟩
    exact surface_slice_sum h2 h3 ref (surface_dimension hf0 hrel hmin) _ T
      (fun _ hb => (Finset.mem_filter.mp hb).2) (hT ref href).1
      (fun b hb => (hT b (Finset.mem_filter.mp hb).1).2)
  change (∑ b ∈ F, (weight b.surface : ℚ) * cost b) ≤ (mixed32 q₁ q₂ r s : ℚ) / 32
  calc
    _ = ∑ P ∈ surfaces, (weight P : ℚ) * ∑ b ∈ fiber P, cost b := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Branch.surface)
        (fun b hb => Finset.mem_image_of_mem Branch.surface hb)
        (fun b => (weight b.surface : ℚ) * cost b)]
      apply Finset.sum_congr rfl
      intro P _
      change (∑ b ∈ fiber P, (weight b.surface : ℚ) * cost b) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      simp [(Finset.mem_filter.mp hb).2]
    _ ≤ ∑ P ∈ surfaces, (localWeight J P : ℚ) * mixedDegree P [r,s] := by
      apply Finset.sum_le_sum
      intro P hP
      obtain ⟨_, hl, hsum⟩ := hsurface P hP
      have hnonneg : 0 ≤ ∑ b ∈ fiber P, cost b := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hnonneg).trans
        (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
    _ ≤ mixedDegree J [r,s] := h3 J [r,s] hboxes (by simpa using hJ) surfaces
      (fun P hP => (hsurface P hP).1)
    _ ≤ mixedDegree H [q₂,r,s] := by
      rw [show J = H ⊔ Ideal.span {toGeneric G₂} from intersection_eq G₁ G₂]
      exact h2 H q₂ [r,s] hq₂ hboxes (by simpa using hH) _ (generic_box hQ₂) hregQ
    _ ≤ mixedDegree (⊥ : Ideal GeoJets) [q₁,q₂,r,s] := by
      rw [show H = (⊥ : Ideal GeoJets) ⊔ Ideal.span {toGeneric G₁} by simp [H]]
      apply h2 _ q₁ [q₂,r,s] hq₁ _ (by simp) _ _ hregF
      · intro u hu
        exact (List.mem_cons.mp hu).elim (fun h => h ▸ hq₂) (hboxes u)
      · exact generic_box hQ₁
    _ ≤ _ := ambient_degree h1 hq₁ hq₂ hr hs

end
end Gate2276

namespace Gate2276
noncomputable section

open P3 (K)
open K1_13 (Row Shape shape InBox chart mixed32)
open K1_13_6 (GeoJets toGeneric cycleLength intersectionIdeal)
open K1_13_6_1_2 (VanishesTo)

open Low6969Gate (bound_with_cut₂ caps₂ caps₂_chamber ordinary_doubled₂ ordinary_budget₂ chart₂ tiltedPair)
open Koala6974.Left2276Base (SmallFactor2276 CutInput2276)
open Low6969GeometryCut_2 (Branch)
open Low6969Prices (taylorLength)
open Low6969SharedTally (Data)
open scoped Polynomial BigOperators

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {qBox : Shape} {W l : ℕ} {S : Set (Ideal GeoJets)}

theorem tilted_pair_tally_2276 (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (G₁ G₂ : Row 4) (hG₁ : G₁ ≠ 0)
    (hrel : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (weight : Ideal GeoJets → ℕ) (htilt : Low6969Prices.tiltedFits (shape f))
    (q₁ q₂ : Shape) (hQ₁ : InBox (shape G₁) q₁) (hQ₂ : InBox (shape G₂) q₂)
    (hq₁ : Low48BentLattice.Chamber (q₁, 0)) (hq₂ : Low48BentLattice.Chamber (q₂, 0))
    (hcut : ∀ b ∈ F, ∃ h : (intersectionIdeal G₁ G₂).IsMinimalPrime b.surface,
      (weight b.surface : ℕ∞) ≤ cycleLength (intersectionIdeal G₁ G₂) b.surface h.isPrime) :
    1920 * (∑ b ∈ F, weight b.surface * (b.weight * (D.points b).card)) ≤
      tiltedPair (shape f).chamber q₁ q₂ := by
  let p := (shape f).chamber
  have ht : 1 ≤ p.t := input.small.2.1
  have hfamily := caps₂_chamber (K1_13_7_1.shape_chamber f).1 ht htilt.1 hq₁ hq₂
  let R := Low48BentCycle.rawFamily (caps₂ p q₁ q₂)
  let B := Low48BentCycle.capFamily (caps₂ p q₁ q₂)
  have h := bound_with_cut₂ (R := R) (B := B) ordinary_doubled₂ f Q G₁ G₂ l hG₁ hrel weight
    (Low48BentCycle.old_section hQ₁) (Low48BentCycle.old_section hQ₂)
    F D.points (fun b hb => Koala6974.Left2276Shared.Tally2276.data_bent D input (chart₂ q₁ q₂ ht) b (hF hb)) hcut
  have hh := (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℚ) ≤ 60 * 32)).trans
    (ordinary_budget₂ hfamily)
  norm_num only [show (60 : ℚ) * 32 = 1920 by norm_num] at hh
  apply (Nat.cast_le (α := ℚ)).mp
  simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, ← Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc] using hh

theorem ordinary_pair_tally_2276 (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (G₁ G₂ : Row 4) (hG₁ : G₁ ≠ 0)
    (hrel : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (q₁ q₂ : Shape) (hq₁ : K1_13_6_2_3.ChamberBox q₁) (hq₂ : K1_13_6_2_3.ChamberBox q₂)
    (hQ₁ : InBox (shape G₁) q₁) (hQ₂ : InBox (shape G₂) q₂)
    (weight : Ideal GeoJets → ℕ)
    (hcut : ∀ b ∈ F, ∃ h : (intersectionIdeal G₁ G₂).IsMinimalPrime b.surface,
      (weight b.surface : ℕ∞) ≤ cycleLength (intersectionIdeal G₁ G₂) b.surface h.isPrime) :
    32 * (∑ b ∈ F, weight b.surface * (b.weight * (D.points b).card)) ≤
      mixed32 q₁ q₂ (chart (taylorLength + 1) (shape f).chamber)
        (chart (taylorLength + 2) (shape f).chamber) := by
  have h := ordinary_bound_with_cut₂_2276 K1_13_6_2_3_1.proof
    (K1_13_6_2_3_2.of_children
      K1_13_6_2_3_2_1.proof K1_13_6_2_3_2_2.proof K1_13_6_2_3_2_3.proof
      K1_13_6_2_3_2_4.proof K1_13_6_2_3_2_5.proof K1_13_6_2_3_2_6.proof)
    (K1_13_6_2_3_3.of_children K1_13_6_2_3_3_1.proof
      (K1_13_6_2_3_3_2.of_children K1_13_6_2_3_3_2_1.proof K1_13_6_2_3_3_2_2.proof))
    f Q G₁ G₂ l input.small hG₁ hrel q₁ q₂ hq₁ hq₂ hQ₁ hQ₂ weight F D.points
    (fun b hb => Koala6974.Left2276Shared.Tally2276.data_four D input b (hF hb)) hcut
  have h' := (le_div_iff₀ (by norm_num : (0 : ℚ) < 32)).mp h
  apply (Nat.cast_le (α := ℚ)).mp
  simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, ← Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc] using h'


end
end Gate2276

namespace GateCount2276

open P3 (K)
open K1_13 (Row Shape shape InBox chart mixed32)
open K1_13_6 (GeoJets toGeneric cycleLength intersectionIdeal)
open K1_13_6_1_2 (VanishesTo pair_height)

open Koala6974.Left2276Base (SmallFactor2276 CutInput2276)
open Low6969GeometryCut_2 (Branch)
open Low6969Prices (taylorLength)
open Low6969SharedTally (Data)
open scoped Polynomial BigOperators
open Low6969SharedChooseCut (mem_of_order)

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {qBox : Shape} {W l : ℕ} {S : Set (Ideal GeoJets)}

theorem minimal_of_height_two {R1 R2 : Row 4} {P : Ideal GeoJets} [P.IsPrime] (hP : P.height = 2)
    (hR1 : toGeneric R1 ≠ 0) (hrel : IsRelPrime (toGeneric R1) (toGeneric R2))
    (hR1P : toGeneric R1 ∈ P) (hYP : toGeneric R2 ∈ P) : (intersectionIdeal R1 R2).IsMinimalPrime P := by
  have hsub : intersectionIdeal R1 R2 ≤ P := by
    unfold intersectionIdeal
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hR1P
    · exact hYP
  obtain ⟨P', hmin, hle⟩ := Ideal.exists_minimalPrimes_le hsub
  have hht : P'.height = 2 := pair_height hR1 hrel hmin
  have : P'.IsPrime := hmin.isPrime
  have heq : P' = P := by
    by_contra hne
    have hs := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne)
    rw [hht, hP] at hs
    exact (by decide : ¬(2 : ℕ∞) + 1 ≤ 2) hs
  exact heq ▸ hmin

theorem branch_height (input : CutInput2276 Γ s f Q qBox W l) (b : Branch f Q l) : b.surface.height = 2 :=
  pair_height (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
    (K1_13_7_1.proper_generic f Q input.small.1 input.proper) b.base

theorem branch_pair_weight (input : CutInput2276 Γ s f Q qBox W l) (b : Branch f Q l) {R1 R2 : Row 4}
    (hR1 : toGeneric R1 ≠ 0) (hrel : IsRelPrime (toGeneric R1) (toGeneric R2)) {α β : ℕ}
    (hα : @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R1) α)
    (hβ : @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R2) β) (hαp : 0 < α) (hβp : 0 < β) :
    ∃ h : (intersectionIdeal R1 R2).IsMinimalPrime b.surface,
      ((α * β : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal R1 R2) b.surface h.isPrime := by
  have : b.surface.IsPrime := b.base.isPrime
  have hmin := minimal_of_height_two (branch_height input b) hR1 hrel (mem_of_order hαp hα)
    (mem_of_order hβp hβ)
  exact ⟨hmin, Shared50Multiplicity.cycleLength_ge_product_of_minimal hmin hR1 hrel hα hβ⟩

theorem pair_sum_tilted (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (R1 R2 : Row 4) (hR1 : toGeneric R1 ≠ 0)
    (hR1' : R1 ≠ 0) (hrel : IsRelPrime (toGeneric R1) (toGeneric R2))
    (htilt : Low6969Prices.tiltedFits (shape f)) (q₁ q₂ : Shape) (hQ₁ : InBox (shape R1) q₁)
    (hQ₂ : InBox (shape R2) q₂) (hq₁ : Low48BentLattice.Chamber (q₁, 0))
    (hq₂ : Low48BentLattice.Chamber (q₂, 0)) (α β : Ideal GeoJets → ℕ)
    (hα : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R1) (α b.surface))
    (hβ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R2) (β b.surface)) :
    1920 * (∑ b ∈ F, α b.surface * β b.surface * (b.weight * (D.points b).card)) ≤
      Low6969Gate.tiltedPair (shape f).chamber q₁ q₂ := by
  classical
  let F' := F.filter (fun b => 0 < α b.surface * β b.surface)
  have hsum : ∑ b ∈ F, α b.surface * β b.surface * (b.weight * (D.points b).card) =
      ∑ b ∈ F', α b.surface * β b.surface * (b.weight * (D.points b).card) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : 0 < α b.surface * β b.surface
    · simp [h]
    · have : α b.surface * β b.surface = 0 := by omega
      simp [this]
  rw [hsum]
  exact Koala6974.Left2276Shared.Gate2276.tilted_pair_tally_2276 D input F' (fun b hb => hF (Finset.mem_filter.mp hb).1) R1 R2 hR1' hrel
    (fun P => α P * β P) htilt q₁ q₂ hQ₁ hQ₂ hq₁ hq₂ (fun b hb => by
      obtain ⟨hbF, hpos⟩ := Finset.mem_filter.mp hb
      have hαp : 0 < α b.surface := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
      have hβp : 0 < β b.surface := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
      exact branch_pair_weight input b hR1 hrel (hα b hbF) (hβ b hbF) hαp hβp)

theorem pair_sum_tilted_rat (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (R1 R2 : Row 4) (hR1 : toGeneric R1 ≠ 0)
    (hR1' : R1 ≠ 0) (hrel : IsRelPrime (toGeneric R1) (toGeneric R2))
    (htilt : Low6969Prices.tiltedFits (shape f)) (q₁ q₂ : Shape) (hQ₁ : InBox (shape R1) q₁)
    (hQ₂ : InBox (shape R2) q₂) (hq₁ : Low48BentLattice.Chamber (q₁, 0))
    (hq₂ : Low48BentLattice.Chamber (q₂, 0)) (α β : Ideal GeoJets → ℕ)
    (hα : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R1) (α b.surface))
    (hβ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R2) (β b.surface)) :
    ∑ b ∈ F, ((α b.surface : ℚ) * β b.surface) * ((b.weight * (D.points b).card : ℕ) : ℚ) ≤
      (Low6969Gate.tiltedPair (shape f).chamber q₁ q₂ : ℚ) / 1920 := by
  have h := pair_sum_tilted D input F hF R1 R2 hR1 hR1' hrel htilt q₁ q₂ hQ₁ hQ₂ hq₁ hq₂ α β hα hβ
  have h' : ((1920 * (∑ b ∈ F, α b.surface * β b.surface * (b.weight * (D.points b).card)) : ℕ) : ℚ) ≤
      (Low6969Gate.tiltedPair (shape f).chamber q₁ q₂ : ℚ) := by exact_mod_cast h
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 1920)]
  push_cast at h' ⊢
  nlinarith [h']

theorem pair_sum_ordinary_rat (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (R1 R2 : Row 4) (hR1 : toGeneric R1 ≠ 0)
    (hR1' : R1 ≠ 0) (hrel : IsRelPrime (toGeneric R1) (toGeneric R2))
    (q₁ q₂ : Shape) (hq₁ : K1_13_6_2_3.ChamberBox q₁) (hq₂ : K1_13_6_2_3.ChamberBox q₂)
    (hQ₁ : InBox (shape R1) q₁) (hQ₂ : InBox (shape R2) q₂) (α β : Ideal GeoJets → ℕ)
    (hα : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R1) (α b.surface))
    (hβ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R2) (β b.surface)) :
    ∑ b ∈ F, ((α b.surface : ℚ) * β b.surface) * ((b.weight * (D.points b).card : ℕ) : ℚ) ≤
      (mixed32 q₁ q₂ (chart (taylorLength + 1) (shape f).chamber)
        (chart (taylorLength + 2) (shape f).chamber) : ℚ) / 32 := by
  classical
  let F' := F.filter (fun b => 0 < α b.surface * β b.surface)
  have hsum : ∑ b ∈ F, α b.surface * β b.surface * (b.weight * (D.points b).card) =
      ∑ b ∈ F', α b.surface * β b.surface * (b.weight * (D.points b).card) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : 0 < α b.surface * β b.surface
    · simp [h]
    · have : α b.surface * β b.surface = 0 := by omega
      simp [this]
  have h := Koala6974.Left2276Shared.Gate2276.ordinary_pair_tally_2276 D input F' (fun b hb => hF (Finset.mem_filter.mp hb).1) R1 R2
    hR1' hrel q₁ q₂ hq₁ hq₂ hQ₁ hQ₂ (fun P => α P * β P) (fun b hb => by
      obtain ⟨hbF, hpos⟩ := Finset.mem_filter.mp hb
      have hαp : 0 < α b.surface := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
      have hβp : 0 < β b.surface := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
      exact branch_pair_weight input b hR1 hrel (hα b hbF) (hβ b hbF) hαp hβp)
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 32)]
  have h' : ((32 * (∑ b ∈ F', α b.surface * β b.surface * (b.weight * (D.points b).card)) : ℕ) : ℚ) ≤
      (mixed32 q₁ q₂ (chart (taylorLength + 1) (shape f).chamber)
        (chart (taylorLength + 2) (shape f).chamber) : ℚ) := by exact_mod_cast h
  have hs : ∑ b ∈ F, ((α b.surface : ℚ) * β b.surface) * ((b.weight * (D.points b).card : ℕ) : ℚ) =
      ((∑ b ∈ F', α b.surface * β b.surface * (b.weight * (D.points b).card) : ℕ) : ℚ) := by
    rw [← hsum]; push_cast; rfl
  rw [hs]
  push_cast at h' ⊢
  nlinarith [h']

end GateCount2276

namespace GateTwoCut2276

open P3 (K)
open K1_13 (Row Shape shape InBox mixed32)
open K1_13_6 (GeoJets toGeneric)
open K1_13_6_1_2 (VanishesTo)

open Low6969GateTwoCut (ClassCert classCert_zero mark_bound_of_good)
open Koala6974.Left2276Base (SmallFactor2276 CutInput2276)
open Low6969GeometryCut_2 (Branch)
open Low6969SharedTally (Data)
open scoped Polynomial BigOperators

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {qBox : Shape} {W l : ℕ} {S : Set (Ideal GeoJets)}

theorem two_cut_count_tilted (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (H G₁ G₂ sf : Row 4)
    (htilt : Low6969Prices.tiltedFits (shape f))
    (qf qH q₁ q₂ qs : Shape) (hbf : InBox (shape f) qf) (hbH : InBox (shape H) qH)
    (hb₁ : InBox (shape G₁) q₁) (hb₂ : InBox (shape G₂) q₂) (hbs : InBox (shape sf) qs)
    (hcf : Low48BentLattice.Chamber (qf, 0)) (hcH : Low48BentLattice.Chamber (qH, 0))
    (hc₁ : Low48BentLattice.Chamber (q₁, 0)) (hc₂ : Low48BentLattice.Chamber (q₂, 0))
    (hcs : Low48BentLattice.Chamber (qs, 0)) (r a : ℕ) (cc v : ℚ) (hc0 : 0 ≤ cc) (hc1 : cc ≤ 1)
    (hv : 0 ≤ v) (hcert : ClassCert r a cc v)
    (e m : Ideal GeoJets → ℕ)
    (hf0 : f ≠ 0) (hH0 : H ≠ 0) (hG0 : G₁ ≠ 0) (hf0' : toGeneric f ≠ 0) (hH0' : toGeneric H ≠ 0)
    (hG0' : toGeneric G₁ ≠ 0) (_hsf : sf ≠ 0) (_hsf' : toGeneric sf ≠ 0)
    (hfH : IsRelPrime (toGeneric f) (toGeneric H)) (hfG : IsRelPrime (toGeneric f) (toGeneric G₁))
    (hHG : IsRelPrime (toGeneric H) (toGeneric G₁)) (hGG : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (hfs : IsRelPrime (toGeneric f) (toGeneric sf))
    (hef : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric f) (e b.surface) ∧
      ¬ @VanishesTo _ _ b.surface b.base.isPrime (toGeneric f) (e b.surface + 1))
    (hmH : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric H) (m b.surface) ∧
      ¬ @VanishesTo _ _ b.surface b.base.isPrime (toGeneric H) (m b.surface + 1))
    (hsfdef : sf = K1_13_6.separant f)
    (hQ₁ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime
      ((toGeneric f) ^ a * (toGeneric H * toGeneric G₁)) r)
    (hQ₂ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime
      ((toGeneric f) ^ a * (toGeneric H * toGeneric G₂)) r)
    (_hρ : a ≤ r) :
    ((r - a : ℕ) : ℚ) ^ 2 * (∑ b ∈ F, ((b.weight * (D.points b).card : ℕ) : ℚ)) ≤
      (1 - cc) * ((Low6969Gate.tiltedPair (shape f).chamber q₁ q₂ : ℚ) / 1920) +
      (Low6969Gate.tiltedPair (shape f).chamber qH q₁ : ℚ) / 1920 +
      ((r - a : ℕ) : ℚ) * ((Low6969Gate.tiltedPair (shape f).chamber qf qH : ℚ) / 1920) +
      cc * ((r - a : ℕ) : ℚ) *
        ((Low6969Gate.tiltedPair (shape f).chamber qf q₁ : ℚ) / 1920) +
      v * ((r - a : ℕ) : ℚ) ^ 2 *
        ((Low6969Gate.tiltedPair (shape f).chamber qf qs : ℚ) / 1920) := by
  classical
  have hsep : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric sf) (e b.surface - 1) := by
    intro b hb
    have : b.surface.IsPrime := b.base.isPrime
    rw [hsfdef]
    exact Low6969GateOrder.separant_order b.surface (hef b hb).1
  let g : Ideal GeoJets → ℕ := fun P => r - e P * a - m P
  have hg₁ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₁) (g b.surface) := by
    intro b hb
    have : b.surface.IsPrime := b.base.isPrime
    exact Low6969GateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₁ b hb)
  have hg₂ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₂) (g b.surface) := by
    intro b hb
    have : b.surface.IsPrime := b.base.isPrime
    exact Low6969GateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₂ b hb)
  have he1 : ∀ b ∈ F, 1 ≤ e b.surface := by
    intro b hb
    by_contra h0
    have h0' : e b.surface = 0 := by omega
    apply (hef b hb).2
    have : b.surface.IsPrime := b.base.isPrime
    rw [h0']
    unfold VanishesTo
    simp only [zero_add, pow_one]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ b.surface _).mpr
      (b.base.le (Ideal.subset_span (by simp)))
  have hgg := Koala6974.Left2276Shared.GateCount2276.pair_sum_tilted_rat D input F hF G₁ G₂ hG0' hG0 hGG htilt q₁ q₂ hb₁ hb₂ hc₁ hc₂ g g hg₁ hg₂
  have hmg := Koala6974.Left2276Shared.GateCount2276.pair_sum_tilted_rat D input F hF H G₁ hH0' hH0 hHG htilt qH q₁ hbH hb₁ hcH hc₁ m g
    (fun b hb => (hmH b hb).1) hg₁
  have hem := Koala6974.Left2276Shared.GateCount2276.pair_sum_tilted_rat D input F hF f H hf0' hf0 hfH htilt qf qH hbf hbH hcf hcH e m
    (fun b hb => (hef b hb).1) (fun b hb => (hmH b hb).1)
  have heg := Koala6974.Left2276Shared.GateCount2276.pair_sum_tilted_rat D input F hF f G₁ hf0' hf0 hfG htilt qf q₁ hbf hb₁ hcf hc₁ e g
    (fun b hb => (hef b hb).1) hg₁
  have hee := Koala6974.Left2276Shared.GateCount2276.pair_sum_tilted_rat D input F hF f sf hf0' hf0 hfs htilt qf qs hbf hbs hcf hcs e (fun P => e P - 1)
    (fun b hb => (hef b hb).1) hsep
  have hee' : ∑ b ∈ F, ((e b.surface : ℚ) * ((e b.surface : ℚ) - 1)) *
      ((b.weight * (D.points b).card : ℕ) : ℚ) ≤
      (Low6969Gate.tiltedPair (shape f).chamber qf qs : ℚ) / 1920 := by
    refine le_trans (le_of_eq ?_) hee
    apply Finset.sum_congr rfl
    intro b hb
    rw [Nat.cast_sub (he1 b hb)]; simp
  have h := Low6969GateAssembly.combine_branches F Branch.surface
    (fun b => b.weight * (D.points b).card) e m g ((r - a : ℕ) : ℚ) cc v _ _ _ _ _ hc0 hc1 hv
    (Nat.cast_nonneg _)
    (fun b hb => by
      have hc := hcert (e b.surface) (m b.surface) (he1 b hb)
      simpa only [g] using hc)
    hgg hmg hem heg hee'
  exact h

theorem two_cut_count_ordinary (D : Data Γ s f Q l S) (input : CutInput2276 Γ s f Q qBox W l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (H G₁ G₂ sf : Row 4)
    (qf qH q₁ q₂ qs : Shape) (hbf : InBox (shape f) qf) (hbH : InBox (shape H) qH)
    (hb₁ : InBox (shape G₁) q₁) (hb₂ : InBox (shape G₂) q₂) (hbs : InBox (shape sf) qs)
    (hcf : K1_13_6_2_3.ChamberBox qf) (hcH : K1_13_6_2_3.ChamberBox qH)
    (hc₁ : K1_13_6_2_3.ChamberBox q₁) (hc₂ : K1_13_6_2_3.ChamberBox q₂)
    (hcs : K1_13_6_2_3.ChamberBox qs) (r a : ℕ) (cc v : ℚ) (hc0 : 0 ≤ cc) (hc1 : cc ≤ 1)
    (hv : 0 ≤ v) (hcert : ClassCert r a cc v)
    (e m : Ideal GeoJets → ℕ)
    (hf0 : f ≠ 0) (hH0 : H ≠ 0) (hG0 : G₁ ≠ 0) (hf0' : toGeneric f ≠ 0) (hH0' : toGeneric H ≠ 0)
    (hG0' : toGeneric G₁ ≠ 0) (_hsf : sf ≠ 0) (_hsf' : toGeneric sf ≠ 0)
    (hfH : IsRelPrime (toGeneric f) (toGeneric H)) (hfG : IsRelPrime (toGeneric f) (toGeneric G₁))
    (hHG : IsRelPrime (toGeneric H) (toGeneric G₁)) (hGG : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (hfs : IsRelPrime (toGeneric f) (toGeneric sf))
    (hef : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric f) (e b.surface) ∧
      ¬ @VanishesTo _ _ b.surface b.base.isPrime (toGeneric f) (e b.surface + 1))
    (hmH : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric H) (m b.surface) ∧
      ¬ @VanishesTo _ _ b.surface b.base.isPrime (toGeneric H) (m b.surface + 1))
    (hsfdef : sf = K1_13_6.separant f)
    (hQ₁ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime
      ((toGeneric f) ^ a * (toGeneric H * toGeneric G₁)) r)
    (hQ₂ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime
      ((toGeneric f) ^ a * (toGeneric H * toGeneric G₂)) r)
    (_hρ : a ≤ r) :
    ((r - a : ℕ) : ℚ) ^ 2 * (∑ b ∈ F, ((b.weight * (D.points b).card : ℕ) : ℚ)) ≤
      (1 - cc) * ((mixed32 q₁ q₂ (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) +
      (mixed32 qH q₁ (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32 +
      ((r - a : ℕ) : ℚ) * ((mixed32 qf qH (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) +
      cc * ((r - a : ℕ) : ℚ) *
        ((mixed32 qf q₁ (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) +
      v * ((r - a : ℕ) : ℚ) ^ 2 *
        ((mixed32 qf qs (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) := by
  classical
  have hsep : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric sf) (e b.surface - 1) := by
    intro b hb
    have : b.surface.IsPrime := b.base.isPrime
    rw [hsfdef]
    exact Low6969GateOrder.separant_order b.surface (hef b hb).1
  let g : Ideal GeoJets → ℕ := fun P => r - e P * a - m P
  have hg₁ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₁) (g b.surface) := by
    intro b hb
    have : b.surface.IsPrime := b.base.isPrime
    exact Low6969GateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₁ b hb)
  have hg₂ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₂) (g b.surface) := by
    intro b hb
    have : b.surface.IsPrime := b.base.isPrime
    exact Low6969GateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₂ b hb)
  have he1 : ∀ b ∈ F, 1 ≤ e b.surface := by
    intro b hb
    by_contra h0
    have h0' : e b.surface = 0 := by omega
    apply (hef b hb).2
    have : b.surface.IsPrime := b.base.isPrime
    rw [h0']
    unfold VanishesTo
    simp only [zero_add, pow_one]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ b.surface _).mpr
      (b.base.le (Ideal.subset_span (by simp)))
  have hgg := Koala6974.Left2276Shared.GateCount2276.pair_sum_ordinary_rat D input F hF G₁ G₂ hG0' hG0 hGG q₁ q₂ hc₁ hc₂ hb₁ hb₂ g g hg₁ hg₂
  have hmg := Koala6974.Left2276Shared.GateCount2276.pair_sum_ordinary_rat D input F hF H G₁ hH0' hH0 hHG qH q₁ hcH hc₁ hbH hb₁ m g
    (fun b hb => (hmH b hb).1) hg₁
  have hem := Koala6974.Left2276Shared.GateCount2276.pair_sum_ordinary_rat D input F hF f H hf0' hf0 hfH qf qH hcf hcH hbf hbH e m
    (fun b hb => (hef b hb).1) (fun b hb => (hmH b hb).1)
  have heg := Koala6974.Left2276Shared.GateCount2276.pair_sum_ordinary_rat D input F hF f G₁ hf0' hf0 hfG qf q₁ hcf hc₁ hbf hb₁ e g
    (fun b hb => (hef b hb).1) hg₁
  have hee := Koala6974.Left2276Shared.GateCount2276.pair_sum_ordinary_rat D input F hF f sf hf0' hf0 hfs qf qs hcf hcs hbf hbs e (fun P => e P - 1)
    (fun b hb => (hef b hb).1) hsep
  have hee' : ∑ b ∈ F, ((e b.surface : ℚ) * ((e b.surface : ℚ) - 1)) *
      ((b.weight * (D.points b).card : ℕ) : ℚ) ≤
      (mixed32 qf qs (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32 := by
    refine le_trans (le_of_eq ?_) hee
    apply Finset.sum_congr rfl
    intro b hb
    rw [Nat.cast_sub (he1 b hb)]; simp
  have h := Low6969GateAssembly.combine_branches F Branch.surface
    (fun b => b.weight * (D.points b).card) e m g ((r - a : ℕ) : ℚ) cc v _ _ _ _ _ hc0 hc1 hv
    (Nat.cast_nonneg _)
    (fun b hb => by
      have hc := hcert (e b.surface) (m b.surface) (he1 b hb)
      simpa only [g] using hc)
    hgg hmg hem heg hee'
  exact h

end GateTwoCut2276

namespace Bank12Gate
noncomputable section
open MvPolynomial
open K1_13_6 (GenericField)
open Low6969SharedRational (FractionJet)
open Low6969GateShape (shp)
open Left2276Bank12072 (jetExponents12 jetExponents12_finite jetColumns12 fitsBox12 ambCount12 gradeCap12)
open Koala6974.Left2276Base (ambient12 ambient12_dim ambCount12_eq jetColumns12_card_eq layerNeed12 layerCount12)
open scoped BigOperators

def boxSpace12 (b j t : ℕ) : Submodule GenericField ↥ambient12 :=
  (restrictSupport GenericField (↑(jetColumns12.filter (fitsBox12 b j t)))).comap ambient12.subtype

theorem boxSpace12_dim (b j t : ℕ) :
    Module.finrank GenericField (boxSpace12 b j t) = ambCount12 b j t := by
  have hle : restrictSupport GenericField (↑(jetColumns12.filter (fitsBox12 b j t))) ≤ ambient12 := by
    intro Q hQ m hm
    have hw := Finset.mem_filter.mp ((mem_restrictSupport_iff GenericField).mp hQ hm)
    exact jetExponents12_finite.mem_toFinset.mp hw.1
  change Module.finrank GenericField
    ((restrictSupport GenericField (↑(jetColumns12.filter (fitsBox12 b j t)))).comap ambient12.subtype) = _
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, finrank_restrictSupport_finset]
  rfl

theorem shp_le_of_mem_boxSpace12 (b j t : ℕ) (v : ↥ambient12) (hv : v ∈ boxSpace12 b j t) (k : Fin 3) :
    shp k (v : FractionJet) ≤ ![b, j, t] k := by
  have hs := (mem_restrictSupport_iff _).mp hv
  unfold shp weightedTotalDegree
  apply Finset.sup_le
  intro m hm
  have hf := (Low6969GateHb.fitsBox_iff b j t m).mp (Finset.mem_filter.mp (hs hm)).2
  fin_cases k
  · exact hf.1
  · exact hf.2.1
  · exact hf.2.2

theorem ambCount12_clamp (b j t : ℕ) :
    ambCount12 b j t = ambCount12 (min b 12072) (min j 5179) (min t 1726) := by
  unfold ambCount12
  congr 1
  apply Finset.filter_congr
  intro m hm
  have hexp := jetExponents12_finite.mem_toFinset.mp hm
  have h1 := hexp.1
  have h2 := hexp.2.1
  have h3 := hexp.2.2.1
  simp only [fitsBox12]
  constructor
  · rintro ⟨a, c, d⟩; exact ⟨le_min a h1, le_min c h2, le_min d h3⟩
  · rintro ⟨a, c, d⟩; exact ⟨a.trans (min_le_left _ _), c.trans (min_le_left _ _), d.trans (min_le_left _ _)⟩

def ambCount12Fast (b j t : ℕ) : ℕ :=
  (Koala6974.Left2276ExactAmb.ambCount12Exact b j t).toNat

theorem ambCount12_eq_fast (b j t : ℕ) : ambCount12 b j t = ambCount12Fast b j t := by
  have h := Koala6974.Left2276ExactAmb.ambCount12_eq_exact b j t
  unfold ambCount12Fast
  omega

theorem ambCount12_full {b j t : ℕ} (hb : 12072 ≤ b) (hj : 5179 ≤ j) (ht : 1726 ≤ t) :
    ambCount12 b j t = 37092968269485 := by
  rw [ambCount12_clamp, min_eq_right hb, min_eq_right hj, min_eq_right ht]
  have hflt : jetColumns12.filter (fitsBox12 12072 5179 1726) = jetColumns12 := by
    apply Finset.filter_true_of_mem
    intro m hm
    have h := jetExponents12_finite.mem_toFinset.mp hm
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  unfold ambCount12
  rw [hflt]
  exact jetColumns12_card_eq

def slope12LossStep (acc : ℕ) (r : ℕ) : ℕ :=
  acc + (37092968269485 - ambCount12Fast (62 * r) (28 * r) (7 * r))

def slope12LossLoop (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => slope12LossStep (slope12LossLoop k) (k + 1)

theorem slope12LossLoop_eq (n : ℕ) :
    slope12LossLoop n = ∑ i ∈ Finset.range n,
      (37092968269485 - ambCount12 (62 * (i + 1)) (28 * (i + 1)) (7 * (i + 1))) := by
  induction n with
  | zero => simp [slope12LossLoop]
  | succ k ih =>
    rw [slope12LossLoop, slope12LossStep, ih, Finset.sum_range_succ, ambCount12_eq_fast]

private theorem slope12_loss_246 : slope12LossLoop 246 = 5581381860260025 := by decide +kernel

theorem slope12_cutoff_loss_lt_layerNeed12 (N : ℕ) :
    (∑ i ∈ Finset.range N,
      (Module.finrank GenericField ambient12 -
        Module.finrank GenericField (boxSpace12 (62 * (i + 1)) (28 * (i + 1)) (7 * (i + 1))))) <
      layerNeed12 := by
  have hterm (i : ℕ) :
      Module.finrank GenericField ambient12 -
        Module.finrank GenericField (boxSpace12 (62 * (i + 1)) (28 * (i + 1)) (7 * (i + 1))) =
      37092968269485 - ambCount12 (62 * (i + 1)) (28 * (i + 1)) (7 * (i + 1)) := by
    rw [ambient12_dim, boxSpace12_dim]
  simp_rw [hterm]
  have hle : (∑ i ∈ Finset.range N,
      (37092968269485 - ambCount12 (62 * (i + 1)) (28 * (i + 1)) (7 * (i + 1)))) ≤
      ∑ i ∈ Finset.range 246,
      (37092968269485 - ambCount12 (62 * (i + 1)) (28 * (i + 1)) (7 * (i + 1))) := by
    by_cases hN : N ≤ 246
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono hN)
    · have hge : 246 ≤ N := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hge]
      have hzero : ∑ i ∈ Finset.Ico 246 N,
          (37092968269485 - ambCount12 (62 * (i + 1)) (28 * (i + 1)) (7 * (i + 1))) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi246 : 246 ≤ i := (Finset.mem_Ico.mp hi).1
        rw [ambCount12_full (by omega) (by omega) (by omega), Nat.sub_self]
      rw [hzero, add_zero]
  rw [← slope12LossLoop_eq 246, slope12_loss_246] at hle
  exact hle.trans_lt (by decide : 5581381860260025 < layerNeed12)

end
end Bank12Gate

namespace GateFinal2276
noncomputable section
open P3 (K)
open K1_13 (Row Shape shape InBox)
open K1_13_6 (GeoJets toGeneric)
open K1_13_6_1_2 (VanishesTo)
open Low6969SharedPrice (coord)
open Low6969GeometryCut_2 (Branch)
open Low6969SharedTally (Data)
open Low6969SharedTallyNew (tally)
open Low6969SharedPersistent (Persistent)
open Low6969SharedRational (FractionJet toGeometric)
open Low6969SharedShapeRank (ambient contactSpace)
open Low6969GateFinal (GoodAt levelCount exact_order_fun boxOf inBox_boxOf boxOf_chamber)
open Koala6974.Left2276Base (SmallFactor2276 CutInput2276 ambient12 contactSpace12 PersistentBox12)
open Bank12Gate (boxSpace12 shp_le_of_mem_boxSpace12)
open scoped Polynomial BigOperators

theorem level_dichotomy_amb {Γ : Finset K} {s : K → Polynomial K} {f Q : Row 4} {qBox : Shape}
    {W l : ℕ} {S_pers : Set (Ideal GeoJets)}
    (hf : SmallFactor2276 f)
    (D : Data Γ s f Q l S_pers) (input : CutInput2276 Γ s f Q qBox W l)
    (htilt : Low6969Prices.tiltedFits (shape f))
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : Low48BentLattice.Chamber (qs, 0))
    (hnd : ¬ f ∣ K1_13_6.separant f) (A r : ℕ) (B : Fin 3 → ℕ) (cert : ℕ → ℚ × ℚ)
    (hc0 : ∀ a, 0 ≤ (cert a).1) (hc1 : ∀ a, (cert a).1 ≤ 1) (hv0 : ∀ a, 0 ≤ (cert a).2)
    (amb : Submodule K1_13_6.GenericField FractionJet)
    (U : Submodule K1_13_6.GenericField ↥amb)
    (hcont_u : ∀ u ∈ U, ∀ P ∈ D.branches.image Branch.surface, ∀ a : Fin 4 →₀ ℕ,
      K1_13_6_1_2.multiOrder a < r → K1_13_6_1_2.hassePartial a (toGeometric (u : FractionJet)) ∈ P)
    (hB_u : ∀ u ∈ U, ∀ k, Low6969GateShape.shp k (u : FractionJet) ≤ B k)
    (hne : U ≠ ⊥) :
    ∃ (a : ℕ) (η : Fin 3 → ℕ),
      Module.finrank K1_13_6.GenericField U ≤
        Low6969GateShape.free (fun k => B k - (a * coord (shape f) k + η k)) ∧
      (∀ k, a * coord (shape f) k + η k ≤ B k) ∧ (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) ∧
      (GoodAt A f qs r a (cert a).1 (cert a).2 B η → tally D D.branches ≤ A) := by
  classical
  set S := D.branches.image Branch.surface with hSdef
  have hS : ∀ P ∈ S, P.IsPrime := by
    intro P hP
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hP
    exact b.base.isPrime
  let U' : Submodule K1_13_6.GenericField FractionJet := U.map amb.subtype
  have hU'ne : U' ≠ ⊥ := by
    intro h
    apply hne
    rw [eq_bot_iff]
    intro u hu
    have : amb.subtype u ∈ U' := ⟨u, hu, rfl⟩
    rw [h] at this
    have h0 : (u : FractionJet) = 0 := by simpa using this
    exact (Submodule.mem_bot _).mpr (Subtype.ext h0)
  have hfirr := hf.1
  have hdeg : 0 < f.totalDegree :=
    Nat.lt_of_lt_of_le hf.2.1 (MvPolynomial.degreeOf_le_totalDegree f 3)
  have hcont : ∀ Q' ∈ U', ∀ (P : Ideal GeoJets) (hP : P ∈ S),
      @VanishesTo _ _ P (hS P hP) (toGeometric Q') r := by
    rintro _ ⟨u, hu, rfl⟩ P hP
    have : P.IsPrime := hS P hP
    exact K1_13_6_1_2_2.vanishesTo_of_hasse _ P r (fun a ha => hcont_u u hu P hP a ha)
  have hB : ∀ Q' ∈ U', ∀ k, Low6969GateShape.shp k Q' ≤ B k := by
    rintro _ ⟨u, hu, rfl⟩ k
    exact hB_u u hu k
  obtain ⟨a, H, K1, K2, hH0, hK10, hfH, hfG, hHG, hGG, hQ1, hQ2, hs1, hs2, hdim, hfit, hval⟩ :=
    Low6969GateRows.rows_from_subspace f hfirr hdeg U' hU'ne r S hS hcont B hB
  refine ⟨a, fun k => coord (shape H) k, ?_, hfit, hval, ?_⟩
  · have hfr : Module.finrank K1_13_6.GenericField U' = Module.finrank K1_13_6.GenericField U :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective amb.subtype amb.injective_subtype U)).symm
    rw [← hfr]
    exact hdim
  · intro hgood
    obtain ⟨hlt, hcertA, hrhs⟩ := hgood
    have hf0 : f ≠ 0 := hfirr.ne_zero
    have hf0' := K1_13_6_3_6.toGeneric_ne_zero hf0
    have hH0' := K1_13_6_3_6.toGeneric_ne_zero hH0
    have hK10' := K1_13_6_3_6.toGeneric_ne_zero hK10
    have hsf0 : K1_13_6.separant f ≠ 0 := fun h => hnd (by rw [h]; exact dvd_zero _)
    have hsf0' := K1_13_6_3_6.toGeneric_ne_zero hsf0
    have hfs := K1_13_7_1.proper_generic f (K1_13_6.separant f) hfirr hnd
    obtain ⟨e, he⟩ := exact_order_fun S hS hf0'
    obtain ⟨m, hm'⟩ := exact_order_fun S hS hH0'
    have hmemS : ∀ b ∈ D.branches, b.surface ∈ S := fun b hb => Finset.mem_image_of_mem _ hb
    have hch : ∀ G : Row 4, Low48BentLattice.Chamber ((shape G).chamber, 0) := fun G =>
      ⟨(K1_13_7_1.shape_chamber G).1, (K1_13_7_1.shape_chamber G).2, Nat.zero_le _⟩
    have hbox : ∀ G : Row 4, InBox (shape G) (shape G).chamber := fun G =>
      ⟨le_max_left _ _, le_rfl, le_rfl⟩
    have hmain := Koala6974.Left2276Shared.GateTwoCut2276.two_cut_count_tilted D input D.branches (subset_refl _) H K1 K2
      (K1_13_6.separant f) htilt (shape f).chamber (boxOf fun k => coord (shape H) k)
      (boxOf fun k => B k - (a * coord (shape f) k + coord (shape H) k))
      (boxOf fun k => B k - (a * coord (shape f) k + coord (shape H) k)) qs
      (hbox f) (inBox_boxOf (fun k => le_rfl)) (inBox_boxOf hs1) (inBox_boxOf hs2) hbs
      (hch f) (boxOf_chamber _) (boxOf_chamber _) (boxOf_chamber _) hcs r a (cert a).1 (cert a).2
      (hc0 a) (hc1 a) (hv0 a) hcertA e m hf0 hH0 hK10 hf0' hH0' hK10' hsf0 hsf0' hfH hfG hHG hGG hfs
      (fun b hb => he b.surface (hmemS b hb)) (fun b hb => hm' b.surface (hmemS b hb)) rfl
      (fun b hb => hQ1 b.surface (hmemS b hb)) (fun b hb => hQ2 b.surface (hmemS b hb)) hlt.le
    have hρ : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    have hN := Low6969GateTwoCut.mark_bound_of_good hρ hmain (by exact hrhs)
    have : ((tally D D.branches : ℕ) : ℚ) ≤ (A : ℚ) := by simpa [tally] using hN
    exact_mod_cast this

theorem level_dichotomy_4 {Γ : Finset K} {s : K → Polynomial K} {f Q : Row 4} {qBox : Shape}
    {W l : ℕ} {S_pers : Set (Ideal GeoJets)}
    (hf : SmallFactor2276 f)
    (D : Data Γ s f Q l S_pers) (input : CutInput2276 Γ s f Q qBox W l)
    (htilt : Low6969Prices.tiltedFits (shape f))
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : Low48BentLattice.Chamber (qs, 0))
    (hnd : ¬ f ∣ K1_13_6.separant f) (A r : ℕ) (B : Fin 3 → ℕ) (cert : ℕ → ℚ × ℚ)
    (hc0 : ∀ a, 0 ≤ (cert a).1) (hc1 : ∀ a, (cert a).1 ≤ 1) (hv0 : ∀ a, 0 ≤ (cert a).2)
    (U : Submodule K1_13_6.GenericField ↥ambient)
    (hU : U ≤ contactSpace (D.branches.image Branch.surface) r ⊓ Low6969GateBox.boxSpace (B 0) (B 1) (B 2))
    (hne : U ≠ ⊥) :
    ∃ (a : ℕ) (η : Fin 3 → ℕ),
      Module.finrank K1_13_6.GenericField U ≤
        Low6969GateShape.free (fun k => B k - (a * coord (shape f) k + η k)) ∧
      (∀ k, a * coord (shape f) k + η k ≤ B k) ∧ (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) ∧
      (GoodAt A f qs r a (cert a).1 (cert a).2 B η → tally D D.branches ≤ A) :=
  level_dichotomy_amb hf D input htilt qs hbs hcs hnd A r B cert hc0 hc1 hv0 ambient U
    (fun u hu P hP a ha => (hU hu).1 P hP a ha)
    (fun u hu k => by
      have h := Low6969GateHb.shp_le_of_mem_boxSpace (B 0) (B 1) (B 2) u (hU hu).2 k
      have hk : (![B 0, B 1, B 2] : Fin 3 → ℕ) k = B k := by fin_cases k <;> rfl
      simpa [hk] using h) hne

theorem level_dichotomy_12 {Γ : Finset K} {s : K → Polynomial K} {f Q : Row 4} {qBox : Shape}
    {W l : ℕ} {S_pers : Set (Ideal GeoJets)}
    (hf : SmallFactor2276 f)
    (D : Data Γ s f Q l S_pers) (input : CutInput2276 Γ s f Q qBox W l)
    (htilt : Low6969Prices.tiltedFits (shape f))
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : Low48BentLattice.Chamber (qs, 0))
    (hnd : ¬ f ∣ K1_13_6.separant f) (A r : ℕ) (B : Fin 3 → ℕ) (cert : ℕ → ℚ × ℚ)
    (hc0 : ∀ a, 0 ≤ (cert a).1) (hc1 : ∀ a, (cert a).1 ≤ 1) (hv0 : ∀ a, 0 ≤ (cert a).2)
    (U : Submodule K1_13_6.GenericField ↥ambient12)
    (hU : U ≤ contactSpace12 (D.branches.image Branch.surface) r ⊓ boxSpace12 (B 0) (B 1) (B 2))
    (hne : U ≠ ⊥) :
    ∃ (a : ℕ) (η : Fin 3 → ℕ),
      Module.finrank K1_13_6.GenericField U ≤
        Low6969GateShape.free (fun k => B k - (a * coord (shape f) k + η k)) ∧
      (∀ k, a * coord (shape f) k + η k ≤ B k) ∧ (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) ∧
      (GoodAt A f qs r a (cert a).1 (cert a).2 B η → tally D D.branches ≤ A) :=
  level_dichotomy_amb hf D input htilt qs hbs hcs hnd A r B cert hc0 hc1 hv0 ambient12 U
    (fun u hu P hP a ha => (hU hu).1 P hP a ha)
    (fun u hu k => by
      have h := shp_le_of_mem_boxSpace12 (B 0) (B 1) (B 2) u (hU hu).2 k
      have hk : (![B 0, B 1, B 2] : Fin 3 → ℕ) k = B k := by fin_cases k <;> rfl
      simpa [hk] using h) hne

end
end GateFinal2276

namespace GateFinalOrd2276
noncomputable section
open P3 (K)
open K1_13 (Row Shape shape InBox mixed32)
open K1_13_6 (GeoJets toGeneric)
open K1_13_6_1_2 (VanishesTo)
open Low6969SharedPrice (coord)
open Low6969GeometryCut_2 (Branch)
open Low6969SharedTally (Data)
open Low6969SharedTallyNew (tally)
open Low6969SharedRational (FractionJet toGeometric)
open Low6969SharedShapeRank (ambient contactSpace)
open Low6969GateFinal (levelCount exact_order_fun)
open Low2307GateFinalOrd (GoodAt boxOfL inBox_boxOfL boxOfL_chamber)
open Koala6974.Left2276Base (SmallFactor2276 CutInput2276 ambient12 contactSpace12)
open Bank12Gate (boxSpace12 shp_le_of_mem_boxSpace12)
open scoped Polynomial BigOperators

theorem level_dichotomy_ord_amb {Γ : Finset K} {s : K → Polynomial K} {f Q : Row 4} {qBox : Shape}
    {W l : ℕ} {S_pers : Set (Ideal GeoJets)}
    (hf : SmallFactor2276 f)
    (D : Data Γ s f Q l S_pers) (input : CutInput2276 Γ s f Q qBox W l)
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : K1_13_6_2_3.ChamberBox qs)
    (hnd : ¬ f ∣ K1_13_6.separant f) (A r : ℕ) (B : Fin 3 → ℕ) (cert : ℕ → ℚ × ℚ)
    (hc0 : ∀ a, 0 ≤ (cert a).1) (hc1 : ∀ a, (cert a).1 ≤ 1) (hv0 : ∀ a, 0 ≤ (cert a).2)
    (amb : Submodule K1_13_6.GenericField FractionJet)
    (U : Submodule K1_13_6.GenericField ↥amb)
    (hcont_u : ∀ u ∈ U, ∀ P ∈ D.branches.image Branch.surface, ∀ a : Fin 4 →₀ ℕ,
      K1_13_6_1_2.multiOrder a < r → K1_13_6_1_2.hassePartial a (toGeometric (u : FractionJet)) ∈ P)
    (hB_u : ∀ u ∈ U, ∀ k, Low6969GateShape.shp k (u : FractionJet) ≤ B k)
    (hne : U ≠ ⊥) :
    ∃ (a : ℕ) (η : Fin 3 → ℕ),
      Module.finrank K1_13_6.GenericField U ≤
        Low6969GateShape.free (fun k => B k - (a * coord (shape f) k + η k)) ∧
      (∀ k, a * coord (shape f) k + η k ≤ B k) ∧ (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) ∧
      (GoodAt A f qs r a (cert a).1 (cert a).2 B η → tally D D.branches ≤ A) := by
  classical
  set S := D.branches.image Branch.surface with hSdef
  have hS : ∀ P ∈ S, P.IsPrime := by
    intro P hP
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hP
    exact b.base.isPrime
  let U' : Submodule K1_13_6.GenericField FractionJet := U.map amb.subtype
  have hU'ne : U' ≠ ⊥ := by
    intro h
    apply hne
    rw [eq_bot_iff]
    intro u hu
    have : amb.subtype u ∈ U' := ⟨u, hu, rfl⟩
    rw [h] at this
    have h0 : (u : FractionJet) = 0 := by simpa using this
    exact (Submodule.mem_bot _).mpr (Subtype.ext h0)
  have hfirr := hf.1
  have hdeg : 0 < f.totalDegree :=
    Nat.lt_of_lt_of_le hf.2.1 (MvPolynomial.degreeOf_le_totalDegree f 3)
  have hcont : ∀ Q' ∈ U', ∀ (P : Ideal GeoJets) (hP : P ∈ S),
      @VanishesTo _ _ P (hS P hP) (toGeometric Q') r := by
    rintro _ ⟨u, hu, rfl⟩ P hP
    have : P.IsPrime := hS P hP
    exact K1_13_6_1_2_2.vanishesTo_of_hasse _ P r (fun a ha => hcont_u u hu P hP a ha)
  have hB : ∀ Q' ∈ U', ∀ k, Low6969GateShape.shp k Q' ≤ B k := by
    rintro _ ⟨u, hu, rfl⟩ k
    exact hB_u u hu k
  obtain ⟨a, H, K1, K2, hH0, hK10, hfH, hfG, hHG, hGG, hQ1, hQ2, hs1, hs2, hdim, hfit, hval⟩ :=
    Low6969GateRows.rows_from_subspace f hfirr hdeg U' hU'ne r S hS hcont B hB
  refine ⟨a, fun k => coord (shape H) k, ?_, hfit, hval, ?_⟩
  · have hfr : Module.finrank K1_13_6.GenericField U' = Module.finrank K1_13_6.GenericField U :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective amb.subtype amb.injective_subtype U)).symm
    rw [← hfr]
    exact hdim
  · intro hgood
    obtain ⟨hlt, hcertA, hrhs⟩ := hgood
    have hf0 : f ≠ 0 := hfirr.ne_zero
    have hf0' := K1_13_6_3_6.toGeneric_ne_zero hf0
    have hH0' := K1_13_6_3_6.toGeneric_ne_zero hH0
    have hK10' := K1_13_6_3_6.toGeneric_ne_zero hK10
    have hsf0 : K1_13_6.separant f ≠ 0 := fun h => hnd (by rw [h]; exact dvd_zero _)
    have hsf0' := K1_13_6_3_6.toGeneric_ne_zero hsf0
    have hfs := K1_13_7_1.proper_generic f (K1_13_6.separant f) hfirr hnd
    obtain ⟨e, he⟩ := exact_order_fun S hS hf0'
    obtain ⟨m, hm'⟩ := exact_order_fun S hS hH0'
    have hmemS : ∀ b ∈ D.branches, b.surface ∈ S := fun b hb => Finset.mem_image_of_mem _ hb
    have hcf : K1_13_6_2_3.ChamberBox (shape f).chamber :=
      ⟨(K1_13_7_1.shape_chamber f).1, (K1_13_7_1.shape_chamber f).2, hf.2.1⟩
    have hbox : ∀ G : Row 4, InBox (shape G) (shape G).chamber := fun G =>
      ⟨le_max_left _ _, le_rfl, le_rfl⟩
    have hmain := Koala6974.Left2276Shared.GateTwoCut2276.two_cut_count_ordinary D input D.branches (subset_refl _) H K1 K2
      (K1_13_6.separant f) (shape f).chamber (boxOfL fun k => coord (shape H) k)
      (boxOfL fun k => B k - (a * coord (shape f) k + coord (shape H) k))
      (boxOfL fun k => B k - (a * coord (shape f) k + coord (shape H) k)) qs
      (hbox f) (inBox_boxOfL (fun k => le_rfl)) (inBox_boxOfL hs1) (inBox_boxOfL hs2) hbs
      hcf (boxOfL_chamber _) (boxOfL_chamber _) (boxOfL_chamber _) hcs r a (cert a).1 (cert a).2
      (hc0 a) (hc1 a) (hv0 a) hcertA e m hf0 hH0 hK10 hf0' hH0' hK10' hsf0 hsf0' hfH hfG hHG hGG hfs
      (fun b hb => he b.surface (hmemS b hb)) (fun b hb => hm' b.surface (hmemS b hb)) rfl
      (fun b hb => hQ1 b.surface (hmemS b hb)) (fun b hb => hQ2 b.surface (hmemS b hb)) hlt.le
    have hρ : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    have hN := Low6969GateTwoCut.mark_bound_of_good hρ hmain (by exact hrhs)
    have : ((tally D D.branches : ℕ) : ℚ) ≤ (A : ℚ) := by simpa [tally] using hN
    exact_mod_cast this

theorem level_dichotomy_ord_4 {Γ : Finset K} {s : K → Polynomial K} {f Q : Row 4} {qBox : Shape}
    {W l : ℕ} {S_pers : Set (Ideal GeoJets)}
    (hf : SmallFactor2276 f)
    (D : Data Γ s f Q l S_pers) (input : CutInput2276 Γ s f Q qBox W l)
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : K1_13_6_2_3.ChamberBox qs)
    (hnd : ¬ f ∣ K1_13_6.separant f) (A r : ℕ) (B : Fin 3 → ℕ) (cert : ℕ → ℚ × ℚ)
    (hc0 : ∀ a, 0 ≤ (cert a).1) (hc1 : ∀ a, (cert a).1 ≤ 1) (hv0 : ∀ a, 0 ≤ (cert a).2)
    (U : Submodule K1_13_6.GenericField ↥ambient)
    (hU : U ≤ contactSpace (D.branches.image Branch.surface) r ⊓ Low6969GateBox.boxSpace (B 0) (B 1) (B 2))
    (hne : U ≠ ⊥) :
    ∃ (a : ℕ) (η : Fin 3 → ℕ),
      Module.finrank K1_13_6.GenericField U ≤
        Low6969GateShape.free (fun k => B k - (a * coord (shape f) k + η k)) ∧
      (∀ k, a * coord (shape f) k + η k ≤ B k) ∧ (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) ∧
      (GoodAt A f qs r a (cert a).1 (cert a).2 B η → tally D D.branches ≤ A) :=
  level_dichotomy_ord_amb hf D input qs hbs hcs hnd A r B cert hc0 hc1 hv0 ambient U
    (fun u hu P hP a ha => (hU hu).1 P hP a ha)
    (fun u hu k => by
      have h := Low6969GateHb.shp_le_of_mem_boxSpace (B 0) (B 1) (B 2) u (hU hu).2 k
      have hk : (![B 0, B 1, B 2] : Fin 3 → ℕ) k = B k := by fin_cases k <;> rfl
      simpa [hk] using h) hne

theorem level_dichotomy_ord_12 {Γ : Finset K} {s : K → Polynomial K} {f Q : Row 4} {qBox : Shape}
    {W l : ℕ} {S_pers : Set (Ideal GeoJets)}
    (hf : SmallFactor2276 f)
    (D : Data Γ s f Q l S_pers) (input : CutInput2276 Γ s f Q qBox W l)
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : K1_13_6_2_3.ChamberBox qs)
    (hnd : ¬ f ∣ K1_13_6.separant f) (A r : ℕ) (B : Fin 3 → ℕ) (cert : ℕ → ℚ × ℚ)
    (hc0 : ∀ a, 0 ≤ (cert a).1) (hc1 : ∀ a, (cert a).1 ≤ 1) (hv0 : ∀ a, 0 ≤ (cert a).2)
    (U : Submodule K1_13_6.GenericField ↥ambient12)
    (hU : U ≤ contactSpace12 (D.branches.image Branch.surface) r ⊓ boxSpace12 (B 0) (B 1) (B 2))
    (hne : U ≠ ⊥) :
    ∃ (a : ℕ) (η : Fin 3 → ℕ),
      Module.finrank K1_13_6.GenericField U ≤
        Low6969GateShape.free (fun k => B k - (a * coord (shape f) k + η k)) ∧
      (∀ k, a * coord (shape f) k + η k ≤ B k) ∧ (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) ∧
      (GoodAt A f qs r a (cert a).1 (cert a).2 B η → tally D D.branches ≤ A) :=
  level_dichotomy_ord_amb hf D input qs hbs hcs hnd A r B cert hc0 hc1 hv0 ambient12 U
    (fun u hu P hP a ha => (hU hu).1 P hP a ha)
    (fun u hu k => by
      have h := shp_le_of_mem_boxSpace12 (B 0) (B 1) (B 2) u (hU hu).2 k
      have hk : (![B 0, B 1, B 2] : Fin 3 → ℕ) k = B k := by fin_cases k <;> rfl
      simpa [hk] using h) hne

end
end GateFinalOrd2276

theorem shape_valid_2276 {f : K1_13.Row 4} (hf : Koala6974.Left2276Base.SmallFactor2276 f) :
    K1_13_8.Valid (K1_13.shape f) := by
  refine ⟨hf.2.1, (K1_13_7_1.shape_chamber f).2, ?_⟩
  change K1_13.indexDegree f ≤ 3 * f.totalDegree
  rw [K1_13_1.indexDegree_eq]
  apply Finset.sup_le
  intro m hm
  have hdeg : (∑ i ∈ m.support, m i) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
  have hw : ∀ i : Fin 4, m i * i.val ≤ 3 * m i := fun i => by
    rw [Nat.mul_comm (m i)]
    exact Nat.mul_le_mul_right _ (by omega)
  change (∑ i ∈ m.support, m i * i.val) ≤ _
  exact (Finset.sum_le_sum (fun i _ => hw i)).trans
    (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hdeg)

end Koala6974.Left2276Shared
