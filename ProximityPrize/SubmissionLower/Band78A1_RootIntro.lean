import ProximityPrize.SubmissionLower.Band78A1_DegreeIntro
import ProximityPrize.SubmissionLower.Band78A1_RootCut

namespace Band78A1


/-!
# C18 - Theorem E ("root cut") on top of class-split (C10) + Theorem D (C15)

Fork of `C15_DegreeIntro` (written from it by hand-driven text substitution, C18) in which every cut weight is the weight of
`C18.cutShapeE` (root helper shape, no factor `copies`) and the retained credit is a free parameter
`rc : Fin 4 → ℕ` (with the root cut the running maximum of the loss weights drops, so the shipped
`retainedCredit` is no longer free of charge).  Reused unchanged: the shipped `Rows`, `Initial`, `CutBooks`,
`Profile.Valid`; C10's `InitialC`, `Split`, `Cell`, `capsAfter`, `totalFee`; C15's `Tier`, `capA`, `capB`,
`parent_size`, `head_cap`.

* `cutWeightE`, `lossWeightE`, `chargedWeightE`, `surchargeE` : the E weights.
* `TierValidE`, `cellLossE`, `RootPointwise`                 : forks of `TierValid`, `cellLoss`, `DegreePointwise`.
* `CutPartsE`, `cutPartsE`, `CutPartsE.books`                 : per-parent covers from `marked_cutter_root`;
                                                                 `books` is a shipped `CutBooks` by `weightE_le`.
* `loss_count_root`                                           : Theorems D + E.
* `packet_of_profile_root`                                    : conclusion of `C15.packet_of_profile_degree` with
                                                                 the credit `rc` (`rc := prof.retainedCredit` gives
                                                                 literally the same conclusion).
-/

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace C18
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.Helper5
  (helperBank helperReserve helperCutoff helper_rect_nonzero helper_rect_not_two helper_cutoff_fit
   helper_rect_common_caps)
open Koala6978.Band78A1.WideData
  (count bank freeShape reserve copies helperIdx free_checked cutoff cutoff_fit copies_fit
   terminalShape reserve_small introIndices free_ode_guard free_seed_small reserve_pos contentLimit)
open Koala6978.Band78A1.Wide (TerminalPass SurfacePass terminal_failure)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6978.Band2429.ExactRank
open K1 (I K p)
open K1_14 (L Shape Jet Seeds FX jetAt seedHasse atX graphEval)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL poleProduct)
open K1_14_2 (Ambient toJet jetMarkHom OnJet ODE fixedAt)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn Fits mass mass_mono sectionDegree
  sum_union_le ordinateIncl ODECaps CutCover weight dot emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points
  Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P0_10R_1 (seed_projection)
open HelperPrefix (timesShape)
open MainPrefixSource (hasse_at_mark)
open Far6969RescueGeometry (Model Family word OnMark OnSurface contact_at_mark zero_of_contact
  label_injective proper_cut)
open HighCore82258_3 (envelope_caps)
open DifferentialContact (Native)
open PrefixRows (Common Prepared)
open P1_7_4 (ODEGuard Mass massQ massQ_mono dotQ dotQ_mono_mass dotQ_mono_weight dotQ_scale_add
  pairedCap running weightedBill bill_bound bill_bound_with_final final_credit_nonneg
  degreeVector introJump introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree tariff_step ordinary_charge residual_tariff collect proper_cover own_J_le_B
  own_caps retained_mass Stripped initial_factors strip irreducible_cut terminal_piece)
open P1_7_4_3 (mix)
open Research6970.Height2313.Lower6960.Prefix6969Rates (curveMarks mem_curveMarks)
open scoped Classical BigOperators
open Koala6978.Band78A1.WideShrink
open C10

open C15

/-! ### The E weights -/

def cutWeightE (prof : Profile) (fee : Fin 3) (i : ℕ) : Mass :=
  fun k => (K1_14_2_2.weight (cutShapeE prof i) fee k : ℚ)

theorem cutWeightE_le (prof : Profile) (fee : Fin 3) (i : ℕ) (k : Fin 4) :
    cutWeightE prof fee i k ≤ prof.cutWeight fee i k :=
  (Nat.cast_le (α := ℚ)).mpr (weightE_le prof i fee k)

theorem cutWeightE_nonneg (prof : Profile) (fee : Fin 3) (i : ℕ) (k : Fin 4) :
    (0 : ℚ) ≤ cutWeightE prof fee i k := Nat.cast_nonneg _

def lossWeightE (prof : Profile) (i : ℕ) : Mass :=
  fun k => (prof.degreeRate i : ℚ) * cutWeightE prof 0 i k +
    (prof.heightRate i : ℚ) * cutWeightE prof 1 i k

/-- `Profile.chargedWeight` with the E weights and an arbitrary retained credit `rc`. -/
def chargedWeightE (prof : Profile) (rc : Fin 4 → ℕ) (i : ℕ) (k : Fin 4) : ℚ :=
  if i + 1 = 25 then max (lossWeightE prof i k) (rc k)
  else lossWeightE prof i k

/-- `Profile.retainedCharge` for the credit `rc`. -/
def chargeE (rc : Fin 4 → ℕ) (S : Finset (Ideal Ambient)) : ℕ :=
  ∑ k : Fin 4, rc k * mass S k

def surchargeE (prof : Profile) (t : Tier) (i : ℕ) : Mass :=
  fun k => ((t.aA i - t.aB i : ℕ) : ℚ) * cutWeightE prof 0 i k

/-- Side conditions on the tier data with the root cut weights. -/
structure TierValidE (prof : Profile) (t : Tier) (i1 : Fin 25) (is : List (Fin 25)) : Prop where
  intro : introIndices = i1 :: is
  mono : ∀ i : Fin 25, t.aB i.val ≤ t.aA i.val
  okB : ∀ i : Fin 25, Band.near.RateOK ((t.aB i.val : ℕ) : ℚ) ((t.h i.val : ℕ) : ℚ)
  okA : ∀ i : Fin 25, Band.near.RateOK ((t.aA i.val : ℕ) : ℚ) ((t.h i.val : ℕ) : ℚ)
  specB : ∀ i : Fin 25, dotQ (cutWeightE prof 0 i.val)
    (fun k => min (prof.history i.val k) ((capB (prof.movingShape 0) i1 is k : ℕ) : ℚ)) ≤ ((t.aB i.val : ℕ) : ℚ)
  specA : ∀ i : Fin 25, dotQ (cutWeightE prof 0 i.val)
    (fun k => min (prof.history i.val k) ((capA i1 k : ℕ) : ℚ)) ≤ ((t.aA i.val : ℕ) : ℚ)

/-- The loss cell of Theorems D + E. -/
def cellLossE (prof : Profile) (t : Tier) (rc : Fin 4 → ℕ) (i1 : Fin 25) (tot : Fin 4 → ℕ)
    (cl : List ClassData) : ℕ :=
  ((feeSum cl : ℚ) +
    weightedBill 25 (chargedWeightE (t.base prof) rc) (capsAfter prof tot (exitX cl) (exitY cl)) +
    weightedBill 25 (surchargeE prof t) (capsA prof i1 cl) + prof.seedLimit).ceil.toNat

/-- Replaces `C15.DegreePointwise` (same quantifiers). -/
def RootPointwise (prof : Profile) (t : Tier) (rc : Fin 4 → ℕ) (i1 : Fin 25) (newLoss : ℕ) : Prop :=
  ∀ (total : Fin 3 → ℕ) (cl : List ClassData), (∀ j, total j ≤ degreeVector (freeShape 0) j) →
    Cell (prof.movingShape 0) introIndices total cl →
    cellLossE prof t rc i1 (classTotal (prof.movingShape 0) introIndices cl) cl ≤ newLoss

/-! ### Per-parent cut covers with the root cut shape -/

structure CutPartsE {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) where
  part : ℕ → Ideal Ambient → CutCover
  cost : ∀ i < 25, ∀ J ∈ ini.lost i, ∀ fee,
    (part i J).cost fee ≤ dot (weight (cutShapeE prof i) fee) (sectionDegree J)
  covers : ∀ i < 25, ∀ J ∈ ini.lost i, ∀ γ ∈ R.marks, OnMark R.family J γ →
    γ ∈ (part i J).direct ∨ ∃ Q ∈ (part i J).curves, OnMark R.family Q γ

theorem cutPartsE {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) : Nonempty (CutPartsE ini) := by
  have pick (i : ℕ) (J : Ideal Ambient) : ∃ C : CutCover, i < 25 → J ∈ ini.lost i →
      (∀ fee, C.cost fee ≤ dot (weight (cutShapeE prof i) fee) (sectionDegree J)) ∧
      ∀ γ ∈ R.marks, OnMark R.family J γ → γ ∈ C.direct ∨ ∃ Q ∈ C.curves, OnMark R.family Q γ := by
    by_cases h : i < 25 ∧ J ∈ ini.lost i
    · obtain ⟨hi, mem⟩ := h
      obtain ⟨P,cap,proper,zero⟩ := marked_cutter_root ini noPole residues hi mem
      have prev := (mem_sdiff.mp mem).1
      rw [Initial.live,ite_eq_left hi] at prev
      let sub := R.marks.filter (OnMark R.family J)
      let G : Family M sub :=
        ⟨R.family.scalar,fun γ hγ=>R.family.mark γ (mem_filter.mp hγ).1,
          R.family.distinct.mono (filter_subset _ _)⟩
      obtain ⟨C,cost,cover⟩ := proper_cut G (cutShapeE prof i) (cutShapeE_fit prof i)
        (ini.kept_geom prev).1 cap proper
        (fun γ hγ=>zero γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
      exact ⟨C, fun _ _ => ⟨cost, fun γ hγ on => cover γ (mem_filter.mpr ⟨hγ,on⟩) on⟩⟩
    · exact ⟨emptyCut, fun a b => (h ⟨a, b⟩).elim⟩
  choose C hC using pick
  exact ⟨⟨C, fun i hi J mem => (hC i J hi mem).1, fun i hi J mem => (hC i J hi mem).2⟩⟩

/-- The shipped `CutBooks`: join of the per-parent covers (as in `Initial.cutCover`). -/
def CutPartsE.books {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} {ini : Initial R}
    (P : CutPartsE ini) : CutBooks ini where
  cover i := joinCuts (ini.lost i) (P.part i)
  cost i hi fee :=
    (joinCuts_cost _ _ _).trans ((sum_le_sum fun J mem => (P.cost i hi J mem fee).trans
      (Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (weightE_le prof i fee k))).trans_eq (sum_dot _ _))
  covers i hi γ hγ := by
    rintro ⟨J, mem, on⟩
    rcases P.covers i hi J mem γ hγ on with point | ⟨Q, hQ, hmark⟩
    · exact Or.inl (mem_biUnion.mpr ⟨J, mem, point⟩)
    · exact Or.inr ⟨Q, mem_biUnion.mpr ⟨J, mem, hQ⟩, hmark⟩

/-! ### The tiered curve count -/

theorem seed_totalE {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) :
    ∑ i ∈ range 25, dotQ (cutWeightE prof 0 i) (massQ (ini.lost i)) ≤ prof.seedLimit :=
  (sum_le_sum fun i _ => dotQ_mono_weight (P1_7_4.massQ_nonneg _) (cutWeightE_le prof 0 i)).trans
    (seed_total ini)

theorem seed_singleE {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R)
    {i : ℕ} (hi : i < 25) :
    dotQ (cutWeightE prof 0 i) (massQ (ini.lost i)) ≤ prof.seedLimit :=
  (dotQ_mono_weight (P1_7_4.massQ_nonneg _) (cutWeightE_le prof 0 i)).trans (seed_single ini hi)

/-- `Band.near.curve_count` for the cover of ONE lost parent, at the rate of its class. -/
theorem parent_countE {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (iC : InitialC R)
    (seedBound : prof.seedLimit < (K1.p : ℚ))
    (P : CutPartsE iC.ini) (t : Tier) {i1 : Fin 25} {is : List (Fin 25)} (tv : TierValidE prof t i1 is)
    (hiM : M.overhead.toNat ≤ Band.near.last) {i : ℕ} (hi : i < 25)
    {J : Ideal Ambient} (mem : J ∈ iC.ini.lost i) :
    ((curveMarks R.family (P.part i J)).card : ℚ) ≤
      (((t.aB i : ℕ) : ℚ) + (if J ∈ headClass iC.cs then ((t.aA i - t.aB i : ℕ) : ℚ) else 0)) *
        dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
      ((t.h i : ℕ) : ℚ) * dotQ (cutWeightE prof 1 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
      dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) := by
  let ini := iC.ini
  have costJ (fee : Fin 3) : ((P.part i J).cost fee : ℚ) ≤
      dotQ (cutWeightE prof fee i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) := by
    have bound := (Nat.cast_le (α := ℚ)).mpr (P.cost i hi J mem fee)
    simpa only [cutWeightE, dotQ, dot, Nat.cast_sum, Nat.cast_mul] using bound
  have wnn : ∀ k : Fin 4, (0 : ℚ) ≤ cutWeightE prof 0 i k := fun _ => Nat.cast_nonneg _
  have secle (k : Fin 4) : ((sectionDegree J k : ℕ) : ℚ) ≤ massQ (ini.lost i) k :=
    (Nat.cast_le (α := ℚ)).mpr (member_le_mass mem k)
  have global : ((P.part i J).cost 0 : ℚ) ≤ prof.seedLimit :=
    ((costJ 0).trans (dotQ_mono_mass wnn secle)).trans (seed_singleE ini hi)
  have prime : (P.part i J).cost 0 < p := by
    exact_mod_cast global.trans_lt seedBound
  have live : J ∈ ini.live i := (mem_sdiff.mp mem).1
  have par : J ∈ ini.parents := by
    have h := live
    rw [Initial.live, ite_eq_left hi] at h
    exact (mem_filter.mp h).1
  have hist (k : Fin 4) : ((sectionDegree J k : ℕ) : ℚ) ≤ prof.history i k :=
    ((Nat.cast_le (α := ℚ)).mpr (member_le_mass live k)).trans (ini.cap_live hi k)
  have h0 : (0 : ℚ) ≤ ((t.h i : ℕ) : ℚ) := Nat.cast_nonneg _
  have m1 := mul_le_mul_of_nonneg_left (costJ 1) h0
  have c0 := costJ 0
  by_cases hd : J ∈ headClass iC.cs
  · rw [if_pos hd]
    have size (k : Fin 4) : ((sectionDegree J k : ℕ) : ℚ) ≤
        min (prof.history i k) ((capA i1 k : ℕ) : ℚ) :=
      le_min (hist k) ((Nat.cast_le (α := ℚ)).mpr ((parent_size iC tv.intro par k).1 hd))
    have deg : ((P.part i J).cost 0 : ℚ) ≤ ((t.aA i : ℕ) : ℚ) :=
      ((costJ 0).trans (dotQ_mono_mass wnn size)).trans (tv.specA ⟨i, hi⟩)
    have count := Band.near.curve_count R.family hiM (tv.okA ⟨i, hi⟩) (P.part i J) global
      ((min_le_right _ _).trans deg) prime
    have e : ((t.aB i : ℕ) : ℚ) + ((t.aA i - t.aB i : ℕ) : ℚ) = ((t.aA i : ℕ) : ℚ) := by
      rw [Nat.cast_sub (tv.mono ⟨i, hi⟩)]; ring
    rw [e]
    have a0 : (0 : ℚ) ≤ ((t.aA i : ℕ) : ℚ) := Nat.cast_nonneg _
    have m0 := mul_le_mul_of_nonneg_left (costJ 0) a0
    linarith only [count, m0, m1, c0]
  · rw [if_neg hd, add_zero]
    have size (k : Fin 4) : ((sectionDegree J k : ℕ) : ℚ) ≤
        min (prof.history i k) ((capB (prof.movingShape 0) i1 is k : ℕ) : ℚ) :=
      le_min (hist k) ((Nat.cast_le (α := ℚ)).mpr ((parent_size iC tv.intro par k).2 hd))
    have deg : ((P.part i J).cost 0 : ℚ) ≤ ((t.aB i : ℕ) : ℚ) :=
      ((costJ 0).trans (dotQ_mono_mass wnn size)).trans (tv.specB ⟨i, hi⟩)
    have count := Band.near.curve_count R.family hiM (tv.okB ⟨i, hi⟩) (P.part i J) global
      ((min_le_right _ _).trans deg) prime
    have a0 : (0 : ℚ) ≤ ((t.aB i : ℕ) : ℚ) := Nat.cast_nonneg _
    have m0 := mul_le_mul_of_nonneg_left (costJ 0) a0
    linarith only [count, m0, m1, c0]

/-- Tiered replacement of `CutBooks.curve_bin_count`. -/
theorem curve_bin_tierE {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (iC : InitialC R)
    (seedBound : prof.seedLimit < (K1.p : ℚ))
    (P : CutPartsE iC.ini) (t : Tier) {i1 : Fin 25} {is : List (Fin 25)} (tv : TierValidE prof t i1 is)
    (hiM : M.overhead.toNat ≤ Band.near.last) {i : ℕ} (hi : i < 25) :
    ((curveMarks R.family (P.books.cover i)).card : ℚ) ≤
      dotQ (lossWeightE (t.base prof) i) (massQ (iC.ini.lost i)) +
      dotQ (surchargeE prof t i) (massQ (iC.ini.lost i ∩ headClass iC.cs)) +
      dotQ (cutWeightE prof 0 i) (massQ (iC.ini.lost i)) := by
  have e : curveMarks R.family (P.books.cover i) =
      (iC.ini.lost i).biUnion (fun J => curveMarks R.family (P.part i J)) := by
    show ((iC.ini.lost i).biUnion fun J => (P.part i J).curves).biUnion _ = _
    exact Finset.biUnion_biUnion _ _ _
  have card : ((curveMarks R.family (P.books.cover i)).card : ℚ) ≤
      ∑ J ∈ iC.ini.lost i, ((curveMarks R.family (P.part i J)).card : ℚ) := by
    rw [e]
    exact_mod_cast card_biUnion_le
  refine card.trans ((sum_le_sum fun J mem => parent_countE iC seedBound P t tv hiM hi mem).trans_eq ?_)
  have split : ∀ J : Ideal Ambient,
      (((t.aB i : ℕ) : ℚ) + (if J ∈ headClass iC.cs then ((t.aA i - t.aB i : ℕ) : ℚ) else 0)) *
        dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
      ((t.h i : ℕ) : ℚ) * dotQ (cutWeightE prof 1 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
      dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) =
      ((t.aB i : ℕ) : ℚ) * dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
      (if J ∈ headClass iC.cs then ((t.aA i - t.aB i : ℕ) : ℚ) *
        dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) else 0) +
      ((t.h i : ℕ) : ℚ) * dotQ (cutWeightE prof 1 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
      dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) := by
    intro J
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun J _ => split J)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_dotQ, sum_dotQ, sum_dotQ]
  have e1 : dotQ (lossWeightE (t.base prof) i) (massQ (iC.ini.lost i)) =
      ((t.aB i : ℕ) : ℚ) * dotQ (cutWeightE prof 0 i) (massQ (iC.ini.lost i)) +
      ((t.h i : ℕ) : ℚ) * dotQ (cutWeightE prof 1 i) (massQ (iC.ini.lost i)) := by
    rw [dotQ_scale_add]; rfl
  have e2 : dotQ (surchargeE prof t i) (massQ (iC.ini.lost i ∩ headClass iC.cs)) =
      ((t.aA i - t.aB i : ℕ) : ℚ) *
        dotQ (cutWeightE prof 0 i) (massQ (iC.ini.lost i ∩ headClass iC.cs)) := dotQ_smul _ _ _
  rw [e1, e2]
  ring

/-! ### Theorems D + E -/

theorem retained_baseE (prof : Profile) (rc : Fin 4 → ℕ) (k : Fin 4) :
    (rc k : ℚ) ≤ running (chargedWeightE prof rc) 25 k := by
  calc
    (rc k : ℚ) ≤ chargedWeightE prof rc 24 k := by
      unfold chargedWeightE
      rw [ite_eq_left (by decide : 24 + 1 = 25)]
      exact le_max_right _ _
    _ ≤ running (chargedWeightE prof rc) 25 k := by
      rw [show (25 : ℕ) = 24 + 1 by decide, running]
      exact le_max_right _ _

/-- **Theorems D + E.** -/
theorem loss_count_root {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (iC : InitialC R)
    (seedBound : prof.seedLimit < (K1.p : ℚ))
    (P : CutPartsE iC.ini) (t : Tier) (rc : Fin 4 → ℕ) {i1 : Fin 25} {is : List (Fin 25)} (tv : TierValidE prof t i1 is)
    (hi : M.overhead.toNat ≤ Band.near.last)
    {newLoss : ℕ} (cell : RootPointwise prof t rc i1 newLoss) :
    P.books.lossMarks.card + chargeE rc iC.ini.final ≤ newLoss := by
  let ini := iC.ini
  let C := P.books
  have hcell : cellLossE prof t rc i1 iC.tot iC.data ≤ newLoss :=
    cell iC.total iC.data iC.total_le
      (cell_of_split iC.split _ (fun J hJ => (ini.rank_geom J hJ).1))
  have rank := rank_fee_split iC hi
  have cum : (C.lossMarks.card : ℚ) ≤ (ini.rankMarks.card : ℚ) +
      ∑ i ∈ range 25, ((curveMarks R.family (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ ini.rankMarks.card +
      ∑ i ∈ range 25, (curveMarks R.family (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have cuts : ∑ i ∈ range 25, ((curveMarks R.family (C.cover i)).card : ℚ) ≤
      ∑ i ∈ range 25, (dotQ (chargedWeightE (t.base prof) rc i) (massQ (ini.lost i)) +
        dotQ (surchargeE prof t i) (massQ (ini.lost i ∩ headClass iC.cs)) +
        dotQ (cutWeightE prof 0 i) (massQ (ini.lost i))) :=
    sum_le_sum (fun i mem => by
      have raw := curve_bin_tierE iC seedBound P t tv hi (mem_range.mp mem)
      have mono : dotQ (lossWeightE (t.base prof) i) (massQ (ini.lost i)) ≤
          dotQ (chargedWeightE (t.base prof) rc i) (massQ (ini.lost i)) := by
        apply dotQ_mono_weight (P1_7_4.massQ_nonneg _)
        intro k
        unfold chargedWeightE
        split
        · exact le_max_left _ _
        · exact le_rfl
      linarith only [raw, mono])
  rw [sum_add_distrib, sum_add_distrib] at cuts
  have bill := bill_bound_with_final 25 (chargedWeightE (t.base prof) rc)
    (capsAfter prof iC.tot (exitX iC.data) (exitY iC.data))
    ini.live ini.lost (fun _ hi' => ini.next_sub hi') (fun _ _ => subset_rfl)
    (fun _ hi' => cap_after_split iC hi')
  have hfin : ini.live 25 = ini.final := by simp [Initial.live]
  rw [hfin] at bill
  have billS := bill_bound 25 (surchargeE prof t) (capsA prof i1 iC.data)
    (fun i => ini.live i ∩ headClass iC.cs) (fun i => ini.lost i ∩ headClass iC.cs)
    (fun _ hi' => Finset.inter_subset_inter (ini.next_sub hi') subset_rfl)
    (fun i _ J hJ => by
      obtain ⟨a, b⟩ := mem_inter.mp hJ
      obtain ⟨c, d⟩ := mem_sdiff.mp a
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨c, b⟩, fun h => d (mem_inter.mp h).1⟩)
    (fun _ hi' k => head_cap iC tv.intro hi' k)
  have hret : (chargeE rc ini.final : ℚ) ≤
      dotQ (running (chargedWeightE (t.base prof) rc) 25) (massQ ini.final) := by
    unfold chargeE dotQ massQ
    push_cast
    exact Finset.sum_le_sum (fun k _ =>
      mul_le_mul_of_nonneg_right (retained_baseE (t.base prof) rc k) (Nat.cast_nonneg _))
  have hseed := seed_totalE ini
  have hrankQ : (ini.rankMarks.card : ℚ) ≤ (feeSum iC.data : ℚ) := by
    exact_mod_cast rank
  have hcard : C.lossMarks.card + chargeE rc ini.final ≤ cellLossE prof t rc i1 iC.tot iC.data := by
    apply C10.card_round
    push_cast
    linarith only [cum, cuts, bill, billS, hret, hseed, hrankQ]
  exact hcard.trans hcell

theorem paid_count_root {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (iC : InitialC R)
    (seedBound : prof.seedLimit < (K1.p : ℚ))
    (P : CutPartsE iC.ini) (t : Tier) (rc : Fin 4 → ℕ) {i1 : Fin 25} {is : List (Fin 25)} (tv : TierValidE prof t i1 is)
    (hi : M.overhead.toNat ≤ Band.near.last)
    {newLoss newPrefix : ℕ} (cell : RootPointwise prof t rc i1 newLoss)
    (fee : totalFee prof newLoss ≤ newPrefix) :
    P.books.paid.card + chargeE rc iC.ini.final ≤ newPrefix := by
  have combined := card_union_le
    ((P.books.lossMarks ∪ P.books.pointMarks) ∪ (iC.ini.seedMarks ∪ iC.ini.ordinateMarks))
    (R.fixedMarks ∪ iC.ini.contentMarks)
  have left := card_union_le (P.books.lossMarks ∪ P.books.pointMarks) (iC.ini.seedMarks ∪ iC.ini.ordinateMarks)
  have cuts := card_union_le P.books.lossMarks P.books.pointMarks
  have low := card_union_le iC.ini.seedMarks iC.ini.ordinateMarks
  have fixed := card_union_le R.fixedMarks iC.ini.contentMarks
  have loss := loss_count_root iC seedBound P t rc tv hi cell
  have points := card_round P.books.point_bill
  have seeds : iC.ini.seedMarks.card ≤ prof.initialSeedLimit := iC.ini.seed_count
  have ordinates : iC.ini.ordinateMarks.card ≤ prof.initialCap 0 := iC.ini.ordinary_count
  have content : iC.ini.contentMarks.card ≤ contentLimit := iC.ini.content_count
  have fixedCard := R.fixed_count hi
  unfold totalFee at fee
  unfold CutBooks.paid at *
  linarith only [combined, left, cuts, low, fixed, loss, points, seeds, ordinates, content, fixedCard, fee]

/-- `Rows.main_prefix` with the degree-split loss cell. -/
theorem main_prefix_root {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (seedBound : prof.seedLimit < (K1.p : ℚ))
    (t : Tier) (rc : Fin 4 → ℕ) {i1 : Fin 25} {is : List (Fin 25)} (tv : TierValidE prof t i1 is)
    (hi : M.overhead.toNat ≤ Band.near.last) (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {newLoss newPrefix : ℕ} (cell : RootPointwise prof t rc i1 newLoss)
    (fee : totalFee prof newLoss ≤ newPrefix) :
    ∃ (ini : Initial R) (C : CutBooks ini) (S : Finset Surface),
      C.paid.card + chargeE rc ini.final ≤ newPrefix ∧
      (∀ k, massQ ini.final k ≤ prof.history 24 k) ∧
      (∀ q ∈ S, Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q ∈ S, ∃ J ∈ ini.final, q.asIdeal = J.comap K1_14_2.toJet) ∧
      ∀ γ ∈ R.marks, γ ∈ C.paid ∨ ∃ q ∈ S, OnSurface F q γ := by
  obtain ⟨iC⟩ := initial_split R
  let ini := iC.ini
  obtain ⟨P⟩ := cutPartsE ini noPole residues
  let C := P.books
  obtain ⟨S, geom, origin, surface⟩ := ini.terminal_surfaces_with_origins
  refine ⟨ini, C, S, paid_count_root iC seedBound P t rc tv hi cell fee, ?_, geom, origin, ?_⟩
  · intro k
    exact (massQ_mono (filter_subset _ _) k).trans (ini.cap_kept (by decide) k)
  · intro γ hγ
    rcases ini.covers γ hγ with fixed | content | seed | ord | rank | ⟨J, mem, on⟩
    · exact Or.inl (mem_union_right _ (mem_union_left _ fixed))
    · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ, content⟩)))
    · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγ, seed⟩))))
    · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ, ord⟩))))
    · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨hγ, rank⟩)))))
    · rcases ini.retained_or_lost mem with final | ⟨i, hi', lost⟩
      · exact Or.inr (surface γ hγ ⟨J, final, on⟩)
      · rcases C.covers i hi' γ hγ ⟨J, lost, on⟩ with point | ⟨Q, hQ, hmark⟩
        · have mark : γ ∈ C.pointMarks := mem_biUnion.mpr ⟨i, mem_range.mpr hi', point⟩
          exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ mark)))
        · have mark : γ ∈ (range 25).biUnion (fun i => curveMarks R.family (C.cover i)) :=
            mem_biUnion.mpr ⟨i, mem_range.mpr hi', mem_curveMarks (F := R.family) hγ hQ hmark⟩
          exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ mark))))


end
end C18
end Band78A1
