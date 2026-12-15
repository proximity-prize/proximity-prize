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

/-- `Profile.retainedCharge` for the credit `rc`. -/
def chargeE (rc : Fin 4 → ℕ) (S : Finset (Ideal Ambient)) : ℕ :=
  ∑ k : Fin 4, rc k * mass S k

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

/-! ### Per-parent cut covers with the root cut shape -/

structure CutPartsE {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (ini : Initial R) where
  part : ℕ → Ideal Ambient → CutCover
  cost : ∀ i < 25, ∀ J ∈ ini.lost i, ∀ fee,
    (part i J).cost fee ≤ dot (weight (cutShapeE prof i) fee) (sectionDegree J)
  covers : ∀ i < 25, ∀ J ∈ ini.lost i, ∀ γ ∈ R.marks, OnMark R.family J γ →
    γ ∈ (part i J).direct ∨ ∃ Q ∈ (part i J).curves, OnMark R.family Q γ

/-! ### The tiered curve count -/

/-! ### Theorems D + E -/

end
end C18
end Band78A1
