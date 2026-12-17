import ProximityPrize.SubmissionLower.Initial80
import ProximityPrize.SubmissionLower.Moment87
import ProximityPrize.SubmissionLower.Fibre87
import ProximityPrize.SubmissionLower.Energy87
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false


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


open Band78A1.C10
open K1_14_3_2 (ProperPair)
open K1_14_2_2_2 (residualBudget)
open P0_10R_1 (section_bound component_height)

open K1_14_2_2_4 (pairCap)
open P1_7_4_1 (caps_iff)
open K1_14_2_2_2_1 (divisor_caps)
open Tight80
open K1_14_2 (UsesSeed)
open P1_7_4_1 (hasse_power factorDegree_dvd factorDegree_pow)
set_option maxSynthPendingDepth 10


open P1_7_4_1 (factorDegree_add ownShape)

variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {R : Rows prof F Crt}

def ptCap87 (k:Fin 4):ℕ:=
  if k=1 then 83893 else if k=2 then 376444 else ptCap k

theorem point_bound87 (Xr:Root R) {I} (h:I∈batch Xr) (nd:¬dual I) :
    ∀ k,sectionDegree I k ≤ ptCap87 k:=by
  have sys:=root_system Xr (S:=batch Xr) (fun _ m => m)
  have m:=mem_filter.mp h
  have live:=Xr.live m.1
  have mom:=sys.moment87 (by decide) h live.1 nd
    (free_nz R 14) (free_cap R 14) (free_seed_small 14)
    (R.fixedFree 14) (live.2.1 14).1 (m.2.2 14 (by decide))
  intro k
  by_cases h1:k=1
  · subst k
    have h':9*sectionDegree I 1 ≤ 2*78*4840:=
      mom 1 1 (Or.inl ⟨rfl,rfl⟩) (by decide) (by decide) (by decide) (by decide)
    change sectionDegree I 1 ≤ 83893
    omega
  by_cases h2:k=2
  · subst k
    have h':9*sectionDegree I 2 ≤ 2*350*4840:=
      mom 2 0 (Or.inr ⟨rfl,rfl⟩) (by decide) (by decide) (by decide) (by decide)
    change sectionDegree I 2 ≤ 376444
    omega
  simpa only [ptCap87,ite_eq_right h1,ite_eq_right h2] using point_bound Xr h k

end
end Band78A1.Early80

