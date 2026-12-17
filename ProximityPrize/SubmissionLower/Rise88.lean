import ProximityPrize.SubmissionLower.Gate88
import ProximityPrize.SubmissionLower.Aux88
import ProximityPrize.SubmissionLower.Moment87
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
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


open Gate88
open K1_14_2 (UsesSeed)
open Lower6960.HelperSource (WidthGuard cutoffCount)
variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}
    {I : Ideal Ambient}

structure Context (M : Model u deleted) (F : Family M Γ) (D : PoleData M.overhead.toNat) : Prop where
  lo : 2415 ≤ M.overhead.toNat
  hi : M.overhead.toNat ≤ Band.near.last
  noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0
  residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)

def Cut88 (R : Rows prof F Crt) (I : Ideal Ambient) (s:Shape) : Prop :=
  ∃ C : Jet, RowCaps C s ∧ toJet C ∉ I ∧
    ∀ γ ∈ R.marks, OnMark R.family I γ → jetAt C (M.label γ) (R.family.scalar γ) = 0

def test88 : Shape := ⟨0,492,109,7450⟩
def chainShape (s:Shape) : Shape := {s with J:=1}

theorem Cut88.mono {s t : Shape} (h:Cut88 R I s) (st:Included s t) : Cut88 R I t := by
  obtain ⟨C,c,d,z⟩:=h
  exact ⟨C,enlarge st c,d,z⟩

theorem Cut88.contact {b:P1_7.Bank} {r:ℕ} (width:WidthGuard b 179516 2415 r)
    (rb:2*r≤b.shape.B) (ctx:Context M F D) (nc:¬Cut88 R I b.shape)
    {G:Jet} (supply:Supply b r Crt (word M) G) :
    ∃ Q : Jet, ¬G∣Q ∧ RowCaps Q b.shape ∧ Native I (r+1) Q := by
  obtain ⟨Q,mem,nd⟩:=supply
  have cap:=evaluated_shape Crt (word M) mem
  refine ⟨Q,nd,cap,?_⟩
  by_contra fail
  obtain ⟨C,c,out,z⟩:=PrefixStage.failed_contact cap fail
  apply nc
  refine ⟨C,c,out,?_⟩
  intro γ mg _
  apply z
  have hh : M.overhead.toNat ≤ 2659:=ctx.hi
  have w:=HelperSource.width_at_height b 179516 2415 M.overhead.toNat r ctx.lo (by omega) rb width
  exact contact_at_mark R.family Crt ctx.noPole (fun δ hd => ctx.residues δ (mem_filter.mp hd).1)
    mem (FreeSource.buffered_fit b 179516 _ r w) γ mg

theorem Cut88.power {b:P1_7.Bank} {r:ℕ} (width:WidthGuard b 179516 2415 r)
    (rb:2*r≤b.shape.B) (ctx:Context M F D) (nc:¬Cut88 R I b.shape)
    (act:Active I) (du:dual I) (rs:r<p)
    {G:Jet} (supply:Supply b r Crt (word M) G) :
    ∃ Q : Jet, ¬G∣Q ∧ RowCaps Q b.shape ∧ orderOn I Q (r+1) := by
  obtain ⟨Q,nd,c,n⟩:=Cut88.contact width rb ctx nc supply
  exact ⟨Q,nd,c,HelperPrefix.dual_order_of_tests act du Q r rs (fun w hw=>n w (Nat.lt_succ_of_le hw))⟩

theorem Cut88.compat (i:Fin 25) (nc:¬Cut88 R I (chainShape (freeShape i))) :
    chainCompatible (free R i) (free R i) I := by
  intro f ir pos dvd _ mem g a clear
  by_contra out
  apply nc
  have nz : (C f : Jet) ≠ 0 := C_ne_zero.mpr ir.ne_zero
  have low := divisor_caps (free_nz R i) (free_cap R i) dvd
  have cap:RowCaps (C f) (chainShape (freeShape i)):=by
    intro v y hy
    obtain ⟨hb,hj,hu⟩:=low v y hy
    have zv : v=0:=by
      by_contra h
      rw [coeff_C_of_ne_zero h] at hy
      exact hy (coeff_zero _)
    subst v
    exact ⟨hb,Nat.zero_le _,hu⟩
  refine ⟨K1_14_3R.chainCutter g,K1_14_3R.chainCutter_caps_of_dvd nz cap
    (by exact le_rfl) (dvd_refl _) clear,out,?_⟩
  intro z _ on
  apply K1_14_3R.chainCutter_zero clear
  have hz:=RingHom.mem_ker.mp (on mem)
  simpa only [K1_14_2.eval_toJet, jetAt, eval₂_C, coe_eval₂RingHom, K1_14.atMark] using hz

theorem Cut88.freedom (nc:¬Cut88 R I test88) :
    Native I 10 (free R 14) ∧ chainCompatible (free R 14) (free R 14) I := by
  constructor
  · by_contra fail
    obtain ⟨C,c,d,z⟩:=PrefixStage.failed_contact (free_cap R 14) fail
    apply nc
    exact ⟨C,enlarge (by intro j;fin_cases j <;> decide +kernel) c,d,
      fun γ m _ => z _ _ (R.main_contact 14 γ m).1⟩
  · exact compat 14 (fun h => nc (h.mono (by intro j;fin_cases j <;> decide +kernel)))

theorem Cut88.extra19 (nc:¬Cut88 R I test88) :
    Native I 17 (free R 19) ∧ chainCompatible (free R 19) (free R 19) I := by
  constructor
  · by_contra fail
    obtain ⟨C,c,d,z⟩:=PrefixStage.failed_contact (free_cap R 19) fail
    apply nc
    exact ⟨C,enlarge (by intro j;fin_cases j <;> decide +kernel) c,d,
      fun γ m _ => z _ _ (R.main_contact 19 γ m).1⟩
  · exact compat 19 (fun h => nc (h.mono (by intro j;fin_cases j <;> decide +kernel)))

end
end Band78A1.Early80
