import ProximityPrize.SubmissionLower.Band78A1_RootCut
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.WideShrink
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.Helper5
  (helperBank helperReserve helperCutoff helper_rect_nonzero helper_rect_not_two helper_cutoff_fit
   helper_rect_common_caps)
open Koala6978.Band78A1.WideData
  (count bank freeShape reserve copies helperIdx free_checked cutoff cutoff_fit copies_fit
   terminalShape reserve_small introIndices free_ode_guard free_seed_small reserve_pos contentLimit)
open Koala6978.Band78A1.WideData (Ext allShape allCopies allReserve axBox allCutoff allFit bankwideFree25)
open Koala6978.Band78A1.Wide (axis_cap86 TerminalPass SurfacePass terminal_failure)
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
open Koala6978.ShaveS2Core (squareBox axisRowMap AxisQuotient axisLength)
open Koala6978.ShaveS2Weighted (axisRowMap_deg0_of_rect axisRowMap_deg0_dvd axisRowMap_deg0_pow_half paired_stage_axis)

/-- A 5-helper `Wide5` profile on `[2291, 2645]` (fixed 25 free banks from `WideData`,
variable 5 helper shapes, history table, rates, retained credits, and exact-rank bill). -/
private theorem axis_free88 {P : Ext → Jet} {V : Submodule FX Jet} {s : Shape}
    (out : Prepared P allShape allCopies V s) (nz : ∀ i, P i ≠ 0)
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ axBox i ax) :
    ∀ i (ax : Fin 2), (axisRowMap ax (out.free i)).degreeOf 0 ≤ axBox i ax := by
  intro i ax
  obtain ⟨k, hk⟩ := out.stripped i
  have hdvd : out.free i ∣ P i := ⟨out.exception ^ k, by rw [hk, mul_comm]⟩
  exact axisRowMap_deg0_dvd hdvd (nz i) (pax i ax)

theorem AxisSlot88.ofKnown {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Ext → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (allShape i))
    (pax : ∀ i (ax : Fin 2), (axisRowMap ax (P i)).degreeOf 0 ≤ axBox i ax)
    (ax : Fin 2) (x : ℕ) {G : Jet}
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (hshr : Common (KoalaRect.rectEvaluated Crt (word M) Profile.axisShape
        (helperCutoff 4 M.overhead.toNat) (Oct86.byAxis ax x 145000)) G ∧
      (∃ H ∈ KoalaRect.rectEvaluated Crt (word M) Profile.axisShape
        (helperCutoff 4 M.overhead.toNat) (Oct86.byAxis ax x 145000), H ≠ 0) ∧
      (∀ Q₁ Q₂,
        Common (KoalaRect.rectEvaluated Crt (word M) Profile.axisShape
          (helperCutoff 4 M.overhead.toNat) (Oct86.byAxis ax x 145000)) Q₁ →
        Common (KoalaRect.rectEvaluated Crt (word M) Profile.axisShape
          (helperCutoff 4 M.overhead.toNat) (Oct86.byAxis ax x 145000)) Q₂ →
        IsRelPrime Q₁ Q₂ → False)) :
    ∃ sl : AxisSlot88 F P ax x,
      sl.full.exception = G := by
  let s := Profile.axisShape
  let V := KoalaRect.rectEvaluated Crt (word M) s (helperCutoff 4 M.overhead.toNat) (Oct86.byAxis ax x 145000)
  have hle : V ≤ evaluated Crt (word M) s (helperCutoff 4 M.overhead.toNat) :=
    KoalaRect.rectEvaluated_le Crt (word M) _ _ _
  obtain ⟨out, hout⟩ := Prefix6969KnownHelper.prepare_known P allShape allCopies V s
    hshr.1 nz pcaps hshr.2.1 (fun _ hH => evaluated_shape Crt (word M) (hle hH)) hshr.2.2

  have hc : RowCaps out.helper s := evaluated_shape Crt (word M) (hle out.helper_mem)
  refine ⟨⟨V, out, ?_, axis_free88 out nz pax (.inr ax) ax, ?_, hc⟩, hout⟩
  · intro γ hγ H hH
    exact contact_at_mark F Crt noPole residues (hle hH)
      (helper_cutoff_fit 4 lo (hi.trans (by decide))) γ hγ
  · have le:=axis_cap86 Crt (word M) out.helper_mem ax
    simp only [Oct86.byAxis,ite_true] at le
    exact le

def AxisSlot88.ofRaw {u del} {M : Model u del} {Γ} {F : Family M Γ} {P : Ext → Jet}
    (a : HelperSlot F P (helperBank 4).shape (helperReserve 4)) (ax:Fin 2) :
    AxisSlot88 F P ax 145000 where
  V := a.V
  full := a.full
  contact := a.contact
  free_ax := a.free_ax (.inr ax) ax
  helper_ax := a.helper_ax ax
  helper_cap := _root_.Band78A1.C18.root_caps a.full.helper_ne (show 0<3 by decide)
    (a.full.moving_caps (.inr ax))

end
end Koala6978.Band78A1.WideShrink
