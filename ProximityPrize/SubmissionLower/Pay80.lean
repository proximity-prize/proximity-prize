import ProximityPrize.SubmissionLower.Grip103
import ProximityPrize.SubmissionLower.Split80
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
open Band78A1.C18 (chargeE)
variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}
def startCap := degreeVector (freeShape 0)
def price (prof : Profile) (L : Ledger) (p:ℕ) := p + L.bill prof

def Cert (prof : Profile) (rc : Vec) (loss : ℕ) : Prop :=
  ∃ (L : Ledger) (B : Menu) (p:ℕ) (qs:List Price92.Fees), L.rc = rc ∧
    Accepted prof L B introIndices startCap ∧ price prof L p ≤ loss ∧
    claim92 prof B introIndices startCap (flat92 p) qs=true ∧ Outer103 (prof.movingShape 0)

theorem due_bound (Xr : Root R) (ctx : Context M F D) (L : Ledger) (B : Menu)
    (ok : Accepted prof L B introIndices startCap) (p:ℕ) (qs:List Price92.Fees)
    (valid:claim92 prof B introIndices startCap (flat92 p) qs=true) :
    ∑ I ∈ rootSet Xr.ini, due Xr L I ≤ price prof L p := by
  have b := charge_bound Xr ctx L B Xr.split Xr.trace startCap Xr.total_le ok (flat92 p) qs valid
  rw [flat92_ok (C:=startCap) p Xr.total_le] at b
  have z:=Nat.le_of_mul_le_mul_left b (by decide : 0<Price92.vol startCap)
  apply le_trans _ (Nat.add_le_add ((sum_le_sum_of_subset Xr.sub).trans z) (credit_sum Xr L))
  unfold rootSet
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro I m
  rw [extra,if_pos (show I ∈ rootSet Xr.ini from m),excess]
  omega

def other (ini : Initial R) := (rootSet ini \ ini.final).biUnion (atParent R)
def paid (ini : Initial R) :=
  other ini ∪ (ini.seedMarks ∪ ini.ordinateMarks) ∪ (R.fixedMarks ∪ ini.contentMarks)

theorem due_card (Xr : Root R) (L : Ledger) :
    (other Xr.ini).card + chargeE L.rc Xr.ini.final ≤ ∑ I ∈ rootSet Xr.ini, due Xr L I := by
  have sub : Xr.ini.final ⊆ rootSet Xr.ini := fun I h =>
    mem_union_right _ (mem_filter.mp (mem_filter.mp h).1).1
  rw [← sum_sdiff sub]
  apply Nat.add_le_add
  · exact card_biUnion_le.trans (sum_le_sum fun I m => by rw [due, if_neg (mem_sdiff.mp m).2])
  · have eq : chargeE L.rc Xr.ini.final = dot L.rc (mass Xr.ini.final) := rfl
    rw [eq, ← sum_dot]
    exact sum_le_sum fun I m => by rw [due,if_pos m]

theorem main (R : Rows prof F Crt) (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ Band.near.last)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {rc : Vec} {loss fee : ℕ} (cell : Cert prof rc loss)
    (bound : totalFee prof loss ≤ fee) :
    ∃ (ini : Initial R) (C : Finset K) (S : Finset Surface),
      C.card + chargeE rc ini.final ≤ fee ∧
      (∀ k, massQ ini.final k ≤ prof.history 24 k) ∧
      (∀ q ∈ S, Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q ∈ S, ∃ J ∈ ini.final, q.asIdeal = J.comap K1_14_2.toJet) ∧
      ∀ γ ∈ R.marks, γ ∈ C ∨ ∃ q ∈ S, OnSurface F q γ := by
  obtain ⟨L,B,p,qs,rfl,ok,cost,valid,ext⟩ := cell
  obtain ⟨Xr⟩ := get_root R (Grip103.access ⟨lo,hi,noPole,residues⟩ R) ext
  let ini := Xr.ini
  obtain ⟨S,geom,org,surface⟩ := ini.terminal_surfaces_with_origins
  refine ⟨ini,paid ini,S,?_,?_,geom,org,?_⟩
  · have lossBound : (other ini).card + chargeE L.rc ini.final ≤ loss :=
      (due_card Xr L).trans ((due_bound Xr ⟨lo,hi,noPole,residues⟩ L B ok p qs valid).trans cost)
    have combined := card_union_le (other ini ∪ (ini.seedMarks ∪ ini.ordinateMarks)) (R.fixedMarks ∪ ini.contentMarks)
    have left := card_union_le (other ini) (ini.seedMarks ∪ ini.ordinateMarks)
    have low := card_union_le ini.seedMarks ini.ordinateMarks
    have fixed := card_union_le R.fixedMarks ini.contentMarks
    have seeds : ini.seedMarks.card ≤ prof.initialSeedLimit := ini.seed_count
    have ordinates : ini.ordinateMarks.card ≤ prof.initialCap 0 := ini.ordinary_count
    have content : ini.contentMarks.card ≤ contentLimit := ini.content_count
    have fixedCard := R.fixed_count hi
    unfold totalFee at bound
    unfold paid
    linarith only [combined, left, low, fixed, lossBound, seeds, ordinates, content, fixedCard, bound, Nat.zero_le prof.pointLimit.ceil.toNat]
  · intro k
    exact (massQ_mono (filter_subset _ _) k).trans (ini.cap_kept (by decide) k)
  · intro γ hγ
    have cut {I} (m : I ∈ rootSet ini) (on : OnMark R.family I γ) :
        γ ∈ paid ini ∨ ∃ q ∈ S, OnSurface F q γ := by
      by_cases f : I ∈ ini.final
      · exact Or.inr (surface γ hγ ⟨I,f,on⟩)
      exact Or.inl (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨I,mem_sdiff.mpr ⟨m,f⟩,mem_filter.mpr ⟨hγ,on⟩⟩)))
    rcases ini.covers γ hγ with fixed | content | seed | ord | ⟨I,m,on⟩ | ⟨I,m,on⟩
    · exact Or.inl (mem_union_right _ (mem_union_left _ fixed))
    · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,content⟩)))
    · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγ,seed⟩))))
    · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,ord⟩))))
    · exact cut (mem_union_left _ m) on
    · exact cut (mem_union_right _ m) on
#print axioms main

end
end Band78A1.Early80

