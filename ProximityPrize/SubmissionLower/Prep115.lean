import ProximityPrize.SubmissionLower.Rise88
import ProximityPrize.SubmissionLower.Early106
import ProximityPrize.SubmissionLower.Holds88
import ProximityPrize.SubmissionLower.Offer114_0
import ProximityPrize.SubmissionLower.Offer114_1
import ProximityPrize.SubmissionLower.Offer114_2
import ProximityPrize.SubmissionLower.Offer114_3
import ProximityPrize.SubmissionLower.Offer114_4
import ProximityPrize.SubmissionLower.Offer114_5
import ProximityPrize.SubmissionLower.Offer114_6
import ProximityPrize.SubmissionLower.Offer114_7
import ProximityPrize.SubmissionLower.Offer114_8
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


open Aux114
open K1_14_2_2_2_1 (jetDegree seedDegree)
open P1_7_4_1 (ownShape)
namespace Quotes115

private theorem deliver {r:Rule} {tr:Tree} (dl:Aux114.all (Delivery r) tr)
    (ctx:Context M F D) (act:Active I) (du:dual I) (nc:¬Cut88 R I r.b) :
    Aux114.all (Verified r I) tr:=by
  induction tr with
  | dead => trivial
  | pay q =>
    obtain ⟨b,a,eq,qe,sm,rb,fit,src⟩:=dl
    intro f ir us sh
    rw [qe]
    refine ⟨Nat.succ_pos _,?_⟩
    rw [←eq]
    exact Cut88.power fit rb ctx (by rw [eq];exact nc) act du sm (src ctx.lo ctx.hi Crt (word M) f ir us sh)
  | splitX _ u v iu iv | splitY _ u v iu iv | splitZ _ u v iu iv =>
    rw [Aux114.all] at dl ⊢
    exact ⟨iu dl.1,iv dl.2⟩

theorem delivery {r:Rule} (reg:Registered r) (ctx:Context M F D)
    (act:Active I) (du:dual I) (nc:¬Cut88 R I r.b) : Ready r I:=by
  obtain ⟨tr,h,dl⟩:=reg
  exact ready tr h (deliver dl ctx act du nc)

theorem native (j:Fin 25) (nc:¬Cut88 R I (freeShape j)) :
    Native I (reserve j+1) (free R j):=by
  by_contra fail
  obtain ⟨C,c,d,z⟩:=PrefixStage.failed_contact (free_cap R j) fail
  exact nc ⟨C,c,d,fun γ m _ => z _ _ (R.main_contact j γ m).1⟩

theorem focused (Xr:Root R) (root:I∈rootSet Xr.ini) {j:Fin 25}
    (tr:Through (free R) Xr.factors j I)
    (fit:Included (freeShape 0) (freeShape j))
    (ok:Native I (reserve j+1) (free R j)) : System {I} (freeShape j) := by
  apply system_of_traces (free_nz R 0) Xr.good (enlarge fit (free_cap R 0)) (free_cap R) [j]
  · intro l hl
    obtain rfl:=List.mem_singleton.mp hl
    intro k;exact le_rfl
  · intro J HJ
    obtain rfl:=mem_singleton.mp HJ
    exact ⟨j,List.mem_singleton_self j,tr⟩
  intro J HJ i hi k a ha
  obtain rfl:=mem_singleton.mp HJ
  obtain rfl:=List.mem_singleton.mp hi
  exact Cheap80.lowered (Xr.live root).1 (Nat.lt_of_succ_lt (reserve_small i)) ok k a ha [] (by simp)

theorem coupon (act:Active I) (du:dual I) {j:Fin 25} (sys:System {I} (freeShape j))
    (i:Fin 25) (nat:Native I (reserve i+1) (free R i)) :
    ∀ k,sectionDegree I k ≤ pairCap (freeShape i) (freeShape j) k / (reserve i+1):=by
  have hd : orderOn I (free R i) (reserve i+1):=
    HelperPrefix.dual_order_of_tests act du _ _ (Nat.lt_of_succ_lt (reserve_small i)) (fun w hw=>nat w (by omega))
  intro k
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm]
  have sp (J) (m:J∈({I}:Finset (Ideal Ambient))) : Active J ∧ dual J ∧ orderOn J (free R i) (reserve i+1):=by
    obtain rfl:=mem_singleton.mp m
    exact ⟨act,du,hd⟩
  simpa only [mass,Finset.sum_singleton] using sys.dual_bound (free_ode_guard j).jb (free_nz R i)
    (free_cap R i) (free_ode_guard i).jb (Nat.succ_pos (reserve i)) sp k

structure Valid (r:Rule) (j:Fin 25) (z:ℕ) : Prop where
  pn : 0 < r.n
  pr : 0 < r.r
  jt : r.t.J ≤ r.t.B
  jb : r.b.J ≤ r.b.B
  fit : volume r.w (freeShape j) r.b ≤ (reserve j+1)*r.r*r.N
  pp : r.w.z*z < r.N
  cx : r.w.x*(r.r*r.N)≤(r.w.x*r.b.J+r.w.z*r.b.U)*(r.N-r.w.z*z)
  cy : r.w.y*(r.r*r.N)≤(r.w.y*r.b.J+r.w.z*r.b.B)*(r.N-r.w.z*z)

set_option maxSynthPendingDepth 10
set_option backward.isDefEq.respectTransparency true

theorem shield115 {r:Rule} {j:Fin 25} {z:ℕ} (ok:Valid r j z) (act:Active I) (du:dual I)
    (clean:¬fixedOn (R.fixedFree j).equation I)
    (comp:chainCompatible (free R j) (free R j) I)
    (ord:orderOn I (free R j) (reserve j+1))
    (hz:sectionDegree I 2 ≤ z)
    (hb:∀ f:Jet, Irreducible f → f∣free R j → UsesSeed f → 0<f.natDegree →
      ∃ c:ℕ, 0<c ∧ ∃ U:Jet, ¬f∣U ∧ RowCaps U (timesShape c r.t) ∧ orderOn I U (c*r.n))
    (hc:Ready r I):amount r.w I ≤ r.N := by
  exact envelope r.w act du (free_nz R j) (free_cap R j) (R.fixedFree j) clean comp
    (reserve j+1) r.n r.r r.N z (Nat.succ_pos _) (reserve_small j) ok.pr ok.pn ord
    (free_ode_guard j).small ok.jt ok.jb ok.fit hz ok.pp ok.cx ok.cy hb
    (fun f ir _ us jp big=>hc f ir us jp big)

theorem early115 {r:Rule} {z:ℕ} (ok:Valid r 19 z) (reg:Registered r) (ctx:Context M F D)
    (Xr:Root R) (root:I∈rootSet Xr.ini) (du:dual I)
    (nc:¬ Cut88 R I r.b) (nf:¬ Cut88 R I (freeShape 19))
    (eq:r.n=1) (hz:sectionDegree I 2 ≤ z)
    {t:Shape} (sys:System {I} t) (fit:Included t r.t) : amount r.w I ≤ r.N :=by
  have act:=(Xr.live root).1
  have chain:= Cut88.compat 19 (R:=R) (I:=I)
      (fun h => nf (h.mono (by intro j;fin_cases j <;> decide +kernel)))
  have live:=native 19 nf
  have ord:=HelperPrefix.dual_order_of_tests act du (free R 19) (reserve 19)
    (Nat.lt_of_succ_lt (reserve_small 19)) (fun w hw=>live w (Nat.lt_succ_of_le hw))
  refine shield115 ok act du ((Xr.live root).2.1 19).1 chain ord hz ?_ (delivery reg ctx act du nc)
  intro f ir _ _ _
  obtain ⟨Q,hQ,mQ,nQ⟩:=sys.avoids f ir
  refine ⟨1,by decide,Q,nQ,?_,?_⟩
  · have eq1 : timesShape 1 r.t=r.t := by simp [timesShape]
    rw [eq1]
    exact enlarge fit hQ
  rw [eq,Nat.one_mul]
  exact ⟨1, act.prime.one_notMem, by
    rw [one_mul,pow_one];exact Submodule.mem_sup_left (mQ I (mem_singleton_self I))⟩

theorem late115 {r:Rule} {z:ℕ} (ctx:Context M F D) (ini:Initial R)
    (j:Fin 25) (ok:Valid r j z) (reg:Registered r)
    (sel:Layer89.boost j) (pos:0 < j.val) (v:prof.usesTier (helperIdx j))
    (scale:reserve j+1=copies j*r.n)
    (mem:I∈ini.live j.val)
    (nc:¬ Cut88 R I r.b) (hz:sectionDegree I 2 ≤ z)
    (fit:Included (prof.helperShape (helperIdx j)) r.t):amount r.w I ≤ r.N :=by
  rw [Initial.live,ite_eq_left j.isLt] at mem
  obtain ⟨act,du,_,clean⟩:=ini.kept_geom mem
  have pass:=(mem_filter.mp mem).2 j pos le_rfl
  have chain:chainCompatible (free R j) (free R j) I:=
    (pass.2.2 ⟨sel,v⟩).2.1
  refine shield115 ok act du (clean.1 j).1 chain pass.1.1 hz ?_ (delivery reg ctx act du nc)
  intro f ir dv us pn
  let V := (R.slot (helperIdx j)).out
  refine ⟨copies j,Koala6978.Band78A1.WideData.copies_pos j,V.helper^copies j,Layer89.avoid (V.no_moving j) ir dv us pn,?_,?_⟩
  · apply enlarge _ (V.moving_caps j)
    intro k
    fin_cases k
    · exact Nat.mul_le_mul_left _ (fit 0)
    · exact Nat.mul_le_mul_left _ (fit 1)
    · exact Nat.mul_le_mul_left _ (fit 2)
  rw [←scale]
  exact pass.1.2.1

end Quotes115
end
end Band78A1.Early80
