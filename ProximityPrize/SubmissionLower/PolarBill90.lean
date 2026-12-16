import ProximityPrize.SubmissionLower.PolarTop90
import ProximityPrize.SubmissionLower.Dual88
import ProximityPrize.SubmissionLower.Rank88
import ProximityPrize.SubmissionLower.Holds88
import ProximityPrize.SubmissionLower.Point87
import ProximityPrize.SubmissionLower.Price80
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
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
open Band78A1.C18 (cutShapeE cutShapeE_fit marked_cutter_root chargeE)
open K1_14_2_2_2 (length_le_mass)
variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}

open Band78A1.Chart90
open ProximityPrize.Benchmark
open Research6970.Height2313.Lower6960.Prefix6969Rates (fixed_word)
def base90 := freeShape 0
def limit90 : Shape := ⟨0,760,167,14310⟩
def turn90 : ℕ := 84
def tariff90 := spend base90 limit90 turn90
def cross90 : ℕ := (base90.U*limit90.J+base90.J*limit90.U)/turn90
def cut90 (cap:Vec) : Vec := ![cap 0, min (cap 1) cross90,cap 2,cap 3]
def dom90 (s:Shape) :Prop:= s.B≤limit90.B ∧ s.J≤limit90.J ∧ s.U≤limit90.U
instance (s:Shape) : Decidable (dom90 s) := by unfold dom90;infer_instance
def Valid90 (prof:Profile) (cap W:Vec) : Prop :=
  dom90 (prof.movingShape 0) ∧ cap 2 ≤ 1900000 ∧
  6*133690*tariff90.U ≤ W 0 ∧ 6*133690*(tariff90.B-tariff90.J)+3*1900001 ≤ W 1 ∧
  6*133690*(1+tariff90.J)+3*1900000 ≤ W 2
instance (prof:Profile) (cap W:Vec) : Decidable (Valid90 prof cap W) := by unfold Valid90;infer_instance
private theorem promote90 {Q:Jet} {s:Shape} (q:RowCaps Q s) (h:dom90 s) : RowCaps Q limit90 := by
  intro j i n
  obtain ⟨b,t,u⟩:=q j i n
  exact ⟨b.trans h.1,t.trans h.2.1,u.trans h.2.2⟩
private theorem intro90 {i:Fin 25} (hi:i∈introIndices) : dom90 (freeShape i) := by
  revert i
  decide +kernel
private theorem fix90 : Band.near.fixedFee base90.B base90.J ≤ 6*133690*tariff90.U := by
  let a := base90.J - 1
  let b := base90.B - 2
  let cap:Vec:=![0,a,b,0]
  let W:Vec:=![1200000,780980*b+780983,780984+b,0]
  have ok:Tangent cap W 0 (780980*b) 0:=by
    unfold Tangent cap W b a
    decide +kernel
  have cnt:=tangent_pay ok (x:=a) (y:=b) le_rfl le_rfl (by unfold a b;decide +kernel)
  have he:b+2=base90.B:=by unfold b;decide +kernel
  have hj:min (a+1) (b+2)=base90.J:=by unfold a b;decide +kernel
  rw [hj,he] at cnt
  exact cnt.trans (by unfold W a b;decide +kernel)
private theorem auxBound90 (x y b j u : ℕ) {w: Vec} (xy:x≤1900000) (yy:y≤1900000) (jb:j≤b)
    (a:6*133690*u ≤ w 0) (c:6*133690*(b-j)+3*1900001 ≤ w 1) (e:6*133690*(1+j)+3*1900000 ≤ w 2)
    (k:Fin 4) :
    3*(![2*133690*u,x+y+(1+2*133690*(1+b))-(x+2*133690*(1+j)),x+2*133690*(1+j),0]:Vec) k ≤ w k := by
  fin_cases k
  · change 3*(2*133690*u) ≤ w 0
    omega
  · change 3*(x+y+(1+2*133690*(1+b))-(x+2*133690*(1+j))) ≤ w 1
    omega
  · change 3*(x+2*133690*(1+j)) ≤ w 2
    omega
  · exact Nat.zero_le _

private theorem bound90 {I:Ideal Ambient} {cap W:Vec} (fit:dom (sectionDegree I) cap)
    (ok:Valid90 prof cap W) (xy:sectionDegree I 1 ≤ sectionDegree I 2) :
    3*dot (weight (bill I 133690 tariff90) 0) (sectionDegree I) ≤ dot W (sectionDegree I) := by
  have hh : sectionDegree I 1 ≤ 1900000 := xy.trans ((fit 2).trans ok.2.1)
  have hn : sectionDegree I 2 ≤ 1900000 := (fit 2).trans ok.2.1
  obtain ⟨_,_,a,b,c⟩:=ok
  have jb : tariff90.J≤tariff90.B:=by decide +kernel
  have each (k:Fin 4) : 3*weight (bill I 133690 tariff90) 0 k ≤ W k := by
    exact auxBound90 (sectionDegree I 1) (sectionDegree I 2) tariff90.B tariff90.J tariff90.U
      hh hn jb a b c k
  unfold dot
  rw [Finset.mul_sum]
  exact sum_le_sum (fun k _=>by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ (each k))

private theorem basic90 : dom90 base90 := by decide +kernel
private theorem jbase90 : base90.J ≤ base90.B := by decide +kernel
private theorem ubase90 : base90.U < K1.p := by decide +kernel
private theorem guard90 :
    ordinaryBudget (retainCap 18 2) (retainCap 18 0) 1 ≤ cross90 := by decide +kernel

private theorem crossed90 {k : ℕ} (lb : cross90 < k) :
    base90.U*limit90.J+limit90.U*base90.J < turn90*k := by
  rw [mul_comm limit90.U,mul_comm turn90]
  exact (Nat.div_lt_iff_lt_mul (by decide:0<turn90)).mp lb


private theorem price90 {I : Ideal Ambient} {P Q : Jet}
    (ac : Active I) (nd : ¬dual I) (pr : ProperPair P Q)
    (pm : toJet P ∈ I) (qm : toJet Q ∈ I) (cs : RowCaps P base90) (cq : RowCaps Q limit90)
    (sm : sectionDegree I 1 < p) (lb : cross90 < sectionDegree I 1)
    (hi : M.overhead.toNat ≤ Band.near.last) :
    (∃G:ODE, ODECaps G base90.B base90.J ∧ fixedOn G I) ∨
    (atParent R I).card ≤ 3*dot (weight (bill I 133690 tariff90) 0) (sectionDegree I) := by
    have big := crossed90 lb
    have fw:=fixed_word R.family hi (show atParent R I⊆R.marks from filter_subset ..)
    exact price_witness (s:=base90) (t:=limit90) (I:=I) (T:=atParent R I) (Z₀:=M.label) (A:=R.family.scalar)
      (n:=turn90) (d:=133690) (req:=179516) ac nd pr cs
      (promote90 cs basic90) cq pm qm jbase90 (by decide +kernel)
      (by decide +kernel) ubase90 sm big
      (fun z hz => (mem_filter.mp hz).2) fw.distinct (by decide +kernel) (by decide +kernel)
      fw.degree
      P1.node M.word IRSProfile.domain.injective
      (Nat.sub_le_iff_le_add.mpr ((Fintype.card_fin 262144).le.trans (by decide +kernel)))
      fw.hits

private theorem fixed90 {I : Ideal Ambient} {cap W : Vec}
    (ac : Active I) (ok : Valid90 prof cap W) (hi : M.overhead.toNat ≤ Band.near.last)
    (G : ODE) (cc : ODECaps G base90.B base90.J) (fx : fixedOn G I) :
    (atParent R I).card ≤ dot W (sectionDegree I) := by
      have hG := Band.near.fixed_count (B:=base90.B) (J:=base90.J) (T:=atParent R I) R.family hi (free_ode_guard 0) G cc
        (show atParent R I ⊆ R.marks from filter_subset ..) (fun z h=>by
          simpa only [K1_14_2_2.eval_fixed] using
            RingHom.mem_ker.mp ((show OnJet I (M.label z) (R.family.scalar z) from (mem_filter.mp h).2) fx))
      refine (hG.trans (fix90.trans ok.2.2.1)).trans ?_
      exact (Nat.le_mul_of_pos_right (W 0) ac.seed_size.1).trans
        (Finset.single_le_sum (f:=fun k=>W k*sectionDegree I k) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
theorem large90 {I:Ideal Ambient} (Xr:Root R) (m:I∈Xr.ini.rankExit)
    {cap W:Vec} (fit:dom (sectionDegree I) cap)
    (ok:Valid90 prof cap W) (xy:sectionDegree I 1 ≤ sectionDegree I 2)
    (lb:cross90 < sectionDegree I 1) (hi:M.overhead.toNat ≤ Band.near.last) :
    (atParent R I).card ≤ dot W (sectionDegree I) := by
  obtain ⟨ac,nd⟩:=Xr.ini.rank_geom I m
  have sm : sectionDegree I 1 < p :=
    xy.trans_lt (((fit 2).trans ok.2.1).trans_lt (by decide +kernel))
  rcases Xr.lift I (Finset.mem_union_left _ m) with ⟨P,Q,pr,pm,qm,pc,qc⟩|d
  · have cs : RowCaps P base90:=pc
    have cq : RowCaps Q limit90:=by
      rcases qc with v|⟨j,hj,h⟩
      · exact promote90 v ok.1
      · exact promote90 h (intro90 hj)
    have pay := price90 (R:=R) ac nd pr pm qm cs cq sm lb hi
    rcases pay with ⟨G,cc,fx⟩|price
    · exact fixed90 (R:=R) ac ok hi G cc fx
    exact price.trans (bound90 fit ok xy)
  · exact False.elim (Nat.not_le_of_lt lb ((d 1).trans guard90))
end
end Band78A1.Early80

