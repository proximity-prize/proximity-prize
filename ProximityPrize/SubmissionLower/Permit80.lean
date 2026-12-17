import ProximityPrize.SubmissionLower.Pay80
import ProximityPrize.SubmissionLower.Band78A1_DegreeCert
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
open Band78A1.C18 (cutShapeE)
open Band78A1.C15 (rateOK_of_fast)
def d4 (u v : Vec) : ℕ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
theorem d4_eq (u v : Vec) : d4 u v = dot u v := by simp [dot,Fin.sum_univ_four,d4,add_assoc]
def le4 (u v : Vec) : Bool :=
  Nat.ble (u 0) (v 0) && Nat.ble (u 1) (v 1) && Nat.ble (u 2) (v 2) && Nat.ble (u 3) (v 3)
theorem le4_ok {u v : Vec} (h : le4 u v = true) : dom u v := by
  simp only [le4,Bool.and_eq_true,Nat.ble_eq] at h
  intro k
  fin_cases k
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

structure Ticket where
  z : ℕ
  x : ℕ
  y : ℕ
  quickA : ℕ
  quickH : ℕ
  failA : ℕ
  failH : ℕ
  rates : List ℕ
  heights : List ℕ
  rates2 : List ℕ
  heights2 : List ℕ

def ratedCheck (s : Shape) (cap W : Vec) (a h : ℕ) : Bool :=
  Nat.ble a 2130706432 && Nat.ble (d4 (weight s 0) cap) a && le4 (normalFee s a h) W
theorem rated_ok {s : Shape} {cap W : Vec} {a h : ℕ}
    (r : Band.near.RateOK a h) (v : ratedCheck s cap W a h = true) : Rated s cap W a h := by
  simp only [ratedCheck,Bool.and_eq_true,Nat.ble_eq,d4_eq] at v
  exact ⟨r,Nat.lt_succ_of_le v.1.1,v.1.2,le4_ok v.2⟩
instance (cap W : Vec) (a b c : ℕ) : Decidable (Tangent cap W a b c) := by unfold Tangent;infer_instance

open Gate88
def baseCheck (prof : Profile) : Bool :=
  Nat.ble (prof.movingShape 0).B 746 && Nat.ble (prof.movingShape 0).J 164 && Nat.ble (prof.movingShape 0).U 20742
theorem base_ok {prof:Profile} (h:baseCheck prof=true) : BaseFitBig92 prof := by
  simp only [baseCheck,Bool.and_eq_true,Nat.ble_eq] at h
  intro j
  fin_cases j
  · exact h.1.1
  · exact h.1.2
  · exact h.2

def checkStage89 (prof : Profile) (i:ℕ) (cap W:Vec) (a h b n:ℕ) : Bool :=
  if hi : i < 23 then
    let j:Fin 25:=⟨i+1,by omega⟩
    ratedCheck (freeShape j) cap W a h &&
    ratedCheck (prof.helperShape (Koala6978.Band78A1.WideData.helperIdx j)) cap W b n
  else ratedCheck (cutShapeE prof i) cap W a h

def checkTier88 (prof : Profile) (i:ℕ) (cap W:Vec) (a h b n:ℕ) : Bool :=
  if late prof i then checkStage89 prof i (clipped i cap) W a h b n &&
    ratedCheck (lateBank i).shape cap W a h
  else checkStage89 prof i cap W a h b n

theorem stage_ok {prof:Profile} {i:ℕ} {cap W:Vec} {a h b n:ℕ} (r:Band.near.RateOK a h) (s:Band.near.RateOK b n)
    (v:checkStage89 prof i cap W a h b n=true):stage89 prof i cap W a h b n:=by
  unfold checkStage89 at v
  unfold stage89
  split
  next he =>
    rw [dite_eq_left he] at v
    simp only [Bool.and_eq_true] at v
    exact ⟨rated_ok r v.1,rated_ok s v.2⟩
  next he =>
    rw [dite_eq_right he] at v
    exact rated_ok r v

theorem tier_ok {prof:Profile} {i:ℕ} {cap W:Vec} {a h b n:ℕ} (r:Band.near.RateOK a h) (s:Band.near.RateOK b n)
    (v:checkTier88 prof i cap W a h b n=true):Tier88 prof i cap W a h b n:=by
  unfold checkTier88 at v
  unfold Tier88
  split
  next he =>
    rw [ite_eq_left he] at v
    simp only [Bool.and_eq_true] at v
    exact ⟨stage_ok r s v.1,rated_ok r v.2⟩
  next he =>
    rw [ite_eq_right he] at v
    exact stage_ok r s v

def checkPermit (prof : Profile) (L : Ledger) (pre : Bool) (cap W : Vec) (t : Ticket) : Bool :=
  (if pre then checkRateOKListNear (List.replicate 25 t.failA) (List.replicate 25 t.failH) 25 &&
    ratedCheck (freeShape 19) (least cap miniCap) W t.failA t.failH &&
    checkRateOKListNear (List.replicate 25 t.quickA) (List.replicate 25 t.quickH) 25 &&
    ratedCheck (freeShape 14) cap W t.quickA t.quickH else
    checkRateOKListNear (List.replicate 25 t.quickA) (List.replicate 25 t.quickH) 25 &&
    ratedCheck test88 cap W t.quickA t.quickH) &&
  decide (Valid90 prof (gateCap prof pre cap) W) &&
  decide (Tangent (cut90 (gateCap prof pre cap)) W t.z t.x t.y) &&
  Nat.ble (Nat.add ((gateCap prof pre cap) 2) 2) 2130706432 &&
  le4 L.rc (add W (L.cum 24)) &&
  checkRateOKListNear t.rates t.heights 25 && checkRateOKListNear t.rates2 t.heights2 25 &&
  (List.range 25).all (fun i => checkTier88 prof i
    (least (parCap prof pre cap) (hist prof i)) (add (bonus L pre W) (L.cum i))
    (t.rates.getD i 0) (t.heights.getD i 0) (t.rates2.getD i 0) (t.heights2.getD i 0)) && baseCheck prof

theorem permit_ok {prof : Profile} {L : Ledger} {pre : Bool} {cap W : Vec} (t : Ticket)
    (h : checkPermit prof L pre cap W t = true) : Permit prof L pre cap W := by
  simp only [checkPermit,Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq,Nat.add_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hf,hpol⟩,hr⟩,hs⟩,hz⟩,hb⟩,hc⟩,ht⟩,hbase⟩ := h
  have rc := le4_ok hz
  refine ⟨base_ok hbase,?_,?_,?_,hpol,⟨_,_,_,hr⟩,Nat.lt_succ_of_le hs,?_,rc,?_⟩
  · intro p
    subst pre
    simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true] at hf
    exact ⟨_,_,rated_ok (rateOK_of_fast _ _ hf.1 0) hf.2⟩
  · intro p
    subst pre
    simp only [ite_true,Bool.and_eq_true] at hf
    exact ⟨_,_,rated_ok (rateOK_of_fast _ _ hf.1.2 0) hf.2⟩
  · intro p
    subst pre
    simp only [ite_true,Bool.and_eq_true] at hf
    exact ⟨_,_,rated_ok (rateOK_of_fast _ _ hf.1.1.1 0) hf.1.1.2⟩
  · intro k
    apply le_trans (rc k)
    unfold add bonus
    split
    · exact Nat.add_le_add_right (Nat.le_add_right ..) _
    · exact le_rfl
  · intro i hi
    exact ⟨_,_,_,_,tier_ok (rateOK_of_fast _ _ hb ⟨i,hi⟩) (rateOK_of_fast _ _ hc ⟨i,hi⟩) (List.all_eq_true.mp ht i (List.mem_range.mpr hi))⟩

def checkAll (prof : Profile) (L : Ledger) (B : Menu) :
    List (Fin 25) → Trip → List Ticket → Bool
  | [],c,[t] => checkPermit prof L false (terminalMass (prof.movingShape 0) c) (B none) t
  | i::is,c,t::ts => checkPermit prof L (decide (i ∈ early)) (classMass (freeShape i) c) (B (some i)) t &&
      checkAll prof L B is (shrink c i) ts
  | _,_,_ => false
theorem accept_of_all {prof : Profile} {L : Ledger} {B : Menu} (is : List (Fin 25)) (c : Trip)
    (ts : List Ticket) (h : checkAll prof L B is c ts = true) : Accepted prof L B is c := by
  induction is generalizing c ts with
  | nil =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      cases ts with
      | nil => exact permit_ok t h
      | cons => contradiction
  | cons i is ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [checkAll,Bool.and_eq_true] at h
      exact ⟨permit_ok t h.1,ih _ _ h.2⟩

theorem approve (prof : Profile) (L : Ledger) (B : Menu) (ts : List Ticket) (loss : ℕ)
    (h : checkAll prof L B introIndices startCap ts = true) (p:ℕ) (qs:List Price92.Fees)
    (ok:claim92 prof B introIndices startCap (flat92 p) qs=true)
    (ub : price prof L p ≤ loss) :
    Cert prof L.rc loss :=
  ⟨L,B,p,qs,rfl,accept_of_all _ _ _ h,ub,ok⟩

end
end Band78A1.Early80


