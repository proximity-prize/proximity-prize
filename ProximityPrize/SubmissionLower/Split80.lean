import ProximityPrize.SubmissionLower.Bill92
import ProximityPrize.SubmissionLower.Sum80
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
open K1_14_2_2_2 (length_le_mass)
abbrev Trip := Fin 3 → ℕ
def mul3 (v d : Trip) := ∑ j, v j * d j
def project (W : Vec) (s : Shape) : Trip := fun j => ∑ k, W k * introWeight s k j
theorem project_eq (W : Vec) (s : Shape) (d : Trip) :
    dot W (classMass s d) = mul3 (project W s) d := by
  simp only [dot,classMass,mul3,project,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm
def max3 (v w : Trip) : Trip := fun j => max (v j) (w j)
def delta (v w : Trip) : Trip := fun j => v j - w j
def shrink (v : Trip) (i : Fin 25) : Trip := fun j => min (v j) (retainCap i j)

theorem step3 (v w cap d r tot : Trip) (bound : ∀ j, tot j ≤ cap j)
    (split : ∀ j, d j + r j = tot j) :
    mul3 v d + mul3 (max3 v w) r ≤ mul3 (delta v w) cap + mul3 w tot := by
  unfold mul3
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hm := Nat.mul_le_mul_left ((delta v w) j) (bound j)
  have hd : v j ≤ max3 v w j := le_max_left .. 
  have eq : max3 v w j = delta v w j + w j := by unfold delta max3;omega
  calc
    _ ≤ max3 v w j * (d j + r j) := by rw [mul_add];exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _
    _ = delta v w j * tot j + w j * tot j := by rw [split j,eq,add_mul]
    _ ≤ _ := Nat.add_le_add_right hm _
theorem dot_add (u v w : Vec) : dot u (add v w) = dot u v + dot u w := by simp [dot,add,mul_add,sum_add_distrib]
theorem class_le (s : Shape) {d c : Trip} (le : ∀ j,d j ≤ c j) :
    dom (classMass s d) (classMass s c) :=
  fun _ => sum_le_sum fun j _ => Nat.mul_le_mul_left _ (le j)
theorem ord_le {d c : Trip} (le : ∀ j,d j ≤ c j) :
    dom (ordinaryBudget (d 2) (d 0)) (ordinaryBudget (c 2) (c 0)) := by
  intro k
  fin_cases k
  · exact le 0
  · exact le 2
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (le 2)) (le 0)
  · exact Nat.mul_le_mul (le 2) (le 2)

abbrev Menu := Option (Fin 25) → Vec

open _root_.Price92
def zero4 : Vec := fun _=>0
def zero3 : Trip := fun _=>0
def flat92 (k:ℕ) : Fees := ⟨k,k,k,k,k,k,k,k⟩
def summit103 (C : Trip) : Trip := fun j=>min (C j) (end103 j)
def summit121 (C : Trip) : Trip := fun j=>min (summit103 C j) (end121 j)
def claim92 (prof : Profile) (B : Menu) :
    List (Fin 25) → Trip → Fees → List Fees → Bool
  | [],C,P,[Q,T] =>
    let D:=summit103 C
    Nat.ble 1 (vol D) &&
    receipts (project (B (some 23)) test103) zero4 zero4 C D P Q &&
    Nat.ble 1 (vol (summit121 C)) &&
    receipts (project (B (some 24)) test121) zero4 zero4 D (summit121 C) Q T &&
    receipts (project (B none) (prof.movingShape 0)) zero4 (B none) (summit121 C) zero3 T isZero
  | i::is,C,P,Q::qs =>
    let D:=shrink C i
    let W:=B (some i)
    Nat.ble 1 (vol D) &&
    receipts (project W (freeShape i)) (fun k=>(reserve i+1)*W k) zero4 C D P Q &&
    claim92 prof B is D Q qs
  | _,_,_,_ => false

theorem nil_debit (s:Shape) (W:Vec) (d:Trip) :
    debit (project W s) W d zero3 =
      dot W (classMass s d)+dot W (ordinaryBudget (d 2) (d 0)) := by
  rw [project_eq]
  simp [debit,dot,mul3,ordinaryBudget,zero3,Fin.sum_univ_succ]
  ring

theorem split_debit (s:Shape) (W:Vec) (d v w:Trip)
    (sp:∀ j,d j+w j=v j) :
    debit (project W s) zero4 v w = dot W (classMass s d) := by
  have eq (j:Fin 3) : v j-w j=d j := by rw [←sp j];omega
  rw [project_eq]
  simp [debit,zero4,eq,mul3,Fin.sum_univ_succ]
  ring

theorem split_token (r:ℕ) (W:Vec) (d v w:Trip)
    (sp:∀ j,d j+w j=v j) :
    token (fun k=>r*W k) v w = dot W (Peel92.coupon r d w) := by
  have eq (j:Fin 3) : v j-w j=d j := by rw [←sp j];omega
  simp [token,dot,Peel92.coupon,eq,Fin.sum_univ_succ]
  ring

theorem single92 (s:Shape) (W:Vec) (d C:Trip) (P:Fees)
    (le:∀j,d j≤C j) (ok:receipts (project W s) zero4 W C zero3 P isZero) :
    vol C*(dot W (classMass s d)+dot W (ordinaryBudget (d 2) (d 0))) ≤ interpN C P d := by
  have b:=bill_ok (D:=zero3) (fun _=>Nat.zero_le _) ok d zero3 le
    (fun _=>Nat.le_refl _) (fun _=>Nat.zero_le _)
  rw [nil_debit] at b
  have q:interpN zero3 isZero zero3=0:=rfl
  have z:token zero4 d zero3=0:=by simp [token,zero4]
  simpa only [q,z,show width zero3=1 by rfl,zero_mul,mul_zero,
    zero_add,add_zero,one_mul,mul_one] using b

theorem flat92_ok {d C:Trip} (k:ℕ) (le:∀j,d j≤C j) :
    interpN C (flat92 k) d=vol C*k := by
  have hh (i:Fin 3) (l:ℕ) : lensN (C i) (d i) l l=C i*l:=by
    unfold lensN
    rw [←add_mul,Nat.sub_add_cancel (le i)]
  simp only [flat92,interpN,hh,vol]
  ring

def Accepted (prof : Profile) (L : Ledger) (B : Menu) : List (Fin 25) → Trip → Prop
  | [],cap => Permit prof L false 0 (classMass test103 cap) (B (some 23)) ∧
      Permit prof L false 0 (classMass test121 (summit103 cap)) (B (some 24)) ∧
      Permit prof L false 0 (terminalMass (prof.movingShape 0) (summit121 cap)) (B none)
  | i::is,cap => Permit prof L (decide (i ∈ early)) i (classMass (freeShape i) cap) (B (some i)) ∧
      Accepted prof L B is (shrink cap i)

variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}
def extra (Xr : Root R) (L : Ledger) (I : Ideal Ambient) :=
  if I ∈ rootSet Xr.ini then excess Xr L I else 0

theorem charge_bound (Xr : Root R) (ctx : Context M F D) (L : Ledger) (B : Menu)
    {is : List (Fin 25)} {d : Trip} {cs} (sp : Split (prof.movingShape 0) is d cs)
    (tr : Traces prof (free R) Xr.factors is cs) (cap : Trip)
    (le : ∀ j, d j ≤ cap j) (ok : Accepted prof L B is cap) (P : Fees) (qs:List Fees)
    (valid:claim92 prof B is cap P qs=true) :
    vol cap*(∑ I ∈ unionAll cs, extra Xr L I) ≤ interpN cap P d := by
  induction sp generalizing cap P qs with
  | nil tot S geom fit =>
    simp only [unionAll, Finset.union_empty]
    rw [Traces] at tr
    rw [Accepted] at ok
    obtain ⟨A,U,a,b,rfl,eq,hb,fa,tu⟩:=tr S tot rfl
    obtain ⟨E,V,c,d,rfl,eq2,hd,fe,fv⟩:=tu
    let s := prof.movingShape 0
    have small : ∀j,a j≤cap j:= fun j=>(Nat.le_add_right _ _).trans ((eq j).le.trans (le j))
    have shift : ∀j,b j≤tot j:= fun j=>(Nat.le_add_left _ _).trans ((eq j).le)
    have rs : ∀j,b j≤summit103 cap j := fun j=>le_min ((shift j).trans (le j)) (hb j)
    have shr : ∀j,summit103 cap j≤cap j := fun j=>min_le_left ..
    have small2 : ∀j,c j≤summit103 cap j:=fun j=>(Nat.le_add_right _ _).trans ((eq2 j).le.trans (rs j))
    have shift2 : ∀j,d j≤b j:=fun j=>(Nat.le_add_left _ _).trans ((eq2 j).le)
    have rs2 : ∀j,d j≤summit121 cap j:=fun j=>le_min ((shift2 j).trans (rs j)) (hd j)
    have shr2 : ∀j,summit121 cap j≤summit103 cap j:=fun j=>min_le_left ..
    have bound : dom (mass V) (terminalMass s (summit121 cap)) :=
      fun k => (fv k).trans (Nat.add_le_add (class_le s rs2 k) (ord_le rs2 k))
    have base : ∑ I ∈ V, extra Xr L I ≤ dot (B none) (mass V) := by
      rw [← sum_dot]
      apply sum_le_sum
      intro I m
      unfold extra
      split
      next hr =>
        exact permit_pay Xr ctx (pre:=false) (cap:=terminalMass s (summit121 cap)) ok.2.2 hr
          (fun k => (length_le_mass m k).trans (bound k)) (by simp) (by simp)
      next => exact Nat.zero_le _
    have ub:dot (B none) (mass V) ≤ dot (B none) (classMass s d) +
        dot (B none) (ordinaryBudget (d 2) (d 0)) := by
      rw [← dot_add]
      exact dot_dom fv _
    have pre2 : ∑ I ∈ E, extra Xr L I ≤ dot (B (some 24)) (mass E) := by
      rw [← sum_dot]
      apply sum_le_sum
      intro J m
      unfold extra
      split
      next hr =>
        exact permit_pay Xr ctx (pre:=false) (cap:=classMass test121 (summit103 cap)) ok.2.1 hr
          (fun k => (length_le_mass m k).trans ((fe k).trans (class_le test121 small2 k))) (by simp) (by simp)
      next => exact Nat.zero_le _
    have pre : ∑ I ∈ A, extra Xr L I ≤ dot (B (some 23)) (mass A) := by
      rw [← sum_dot]
      apply sum_le_sum
      intro J m
      unfold extra
      split
      next hr =>
        exact permit_pay Xr ctx (pre:=false) (cap:=classMass test103 cap) ok.1 hr
          (fun k => (length_le_mass m k).trans ((fa k).trans (class_le test103 small k))) (by simp) (by simp)
      next => exact Nat.zero_le _
    cases qs with
    | nil => simp [claim92] at valid
    | cons Q qs =>
      cases qs with
      | nil => simp [claim92] at valid
      | cons T ts =>
        cases ts with
        | cons => simp [claim92] at valid
        | nil =>
          rw [claim92] at valid
          simp only [Bool.and_eq_true,Nat.ble_eq] at valid
          obtain ⟨⟨⟨⟨nz,v1⟩,nz2⟩,v2⟩,v3⟩:=valid
          have q2: width (summit121 cap) * (∑ I∈V,extra Xr L I) ≤ interpN (summit121 cap) T d := by
            rw [show width (summit121 cap)=vol (summit121 cap) from Nat.sub_add_cancel nz2]
            exact (Nat.mul_le_mul_left _ (base.trans ub)).trans (single92 s _ _ _ T rs2 v3)
          have bd2:=bill_ok shr2 v2 b d rs rs2 shift2
          rw [split_debit test121 _ c _ _ eq2] at bd2
          have p2:(∑ I∈E,extra Xr L I)+token zero4 b d ≤ dot (B (some 24)) (classMass test121 c) := by
            rw [show token zero4 b d=0 by simp [token,zero4],Nat.add_zero]
            exact pre2.trans (dot_dom fe _)
          have q: width (summit103 cap) * (∑ I∈E ∪ V,extra Xr L I) ≤ interpN (summit103 cap) Q b := by
            rw [show width (summit103 cap)=vol (summit103 cap) from Nat.sub_add_cancel nz]
            exact (Nat.mul_le_mul_left _ (sum_union_le _ _ _)).trans (combine (by unfold width;omega) bd2 q2 p2)
          have bd:=bill_ok shr v1 tot b le rs shift
          rw [split_debit test103 _ a _ _ eq] at bd
          have p:(∑ I∈A,extra Xr L I)+token zero4 tot b ≤ dot (B (some 23)) (classMass test103 a) := by
            rw [show token zero4 tot b=0 by simp [token,zero4],Nat.add_zero]
            exact pre.trans (dot_dom fa _)
          exact (Nat.mul_le_mul_left _ (sum_union_le _ _ _)).trans
              (combine (by unfold width;omega) bd q p)
  | cons i is tot d rest S cs split ret geom fit tail ih =>
    change (∀ I ∈ S, Through (free R) Xr.factors i I) ∧ _ at tr
    rw [Accepted] at ok
    have small : ∀ j, d j ≤ cap j := fun j => (Nat.le_add_right _ _).trans ((split j).le.trans (le j))
    have rs : ∀ j, rest j ≤ shrink cap i j := fun j =>
      le_min ((Nat.le_add_left _ _).trans ((split j).le.trans (le j))) (ret j)
    have base : ∑ I ∈ S, extra Xr L I ≤ dot (B (some i)) (mass S) := by
      rw [← sum_dot]
      apply sum_le_sum
      intro I m
      unfold extra
      split
      next hr =>
        refine permit_pay Xr ctx ok.1 hr (fun k => (length_le_mass m k).trans ((fit k).trans
          (class_le (freeShape i) small k))) ?_ (fun _=>tr.1 I m)
        exact fun hi => ⟨of_decide_eq_true hi,tr.1 I m⟩
      next => exact Nat.zero_le _

    cases qs with
    | nil => simp [claim92] at valid
    | cons Q qs =>
      rw [claim92] at valid
      simp only [Bool.and_eq_true,Nat.ble_eq] at valid
      have q := ih tr.2.2 (shrink cap i) rs ok.2 Q qs valid.2
      have shift:∀ j,rest j≤tot j:=fun j=>(Nat.le_add_left _ _).trans ((split j).le)
      have shr:∀ j,shrink cap i j ≤ cap j:=fun j=>min_le_left ..
      have bd:=bill_ok shr valid.1.2 tot rest le rs shift
      rw [split_debit (freeShape i) _ d _ _ split,
        split_token (reserve i+1) _ d _ _ split] at bd
      have q' : width (shrink cap i) * (∑ I∈unionAll cs,extra Xr L I)
          ≤ interpN (shrink cap i) Q rest := by
        rwa [show width (shrink cap i)=vol (shrink cap i) from Nat.sub_add_cancel valid.1.1]
      have p : (∑ I ∈ S, extra Xr L I)+dot (B (some i)) (Peel92.coupon (reserve i+1) d rest)
          ≤ dot (B (some i)) (classMass (freeShape i) d) := by
        have proof:=tr.2.1
        rw [tracedMass_eq tail] at proof
        refine (Nat.add_le_add_right base _).trans ?_
        rw [← dot_add]
        exact dot_dom proof _
      rw [unionAll]
      exact (Nat.mul_le_mul_left _ (sum_union_le _ _ _)).trans
        (combine (by unfold width;omega) bd q' p)

end
end Band78A1.Early80

