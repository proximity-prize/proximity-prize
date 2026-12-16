import ProximityPrize.SubmissionLower.Layer89AL
import ProximityPrize.SubmissionLower.Layer89RL2
import ProximityPrize.SubmissionLower.Layer89RL3
import ProximityPrize.SubmissionLower.Layer89RL4
import ProximityPrize.SubmissionLower.Band78A1_HelperForbid
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module




open Dir
open Koala6978.Band78A1.Helper5 Koala6978.Band78A1.HelperForbid Koala6978.Band78A1.WideData
open Koala6978.ShaveS2Core
open Lower6960.PrefixRows (Common)
variable {j:Fin 5} {d:Fin 4} {H E:Jet} {q0:ℕ}

def budgetU (j:Fin 5) (d:Fin 4):ℕ:=![helperU j,naU j,hvyU j,dpU j] d
def tier (j:Fin 5) (v:ℕ):Fin 4:=
  if v=helperU j then 0 else if v=naU j then 1 else if v=hvyU j then 2 else 3

def target (d:Fin 4):List Point:=![AX0.es,AX1.es,AX2.es,AX3.es] d
def side4 (d:Fin 4):ℕ:=![77174,49945,40745,32945] d
def axisLimit (d:Fin 4):ℕ:=![6870,3870,3360,2910] d
def deck (j:Fin 5) (d:Fin 4):Bank:=⟨bankAt j (budgetU j d),min (budgetU j d) 77174⟩
def axisBank : Bank := ⟨helperBank 4,77174⟩

def Key (Crt:CRTLift D) (word:K1.I→L) (j:Fin 5) (d:Fin 4) (E:Jet):Prop:=
 d=0 ∨ (Common (helperSub Crt word j) E ∧ ∃e∈target d, Above e (grade E))

theorem main_key (c:Common (helperSub Crt word j) E)
    (b:2≤jetDegree E) (sj:E.natDegree=1) (u:1≤seedDegree E):
    Key Crt word j 1 E:=by
  refine Or.inr ⟨c,⟨2,1,1⟩,by simp [target, AX1.es],b,sj.ge,u⟩

theorem heavy_key (c:Common (helperSub Crt word j) E)
    (sj:E.natDegree=1) (u:1≤seedDegree E) (hv:IsHeavy (jetDegree E) (seedDegree E)):
    Key Crt word j 2 E:=by
  refine Or.inr ⟨c,?_⟩
  rcases hv with m|m|m|m|m|m
  · exact ⟨⟨2,1,15⟩,by simp [target, AX2.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨3,1,11⟩,by simp [target, AX2.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨4,1,10⟩,by simp [target, AX2.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨5,1,8⟩,by simp [target, AX2.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨6,1,7⟩,by simp [target, AX2.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨7,1,1⟩,by simp [target, AX2.es],m,sj.ge,u⟩

theorem deep_key (c:Common (helperSub Crt word j) E)
    (sj:E.natDegree=1) (u:1≤seedDegree E) (hv:IsDeep (jetDegree E) (seedDegree E)):
    Key Crt word j 3 E:=by
  refine Or.inr ⟨c,?_⟩
  rcases hv with m|m|m|m|m|m
  · exact ⟨⟨2,1,33⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨3,1,25⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨4,1,19⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨5,1,14⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨6,1,9⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨7,1,1⟩,by simp [target, AX3.es],m,sj.ge,u⟩

theorem rel (com:Common (helperSub Crt word j) E) {V:Submodule FX Jet}
    (kind:E=1∨Common V E) (hit:H∈V) (safe:NoMovingCommon P H):
    IsRelPrime E P:=by
  have zh:=com.1.ne_one
  have dvd:E∣H:=(kind.resolve_left zh).2.2.2 H hit
  exact com.1.isRelPrime_iff_not_dvd.mpr fun dv=>avoid safe com.1 dv com.2.2.1 com.2.1 dvd

theorem cut_le {w:ℕ} (le:w≤helperU j) (x:Fin 2→ℕ)
    (side:∀z,x z≤Oct86.side (helperU j)) :
    rectEvaluated Crt word (bankAt j w).shape
      (ceiling (bankAt j w).shape (helperReserve j+1) h - 1) x ≤
    helperSub Crt word j:=by
  apply Submodule.span_mono
  apply Set.image_mono
  intro R mem
  have hu:(helperBank j).shape.U=helperU j:=by fin_cases j <;>rfl
  refine ⟨?_,?_⟩
  case refine_2 =>
    rw [hu]
    exact fun a b l u hz z=>(mem.2 a b l u hz z).trans (side z)
  refine K1_14_1.complete_mono Crt word (s:=(bankAt j w).shape) (W:=ceiling (bankAt j w).shape (helperReserve j+1) h - 1) ?_ ?_ ?_ ?_ ?_ mem.1
  all_goals fin_cases j <;> first | rfl | exact le

theorem ready {V:Submodule FX Jet} (lo:2404≤h) (hi:h≤2599)
    (key:Key Crt word j d E) (kind:E=1∨Common V E) (hit:H∈V) (safe:NoMovingCommon P H)
    {w:ℕ} (le:w≤helperU j) (sy:ℕ) (x:Fin 2→ℕ)
    (side:∀z,x z≤Oct86.side (helperU j)) :
    Dir.Basis P Crt word ⟨bankAt j w,sy⟩ x (helperReserve j+1) (target d):=by
  rcases key with rfl|⟨c,e,mem,b⟩
  · refine ⟨⟨0,0,0⟩,by simp [target,AX0.es],1,bankAt_ok j w,lo,hi,
      Nat.succ_pos _,one_ne_zero,isRelPrime_one_left,⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,?_⟩
    intro U sub W lt R hR
    simp
  have sm : (bankAt j w).shape.U<K1.p:=by
    fin_cases j <;> exact le.trans_lt (by decide)
  refine ⟨e,mem,E,bankAt_ok j w,lo,hi,Nat.succ_pos _,c.1.ne_zero,
    rel c kind hit safe,b,Dir.forced (by omega) sm c.1 c.2.2.1 ?_⟩
  intro Q hQ
  exact c.2.2.2 Q (cut_le le x side hQ)

theorem ready_deck {V:Submodule FX Jet} (lo:2404≤h) (hi:h≤2599)
    (key:Key Crt word j d E) (kind:E=1∨Common V E) (hit:H∈V) (safe:NoMovingCommon P H):
    Dir.Basis P Crt word (deck j d) (fun _=>(deck j d).side) (helperReserve j+1) (target d):=by
  apply ready lo hi key kind hit safe (w:=budgetU j d)
  · fin_cases j <;>fin_cases d <;>decide
  · intro z; fin_cases j <;>fin_cases d <;>decide

theorem ready_axis {V:Submodule FX Jet} (lo:2404≤h) (hi:h≤2599)
    (key:Key Crt word 4 d E) (kind:E=1∨Common V E) (hit:H∈V)
    (safe:NoMovingCommon P H) (i:Fin 2):
    Dir.Basis P Crt word axisBank (byAxis i (side4 d) 77174) 81 (target d):=by
  apply ready lo hi key kind hit safe (w:=helperU 4) le_rfl
  intro z;unfold byAxis
  split <;>fin_cases d <;>decide

theorem lower_moving (ok:NoMovingCommon P (H^q)) (pos:0<q):NoMovingCommon P H:=by
  intro f ir dv hd
  exact ok f ir dv (hd.trans (dvd_pow_self _ pos.ne'))

end Layer89
end
