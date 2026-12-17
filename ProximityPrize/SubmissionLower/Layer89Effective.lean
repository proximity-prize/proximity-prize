import ProximityPrize.SubmissionLower.NarrowBook126
import ProximityPrize.SubmissionLower.Layer89RL1
import ProximityPrize.SubmissionLower.Layer89AL
import ProximityPrize.SubmissionLower.Layer89RL2
import ProximityPrize.SubmissionLower.Layer89RL3
import ProximityPrize.SubmissionLower.Layer89RL4
import ProximityPrize.SubmissionLower.Band78A1_HelperForbid

set_option autoImplicit false
section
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
def side4 (d:Fin 4):ℕ:=![145000,63240,55350,47699] d
def axisLimit (d:Fin 4):ℕ:=![8616, 4182, 3784, 3416] d
def deck (j:Fin 5) (d:Fin 4):Bank:=⟨bankAt j (budgetU j d),min (budgetU j d) 145000⟩
def axisBank : Bank := ⟨helperBank 4,145000⟩

def Key (Crt:CRTLift D) (word:K1.I→L) (j:Fin 5) (d:Fin 4) (E:Jet):Prop:=
 d=0 ∨ ((Common (helperSub Crt word j) E ∨ (j=2 ∧ d=3 ∧ Common (K1_14_1.evaluated Crt word (bankAt 2 (dpU 2)).shape (helperCutoff 2 h)) E)) ∧ ∃e∈target d, Above e (grade E))

theorem main_key (c:Common (helperSub Crt word j) E)
    (b:2≤jetDegree E) (sj:E.natDegree=1) (u:1≤seedDegree E):
    Key Crt word j 1 E:=by
  refine Or.inr ⟨Or.inl c,⟨2,1,1⟩,by simp [target, AX1.es],b,sj.ge,u⟩

theorem heavy_key (c:Common (helperSub Crt word j) E)
    (sj:E.natDegree=1) (u:1≤seedDegree E) (hv:IsHeavy (jetDegree E) (seedDegree E)):
    Key Crt word j 2 E:=by
  refine Or.inr ⟨Or.inl c,?_⟩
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
  refine Or.inr ⟨Or.inl c,?_⟩
  rcases hv with m|m|m|m|m|m
  · exact ⟨⟨2,1,33⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨3,1,25⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨4,1,19⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨5,1,14⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨6,1,9⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨7,1,1⟩,by simp [target, AX3.es],m,sj.ge,u⟩

theorem deep135_key (c:Common (K1_14_1.evaluated Crt word (bankAt 2 (dpU 2)).shape (helperCutoff 2 h)) E)
    (sj:E.natDegree=1) (u:1≤seedDegree E) (hv:IsDeep (jetDegree E) (seedDegree E)):
    Key Crt word 2 3 E:=by
  refine Or.inr ⟨Or.inr ⟨rfl,rfl,c⟩,?_⟩
  rcases hv with m|m|m|m|m|m
  · exact ⟨⟨2,1,33⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨3,1,25⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨4,1,19⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨5,1,14⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨6,1,9⟩,by simp [target, AX3.es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨7,1,1⟩,by simp [target, AX3.es],m,sj.ge,u⟩

theorem rel {W:Submodule FX Jet} (com:Common W E) {V:Submodule FX Jet}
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

theorem ready {V:Submodule FX Jet} (lo:2401≤h) (hi:h≤2703)
    (key:Key Crt word j d E) (kind:E=1∨Common V E) (hit:H∈V) (safe:NoMovingCommon P H)
    {w:ℕ} (le:w≤helperU j) (sy:ℕ) (x:Fin 2→ℕ)
    (side:∀z,x z≤Oct86.side (helperU j)) (cap135 : j=2 → d=3 → w=dpU 2) :
    Dir.Basis P Crt word ⟨bankAt j w,sy⟩ x (helperReserve j+1) (target d):=by
  rcases key with rfl|⟨c,e,mem,b⟩
  · refine ⟨⟨0,0,0⟩,by simp [target,AX0.es],1,bankAt_ok j w,lo,hi,
      Nat.succ_pos _,one_ne_zero,isRelPrime_one_left,⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,?_⟩
    intro U sub W lt R hR
    simp
  have sm : (bankAt j w).shape.U<K1.p:=by
    fin_cases j <;> exact le.trans_lt (by decide)
  rcases c with c|⟨rfl,rfl,c⟩
  · refine ⟨e,mem,E,bankAt_ok j w,lo,hi,Nat.succ_pos _,c.1.ne_zero,
      rel c kind hit safe,b,Dir.forced (by omega) sm c.1 c.2.2.1 ?_⟩
    intro Q hQ
    exact c.2.2.2 Q (cut_le le x side hQ)
  · have ew := cap135 rfl rfl
    subst w
    refine ⟨e,mem,E,bankAt_ok 2 _,lo,hi,Nat.succ_pos _,c.1.ne_zero,
      rel c kind hit safe,b,Dir.forced (by omega) sm c.1 c.2.2.1 ?_⟩
    intro Q hQ
    exact c.2.2.2 Q (KoalaRect.rectEvaluated_le Crt word _ _ _ hQ)

theorem ready_deck {V:Submodule FX Jet} (lo:2401≤h) (hi:h≤2703)
    (key:Key Crt word j d E) (kind:E=1∨Common V E) (hit:H∈V) (safe:NoMovingCommon P H):
    Dir.Basis P Crt word (deck j d) (fun _=>(deck j d).side) (helperReserve j+1) (target d):=by
  apply ready lo hi key kind hit safe (w:=budgetU j d)
  · fin_cases j <;>fin_cases d <;>decide
  · intro z; fin_cases j <;>fin_cases d <;>decide

  · intro j2 d3; subst j; subst d; rfl

theorem ready_axis {V:Submodule FX Jet} (lo:2401≤h) (hi:h≤2703)
    (key:Key Crt word 4 d E) (kind:E=1∨Common V E) (hit:H∈V)
    (safe:NoMovingCommon P H) (i:Fin 2):
    Dir.Basis P Crt word axisBank (byAxis i (side4 d) 145000) 81 (target d):=by
  apply ready lo hi key kind hit safe (w:=helperU 4) le_rfl
  · intro z;unfold byAxis
    split <;>fin_cases d <;>decide
  · intro eq; exact ((by decide : (4:Fin 5) ≠ 2) eq).elim

theorem lower_moving (ok:NoMovingCommon P (H^q)) (pos:0<q):NoMovingCommon P H:=by
  intro f ir dv hd
  exact ok f ir dv (hd.trans (dvd_pow_self _ pos.ne'))

end Layer89
end
end

section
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


def boost (i:Fin 25):Prop:=i.val∈[1,2,3,4,5,6,8,11,20,21,22,23,24]
instance (i:Fin 25):Decidable (boost i):=by unfold boost;infer_instance
def fresh (i:Fin 25) (d:Fin 4):Four:=
 match i.val with
 | 1 => ![Reg10.N1, Reg11.N1, Reg12.N1, Reg13.N1] d
 | 2 => ![Reg10.N2, Reg11.N2, Reg12.N2, Reg13.N2] d
 | 3 => ![Reg10.N3, Reg11.N3, Reg12.N3, Reg13.N3] d
 | 4 => ![Reg10.N4, Reg11.N4, Reg12.N4, Reg13.N4] d
 | 5 => ![Reg10.N5, Reg11.N5, Reg12.N5, Reg13.N5] d
 | 6 => ![Reg10.N6, Reg11.N6, Reg12.N6, Reg13.N6] d
 | 8 => ![Reg20.N8,Reg21.N8,Reg22.N8,Reg23.N8] d
 | 11 => ![Reg20.N11,Reg21.N11,Reg22.N11,Reg23.N11] d
 | 20 => ![Reg30.N20,Reg31.N20,Reg32.N20,Reg33.N20] d
 | 21 => ![Reg30.N21,Reg31.N21,Reg32.N21,Reg33.N21] d
 | 22 => ![Reg40.N22,Reg41.N22,Reg42.N22,Reg43.N22] d
 | 23 => ![Reg40.N23,Reg41.N23,Reg42.N23,Reg43.N23] d
 | 24 => ![Reg40.N24,Reg41.N24,Reg42.N24,Reg43.N24] d
 | _=>⟨0,0,0,0⟩

theorem boost_limit {i:Fin 25} (sel:boost i)
    (b:Holds S P Crt word (deck (helperIdx i) d) (helperReserve (helperIdx i)+1) (target d) H)
    (cap:RowCaps P (freeShape i)) (on:∀I∈S,orderOn I P (reserve i+1)) (k:Fin 4) :
    mass S k ≤ (fresh i d).get k:=by
  have sm:=reserve_small i
  fin_cases i <;> try (exfalso; revert sel;decide)
  · fin_cases d
    · exact b.limit cap sm on Reg10.go27 (by decide) Reg10.ordok (Reg10.L1 k)
    · exact b.limit cap sm on Reg11.go27 (by decide) Reg11.ordok (Reg11.L1 k)
    · exact b.limit cap sm on Reg12.go27 (by decide) Reg12.ordok (Reg12.L1 k)
    · exact b.limit cap sm on Reg13.go23 (by decide) Reg13.ordok (Reg13.L1 k)
  · fin_cases d
    · exact b.limit cap sm on Reg10.go27 (by decide) Reg10.ordok (Reg10.L2 k)
    · exact b.limit cap sm on Reg11.go27 (by decide) Reg11.ordok (Reg11.L2 k)
    · exact b.limit cap sm on Reg12.go27 (by decide) Reg12.ordok (Reg12.L2 k)
    · exact b.limit cap sm on Reg13.go23 (by decide) Reg13.ordok (Reg13.L2 k)
  · fin_cases d
    · exact b.limit cap sm on Reg10.go27 (by decide) Reg10.ordok (Reg10.L3 k)
    · exact b.limit cap sm on Reg11.go27 (by decide) Reg11.ordok (Reg11.L3 k)
    · exact b.limit cap sm on Reg12.go27 (by decide) Reg12.ordok (Reg12.L3 k)
    · exact b.limit cap sm on Reg13.go23 (by decide) Reg13.ordok (Reg13.L3 k)
  · fin_cases d
    · exact b.limit cap sm on Reg10.go27 (by decide) Reg10.ordok (Reg10.L4 k)
    · exact b.limit cap sm on Reg11.go27 (by decide) Reg11.ordok (Reg11.L4 k)
    · exact b.limit cap sm on Reg12.go27 (by decide) Reg12.ordok (Reg12.L4 k)
    · exact b.limit cap sm on Reg13.go23 (by decide) Reg13.ordok (Reg13.L4 k)
  · fin_cases d
    · exact b.limit cap sm on Reg10.go27 (by decide) Reg10.ordok (Reg10.L5 k)
    · exact b.limit cap sm on Reg11.go27 (by decide) Reg11.ordok (Reg11.L5 k)
    · exact b.limit cap sm on Reg12.go27 (by decide) Reg12.ordok (Reg12.L5 k)
    · exact b.limit cap sm on Reg13.go23 (by decide) Reg13.ordok (Reg13.L5 k)
  · fin_cases d
    · exact b.limit cap sm on Reg10.go27 (by decide) Reg10.ordok (Reg10.L6 k)
    · exact b.limit cap sm on Reg11.go27 (by decide) Reg11.ordok (Reg11.L6 k)
    · exact b.limit cap sm on Reg12.go27 (by decide) Reg12.ordok (Reg12.L6 k)
    · exact b.limit cap sm on Reg13.go23 (by decide) Reg13.ordok (Reg13.L6 k)
  · fin_cases d
    · exact b.limit cap sm on Reg20.go36 (by decide) Reg20.ordok (Reg20.L8 k)
    · exact b.limit cap sm on Reg21.go36 (by decide) Reg21.ordok (Reg21.L8 k)
    · exact b.limit cap sm on Reg22.go36 (by decide) Reg22.ordok (Reg22.L8 k)
    · exact b.limit cap sm on Reg23.go32 (by decide) Reg23.ordok (Reg23.L8 k)
  · fin_cases d
    · exact b.limit cap sm on Reg20.go36 (by decide) Reg20.ordok (Reg20.L11 k)
    · exact b.limit cap sm on Reg21.go36 (by decide) Reg21.ordok (Reg21.L11 k)
    · exact b.limit cap sm on Reg22.go36 (by decide) Reg22.ordok (Reg22.L11 k)
    · exact b.limit cap sm on Reg23.go32 (by decide) Reg23.ordok (Reg23.L11 k)
  · fin_cases d
    · exact b.limit cap sm on Reg30.go88 (by decide) Reg30.ordok (Reg30.L20 k)
    · exact b.limit cap sm on Reg31.go88 (by decide) Reg31.ordok (Reg31.L20 k)
    · exact b.limit cap sm on Reg32.go76 (by decide) Reg32.ordok (Reg32.L20 k)
    · exact b.limit cap sm on Reg33.go76 (by decide) Reg33.ordok (Reg33.L20 k)
  · fin_cases d
    · exact b.limit cap sm on Reg30.go88 (by decide) Reg30.ordok (Reg30.L21 k)
    · exact b.limit cap sm on Reg31.go88 (by decide) Reg31.ordok (Reg31.L21 k)
    · exact b.limit cap sm on Reg32.go76 (by decide) Reg32.ordok (Reg32.L21 k)
    · exact b.limit cap sm on Reg33.go76 (by decide) Reg33.ordok (Reg33.L21 k)
  · fin_cases d
    · exact b.limit cap sm on Reg40.go300 (by decide) Reg40.ordok (Reg40.L22 k)
    · exact b.limit cap sm on Reg41.go280 (by decide) Reg41.ordok (Reg41.L22 k)
    · exact b.limit cap sm on Reg42.go280 (by decide) Reg42.ordok (Reg42.L22 k)
    · exact b.limit cap sm on Reg43.go245 (by decide) Reg43.ordok (Reg43.L22 k)
  · fin_cases d
    · exact b.limit cap sm on Reg40.go300 (by decide) Reg40.ordok (Reg40.L23 k)
    · exact b.limit cap sm on Reg41.go280 (by decide) Reg41.ordok (Reg41.L23 k)
    · exact b.limit cap sm on Reg42.go280 (by decide) Reg42.ordok (Reg42.L23 k)
    · exact b.limit cap sm on Reg43.go245 (by decide) Reg43.ordok (Reg43.L23 k)
  · fin_cases d
    · exact b.limit cap sm on Reg40.go300 (by decide) Reg40.ordok (Reg40.L24 k)
    · exact b.limit cap sm on Reg41.go280 (by decide) Reg41.ordok (Reg41.L24 k)
    · exact b.limit cap sm on Reg42.go280 (by decide) Reg42.ordok (Reg42.L24 k)
    · exact b.limit cap sm on Reg43.go245 (by decide) Reg43.ordok (Reg43.L24 k)

theorem bound_axis {i:Fin 2} (b:AxHolds S P Crt word axisBank i (side4 d) 81 (target d) H)
    (sx:Ax.wid P i≤19634) (sj:P.natDegree≤1013)
    (on:∀I∈S,orderOn I P 243): (∑ I∈S,axisLength i I) ≤ axisLimit d/2:=by
  fin_cases d
  · exact Ax.Narrow126.new_axis b sx sj on
  · exact AX1.result b sx sj on
  · exact AX2.result b sx sj on
  · exact AX3.result b sx sj on

end Layer89
end
end
