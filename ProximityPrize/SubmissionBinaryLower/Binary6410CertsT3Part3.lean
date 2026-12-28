import ProximityPrize.SubmissionBinaryLower.FourthBatch68
import ProximityPrize.SubmissionBinaryLower.TableFirst67
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6410CertsT3Part2
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT1T2
set_option Elab.async false
set_option linter.all false
section UnitBinary6410CertsT3Part3
namespace ProximityPrize.SubmissionBinaryLower.u1S
open uke ukI
set_option maxHeartbeats 1950000
set_option maxRecDepth 65536
def u6R:List T3Cert:=uAaQ ++ uAaS ++ uAaT ++ uAaU
theorem lz (c:T3Cert) (hc:c∈u6R):ujj c=true:=by
 have checked:u6R.all ujj=true:=by
  simp only[u6R,List.all_append,Kfx,KdY,
   Kb1,Kb0,Bool.true_and]
 exact List.all_eq_true.mp checked c hc
open ubl
open uxT (splitLeading uAmR)
open uxT (cMax u6T uAEu)
def ls:List (ℕ × ℕ × ℕ):=
 ((List.range 11).map fun i=> 2*(i+1)).flatMap fun d2=>
  (((List.range 11).map fun j=> 2*(j+1)).filter (·<=d2)).flatMap fun dg=>
   ((List.range 25).filter fun d1=> dg<=d1 && (d1<=d2+1 || d1 % 2 == 0)).map fun d1=> (d2,dg,d1)
def lw (m0:ℕ):List ℕ:=
 m0::((List.range 13).map (2 * ·)).filter (m0 < ·)
def ly (d2 dg d1:ℕ) (run:List T3Cert):Bool:=
 let m0:=max (d2+2) (d1+1)
 let noDs:=run.filter fun c=> !c.hasDStar && c.mode == 0
 if u6T (fun c=> (c.cLoNum,c.cLoDen)) (fun c=> (c.cHiNum,c.cHiDen)) (m0*wY-2) wY 1979 100 noDs then true
 else
  (lw m0).all fun ds=>
   let runDs:=run.filter fun c=>
    c.hasDStar && c.dStar == ds &&
    (c.mode == 0 || c.mode == 1 || (d2 == 8 && dg == 8 && d1 == 10 && ds == 11 && c.mode == 3))
   u6T (fun c=> (c.cLoNum,c.cLoDen)) (fun c=> (c.cHiNum,c.cHiDen)) (ds*wY-2) wY 1979 100 runDs
def lv:List (ℕ × ℕ × ℕ)->List T3Cert->Bool
 | [],_=> true
 | (d2,dg,d1)::ts,rem=>
   let pr:=splitLeading (fun c=> c.d2 == d2 && c.dg == dg && c.d1 == d1) rem
   ly d2 dg d1 pr.1 && lv ts pr.2
theorem lS:lv ls u6R=true:=by decide +kernel
lemma lT: ∀ (ts:List (ℕ × ℕ × ℕ)) (rem:List T3Cert),
  lv ts rem=true →
  ∀ t∈ts,∃ run:List T3Cert,
   (∀ c∈run,c∈rem/\c.d2=t.1/\c.dg=t.2.1/\c.d1=t.2.2)/\
   ly t.1 t.2.1 t.2.2 run=true:=by
 intro ts
 induction ts with
 | nil=> intro _ _ _ ht;cases ht
 | cons a as ih=>
   intro rem hchk t ht
   rcases a with ⟨d2,dg,d1⟩
   unfold lv at hchk
   simp only[Bool.and_eq_true] at hchk
   have a9:=uAmR (fun c:T3Cert=> c.d2 == d2 && c.dg == dg && c.d1 == d1) rem
   rcases List.mem_cons.mp ht with rfl|htas
   ·refine ⟨(splitLeading (fun c=> c.d2 == d2 && c.dg == dg && c.d1 == d1) rem).1,?_,hchk.1⟩
    intro c hc
    have ⟨hmem,hpred⟩:=a9.1 c hc
    simp only[Bool.and_eq_true,beq_iff_eq] at hpred
    exact ⟨hmem,hpred.1.1,hpred.1.2,hpred.2⟩
   ·obtain ⟨run,a7,a8⟩:=ih _ hchk.2 t htas
    exact ⟨run,fun c hc=> ⟨a9.2 c (a7 c hc).1,(a7 c hc).2⟩,a8⟩
theorem KcS (d2 dg d1 dStar:ℕ)
  (hd2_lo:2<=d2) (hd2_hi:d2<=22) (hd2_ev:d2 % 2=0)
  (hdg_lo:2<=dg) (hdg_hi:dg<=d2) (hdg_ev:dg % 2=0)
  (ap:dg<=d1) (hd1_hi:d1<=24) (aj:d1<=d2+1\/d1 % 2=0)
  (a8:dStar=max (d2+2) (d1+1)\/(max (d2+2) (d1+1)<dStar/\dStar<=24/\dStar % 2=0))
  (cVal:ℚ)
  (aw:((dStar*wY-2:ℕ):ℚ)/(wY:ℚ)<=cVal) (aA:cVal<=cMax):
  (∃ c∈u6R,c.d2=d2/\c.dg=dg/\c.d1=d1/\ujj c=true/\
   ((c.hasDStar=false/\c.mode=0)\/
    (c.hasDStar=true/\c.dStar=dStar/\
    (c.mode=0\/c.mode=1\/(d2=8/\dg=8/\d1=10/\dStar=11/\c.mode=3))))/\
   (c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=cVal/\cVal<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
 have am:(d2,dg,d1)∈ls:=by
  unfold ls
  rw[List.mem_flatMap]
  refine ⟨d2,List.mem_map.mpr ⟨d2/2-1,List.mem_range.mpr (by omega),by omega⟩,?_⟩
  rw[List.mem_flatMap]
  refine ⟨dg,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨dg/2-1,List.mem_range.mpr (by omega),by omega⟩,
   by simp;omega⟩,?_⟩
  rw[List.mem_map]
  refine ⟨d1,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,rfl⟩
  simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨ap,aj⟩
 obtain ⟨run,a9,a7⟩:=lT ls u6R lS (d2,dg,d1) am
 unfold ly at a7
 dsimp only at a7
 set m0:ℕ:=max (d2+2) (d1+1)
 have ao:m0<=dStar:=by rcases a8 with rfl|⟨hgt,_,_⟩<;>omega
 have hwY_pos:0<wY:=by norm_num[wY]
 have aq:((m0*wY-2:ℕ):ℚ)/(wY:ℚ)<=cVal:=by
  refine le_trans ?_ aw
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hwY_pos.le)
  have:m0*wY-2<=dStar*wY-2:=Nat.sub_le_sub_right (Nat.mul_le_mul_right wY ao) 2
  exact_mod_cast this
 split_ifs at a7 with hno
 ·obtain ⟨c,al,ai,ak⟩:=uAEu
   (fun c:T3Cert=> (c.cLoNum,c.cLoDen)) (fun c:T3Cert=> (c.cHiNum,c.cHiDen))
   (m0*wY-2) wY 1979 100 hwY_pos (by norm_num) _ hno cVal aq aA
  have ⟨hc_run,hc_p⟩:=List.mem_filter.mp al
  simp only[Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hc_p
  have ⟨hc_all,h1,h2,h3⟩:=a9 c hc_run
  exact ⟨c,hc_all,h1,h2,h3,lz c hc_all,Or.inl hc_p,ai,ak⟩
 ·have ab:dStar∈lw m0:=by
   unfold lw
   rcases a8 with rfl|⟨hgt,hle,hev⟩
   ·exact List.mem_cons_self
   ·refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_,by simp;omega⟩)
    exact List.mem_map.mpr ⟨dStar/2,List.mem_range.mpr (by omega),by omega⟩
  have av:=List.all_eq_true.mp a7 dStar ab
  obtain ⟨c,al,ai,ak⟩:=uAEu
   (fun c:T3Cert=> (c.cLoNum,c.cLoDen)) (fun c:T3Cert=> (c.cHiNum,c.cHiDen))
   (dStar*wY-2) wY 1979 100 hwY_pos (by norm_num) _ av cVal aw aA
  have ⟨hc_run,hc_p⟩:=List.mem_filter.mp al
  simp only[Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc_p
  have ⟨hc_all,h1,h2,h3⟩:=a9 c hc_run
  refine ⟨c,hc_all,h1,h2,h3,lz c hc_all,Or.inr ⟨hc_p.1.1,hc_p.1.2,?_⟩,ai,ak⟩
  rcases hc_p.2 with (hm0|hm1)|⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,hm3⟩
  ·exact Or.inl hm0
  ·exact Or.inr (Or.inl hm1)
  ·exact Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,hm3⟩)
end ProximityPrize.SubmissionBinaryLower.u1S
end UnitBinary6410CertsT3Part3
