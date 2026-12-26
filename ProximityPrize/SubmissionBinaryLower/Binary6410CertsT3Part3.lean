import ProximityPrize.SubmissionBinaryLower.ThirdBatch68
import ProximityPrize.SubmissionBinaryLower.FourthBatch68
import ProximityPrize.SubmissionBinaryLower.TableFirst67
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6410CertsT3Part2
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT1T2

set_option Elab.async false

set_option linter.all false

section UnitBinary6410CertsT3Part3
namespace ProximityPrize.SubmissionBinaryLower.B6410CertsT3
open B6407IntSmallCerts B6410PointSurplus
set_option maxHeartbeats 1950000
set_option maxRecDepth 65536
def certsT3All:List T3Cert:=certsT3_0 ++ certsT3_1 ++ certsT3_2 ++ certsT3_3
theorem certsT3All_ok (c:T3Cert) (hc:c∈certsT3All):checkT3Entry c=true:=by
 have checked:certsT3All.all checkT3Entry=true:=by
  simp only[certsT3All,List.all_append,certsT3_0_ok,certsT3_1_ok,
   certsT3_2_ok,certsT3_3_ok,Bool.true_and]
 exact List.all_eq_true.mp checked c hc
open B6401Params
open B6410CertsT1T2 (splitLeading splitLeading_spec)
open B6410CertsT1T2 (cMax checkLiveCover exists_mem_of_checkLiveCover)
def t3ExpectedTriples:List (ℕ × ℕ × ℕ):=
 ((List.range 11).map fun i=> 2*(i+1)).flatMap fun d2=>
  (((List.range 11).map fun j=> 2*(j+1)).filter (·≤d2)).flatMap fun dg=>
   ((List.range 25).filter fun d1=> dg≤ d1 && (d1≤ d2+1 || d1 % 2 == 0)).map fun d1=> (d2,dg,d1)
def t3ExpectedDStars (m0:ℕ):List ℕ:=
 m0::((List.range 13).map (2 * ·)).filter (m0 < ·)
def checkT3Run (d2 dg d1:ℕ) (run:List T3Cert):Bool:=
 let m0:=max (d2+2) (d1+1)
 let noDs:=run.filter fun c=> !c.hasDStar && c.mode == 0
 if checkLiveCover (fun c=> (c.cLoNum,c.cLoDen)) (fun c=> (c.cHiNum,c.cHiDen)) (m0*wY-2) wY 1979 100 noDs then true
 else
  (t3ExpectedDStars m0).all fun ds=>
   -- The ordinary rows also cover (8,6,10,11) from its first endpoint.
   let runDs:=run.filter fun c=>
    c.hasDStar && c.dStar == ds &&
    (c.mode == 0 || c.mode == 1 || (d2 == 8 && dg == 8 && d1 == 10 && ds == 11 && c.mode == 3))
   checkLiveCover (fun c=> (c.cLoNum,c.cLoDen)) (fun c=> (c.cHiNum,c.cHiDen)) (ds*wY-2) wY 1979 100 runDs
def checkT3Sync:List (ℕ × ℕ × ℕ)→List T3Cert→Bool
 | [],_=> true
 | (d2,dg,d1)::ts,rem=>
   let pr:=splitLeading (fun c=> c.d2 == d2 && c.dg == dg && c.d1 == d1) rem
   checkT3Run d2 dg d1 pr.1 && checkT3Sync ts pr.2
theorem t3Sync_ok:checkT3Sync t3ExpectedTriples certsT3All=true:=by decide +kernel
lemma checkT3Sync_mem: ∀ (ts:List (ℕ × ℕ × ℕ)) (rem:List T3Cert),
  checkT3Sync ts rem=true →
  ∀ t∈ts,∃ run:List T3Cert,
   (∀ c∈run,c∈rem∧c.d2=t.1∧c.dg=t.2.1∧c.d1=t.2.2) ∧
   checkT3Run t.1 t.2.1 t.2.2 run=true:=by
 intro ts
 induction ts with
 | nil=> intro _ _ _ ht;cases ht
 | cons a as ih=>
   intro rem hchk t ht
   rcases a with ⟨d2,dg,d1⟩
   unfold checkT3Sync at hchk
   simp only[Bool.and_eq_true] at hchk
   have hsp:=splitLeading_spec (fun c:T3Cert=> c.d2 == d2 && c.dg == dg && c.d1 == d1) rem
   rcases List.mem_cons.mp ht with rfl | htas
   ·refine ⟨(splitLeading (fun c=> c.d2 == d2 && c.dg == dg && c.d1 == d1) rem).1, ?_,hchk.1⟩
    intro c hc
    have ⟨hmem,hpred⟩:=hsp.1 c hc
    simp only[Bool.and_eq_true,beq_iff_eq] at hpred
    exact ⟨hmem,hpred.1.1,hpred.1.2,hpred.2⟩
   ·obtain ⟨run,hrun_m,hrun_ok⟩:=ih _ hchk.2 t htas
    exact ⟨run,fun c hc=> ⟨hsp.2 c (hrun_m c hc).1,(hrun_m c hc).2⟩,hrun_ok⟩
theorem exists_t3Cert (d2 dg d1 dStar:ℕ)
  (hd2_lo:2≤ d2) (hd2_hi:d2≤22) (hd2_ev:d2 % 2=0)
  (hdg_lo:2≤ dg) (hdg_hi:dg≤ d2) (hdg_ev:dg % 2=0)
  (hd1_lo:dg≤ d1) (hd1_hi:d1≤24) (hd1_par:d1≤ d2+1∨d1 % 2=0)
  (hdStar:dStar=max (d2+2) (d1+1)∨(max (d2+2) (d1+1)<dStar∧dStar≤24∧dStar % 2=0))
  (cVal:ℚ)
  (hlo:((dStar*wY-2:ℕ):ℚ)/(wY:ℚ)≤ cVal) (hhi:cVal≤ cMax):
  (∃ c∈certsT3All,c.d2=d2∧c.dg=dg∧c.d1=d1∧checkT3Entry c=true ∧
   ((c.hasDStar=false∧c.mode=0) ∨
    (c.hasDStar=true∧c.dStar=dStar ∧
    (c.mode=0∨c.mode=1∨(d2=8∧dg=8∧d1=10∧dStar=11∧c.mode=3)))) ∧
   (c.cLoNum:ℚ)/(c.cLoDen:ℚ)≤ cVal∧cVal≤(c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
 have hmem_t:(d2,dg,d1)∈t3ExpectedTriples:=by
  unfold t3ExpectedTriples
  rw[List.mem_flatMap]
  refine ⟨d2,List.mem_map.mpr ⟨d2/2-1,List.mem_range.mpr (by omega),by omega⟩, ?_⟩
  rw[List.mem_flatMap]
  refine ⟨dg,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨dg/2-1,List.mem_range.mpr (by omega),by omega⟩,
   by simp;omega⟩, ?_⟩
  rw[List.mem_map]
  refine ⟨d1,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩,rfl⟩
  simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨hd1_lo,hd1_par⟩
 obtain ⟨run,hrun_m,hrun_ok⟩:=checkT3Sync_mem t3ExpectedTriples certsT3All t3Sync_ok (d2,dg,d1) hmem_t
 unfold checkT3Run at hrun_ok
 dsimp only at hrun_ok
 set m0:ℕ:=max (d2+2) (d1+1)
 have hm0_le:m0≤ dStar:=by rcases hdStar with rfl | ⟨hgt,_,_⟩<;>omega
 have hwY_pos:0<wY:=by norm_num[wY]
 have hlo_m0:((m0*wY-2:ℕ):ℚ)/(wY:ℚ)≤ cVal:=by
  refine le_trans ?_ hlo
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hwY_pos.le)
  have:m0*wY-2≤ dStar*wY-2:=Nat.sub_le_sub_right (Nat.mul_le_mul_right wY hm0_le) 2
  exact_mod_cast this
 split_ifs at hrun_ok with hno
 ·obtain ⟨c,hc_f,hclo,hchi⟩:=exists_mem_of_checkLiveCover
   (fun c:T3Cert=> (c.cLoNum,c.cLoDen)) (fun c:T3Cert=> (c.cHiNum,c.cHiDen))
   (m0*wY-2) wY 1979 100 hwY_pos (by norm_num) _ hno cVal hlo_m0 hhi
  have ⟨hc_run,hc_p⟩:=List.mem_filter.mp hc_f
  simp only[Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hc_p
  have ⟨hc_all,h1,h2,h3⟩:=hrun_m c hc_run
  exact ⟨c,hc_all,h1,h2,h3,certsT3All_ok c hc_all,Or.inl hc_p,hclo,hchi⟩
 ·have hmem_ds:dStar∈t3ExpectedDStars m0:=by
   unfold t3ExpectedDStars
   rcases hdStar with rfl | ⟨hgt,hle,hev⟩
   ·exact List.mem_cons_self
   ·refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_,by simp;omega⟩)
    exact List.mem_map.mpr ⟨dStar/2,List.mem_range.mpr (by omega),by omega⟩
  have hds_ok:=List.all_eq_true.mp hrun_ok dStar hmem_ds
  obtain ⟨c,hc_f,hclo,hchi⟩:=exists_mem_of_checkLiveCover
   (fun c:T3Cert=> (c.cLoNum,c.cLoDen)) (fun c:T3Cert=> (c.cHiNum,c.cHiDen))
   (dStar*wY-2) wY 1979 100 hwY_pos (by norm_num) _ hds_ok cVal hlo hhi
  have ⟨hc_run,hc_p⟩:=List.mem_filter.mp hc_f
  simp only[Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc_p
  have ⟨hc_all,h1,h2,h3⟩:=hrun_m c hc_run
  refine ⟨c,hc_all,h1,h2,h3,certsT3All_ok c hc_all,Or.inr ⟨hc_p.1.1,hc_p.1.2, ?_⟩,hclo,hchi⟩
  rcases hc_p.2 with (hm0 | hm1) | ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,hm3⟩
  ·exact Or.inl hm0
  ·exact Or.inr (Or.inl hm1)
  ·exact Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,hm3⟩)
end ProximityPrize.SubmissionBinaryLower.B6410CertsT3
end UnitBinary6410CertsT3Part3
