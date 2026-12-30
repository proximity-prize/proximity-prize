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
def u6R:List AX2:=JjZ++Jjb++Jjc++Jjd
theorem Mur (c:AX2) (hc:c∈u6R):ujj c=true:=by
 have checked:u6R.all ujj=true:=by
  simp only[u6R,List.all_append,Rm8,RnI,
   RnS,Rnc,Bool.true_and]
 exact List.all_eq_true.mp checked c hc
open ubl
open uxT (EVu Jr3)
open uxT (CeM u6T G2P)
def ID6:List (ℕ × ℕ × ℕ):=
 ((List.range 11).map fun i=>2*(i+1)).flatMap fun d2=>
  (((List.range 11).map fun j=>2*(j+1)).filter (·<=d2)).flatMap fun dg=>
   ((List.range 25).filter fun d1=>dg<=d1 && (d1<=d2+1 || d1 % 2==0)).map fun d1=>(d2,dg,d1)
def JsA (m0:ℕ):List ℕ:=
 m0::((List.range 13).map (2*·)).filter (m0<·)
def Jjk (d2 dg d1:ℕ) (run:List AX2):Bool:=
 let m0:=max (d2+2) (d1+1)
 let K9:=run.filter fun c=>!c.APQ && c.mode==0
 if u6T (fun c=>(c.AP8,c.ANo)) (fun c=>(c.AIs,c.AGM)) (m0*wY-2) wY 1979 100 K9 then true
 else
  (JsA m0).all fun ds=>
   let K8:=run.filter fun c=>
    c.APQ && c.AGg==ds &&
    (c.mode==0 || c.mode==1 || (d2==8 && dg==8 && d1==10 && ds==11 && c.mode==3))
   u6T (fun c=>(c.AP8,c.ANo)) (fun c=>(c.AIs,c.AGM)) (ds*wY-2) wY 1979 100 K8
def IAx:List (ℕ × ℕ × ℕ)->List AX2->Bool
 | [],_=>true
 | (d2,dg,d1)::ts,rem=>
   let pr:=EVu (fun c=>c.d2==d2 && c.dg==dg && c.d1==d1) rem
   Jjk d2 dg d1 pr.1 && IAx ts pr.2
theorem S1t:IAx ID6 u6R=true:=by decide+kernel
lemma Rnp:∀ (ts:List (ℕ × ℕ × ℕ)) (rem:List AX2),
  IAx ts rem=true ->
  ∀ t∈ts,∃ run:List AX2,
   (∀ c∈run,c∈rem/\c.d2=t.1/\c.dg=t.2.1/\c.d1=t.2.2)/\
   Jjk t.1 t.2.1 t.2.2 run=true:=by
 intro ts
 induction ts with
 | nil=>intro _ _ _ ht;cases ht
 | cons a as ih=>
   intro rem AM9 t ht
   rcases a with ⟨d2,dg,d1⟩
   unfold IAx at AM9
   simp only[Bool.and_eq_true] at AM9
   have hsp:=Jr3 (fun c:AX2=>c.d2==d2 && c.dg==dg && c.d1==d1) rem
   rcases List.mem_cons.mp ht with rfl | htas
   .refine ⟨(EVu (fun c=>c.d2==d2 && c.dg==dg && c.d1==d1) rem).1,?_,AM9.1⟩
    intro c hc
    have ⟨AEr,hpred⟩:=hsp.1 c hc
    simp only[Bool.and_eq_true,beq_iff_eq] at hpred
    exact ⟨AEr,hpred.1.1,hpred.1.2,hpred.2⟩
   .obtain ⟨run,hrun_m,hrun_ok⟩:=ih _ AM9.2 t htas
    exact ⟨run,fun c hc=>⟨hsp.2 c (hrun_m c hc).1,(hrun_m c hc).2⟩,hrun_ok⟩
theorem SCa (d2 dg d1 AGg:ℕ)
  (L6:2<=d2) (L5:d2<=22) (Foy:d2 % 2=0)
  (LXO:2<=dg) (L7:dg<=d2) (HaB:dg % 2=0)
  (K3:dg<=d1) (Kj:d1<=24) (FnJ:d1<=d2+1\/d1 % 2=0)
  (Foz:AGg=max (d2+2) (d1+1)\/(max (d2+2) (d1+1)<AGg/\AGg<=24/\AGg % 2=0))
  (AZp:ℚ)
  (hlo:((AGg*wY-2:ℕ):ℚ)/(wY:ℚ)<=AZp) (hhi:AZp<=CeM):
  (∃ c∈u6R,c.d2=d2/\c.dg=dg/\c.d1=d1/\ujj c=true/\
   ((c.APQ=false/\c.mode=0) \/
    (c.APQ=true/\c.AGg=AGg/\
    (c.mode=0\/c.mode=1\/(d2=8/\dg=8/\d1=10/\AGg=11/\c.mode=3))))/\
   (c.AP8:ℚ)/(c.ANo:ℚ)<=AZp/\AZp<=(c.AIs:ℚ)/(c.AGM:ℚ)):=by
 have K7:(d2,dg,d1)∈ID6:=by
  unfold ID6
  rw[List.mem_flatMap]
  refine ⟨d2,List.mem_map.mpr ⟨d2/2-1,List.mem_range.mpr (by omega),by omega⟩,?_⟩
  rw[List.mem_flatMap]
  refine ⟨dg,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨dg/2-1,List.mem_range.mpr (by omega),by omega⟩,
   by simp;omega⟩,?_⟩
  rw[List.mem_map]
  refine ⟨d1,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,rfl⟩
  simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨K3,FnJ⟩
 obtain ⟨run,hrun_m,hrun_ok⟩:=Rnp ID6 u6R S1t (d2,dg,d1) K7
 unfold Jjk at hrun_ok
 dsimp only at hrun_ok
 set m0:ℕ:=max (d2+2) (d1+1)
 have K6:m0<=AGg:=by rcases Foz with rfl | ⟨hgt,_,_⟩<;>omega
 have Brg:0<wY:=by norm_num[wY]
 have K5:((m0*wY-2:ℕ):ℚ)/(wY:ℚ)<=AZp:=by
  refine le_trans ?_ hlo
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast Brg.le)
  have:m0*wY-2<=AGg*wY-2:=Nat.sub_le_sub_right (Nat.mul_le_mul_right wY K6) 2
  exact_mod_cast this
 split_ifs at hrun_ok with hno
 .obtain ⟨c,hc_f,hclo,hchi⟩:=G2P
   (fun c:AX2=>(c.AP8,c.ANo)) (fun c:AX2=>(c.AIs,c.AGM))
   (m0*wY-2) wY 1979 100 Brg (by norm_num) _ hno AZp K5 hhi
  have ⟨hc_run,hc_p⟩:=List.mem_filter.mp hc_f
  simp only[Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hc_p
  have ⟨hc_all,h1,h2,h3⟩:=hrun_m c hc_run
  exact ⟨c,hc_all,h1,h2,h3,Mur c hc_all,Or.inl hc_p,hclo,hchi⟩
 .have K2:AGg∈JsA m0:=by
   unfold JsA
   rcases Foz with rfl | ⟨hgt,hle,hev⟩
   .exact List.mem_cons_self
   .refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_,by simp;omega⟩)
    exact List.mem_map.mpr ⟨AGg/2,List.mem_range.mpr (by omega),by omega⟩
  have K4:=List.all_eq_true.mp hrun_ok AGg K2
  obtain ⟨c,hc_f,hclo,hchi⟩:=G2P
   (fun c:AX2=>(c.AP8,c.ANo)) (fun c:AX2=>(c.AIs,c.AGM))
   (AGg*wY-2) wY 1979 100 Brg (by norm_num) _ K4 AZp hlo hhi
  have ⟨hc_run,hc_p⟩:=List.mem_filter.mp hc_f
  simp only[Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc_p
  have ⟨hc_all,h1,h2,h3⟩:=hrun_m c hc_run
  refine ⟨c,hc_all,h1,h2,h3,Mur c hc_all,Or.inr ⟨hc_p.1.1,hc_p.1.2,?_⟩,hclo,hchi⟩
  rcases hc_p.2 with (hm0 | hm1) | ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,hm3⟩
  .exact Or.inl hm0
  .exact Or.inr (Or.inl hm1)
  .exact Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,hm3⟩)
end ProximityPrize.SubmissionBinaryLower.u1S
end UnitBinary6410CertsT3Part3
