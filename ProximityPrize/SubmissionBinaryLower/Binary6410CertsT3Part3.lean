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
def u6R:List aej:=fny ++ fnA ++ fnB ++ fnC
lemma hF9(c:aej)(b:c∈u6R):ujj c=true:=by
 have a:u6R.all ujj=true:=by
  simp only[u6R,List.all_append,lnn,lnx,
   lnH,lnR,Bool.true_and]
 exact List.all_eq_true.mp a c b
open ubl
open uxT (bOd fv9)
open uxT (cMax u6T dh4)
def eie:List (ℕ×ℕ×ℕ):=
 ((List.range 11).map fun i=>2*(i+1)).flatMap fun b=>
  (((List.range 11).map fun j=>2*(j+1)).filter (·<=b)).flatMap fun c=>
   ((List.range 25).filter fun a=>c<=a && (a<=b+1 || a % 2== 0)).map fun a=>(b,c,a)
def fwk(m0:ℕ):List ℕ:=
 m0::((List.range 13).map (2 * ·)).filter (m0 < ·)
def fnK(d2 dg d1:ℕ)(d:List aej):Bool:=
 let f:=max (d2+2) (d1+1)
 let b:=d.filter fun c=> !c.hasDStar && c.mode== 0
 if u6T (fun c=>(c.cLoNum,c.cLoDen)) (fun c=>(c.cHiNum,c.cHiDen)) (f*wY-2) wY 1979 100 b then true
 else
  (fwk f).all fun e=>
   let a:=d.filter fun c=>
    c.hasDStar && c.dStar== e &&
    (c.mode== 0 || c.mode== 1 || (d2== 8 && dg== 8 && d1== 10 && e== 11 && c.mode== 3))
   u6T (fun c=>(c.cLoNum,c.cLoDen)) (fun c=>(c.cHiNum,c.cHiDen)) (e*wY-2) wY 1979 100 a
def eeg:List (ℕ×ℕ×ℕ)->List aej->Bool
 | [],_=>true
 | (d2,dg,d1)::ts,rem=>
  let a:=bOd (fun c=>c.d2== d2 && c.dg== dg && c.d1== d1) rem
  fnK d2 dg d1 a.1 && eeg ts a.2
lemma mKP:eeg eie u6R=true:=by decide+kernel
lemma ln5: ∀ (h:List (ℕ×ℕ×ℕ))(d:List aej),
  eeg h d=true ->
  ∀ t∈h,∃ run:List aej,
   (∀ c∈run,c∈d/\c.d2=t.1/\c.dg=t.2.1/\c.d1=t.2.2) /\
   fnK t.1 t.2.1 t.2.2 run=true:=by
 intro h
 induction h with
 | nil=>intro _ _ _ j;cases j
 | cons a as ih=>
   intro d b t j
   rcases a with ⟨d2,dg,d1⟩
   unfold eeg at b
   simp only[Bool.and_eq_true] at b
   have e:=fv9 (fun c:aej=>c.d2== d2 && c.dg== dg && c.d1== d1) d
   rcases List.mem_cons.mp j with rfl | f
   ·refine⟨(bOd (fun c=>c.d2== d2 && c.dg== dg && c.d1== d1) d).1, ?_,b.1⟩
    intro c g
    have⟨hmem,hpred⟩:=e.1 c g
    simp only[Bool.and_eq_true,beq_iff_eq] at hpred
    exact⟨hmem,hpred.1.1,hpred.1.2,hpred.2⟩
   ·obtain⟨run,hrun_m,hrun_ok⟩:=ih _ b.2 t f
    exact⟨run,fun c g=>⟨e.2 c (hrun_m c g).1,(hrun_m c g).2⟩,hrun_ok⟩
lemma lNA(d2 dg d1 dStar:ℕ)
  (s:2<=d2)(r:d2<=22)(q:d2 % 2=0)
  (v:2<=dg)(u:dg<=d2)(t:dg % 2=0)
  (g:dg<=d1)(p:d1<=24)(e:d1<=d2+1\/d1 % 2=0)
  (d:dStar=max (d2+2) (d1+1)\/(max (d2+2) (d1+1)<dStar/\dStar<=24/\dStar % 2=0))
  (a:ℚ)
  (n:((dStar*wY-2:ℕ):ℚ)/(wY:ℚ)<=a)(m:a<=cMax):
  (∃ c∈u6R,c.d2=d2/\c.dg=dg/\c.d1=d1/\ujj c=true /\
   ((c.hasDStar=false/\c.mode=0) \/
    (c.hasDStar=true/\c.dStar=dStar /\
    (c.mode=0\/c.mode=1\/(d2=8/\dg=8/\d1=10/\dStar=11/\c.mode=3)))) /\
   (c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=a/\a<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
 have l:(d2,dg,d1)∈eie:=by
  unfold eie
  rw[List.mem_flatMap]
  refine⟨d2,List.mem_map.mpr ⟨d2/2-1,List.mem_range.mpr (by omega),by omega⟩, ?_⟩
  rw[List.mem_flatMap]
  refine⟨dg,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨dg/2-1,List.mem_range.mpr (by omega),by omega⟩,
   by simp;omega⟩, ?_⟩
  rw[List.mem_map]
  refine⟨d1,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩,rfl⟩
  simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact⟨g,e⟩
 obtain⟨run,hrun_m,hrun_ok⟩:=ln5 eie u6R mKP (d2,dg,d1) l
 unfold fnK at hrun_ok
 dsimp only at hrun_ok
 set o:ℕ:=max (d2+2) (d1+1)
 have k:o<=dStar:=by rcases d with rfl | ⟨w,_,_⟩<;>omega
 have b:0<wY:=by norm_num[wY]
 have j:((o*wY-2:ℕ):ℚ)/(wY:ℚ)<=a:=by
  refine le_trans ?_ n
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast b.le)
  have:o*wY-2<=dStar*wY-2:=Nat.sub_le_sub_right (Nat.mul_le_mul_right wY k) 2
  exact_mod_cast this
 split_ifs at hrun_ok with x
 ·obtain⟨c,hc_f,hclo,hchi⟩:=dh4
   (fun c:aej=>(c.cLoNum,c.cLoDen)) (fun c:aej=>(c.cHiNum,c.cHiDen))
   (o*wY-2) wY 1979 100 b (by norm_num) _ x a j m
  have⟨hc_run,hc_p⟩:=List.mem_filter.mp hc_f
  simp only[Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hc_p
  have⟨hc_all,h1,h2,h3⟩:=hrun_m c hc_run
  exact⟨c,hc_all,h1,h2,h3,hF9 c hc_all,Or.inl hc_p,hclo,hchi⟩
 ·have f:dStar∈fwk o:=by
   unfold fwk
   rcases d with rfl | ⟨w,z,y⟩
   ·exact List.mem_cons_self
   ·refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_,by simp;omega⟩)
    exact List.mem_map.mpr ⟨dStar/2,List.mem_range.mpr (by omega),by omega⟩
  have h:=List.all_eq_true.mp hrun_ok dStar f
  obtain⟨c,hc_f,hclo,hchi⟩:=dh4
   (fun c:aej=>(c.cLoNum,c.cLoDen)) (fun c:aej=>(c.cHiNum,c.cHiDen))
   (dStar*wY-2) wY 1979 100 b (by norm_num) _ h a n m
  have⟨hc_run,hc_p⟩:=List.mem_filter.mp hc_f
  simp only[Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc_p
  have⟨hc_all,h1,h2,h3⟩:=hrun_m c hc_run
  refine⟨c,hc_all,h1,h2,h3,hF9 c hc_all,Or.inr ⟨hc_p.1.1,hc_p.1.2, ?_⟩,hclo,hchi⟩
  rcases hc_p.2 with (hm0 | hm1) | ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,hm3⟩
  ·exact Or.inl hm0
  ·exact Or.inr (Or.inl hm1)
  ·exact Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,hm3⟩)
