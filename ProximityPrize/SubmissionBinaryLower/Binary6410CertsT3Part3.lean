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
lemma uAql (c:T3Cert)(b:c∈u6R):ujj c=true:=by
 have a:u6R.all ujj=true:=by
  simp only[u6R,List.all_append,uBbG,uBbQ,
   uBba,uBbk,Bool.true_and]
 exact List.all_eq_true.mp a c b
open ubl
open uxT (splitLeading uAmR)
open uxT (cMax u6T uAEu)
def uAXf:List (ℕ × ℕ × ℕ):=
 ((List.range 11).map fun i=> 2*(i+1)).flatMap fun d2=>
  (((List.range 11).map fun j=> 2*(j+1)).filter (·<=d2)).flatMap fun dg=>
   ((List.range 25).filter fun d1=> dg<= d1 && (d1<= d2+1 || d1 % 2 == 0)).map fun d1=> (d2,dg,d1)
def uAme (m0:ℕ):List ℕ:=
 m0::((List.range 13).map (2 * ·)).filter (m0 < ·)
def uAac (d g b:ℕ)(a:List T3Cert):Bool:=
 let m0:=max (d+2) (b+1);let f:=a.filter fun c=> !c.hasDStar && c.mode == 0
 if u6T (fun c=> (c.cLoNum,c.cLoDen)) (fun c=> (c.cHiNum,c.cHiDen)) (m0*wY-2) wY 1979 100 f then true
 else
  (uAme m0).all fun ds=>
   let e:=a.filter fun c=>
    c.hasDStar && c.dStar == ds &&
    (c.mode == 0 || c.mode == 1 || (d == 8 && g == 8 && b == 10 && ds == 11 && c.mode == 3))
   u6T (fun c=> (c.cLoNum,c.cLoDen)) (fun c=> (c.cHiNum,c.cHiDen)) (ds*wY-2) wY 1979 100 e
def uASb:List (ℕ × ℕ × ℕ)->List T3Cert->Bool
 | [],_=> true
 | (d2,dg,d1)::ts,rem=>
   let a:=splitLeading (fun c=> c.d2 == d2 && c.dg == dg && c.d1 == d1) rem
   uAac d2 dg d1 a.1 && uASb ts a.2
lemma uDhb:uASb uAXf u6R=true:=by decide +kernel
lemma uBc2: ∀ (ts:List (ℕ × ℕ × ℕ))(rem:List T3Cert),
  uASb ts rem=true ->
  ∀ t∈ts,∃ run:List T3Cert,
   (∀ c∈run,c∈rem/\c.d2=t.1/\c.dg=t.2.1/\c.d1=t.2.2) /\
   uAac t.1 t.2.1 t.2.2 run=true:=by
 intro ts
 induction ts with
 | nil=> intro _ _ _ ht;cases ht
 | cons a as ih=>
   intro rem hchk t ht;rcases a with ⟨d2,dg,d1⟩;unfold uASb at hchk;simp only[Bool.and_eq_true] at hchk;have b:=uAmR (fun c:T3Cert=> c.d2 == d2 && c.dg == dg && c.d1 == d1) rem
   rcases List.mem_cons.mp ht with rfl | htas
   .refine ⟨(splitLeading (fun c=> c.d2 == d2 && c.dg == dg && c.d1 == d1) rem).1,?_,hchk.1⟩
    intro c hc;have ⟨hmem,hpred⟩:=b.1 c hc;simp only[Bool.and_eq_true,beq_iff_eq] at hpred;exact ⟨hmem,hpred.1.1,hpred.1.2,hpred.2⟩
   .obtain ⟨run,hrun_m,hrun_ok⟩:=ih _ hchk.2 t htas
    exact ⟨run,fun c hc=> ⟨b.2 c (hrun_m c hc).1,(hrun_m c hc).2⟩,hrun_ok⟩
lemma uCBr (d2 dg d1 dStar:ℕ)(q:2<= d2)(p:d2<=22)(o:d2 % 2=0)(t:2<= dg)(s:dg<= d2)(r:dg % 2=0)(i:dg<= d1)(n:d1<=24)(g:d1<= d2+1\/d1 % 2=0)(d:dStar=max (d2+2) (d1+1)\/(max (d2+2) (d1+1)<dStar/\dStar<=24/\dStar % 2=0))(a:ℚ)(f:((dStar*wY-2:ℕ):ℚ)/(wY:ℚ)<= a)(e:a<= cMax):
  (∃ c∈u6R,c.d2=d2/\c.dg=dg/\c.d1=d1/\ujj c=true /\
   ((c.hasDStar=false/\c.mode=0) \/
    (c.hasDStar=true/\c.dStar=dStar /\
    (c.mode=0\/c.mode=1\/(d2=8/\dg=8/\d1=10/\dStar=11/\c.mode=3)))) /\
   (c.cLoNum:ℚ)/(c.cLoDen:ℚ)<= a/\a<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
 have m:(d2,dg,d1)∈uAXf:=by
  unfold uAXf;rw[List.mem_flatMap];refine ⟨d2,List.mem_map.mpr ⟨d2/2-1,List.mem_range.mpr (by omega),by omega⟩,?_⟩
  rw[List.mem_flatMap]
  refine ⟨dg,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨dg/2-1,List.mem_range.mpr (by omega),by omega⟩,
   by simp;omega⟩,?_⟩
  rw[List.mem_map];refine ⟨d1,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,rfl⟩
  simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq];exact ⟨i,g⟩
 obtain ⟨run,hrun_m,hrun_ok⟩:=uBc2 uAXf u6R uDhb (d2,dg,d1) m;unfold uAac at hrun_ok;dsimp only at hrun_ok
 set m0:ℕ:=max (d2+2) (d1+1)
 have l:m0<= dStar:=by rcases d with rfl | ⟨hgt,_,_⟩<;>omega
 have b:0<wY:=by norm_num[wY]
 have k:((m0*wY-2:ℕ):ℚ)/(wY:ℚ)<= a:=by
  refine le_trans ?_ f;apply div_le_div_of_nonneg_right _ (by exact_mod_cast b.le)
  have:m0*wY-2<= dStar*wY-2:=Nat.sub_le_sub_right (Nat.mul_le_mul_right wY l) 2;exact_mod_cast this
 split_ifs at hrun_ok with hno
 .obtain ⟨c,hc_f,hclo,hchi⟩:=uAEu
   (fun c:T3Cert=> (c.cLoNum,c.cLoDen)) (fun c:T3Cert=> (c.cHiNum,c.cHiDen))
   (m0*wY-2) wY 1979 100 b (by norm_num) _ hno a k e
  have ⟨hc_run,hc_p⟩:=List.mem_filter.mp hc_f;simp only[Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hc_p;have ⟨hc_all,h1,h2,h3⟩:=hrun_m c hc_run;exact ⟨c,hc_all,h1,h2,h3,uAql c hc_all,Or.inl hc_p,hclo,hchi⟩
 .have h:dStar∈uAme m0:=by
   unfold uAme;rcases d with rfl | ⟨hgt,hle,hev⟩
   .exact List.mem_cons_self
   .refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_,by simp;omega⟩)
    exact List.mem_map.mpr ⟨dStar/2,List.mem_range.mpr (by omega),by omega⟩
  have j:=List.all_eq_true.mp hrun_ok dStar h
  obtain ⟨c,hc_f,hclo,hchi⟩:=uAEu
   (fun c:T3Cert=> (c.cLoNum,c.cLoDen)) (fun c:T3Cert=> (c.cHiNum,c.cHiDen))
   (dStar*wY-2) wY 1979 100 b (by norm_num) _ j a f e
  have ⟨hc_run,hc_p⟩:=List.mem_filter.mp hc_f;simp only[Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc_p;have ⟨hc_all,h1,h2,h3⟩:=hrun_m c hc_run;refine ⟨c,hc_all,h1,h2,h3,uAql c hc_all,Or.inr ⟨hc_p.1.1,hc_p.1.2,?_⟩,hclo,hchi⟩;rcases hc_p.2 with (hm0 | hm1) | ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,hm3⟩
  .exact Or.inl hm0
  .exact Or.inr (Or.inl hm1)
  .exact Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,hm3⟩)
