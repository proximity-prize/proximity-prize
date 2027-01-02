import ProximityPrize.SubmissionBinaryLower.OuterLoad72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
open ucK uck ucz DG ujb
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [Fintype R]
lemma lkq{w W WF s q T H J:ℕ}
  (hw:1< w)(hs:1<=s)
  (x:I↪K)(y:I->K[X])(c:R->I)(M:E->I)
  (k m b:I->ℕ)(br:R->ℕ)(be er:E->ℕ)
  (wh: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\br r=b i)\/(∃ r:E,M r=i/\be r=b i))
  (O:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (A:F=∑ e,cC (O e)*ucS e.1)(height:mixed q F<=H)
  (wm:Irreducible F)(f:F.natDegree=1)(we:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (wi: ∀ i,twOrdGE (localized (x i) (y i) O) (k i))
  (wf:∀ r,k (c r)=2\/k (c r)=1/\und.quartic F (x (c r))=0)
  (V: ∀ r,GU (F.coeff 1) (x (c r))≠0)
  (u:afD K w W s q T)(v:Aux K m k s 1 q T H)
  {hE:(K[X])[X]}{bd:ℕ}(D:uiU.aI3 F (source q T u) hE bd)
  (wl:resultant F (source q T u) 1 s≠0)
  (wj:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (g: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) O*akf (decode (alw q (T-H)) (v i))) (m i))
  (o: ∀ r,∀ l< br r,∀ j,UL (m (c r)) (k (c r)) s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (c r)) (y (c r)) u).coeff j).coeff (2*l)=0)
  (L:E->Nu K)
  (N: ∀ r,(localized (x (M r)) (y (M r)) O).coeff 0=
   (X:Nu K)^(er r)*L r)
  (t: ∀ r,ato (localized (x (M r)) (y (M r)) O)
   ((X:Nu K)^(er r)) (L r) (be r) (ug8.alc (x (M r)) (y (M r)) u)):
  ∃ afx:Finset K,afx.card<=Fintype.card R*H /\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H) /\
   (∀ i,ahY (resultant F (source q T u) 1 s) (x i) (y i) (UL (m i) (k i) s)) /\
   ∀ z∉afx,uiU.a5V x F hE z->∀ P:K[X],P.natDegree<=w->evalContact (ubu F z) P=0 ->
    W<2*bd*hE.natDegree+(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have wb:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI wb u
 have wc:F.coeff 1≠0:=by rw[<-f,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wm.ne_zero
 have U (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[A]
  have p:=u2Y wb hs (x i) (y i) O (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (A ▸ wc) (wi i) (g i)
  simpa only[G,source,UL] using p
 have mk (r:R):=dhc.dGQ wb (x (c r)) (y (c r)) O F A
   (wi (c r)) f we quartic.le (wf r)
 obtain⟨afx,count,safe⟩:=dhc.afx F q H height
  (fun r:R=>x (c r)) (fun r:R=>k (c r)) Finset.univ
  (fun r _=>dhc.nonzero F _ _ _ (V r) (mk r))
 have wn (r:R):C ((X:(Polynomial K)[X])-C (C (x (c r))))^(2*br r)∣Q:=by
  apply ut1.egr F G (x (c r)) (y (c r)) (br r) s J (UL (m (c r)) (k (c r)) s)
   f.le Gs we Gi _ wj (U (c r)) (o r)
  rintro⟨a,h⟩
  exact V r (by simp[GU,h])
 have wk (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=DG.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 refine⟨afx,by simpa only[Finset.card_univ] using count,wk,U,?_⟩
 intro z hz wd P pd B wg
 let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have wo (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  ·simp only[n,ite_eq_left h]
   exact urK.al6 (x i) (y i) z P O (decode (width q T) u)
    (akf (decode (alw q (T-H)) (v i))) (m i) (g i) (A ▸ B) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  ·simp[d]
  rcases wh i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  ·have wa:br r=b (c r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-wa]
   exact dhc.aMR F G (x (c r)) (y (c r)) z P s (br r) (k (c r))
    f.le Gs B (mk r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (wn r)
  ·have wa:be r=b (M r):=dE.trans (congrArg b hr).symm
   rw[<-hr,<-wa]
   exact u9N.cpB (x (M r)) (y (M r)) z P O (decode (width q T) u)
    (er r) (be r) (L r) (N r) (t r) (A ▸ B) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ubu G z) P pd
  (urK.uzR w W G Gw z)
 have S:=uiU.mge x _ n wo wd (D.lift z wd.alW P B) (dG.trans_lt wg)
 exact uxP F G 1 s f.le Gs (by omega) z P B S
end ProximityPrize.SubmissionBinaryLower.MX
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
open ucK uck ucz DG ujb
section
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
lemma hUX{w W WF s q T H J:ℕ}
  (hw:1< w)(hs:1<=s)
  (x:I↪K)(y:I->K[X])(f:R->I)(V:E->I)
  (c:Finset I)(d:ℕ)
  (k m b:I->ℕ)(br:R->ℕ)(be er:E->ℕ)
  (wd: ∀ i∈c,∃ r,f r=i/\br r=d)
  (wm: ∀ i,b i≠0 ->
   (∃ r:R,f r=i/\br r=b i)\/(∃ r:E,V r=i/\be r=b i))
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (we:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wj:Irreducible F)(t:F.natDegree=1)(wi:contactDeriv F=0)
  (N:wdeg w F<=WF)(wo:w-1<=WF)
  (quartic:(F.coeff 1).natDegree=4)
  (wn: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (wk:∀ r,k (f r)=2\/k (f r)=1/\und.quartic F (x (f r))=0)
  (wb: ∀ r,GU (F.coeff 1) (x (f r))≠0)
  (u:afD K w W s q T)(v:Aux K m k s 1 q T H)
  {hE:(K[X])[X]}{bd:ℕ}(O:uiU.aI3 F (source q T u) hE bd)
  (g:resultant F (source q T u) 1 s≠0)
  (B:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (o: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (m i))
  (n: ∀ r,∀ l< br r,∀ j,UL (m (f r)) (k (f r)) s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (f r)) (y (f r)) u).coeff j).coeff (2*l)=0)
  (L:E->Nu K)
  (S: ∀ r,(localized (x (V r)) (y (V r)) fc).coeff 0=
   (X:Nu K)^(er r)*L r)
  (M: ∀ r,ato (localized (x (V r)) (y (V r)) fc)
   ((X:Nu K)^(er r)) (L r) (be r) (ug8.alc (x (V r)) (y (V r)) u)):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*d*c.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=
    Da Q' (x i) (y i)+(if i∈c then 2*d else 0)) /\
   ∀ z∉afx,uiU.a5V x F hE z->∀ (P:K[X])(A:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈A↔P.eval (x i)=(y i).eval z) ->
    W<2*bd*hE.natDegree+(∑ i,if i∈A then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have wh:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI wh u
 have wg:F.coeff 1≠0:=by rw[<-t,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wj.ne_zero
 have wa (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[we]
  have p:=u2Y wh hs (x i) (y i) fc (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (we ▸ wg) (wn i) (o i)
  simpa only[G,source,UL] using p
 have wq (i:I)(hi:i∈c):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*d)∣Q:=by
  obtain⟨r,hr,hb⟩:=wd i hi
  rw[<-hr,<-hb]
  apply ut1.egr F G (x (f r)) (y (f r)) (br r) s J (UL (m (f r)) (k (f r)) s)
   t.le Gs wi Gi _ B (wa (f r)) (n r)
  rintro⟨a,h⟩
  exact wb r (by simp[GU,h])
 obtain⟨afx,Di,zcap,_,captures⟩:=lkq hw hs x y f V k m b br be er
  wm fc F we height wj t wi quartic wn wk wb u v O g B o n L S M
 obtain⟨Q',qn,eq⟩:=a2h x c d Q g wq
 have ln:=bnv x c d
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at B
  rw[eq,natDegree_mul ln qn] at B
  omega
 have U:tG Q' w+2*d*c.card<=W+s*(WF-(w-1)):=by
  have h:tG Q w<=W+s*(WF-(w-1)):=by
   simpa only[one_mul] using
    uu4 F G w WF W 1 s N Gw (by simpa using wo)
  rw[eq,uwM _ _ _ ln qn,b9V,add_comm] at h
  exact h
 refine⟨Q',afx,qn,qp,Di,u8K Q _ Q' g eq _ zcap,U,?_,?_⟩
 ·intro i
  have hr:=cpG x c d i (y i) Q Q' qn eq
  have ho:UL (m i) (k i) s<=Da Q (x i) (y i):=
   (aOZ g _ _ _).mp (wa i)
  omega
 ·intro z hz wp P A pd wr D wl
  have wf:W<2*bd*hE.natDegree+(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine wl.trans_le (Nat.add_le_add_left (Finset.sum_le_sum ?_) _)
   intro i _
   by_cases h:i∈A
   ·simp only[ite_eq_left h,ite_eq_left ((D i).mp h),le_refl]
   ·simp only[ite_eq_right h,ite_eq_right (fun e=>h ((D i).mpr e)),le_refl]
  have wc:BCHKSSubstitutionVanish.triEval Q z P=0:=captures z hz wp P pd wr wf
  rw[eq,uiw.u89] at wc
  exact(mul_eq_zero.mp wc).resolve_left (b0l x c d z P)
