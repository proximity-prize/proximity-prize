import ProximityPrize.SubmissionBinaryLower.OuterLoad72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
theorem Rkz {w W WF s q T H J:ℕ}
  (hw:1<w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AsU:∀ r,k (reg r)=2\/k (reg r)=1/\und.Uu F (x (reg r))=0)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (u:Ajn K w W s q T) (v:Aux K m k s 1 q T H)
  {hE:(K[X])[X]} {bd:ℕ} (CRW:uiU.B1n F (source q T u) hE bd)
  (proper:resultant F (source q T u) 1 s≠0)
  (AjB:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (ABd:∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (m i))
  (Buh:∀ r,∀ l<br r,∀ j,ALw (m (reg r)) (k (reg r)) s<=2*l+j->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->AEG K)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (CWg:∀ r,BW5 (localized (x (ex r)) (y (ex r)) fc)
   ((X:AEG K)^(er r)) (L r) (be r) (ug8.A4t (x (ex r)) (y (ex r)) u)):
  ∃ AkO:Finset K,AkO.card<=Fintype.card R*H/\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H)/\
   (∀ i,Asn (resultant F (source q T u) 1 s) (x i) (y i) (ALw (m i) (k i) s))/\
   ∀ z∉AkO,uiU.Clear x F hE z->∀ P:K[X],P.natDegree<=w->ABm (ZG F z) P=0 ->
    W<2*bd*hE.natDegree+(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0<w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Cjl:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have BSt (i:I):Asn Q (x i) (y i) (ALw (m i) (k i) s):=by
  change Asn (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (A4u q (T-H)) (v i)) (heq ▸ Cjl) (ord i) (ABd i)
  simpa only [G,source,ALw] using p
 have mk (r:R):=uADK.FHg hw0 (x (reg r)) (y (reg r)) fc F heq
   (ord (reg r)) slope inv Uu.le (AsU r)
 obtain ⟨AkO,count,safe⟩:=uADK.AkO F q H height
  (fun r:R=>x (reg r)) (fun r:R=>k (reg r)) Finset.univ
  (fun r _=>uADK.nonzero F _ _ _ (AsA r) (mk r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.ICJ F G (x (reg r)) (y (reg r)) (br r) s J (ALw (m (reg r)) (k (reg r)) s)
   slope.le Gs inv Gi _ AjB (BSt (reg r)) (Buh r)
  rintro ⟨a,h⟩
  exact AsA r (by simp[yN,h])
 have BCL (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 refine ⟨AkO,by simpa only [Finset.card_univ] using count,BCL,BSt,?_⟩
 intro z hz hzE P pd onF load
 let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have pow (i:I):(X-C (x i))^(n i)∣ABm (ZG G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  .simp only[n,ite_eq_left h]
   exact urK.A6W (x i) (y i) z P fc (decode (width q T) u)
    (Ayv (decode (A4u q (T-H)) (v i))) (m i) (ABd i) (heq ▸ onF) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  .simp[d]
  rcases Ya i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  .have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact uADK.AUr F G (x (reg r)) (y (reg r)) z P s (br r) (k (reg r))
    slope.le Gs onF (mk r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  .have dep:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact u9N.GBT (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (BTn r) (CWg r) (heq ▸ onF) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ZG G z) P pd
  (urK.uzR w W G Gw z)
 have Adi:=uiU.SfK x _ n pow hzE (CRW.lift z hzE.ADK P onF) (dG.trans_lt load)
 exact uxP F G 1 s slope.le Gs (by omega) z P onF Adi
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
section
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
theorem M7R {w W WF s q T H J:ℕ}
  (hw:1<w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (AZg:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AsU:∀ r,k (reg r)=2\/k (reg r)=1/\und.Uu F (x (reg r))=0)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (u:Ajn K w W s q T) (v:Aux K m k s 1 q T H)
  {hE:(K[X])[X]} {bd:ℕ} (CRW:uiU.B1n F (source q T u) hE bd)
  (proper:resultant F (source q T u) 1 s≠0)
  (AjB:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (ABd:∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (m i))
  (Buh:∀ r,∀ l<br r,∀ j,ALw (m (reg r)) (k (reg r)) s<=2*l+j->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->AEG K)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (CWg:∀ r,BW5 (localized (x (ex r)) (y (ex r)) fc)
   ((X:AEG K)^(er r)) (L r) (be r) (ug8.A4t (x (ex r)) (y (ex r)) u)):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,uiU.Clear x F hE z->∀ (P:K[X]) (AGy:Finset I),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (x i)=(y i).eval z) ->
    W<2*bd*hE.natDegree+(∑ i,if i∈AGy then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0<w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Cjl:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have BSt (i:I):Asn Q (x i) (y i) (ALw (m i) (k i) s):=by
  change Asn (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (A4u q (T-H)) (v i)) (heq ▸ Cjl) (ord i) (ABd i)
  simpa only [G,source,ALw] using p
 have loc (i:I) (hi:i∈AZg):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
  apply ut1.ICJ F G (x (reg r)) (y (reg r)) (br r) s J (ALw (m (reg r)) (k (reg r)) s)
   slope.le Gs inv Gi _ AjB (BSt (reg r)) (Buh r)
  rintro ⟨a,h⟩
  exact AsA r (by simp[yN,h])
 obtain ⟨AkO,XC,BCL,_,captures⟩:=Rkz hw hs x y reg ex k m b br be er
  Ya fc F heq height irr slope inv Uu ord AsU AsA u v CRW proper AjB ABd Buh L BTn CWg
 obtain ⟨Q',qn,eq⟩:=CRK x AZg depth Q proper loc
 have ln:=Dn2 x AZg depth
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at AjB
  rw[eq,natDegree_mul ln qn] at AjB
  omega
 have weight:Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1)):=by
  have h:Vi Q w<=W+s*(WF-(w-1)):=by
   simpa only [one_mul] using
    uu4 F G w WF W 1 s A5d Gw (by simpa using hwf)
  rw[eq,uwM _ _ _ ln qn,FW5,add_comm] at h
  exact h
 refine ⟨Q',AkO,qn,qp,XC,u8K Q _ Q' proper eq _ BCL,weight,?_,?_⟩
 .intro i
  have hr:=GBe x AZg depth i (y i) Q Q' qn eq
  have ho:ALw (m i) (k i) s<=YJ Q (x i) (y i):=
   (CRI proper _ _ _).mp (BSt i)
  omega
 .intro z hz hzE P AGy pd onF agree load
  have Hen:W<2*bd*hE.natDegree+(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine load.trans_le (Nat.add_le_add_left (Finset.sum_le_sum ?_) _)
   intro i _
   by_cases h:i∈AGy
   .simp only[ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
   .simp only[ite_eq_right h,ite_eq_right (fun e=>h ((agree i).mpr e)),le_refl]
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=captures z hz hzE P pd onF Hen
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (FFA x AZg depth z P)
end
end ProximityPrize.SubmissionBinaryLower.uda
