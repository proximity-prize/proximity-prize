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
lemma uBXI {w W WF s q T H J:ℕ}(hw:1< w)(hs:1<= s)(x:I↪K)(y:I-> K[X])(c:R-> I)(ex:E-> I)(k m b:I->ℕ)(g:R->ℕ)(be er:E->ℕ)(ao: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\g r=b i)\/(∃ r:E,ex r=i/\be r=b i))(f:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(t:F=∑ e,cC (f e)*ucS e.1)(height:mixed q F<= H)(ar:Irreducible F)(o:F.natDegree=1)(af:contactDeriv F=0)(quartic:(F.coeff 1).natDegree=4)(ag: ∀ i,twOrdGE (localized (x i) (y i) f) (k i))(an:∀ r,k (c r)=2\/k (c r)=1/\und.quartic F (x (c r))=0)(ae: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(u:Global K w W s q T)(v:Aux K m k s 1 q T H)
  {hE:(K[X])[X]} {bd:ℕ}(aj:uiU.Paid F (source q T u) hE bd)(av:resultant F (source q T u) 1 s≠0)(ap:(resultant F (source q T u) 1 s).natDegree<= J+4*s)(ac: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) f*multiplier (decode (localWidth q (T-H)) (v i))) (m i))(ah: ∀ r,∀ l< g r,∀ j,resultantOrder (m (c r)) (k (c r)) s<=2*l+j->j<= J+4*s ->
   ((ubo.phi F (x (c r)) (y (c r)) u).coeff j).coeff (2*l)=0)(L:E-> Fibre K)(ak: ∀ r,(localized (x (ex r)) (y (ex r)) f).coeff 0=
   (X:Fibre K)^(er r)*L r)(ai: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) f)
   ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card<= Fintype.card R*H /\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<= T+s*H) /\
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) /\
   ∀ z∉excluded,uiU.Clear x F hE z->∀ P:K[X],P.natDegree<= w->evalContact (ubu F z) P=0 ->
    W<2*bd*hE.natDegree+(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u;let Q:=resultant F G 1 s;have ab:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI ab u;have am:F.coeff 1≠0:=by rw[<-o,coeff_natDegree];exact leadingCoeff_ne_zero.mpr ar.ne_zero
 have ad (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _;rw[t]
  have p:=u2Y ab hs (x i) (y i) f (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (t ▸ am) (ag i) (ac i)
  simpa only [G,source,resultantOrder] using p
 have mk (r:R):=uADK.either ab (x (c r)) (y (c r)) f F t
   (ag (c r)) o af quartic.le (an r)
 obtain ⟨excluded,count,safe⟩:=uADK.excluded F q H height
  (fun r:R=>x (c r)) (fun r:R=>k (c r)) Finset.univ
  (fun r _=>uADK.nonzero F _ _ _ (ae r) (mk r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (c r))))^(2*g r)∣Q:=by
  apply ut1.uAUq F G (x (c r)) (y (c r)) (g r) s J (resultantOrder (m (c r)) (k (c r)) s)
   o.le Gs af Gi _ ap (ad (c r)) (ah r)
  rintro ⟨a,h⟩;exact ae r (by simp[evalXAt,h])
 have aq (j a:ℕ):((Q.coeff j).coeff a).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne;simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h;omega
 refine ⟨excluded,by simpa only [Finset.card_univ] using count,aq,ad,?_⟩
 intro z hz hzE P pd onF load;let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have au (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  .simp only[n,ite_eq_left h]
   exact urK.fitted (x i) (y i) z P f (decode (width q T) u)
    (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (ac i) (t ▸ onF) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  .simp[d]
  rcases ao i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  .have aa:g r=b (c r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-aa]
   exact uADK.miss F G (x (c r)) (y (c r)) z P s (g r) (k (c r))
    o.le Gs onF (mk r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  .have aa:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[<-hr,<-aa]
   exact u9N.uATK (x (ex r)) (y (ex r)) z P f (decode (width q T) u)
    (er r) (be r) (L r) (ak r) (ai r) (t ▸ onF) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ubu G z) P pd
  (urK.uzR w W G Gw z)
 have al:=uiU.uD2H x _ n au hzE (aj.lift z hzE.lead P onF) (dG.trans_lt load);exact uxP F G 1 s o.le Gs (by omega) z P onF al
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
lemma uBdn {w W WF s q T H J:ℕ}(hw:1< w)(hs:1<= s)(x:I↪K)(y:I-> K[X])(c:R-> I)(ex:E-> I)(d:Finset I)(depth:ℕ)(k m b:I->ℕ)(g:R->ℕ)(be er:E->ℕ)(ap: ∀ i∈d,∃ r,c r=i/\g r=depth)(av: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\g r=b i)\/(∃ r:E,ex r=i/\be r=b i))(f:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(ab:F=∑ e,cC (f e)*ucS e.1)(height:mixed q F<= H)(aj:Irreducible F)(aa:F.natDegree=1)(ai:contactDeriv F=0)(am:wdeg w F<= WF)(aw:w-1<= WF)(quartic:(F.coeff 1).natDegree=4)(ak: ∀ i,twOrdGE (localized (x i) (y i) f) (k i))(au:∀ r,k (c r)=2\/k (c r)=1/\und.quartic F (x (c r))=0)(af: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(u:Global K w W s q T)(v:Aux K m k s 1 q T H)
  {t:(K[X])[X]} {bd:ℕ}(an:uiU.Paid F (source q T u) t bd)(n:resultant F (source q T u) 1 s≠0)(o:(resultant F (source q T u) 1 s).natDegree<= J+4*s)(ad: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) f*multiplier (decode (localWidth q (T-H)) (v i))) (m i))(ac: ∀ r,∀ l< g r,∀ j,resultantOrder (m (c r)) (k (c r)) s<=2*l+j->j<= J+4*s ->
   ((ubo.phi F (x (c r)) (y (c r)) u).coeff j).coeff (2*l)=0)(L:E-> Fibre K)(ao: ∀ r,(localized (x (ex r)) (y (ex r)) f).coeff 0=
   (X:Fibre K)^(er r)*L r)(al: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) f)
   ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ (Q':BiPoly (Polynomial K))(excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s /\
   excluded.card<= Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q' w+2*depth*d.card<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=
    lineOrd Q' (x i) (y i)+(if i∈d then 2*depth else 0)) /\
   ∀ z∉excluded,uiU.Clear x F t z->∀ (P:K[X])(fits:Finset I),P.natDegree<= w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<2*bd*t.natDegree+(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u;let Q:=resultant F G 1 s;have ah:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI ah u;have ar:F.coeff 1≠0:=by rw[<-aa,coeff_natDegree];exact leadingCoeff_ne_zero.mpr aj.ne_zero
 have ae (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _;rw[ab]
  have p:=u2Y ah hs (x i) (y i) f (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (ab ▸ ar) (ak i) (ad i)
  simpa only [G,source,resultantOrder] using p
 have loc (i:I) (hi:i∈d):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=ap i hi;rw[<-hr,<-hb]
  apply ut1.uAUq F G (x (c r)) (y (c r)) (g r) s J (resultantOrder (m (c r)) (k (c r)) s)
   aa.le Gs ai Gi _ o (ae (c r)) (ac r)
  rintro ⟨a,h⟩;exact af r (by simp[evalXAt,h])
 obtain ⟨excluded,loss,zcap,_,captures⟩:=uBXI hw hs x y c ex k m b g be er
  av f F ab height aj aa ai quartic ak au af u v an n o ad ac L ao al
 obtain ⟨Q',qn,eq⟩:=factored x d depth Q n loc;have ln:=loc_ne x d depth
 have qp:Q'.natDegree<= J+4*s:=by
  change Q.natDegree<= J+4*s at o;rw[eq,natDegree_mul ln qn] at o;omega
 have weight:ubm Q' w+2*depth*d.card<= W+s*(WF-(w-1)):=by
  have h:ubm Q w<= W+s*(WF-(w-1)):=by
   simpa only [one_mul] using
    uu4 F G w WF W 1 s am Gw (by simpa using aw)
  rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h;exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' n eq _ zcap,weight,?_,?_⟩
 .intro i
  have hr:=uAWp x d depth i (y i) Q Q' qn eq
  have ho:resultantOrder (m i) (k i) s<= lineOrd Q (x i) (y i):=
   (ordGE_iff n _ _ _).mp (ae i)
  omega
 .intro z hz hzE P fits pd onF agree load
  have aq:W<2*bd*t.natDegree+(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine load.trans_le (Nat.add_le_add_left (Finset.sum_le_sum ?_) _);intro i _
   by_cases h:i∈fits
   .simp only[ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
   .simp only[ite_eq_right h,ite_eq_right (fun e=> h ((agree i).mpr e)),le_refl]
  have ag:BCHKSSubstitutionVanish.triEval Q z P=0:=captures z hz hzE P pd onF aq;rw[eq,uiw.u89] at ag;exact (mul_eq_zero.mp ag).resolve_left (curve_ne x d depth z P)
end
end ProximityPrize.SubmissionBinaryLower.uda
