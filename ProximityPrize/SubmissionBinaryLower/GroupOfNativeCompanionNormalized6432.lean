import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
set_option Elab.async false
set_option linter.all false
section UnitGroupOfGradedShearCapture6407
section
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T
open BE hiding grade
open scoped BigOperators Classical
set_option maxHeartbeats 1800000
abbrev bYp (w W s q T d:ℕ):=
 {i:aCU w W s q T // grade i.1.val=d}
variable {K:Type*} [Field K]
noncomputable def extend (w W s q T d:ℕ):
  (bYp w W s q T d-> K)→ₗ[K](aCU w W s q T-> K) where
 toFun u i:=if h:grade i.1.val=d then u ⟨i,h⟩ else 0
 map_add' u v:=by
  funext i
  let pos:=grade i.1.val=d
  change (if h:pos then (u+v) ⟨i,h⟩ else 0) =
   (if h:pos then u ⟨i,h⟩ else 0)+(if h:pos then v ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
 map_smul' a u:=by
  funext i
  let pos:=grade i.1.val=d
  change (if h:pos then (a • u) ⟨i,h⟩ else 0) =
   a • (if h:pos then u ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
noncomputable def restrict (w W s q T d:ℕ):
  (aCU w W s q T-> K)→ₗ[K](bYp w W s q T d-> K) where
 toFun u i:=u i.val
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma djI (w W s q T d:ℕ) (u:bYp w W s q T d-> K):
  restrict w W s q T d (extend w W s q T d u)=u:=by
 funext ⟨i,hi⟩
 change (if h:grade i.1.val=d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩
 rw[dif_pos hi]
private lemma fln {w W s q T d:ℕ} (u:bYp w W s q T d-> K)
  (e:KerDIdx w W s) (h:¬grade e.val=d):
  decode (width q T) (extend w W s q T d u) e=0:=by
 unfold decode
 have a:(fun t:Fin (width q T e)=>extend w W s q T d u ⟨e,t⟩)=0:=by
  funext i
  change (if hi:grade e.val=d then u ⟨⟨e,i⟩,hi⟩ else 0)=0
  rw[dif_neg h]
 rw[a,map_zero]
 rfl
private lemma lhW {R:Type*} [CommRing R] (e:ℕ×ℕ×ℕ×ℕ) (c:e.2.1<2):
  avb (grade e) (ucS (A:=R) e):=by
 rcases e with ⟨k,r,b,a⟩
 change r<2 at c
 intro l j h
 apply Polynomial.ext
 intro i
 rw[fnU k r b a c,coeff_zero]
 change l+j≠2*b+r+k at h
 by_cases g:r=0
 ·rw[if_pos g]
  have e:¬ (l=k/\j=2*b/\i=2*a):=by
   rintro⟨f,d,_⟩
   omega
  rw[if_neg e]
 ·rw[if_neg g]
  have m:r=1:=by omega
  have e:¬ ((l=k/\j=2*b+1/\i=2*a) \/
    (l=k+1/\j=2*b/\i=2*a+1)):=by
   rintro(⟨f,d,_⟩|⟨f,d,_⟩)<;>omega
  rw[if_neg e]
lemma hIJ {w W s q T d:ℕ} (b:0< w) (u:bYp w W s q T d-> K):
  avb d (source q T (extend w W s q T d u)):=by
 intro k j a
 unfold source
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro e _
 by_cases h:grade e.val=d
 ·simp only[cC,coeff_C_mul]
  have r:=((uew _ _ _ b _ _ _ _).mp e.property).1
  rw[lhW e.val r k j (fun g=>a (g.trans h)),mul_zero]
 ·rw[fln u e h]
  simp[cC]
lemma mGL [CharP K 2] {w W s q T d:ℕ} (h:0< w)
  (P:ContactPoly (Polynomial K)) (b:contactDeriv P=0) (sp:P.natDegree<=s)
  (k:wdeg w P<=W) (a:mixed q P<=T) (l:avb d P):
  ∃ u:bYp w W s q T d-> K,source q T (extend w W s q T d u)=P:=by
 obtain⟨v,g⟩:=eh2 h P b sp k a
 let u:=restrict w W s q T d v
 have e:extend w W s q T d u=v:=by
  funext i
  change (if f:grade i.1.val=d then v i else 0)=v i
  split_ifs with f
  ·rfl
  ·have j:=u5N h v
   rw[g] at j
   rw[<-congrFun j i]
   unfold uf8.read coord
   have c:i.1.val.1+(2*i.1.val.2.2.1+i.1.val.2.1)≠d:=by
    unfold grade at f
    omega
   have e:=l i.1.val.1 _ c
   rw[e]
   simp
 exact⟨u,by rw[e];exact g⟩
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial ubi ubw
open uck uf8 ucK BE
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K=>ContactPoly (Polynomial K)
local notation "R" K=>Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
abbrev bie (w W s q T J t h:ℕ):=
 {d:Fin (W+1) // tax w t J d.val<=W/\jS J d.val<=s/\jS J d.val*(q+h)<=T}
abbrev SU (w W s q T J t h:ℕ):=
 (d:bie w W s q T J t h) ×
  bYp w (W-tax w t J d.val.val) (s-jS J d.val.val) q
   (T-jS J d.val.val*(q+h)) (d.val.val-jS J d.val.val)
noncomputable def mmm (w W s q T:ℕ):
  (uf8.aCU w W s q T-> K) →ₗ[K] CP K where
 toFun:=source q T
 map_add':=cbY
 map_smul' b u:=by rw[cMh,Algebra.smul_def];rfl
noncomputable def aUE (a:R K) (w W s q T J:ℕ)
  (u:SU w W s q T J a.natDegree (TS a)-> K)
  (d:bie w W s q T J a.natDegree (TS a)):CP K:=
 source q (T-jS J d.val.val*(q+TS a))
  (extend w (W-tax w a.natDegree J d.val.val) (s-jS J d.val.val) q
   (T-jS J d.val.val*(q+TS a)) (d.val.val-jS J d.val.val) (fun i=>u ⟨d,i⟩))
noncomputable def aLk (a:R K) (w W s q T J:ℕ):
  (SU w W s q T J a.natDegree (TS a)-> K) →ₗ[K] CP K where
 toFun u:= ∑ d:bie w W s q T J a.natDegree (TS a),
  apj a a.derivative^(jS J d.val.val)*aUE a w W s q T J u d
 map_add' u v:=by
  change (∑ d,apj a a.derivative^jS J d.val.val*aUE a w W s q T J (u+v) d) =
   (∑ d,apj a a.derivative^jS J d.val.val*aUE a w W s q T J u d)+
   (∑ d,apj a a.derivative^jS J d.val.val*aUE a w W s q T J v d)
  rw[<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold aUE
  rw[show (fun i=>(u+v) ⟨d,i⟩)=(fun i=>u ⟨d,i⟩)+(fun i=>v ⟨d,i⟩) from rfl,
   map_add,cbY,mul_add]
 map_smul' b u:=by
  change (∑ d,apj a a.derivative^jS J d.val.val*aUE a w W s q T J (b • u) d)=
   b • (∑ d,apj a a.derivative^jS J d.val.val*aUE a w W s q T J u d)
  rw[Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold aUE
  rw[show (fun i=>(b • u) ⟨d,i⟩)=b • (fun i=>u ⟨d,i⟩) from rfl,
   map_smul]
  rw[show source q _ (b • _)=b • source q _ _ from (mmm _ _ _ _ _).map_smul b _]
  exact mul_smul_comm _ _ _
lemma cP9 (a:R K) (w W s q T J:ℕ) (c:0< w)
  (u:SU w W s q T J a.natDegree (TS a)-> K)
  (d:bie w W s q T J a.natDegree (TS a)):
  avb d.val.val
   (apj a a.derivative^(jS J d.val.val)*aUE a w W s q T J u d):=by
 have b:=hIJ c (fun i=>u ⟨d,i⟩)
 have h:=u7S (ftd (hBP a a.derivative)
  (jS J d.val.val)) b
 simp only[Nat.mul_one] at h
 rw[show jS J d.val.val+(d.val.val-jS J d.val.val)=d.val.val from by unfold jS;omega] at h
 exact h
lemma hNE (a:R K) (w W s q T J:ℕ) (b:0< w)
  (u:SU w W s q T J a.natDegree (TS a)-> K)
  (d:bie w W s q T J a.natDegree (TS a)):
  aGD d.val.val (aLk a w W s q T J u) =
   apj a a.derivative^(jS J d.val.val)*aUE a w W s q T J u d:=by
 change aGD d.val.val (∑ d':bie w W s q T J a.natDegree (TS a),
  apj a a.derivative^jS J d'.val.val*aUE a w W s q T J u d')=_
 rw[fuB,Finset.sum_eq_single d]
 ·exact egD (cP9 a w W s q T J b u d)
 ·intro e _ c
  rw[egC (cP9 a w W s q T J b u e),if_neg]
  exact fun h=>c (Subtype.ext (Fin.ext h.symm))
 ·simp
lemma dsi {a:R K} (k:a≠0) (w W s q T J:ℕ) (f:0< w):
  Function.Injective (aLk a w W s q T J):=by
 have g:=diU (b:=a.derivative) k
 have m:apj a a.derivative≠0:=by
  intro z
  rw[z,natDegree_zero] at g
  contradiction
 intro u v l
 funext ⟨d,i⟩
 have e:=congrArg (aGD d.val.val) l
 rw[hNE a w W s q T J f u d,hNE a w W s q T J f v d] at e
 have j:=mul_left_cancel₀ (pow_ne_zero _ m) e
 unfold aUE at j
 have c:=congrArg (uf8.read w
  (W-tax w a.natDegree J d.val.val) (s-jS J d.val.val) q
  (T-jS J d.val.val*(q+TS a))) j
 rw[u5N f,u5N f] at c
 have h:=congrArg (restrict (K:=K) w (W-tax w a.natDegree J d.val.val)
  (s-jS J d.val.val) q (T-jS J d.val.val*(q+TS a))
  (d.val.val-jS J d.val.val)) c
 rw[djI,djI] at h
 exact congrFun h i
lemma ejt {a:R K} (n:a≠0) (m:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (r:1< w) (P:CP K) (l:contactDeriv P=0)
  (A:wdeg w P<=W) (y:P.natDegree<=s) (x:mixed q P<=T)
  (cap:(alI (ajt a) P).natDegree<=J):
  ∃ u,aLk a w W s q T J u=P:=by
 obtain⟨Q,b,f⟩:=lWy n m w W s q T J r l A y x cap
 have j (d:bie w W s q T J a.natDegree (TS a)):
   ∃ u:bYp w (W-tax w a.natDegree J d.val.val) (s-jS J d.val.val) q
     (T-jS J d.val.val*(q+TS a)) (d.val.val-jS J d.val.val)-> K,
    source q (T-jS J d.val.val*(q+TS a)) (extend _ _ _ _ _ _ u)=Q d.val.val:=by
  obtain⟨h,z,s,w,t,_,_⟩:=b d.val.val (Nat.lt_succ_iff.mp d.val.isLt)
  exact mGL (by omega) _ z s w t h
 choose u eu using j
 refine⟨fun d=>u d.1 d.2,?_⟩
 let g (d:Fin (W+1)):=apj a a.derivative^(jS J d.val)*Q d.val
 have e:aLk a w W s q T J (fun d=>u d.1 d.2)=
   ∑ d:bie w W s q T J a.natDegree (TS a),g d.val:=by
  change (∑ d,apj a a.derivative^jS J d.val.val*
    aUE a w W s q T J (fun d=>u d.1 d.2) d)=_
  apply Finset.sum_congr rfl
  intro d _
  unfold aUE g
  rw[eu d]
 rw[e]
 have k:=Fintype.sum_of_injective
  (Subtype.val:bie w W s q T J a.natDegree (TS a)-> Fin (W+1))
  Subtype.val_injective (fun d=>g d.val) g (fun d o=>by
   have v:Q d.val=0:=by
    by_contra p
    have c:=(b d.val (Nat.lt_succ_iff.mp d.isLt)).2.2.2.2.2.1 p
    exact o ⟨⟨d,c⟩,rfl⟩
   simp[g,v]) (fun _=>rfl)
 rw[k]
 change (∑ d:Fin (W+1),apj a a.derivative^(jS J d.val)*Q d.val)=P
 rw[Fin.sum_univ_eq_sum_range (fun d=>apj a a.derivative^(jS J d)*Q d)]
 exact f
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial ubi ubw
open uck uf8 ucK BE
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K=>ContactPoly (Polynomial K)
local notation "R" K=>Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
private lemma cvJ {a:R K} (c:a≠0):apj a a.derivative≠0:=by
 intro z
 have h:=diU (b:=a.derivative) c
 rw[z,natDegree_zero] at h
 contradiction
lemma mfx {a:R K} (c:a≠0) (w:ℕ) (d:1<=w) (n:ℕ):
  wdeg w (apj a a.derivative^n)=n*(w-1+a.natDegree):=by
 have b:=cvJ c
 induction n with
 | zero =>
  simp only[pow_zero,zero_mul]
  apply Nat.eq_zero_of_le_zero
  apply(ug4 _ _ _).mpr
  intro k j i h
  have o:k=0:=by by_contra l;simp[coeff_one,l] at h
  subst k
  have m:j=0:=by by_contra g;simp[coeff_one,g] at h
  subst j
  have e:i=0:=by by_contra f;simp[coeff_one,f] at h
  simp[e]
 | succ n ih =>
  rw[pow_succ,wdeg_mul w (pow_ne_zero _ b) b,ih,hzP w d c,Nat.succ_mul]
lemma l3g {a:R K} (d:a≠0) (q n:ℕ):
  mixed q (apj a a.derivative^n)=n*(q+TS a):=by
 have c:=cvJ d
 induction n with
 | zero =>
  simp only[pow_zero,zero_mul]
  apply Nat.eq_zero_of_le_zero
  apply(ujW _ _ _).mpr
  intro k j i b
  have m:k=0:=by by_contra g;simp[coeff_one,g] at b
  subst k
  have l:j=0:=by by_contra f;simp[coeff_one,f] at b
  subst j
  have h:i=0:=by by_contra e;simp[coeff_one,e] at b
  subst i
  simp
 | succ n ih=>rw[pow_succ,bOI q (pow_ne_zero _ c) c,ih,hzO q d,Nat.succ_mul]
lemma u4c {a:R K} (m:a≠0) (z:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (H:1< w)
  (u:SU w W s q T J a.natDegree (TS a)-> K):
  let P:=aLk a w W s q T J u
  contactDeriv P=0/\P.natDegree<=s/\wdeg w P<=W/\mixed q P<=T /\
   (alI (ajt a) P).natDegree<=J:=by
 let D:=bie w W s q T J a.natDegree (TS a)
 let c (d:D):CP K:=apj a a.derivative^jS J d.val.val
 let Q (d:D):CP K:=aUE a w W s q T J u d
 let f (d:D):=c d*Q d
 have g (d:D):contactDeriv (f d)=0/\(f d).natDegree<=s /\
    wdeg w (f d)<=W/\mixed q (f d)<=T:=by
  obtain⟨x,M,O,N⟩:=unI (show 0< w by omega)
   (extend w (W-tax w a.natDegree J d.val.val) (s-jS J d.val.val) q
    (T-jS J d.val.val*(q+TS a)) (d.val.val-jS J d.val.val) (fun i=>u ⟨d,i⟩))
  change contactDeriv (Q d)=0 at x
  change (Q d).natDegree<=_ at M
  change wdeg w (Q d)<=_ at O
  change mixed q (Q d)<=_ at N
  have B:contactDeriv (c d)=0:=co4 _ _ (hzM a)
  have y:c d≠0:=pow_ne_zero _ (cvJ m)
  have U:(c d).natDegree=jS J d.val.val:=by
   unfold c
   rw[natDegree_pow,diU (b:=a.derivative) m,mul_one]
  have t:wdeg w (c d)=tax w a.natDegree J d.val.val:=
   mfx m w H.le _
  have S:mixed q (c d)=jS J d.val.val*(q+TS a):=
   l3g m q _
  obtain⟨C,V,tt⟩:=d.property
  refine⟨by simp[f,urS,B,x],natDegree_mul_le.trans (by omega),?_,?_⟩
  ·by_cases zero:Q d=0
   ·simp[f,zero,wdeg]
   ·unfold f
    rw[wdeg_mul _ y zero,t]
    omega
  ·by_cases zero:Q d=0
   ·apply(ujW _ _ _).mpr
    simp[f,zero]
   ·unfold f
    rw[bOI _ y zero,S]
    omega
 have r (d:D):∀ k,
   ((shift (ajt a) (baseChange (F:=FractionRing (R K)) (f d))).coeff k).natDegree<=J:=by
  have n:=cP9 a w W s q T J (by omega) u d
  change avb d.val.val (f d) at n
  apply(uAz0
   (efC (efA (F:=FractionRing (R K)) n) (ajt a))).mpr
  rw[hHu,hHp]
  apply(hO2 (F:=FractionRing (R K)) m z _ _).mp
  change line a a.derivative^jS J d.val.val∣aTl (c d*Q d)
  unfold c
  rw[map_mul,map_pow,hHt]
  exact dvd_mul_right _ _
 change contactDeriv (∑ d:D,f d)=0/\(∑ d:D,f d).natDegree<=s /\
   wdeg w (∑ d:D,f d)<=W/\mixed q (∑ d:D,f d)<=T /\
   (alI (ajt a) (∑ d:D,f d)).natDegree<=J
 refine⟨?_,natDegree_sum_le_of_forall_le _ _ (fun d _=>(g d).2.1),?_,?_,?_⟩
 ·have e (A:Finset D):contactDeriv (∑ d∈A,f d)=0:=by
   induction A using Finset.induction_on with
   | empty=>simp[contactDeriv]
   | insert d A h ih=>rw[Finset.sum_insert h,u37,(g d).1,ih,zero_add]
  exact e _
 ·apply(ug4 _ _ _).mpr
  intro k j i o
  simp only[finsetSum_coeff] at o
  obtain⟨d,_,p⟩:=Finset.exists_ne_zero_of_sum_ne_zero o
  exact(ug4 _ _ _).mp (g d).2.2.1 k j i p
 ·apply(ujW _ _ _).mpr
  intro k j i o
  simp only[finsetSum_coeff] at o
  obtain⟨d,_,p⟩:=Finset.exists_ne_zero_of_sum_ne_zero o
  have h:=(ujW _ _ _).mp (g d).2.2.2 k j i p
  simp only[finsetSum_coeff]
  have l:(∑ e:D,(((f e).coeff k).coeff j).coeff i).natDegree<=T-q*(j+k):=by
   apply natDegree_sum_le_of_forall_le
   intro e _
   by_cases v:(((f e).coeff k).coeff j).coeff i=0
   ·rw[v,natDegree_zero]
    exact Nat.zero_le _
   ·have:=(ujW _ _ _).mp (g e).2.2.2 k j i v
    omega
  omega
 ·apply(u97 _ _ _).mpr
  intro k
  rw[map_sum,map_sum,finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun d _=>r d k
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T BE
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K=>ContactPoly (Polynomial K)
local notation "R" K=>Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def cQI (a:R K) (w W s q T J:ℕ) (F:CP K):
  Submodule K (SU w W s q T J a.natDegree (TS a)-> K):=
 (LinearMap.range (LinearMap.mulLeft K F)).comap (aLk a w W s q T J)
lemma hUU (a:R K) (F G:CP K):
  alI (ajt a) (F*G)=
   alI (ajt a) F*alI (ajt a) G:=by
 unfold alI
 simp only[map_mul]
lemma eja (a:R K) {F:CP K} (h:F≠0):
  alI (ajt a) F≠0:=by
 intro g
 apply h
 have c:Polynomial.Bivariate.swap
   (shift (ajt a) (baseChange (F:=FractionRing (R K)) F))=0:=g
 have b:shift (ajt a) (baseChange (F:=FractionRing (R K)) F)=0:=
  Polynomial.Bivariate.swap.injective (c.trans (map_zero _).symm)
 have d:baseChange (F:=FractionRing (R K)) F=0:=
  (taylorEquiv (C (ajt a)*Polynomial.X)).injective
   (b.trans (map_zero _).symm)
 ext k j
 have e:=congrArg (fun P=>P.coeff k) d
 rw[eqk,coeff_zero] at e
 have f:F.coeff k=0:=(Polynomial.map_injective
  (algebraMap (R K) (FractionRing (R K)))
  (IsFractionRing.injective (R K) (FractionRing (R K)))) (by simpa using e)
 simp[f]
attribute [local irreducible] aLk alI
lemma bWS {a:R K} (p:a≠0) (B:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (P:1< w) (F:CP K)
  (m:F≠0) (y:F.natDegree=1) (x:contactDeriv F=0)
  (cap:(alI (ajt a) F).natDegree=4):
  ∃ f:cQI a w W s q T J F→ₗ[K]
    (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (TS a)-> K),
   Function.Injective f:=by
 let k:=cQI a w W s q T J F
 let b:=aLk a w W s q T J
 let d:=LinearMap.mulLeft K F
 have Q:Function.Injective d:=fun _ _ e=>mul_left_cancel₀ m e
 let j:k→ₗ[K]LinearMap.range d:=
  LinearMap.codRestrict (LinearMap.range d) (b.comp k.subtype) fun u=>u.property
 let H:k→ₗ[K]CP K:=(LinearEquiv.ofInjective d Q).symm.toLinearMap.comp j
 have e (u:k):b u.val=F*H u:=by
  have h:=(LinearEquiv.ofInjective d Q).apply_symm_apply (j u)
  exact(congrArg Subtype.val h).symm
 let n:=aLk a w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4)
 have C:Function.Injective n:=dsi p w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) (by omega)
 have z (u:k):H u∈LinearMap.range n:=by
  by_cases o:H u=0
  ·rw[o]
   exact Submodule.zero_mem _
  obtain⟨r,M,N,D,O⟩:=u4c p B w W s q T J P u.val
  change contactDeriv (b u.val)=0 at r
  change (b u.val).natDegree<=s at M
  change wdeg w (b u.val)<=W at N
  change mixed q (b u.val)<=T at D
  change (alI (ajt a) (b u.val)).natDegree<=J at O
  rw[e u,urS,x,zero_mul,zero_add] at r
  rw[e u,natDegree_mul m o,y] at M
  rw[e u,wdeg_mul _ m o] at N
  rw[e u,bOI _ m o] at D
  rw[e u,hUU,
   natDegree_mul (eja a m) (eja a o),cap] at O
  obtain⟨v,S⟩:=ejt p B w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) P (H u)
   ((mul_eq_zero.mp r).resolve_left m) (by omega) (by omega) (by omega) (by omega)
  exact⟨v,S⟩
 let c:=LinearMap.codRestrict (LinearMap.range n) H z
 let l:=(LinearEquiv.ofInjective n C).symm.toLinearMap
 refine⟨l.comp c,?_⟩
 intro u v h
 change l (c u)=l (c v) at h
 have t:c u=c v:=(LinearEquiv.ofInjective n C).symm.injective h
 have g:H u=H v:=congrArg Subtype.val t
 have A:b u.val=b v.val:=by rw[e u,e v,g]
 have U:Function.Injective b:=dsi p w W s q T J (by omega)
 exact Subtype.ext (U A)
lemma bWT {a:R K} (m:a≠0) (o:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (v:1< w) (F:CP K)
  (g:Irreducible F) (d:Irreducible (adY F))
  (k:F.natDegree=1) (j:contactDeriv F=0)
  (u:SU w W s q T J a.natDegree (TS a)-> K)
  (b:u∉cQI a w W s q T J F):
  resultant F (aLk a w W s q T J u) 1 s≠0:=by
 let G:=aLk a w W s q T J u
 have l:=dsi m w W s q T J (by omega)
 have f:G≠0:=by
  intro e
  have x:u=0:=l (e.trans (map_zero _).symm)
  exact b (x ▸ Submodule.zero_mem _)
 obtain⟨p,n,t,r,_⟩:=u4c m o w W s q T J v u
 apply cL7 F G 1 s d k (by decide) n f
 rintro⟨c,h⟩
 obtain⟨P,e,_,_,_,_⟩:=fnm g (by omega) f j p q T w W s n t r ⟨c,h⟩
 exact b ⟨P,e.symm⟩
end ProximityPrize.SubmissionBinaryLower.LG
end
namespace ProximityPrize.SubmissionBinaryLower.lff
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH DG ujb
open dgZ Fa
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
local notation (priority:=high) "X" => Polynomial.X
section
end
section
end
end ProximityPrize.SubmissionBinaryLower.lff
namespace ProximityPrize.SubmissionBinaryLower.KW
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH DG ujb
open Fa
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
local notation (priority:=high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.KW
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH DG ujb
open Fa
open scoped BigOperators Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
end ProximityPrize.SubmissionBinaryLower.LG
end
end UnitGroupOfGradedShearCapture6407
section UnitGroupOfNativeCompanionInfinity6434
section
namespace ProximityPrize.SubmissionBinaryLower.LG
section
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH DG ujb sY
open Fa
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
local notation "CP" K=>ContactPoly (Polynomial K)
local notation "R" K=>Polynomial (Polynomial K)
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
noncomputable def izZ (w W s q T:ℕ):(CP K)→ₗ[K]afD K w W s q T where
 toFun:=uf8.read w W s q T
 map_add' _ _:=by funext i;simp[uf8.read,coord]
 map_smul' _ _:=by funext i;simp[uf8.read,coord,Polynomial.coeff_smul]
noncomputable def aon (a:R K) (w W s q T J:ℕ):
  (SU w W s q T J a.natDegree (TS a)-> K) →ₗ[K] afD K w W s q T:=
 (izZ w W s q T).comp (aLk a w W s q T J)
attribute [local irreducible] aLk
lemma u8S {a:R K} (c:a≠0) (b:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (j:1< w)
  (u:SU w W s q T J a.natDegree (TS a)-> K):
  source q T (aon a w W s q T J u)=aLk a w W s q T J u:=by
 obtain⟨d,g,h,f,_⟩:=u4c c b w W s q T J j u
 obtain⟨v,e⟩:=eh2 (by omega:0< w) _ d g h f
 change source q T (uf8.read w W s q T
  (aLk a w W s q T J u))=_
 rw[<-e,u5N (by omega)]
attribute [local irreducible] aon
end
section
open Polynomial ubi ubw uck uf8
open ucK Sc ug8 BE
open LA
open scoped BigOperators
variable {K:Type} [Field K] [CharP K 2]
lemma fxD (a:K[X][X]) (w W s q T J:ℕ) (b:0< w)
  (u:SU w W s q T J a.natDegree (TS a)-> K)
  (k j:ℕ) (c:J+s< j):((aLk a w W s q T J u).coeff k).coeff j=0:=by
 change ((∑ d:bie w W s q T J a.natDegree (TS a),
  apj a a.derivative^jS J d.val.val*aUE a w W s q T J u d).coeff k).coeff j=0
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro d _
 apply cP9 a w W s q T J b u d k j
 have h:=d.property.2.1
 unfold jS at h
 omega
lemma iaJ {a:K[X][X]} (g:a≠0) (f:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ} (l:1< w) (x:K) (y:K[X]) (m:y.natDegree<=q)
  (u:SU w W s q T J a.natDegree (TS a)-> K) (j:ℕ):
  Pl ((alc x y (aon a w W s q T J u)).coeff j) (s+3*j) (J+s) T:=by
 let v:=aon a w W s q T J u
 have c:0< w:=by omega
 have h:=ukd.sum (J:=J+s) (T:=T) x y q m c (decode (width q T) v)
 have n (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T:=by
  have d:=u0F (fun e:KerDIdx w W s=>q*uck.grade e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*uck.grade e.1<=T at d
  have p:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  unfold uck.grade at d
  omega
 have o (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   2*e.1.2.2.1+e.1.2.1<=J+s:=by
  have b:coord (aLk a w W s q T J u) e=decode (width q T) v e:=by
   rw[<-u8S g f w W s q T J l u]
   change coord (∑ e',cC (decode (width q T) v e')*ucS e'.1) e=_
   exact coord_sum c _ _
  by_contra! k
  apply hn
  rw[<-b]
  unfold coord
  rw[fxD a w W s q T J c u _ _ k,coeff_zero]
 exact(h n o j).mono (by omega) le_rfl le_rfl
end
end ProximityPrize.SubmissionBinaryLower.LG
section
namespace ProximityPrize.SubmissionBinaryLower.KW
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
noncomputable abbrev bGG (B:Type*) (s m b J T H:ℕ):=
 iUL Empty B s m b J T H
end ProximityPrize.SubmissionBinaryLower.KW
end
section
namespace ProximityPrize.SubmissionBinaryLower.lfc
open Polynomial ubi ubw ucq
open uck uf8 ucz ucK DG
open LA flY uf4 flZ
open und ujb ut1 Fa urJ
open KW Fe.Gl umc up3
open scoped BigOperators Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I] [DecidableEq I]
end ProximityPrize.SubmissionBinaryLower.lfc
end
section
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW (bGG)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
abbrev alu (B:Type*) (s JB T H:ℕ) (b a:B->ℕ):=
 Σ i:B,Σ j:Fin (b i),↥(bHG s JB T H (a i) j.val)
abbrev akd (B:Type*) (s JB T H:ℕ) (a:B->ℕ):=
 Σ i:B,Σ j:Fin (a i),↥(bHm s JB T H j.val)
lemma nTT {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<=s) (hH:H<=T) (ws:W/(w-1)<=JB\/J+s<=JB)
  (x:I-> K) (y:I-> K[X]) (hy:∀ i,(y i).natDegree<=q)
  (n f:I->ℕ) (P:R-> I) (N:B-> I) (m k:R->ℕ) (c:B->ℕ)
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (wo:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (wg:Irreducible F) (wb:F.natDegree=1) (wq:contactDeriv F=0)
  (wi:Irreducible (adY F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wm:∀ j,(F.coeff j).natDegree<=5)
  (wu:∀ i,twOrdGE (localized (x i) (y i) fc) (n i))
  (wa:∀ i,∃ a b,a+b=n i/\acO (localized (x i) (y i) fc) a b≠0)
  (a L:B-> Nu K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (wn:∀ i,L i≠0)
  (ha:∀ i,Pl (a i) 0 5 0) (hL:∀ i,Pl (L i) 0 (db i) H)
  (wc:(∑ i,Fintype.card (FC (f i) s q T))+
    (∑ r,Fintype.card (DG.acV (k r) s (m r) J (T+s*H)))+
    Fintype.card (akd B s JB T H c)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (f i-n i) (s-1) q (T-H)))+
    Fintype.card (alu B s JB T H c db)):
  ∃ (u:afD K w W s q T) (v:Aux K f n s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (f i)) /\
   (∀ r:R,∀ l< m r,∀ j,2*k r+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (P r)) (y (P r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (N r)) (y (N r)) fc) (a r) (L r) (c r)
    (alc (x (N r)) (y (N r)) u)):=by
 classical
 let U:=SU w W s q T J d.natDegree (TS d)-> K
 let V:=Aux K f n s 1 q T H
 let C:=alu B s JB T H c db-> K
 let bx:=x ∘ N
 let S:=y ∘ N
 let bf (r:B):=localized (bx r) (S r) fc
 let wk:(U×V)→ₗ[K](afD K w W s q T×V):=
  ((aon d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let o:=(aon d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let O:=(primary f n x y fc).comp
  (wk.comp (LinearMap.fst K (U×V) C))
 let A:((U×V)×C)→ₗ[K]((r:R)-> DG.acV (k r) s (m r) J (T+s*H)-> K):=
  LinearMap.pi (fun i =>
   (DG.equations F (x (P i)) (y (P i)) (k i) (m i) J (T+s*H)).comp o)
 let D (i:B):C→ₗ[K] bEZ K s JB T H (db i) (c i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let Q (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (c i):=
  (ug8.aiJ (bf i) (a i) (L i) (alc (bx i) (S i))).comp
   (o.prod ((D i).comp (LinearMap.snd K (U×V) C)))
 let M:((U×V)×C)→ₗ[K](akd B s JB T H c-> K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (Q r.1))
 let wh:=O.prod (A.prod M)
 have bz (uvz:(U×V)×C) (h:M uvz=0) (i:B):Q i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let wr:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have wj:0< w:=by omega
 have wp:=wo ▸ height
 have hf r j:Pl ((bf r).coeff (j+1)) (3*(j+1)) 5 H:=
  dtN (by omega) _ _ (hy (N r)) fc F wo height wm j
 have wf:∀ u,wh u=0->wr u=0->u=0:=by
  rintro⟨⟨u,v⟩,z⟩ eq eu
  have p:primary f n x y fc (aon d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:aon d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=brp f n x y fc wj hs hH hy wp wu wa
   (aon d w W s q T J u,v) p uu
  have ez:M ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (S i)
   have e:o ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.aiJ (bf i) (a i) (L i) g
    (o ((u,v),z),D i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Pl ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact(awo _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.ej0 (bf i) (a i) (L i) g (0,D i z)
    hH (hd i) (wn i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K f s q T ×
    (((r:R)-> DG.acV (k r) s (m r) J (T+s*H)-> K)×(akd B s JB T H c-> K)))+
    Module.finrank K (SU w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (TS d)-> K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using wc
 obtain⟨co,wt⟩:=bWS dn dp w W s q T J hw F wg.ne_zero wb wq cap
 obtain⟨⟨⟨u,v⟩,z⟩,zero,wd⟩:=caF wh wr _ co wt wf sz
 let U':=aon d w W s q T J u
 have hp:primary f n x y fc (U',v)=0:=congrArg Prod.fst zero
 have we:=bWT dn dp w W s q T J hw F wg wi wb wq u wd
 have wl:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine⟨U',v,r.symm ▸ we,r.symm ▸ wl,?_,?_,?_⟩
 ·exact uyy f n x y fc wj hs hH hy wp (U',v) hp
 ·have er:A ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:DG.equations F (x (P i)) (y (P i)) (k i) (m i) J (T+s*H) U'=0:=
   congrFun er i
  exact DG.dti F (x (P i)) (y (P i)) (k i) (m i) J H wj
   (hy (P i)) height U' eo l j hl lo hi
 ·have eb:M ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (S i)
  change ug8.aiJ (bf i) (a i) (L i) g (U',D i z)=0 at e
  have gr j:Pl ((g U').coeff j) (s+3*j) JB T:=by
   rcases ws with h | h
   ·exact(ekS hw (bx i) (S i) (hy (N i)) U' j).mono le_rfl h le_rfl
   ·exact(iaJ dn dp hw (bx i) (S i) (hy (N i)) u j).mono le_rfl h le_rfl
  exact ug8.ej5 (bf i) (a i) (L i) g (U',D i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
lemma nTU {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<=s) (U:H<=T) (M:W/(w-1)<=JB\/J+s<=JB)
  (x:I-> K) (y:I-> K[X]) (hy:∀ i,(y i).natDegree<=q)
  (h c:I->ℕ) (m:R-> I) (n:B-> I) (g:R->ℕ) (f:B->ℕ)
  (z:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (N:F=∑ e,cC (z e)*ucS e.1) (height:mixed q F<=H)
  (D:Irreducible F) (t:F.natDegree=1) (O:contactDeriv F=0)
  (p:Irreducible (adY F))
  (d:K[X][X]) (Q:d≠0) (S:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (A:∀ j,(F.coeff j).natDegree<=5)
  (P:∀ i,twOrdGE (localized (x i) (y i) z) (h i))
  (k:∀ i,∃ a b,a+b=h i/\acO (localized (x i) (y i) z) a b≠0)
  (a L:B-> Nu K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (C:∀ i,L i≠0)
  (ha:∀ i,Pl (a i) 0 5 0) (V:∀ i,Pl (L i) 0 (db i) H)
  (o:(∑ i,Fintype.card (FC (c i) s q T))+
    (∑ r,Fintype.card (DG.acV (c (m r)) s (g r) J (T+s*H)))+
    Fintype.card (akd B s JB T H f)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (c i-h i) (s-1) q (T-H)))+
    Fintype.card (alu B s JB T H f db)):
  ∃ (u:afD K w W s q T) (v:Aux K c h s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) z*akf (decode (alw q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< g r,∀ j,2*c (m r)+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (m r)) (y (m r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (n r)) (y (n r)) z) (a r) (L r) (f r)
    (alc (x (n r)) (y (n r)) u)):=
 nTT hw hs U M x y hy h c m n g
  (fun r=>c (m r)) f z F N height D t O p d Q S
  cap A P k a L db hd C ha V o
end ProximityPrize.SubmissionBinaryLower.MX
end
section
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW MX
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
lemma interpolate {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<=s) (hH:H<=T) (wq:W/(w-1)<=JB)
  (x:I-> K) (y:I-> K[X]) (hy:∀ i,(y i).natDegree<=q)
  (k c:I->ℕ) (n:R-> I) (N:B-> I) (f:R->ℕ) (d:B->ℕ)
  (Q:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (wm:F=∑ e,cC (Q e)*ucS e.1) (height:mixed q F<=H)
  (wo:Irreducible F) (wb:F.natDegree=1) (wr:contactDeriv F=0)
  (wh:Irreducible (adY F))
  (wi:totalDegree F=5)
  (wk:∀ j,(F.coeff j).natDegree<=5)
  (ws:∀ i,twOrdGE (localized (x i) (y i) Q) (k i))
  (P:∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) Q) a b≠0)
  (a L:B-> Nu K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (wl:∀ i,L i≠0)
  (ha:∀ i,Pl (a i) 0 5 0) (hL:∀ i,Pl (L i) 0 (db i) H)
  (wc:(∑ i,Fintype.card (FC (c i) s q T))+
    (∑ r,Fintype.card (DG.acV (c (n r)) s (f r) J (T+s*H)))+
    Fintype.card (akd B s JB T H d)+
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J)+
    (∑ i,Fintype.card (FC (c i-k i) (s-1) q (T-H)))+
    Fintype.card (alu B s JB T H d db)):
  ∃ (u:afD K w W s q T) (v:Aux K c k s 1 q T H),
   resultant F (source q T u) 1 s≠0/\totalDegree (source q T u)<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) Q*akf (decode (alw q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< f r,∀ j,2*c (n r)+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (n r)) (y (n r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (N r)) (y (N r)) Q) (a r) (L r) (d r)
    (alc (x (N r)) (y (N r)) u)):=by
 classical
 let U:=Tg w W s q T J-> K
 let V:=Aux K c k s 1 q T H
 let C:=alu B s JB T H d db-> K
 let bx:=x ∘ N
 let S:=y ∘ N
 let bf (r:B):=localized (bx r) (S r) Q
 let wj:(U×V)→ₗ[K](afD K w W s q T×V):=
  ((KW.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let m:=(KW.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let M:=(primary c k x y Q).comp
  (wj.comp (LinearMap.fst K (U×V) C))
 let o:((U×V)×C)→ₗ[K]((r:R)-> DG.acV (c (n r)) s (f r) J (T+s*H)-> K):=
  LinearMap.pi (fun i =>
   (DG.equations F (x (n i)) (y (n i)) (c (n i)) (f i) J (T+s*H)).comp m)
 let A (i:B):C→ₗ[K] bEZ K s JB T H (db i) (d i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let O (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (d i):=
  (ug8.aiJ (bf i) (a i) (L i) (alc (bx i) (S i))).comp
   (m.prod ((A i).comp (LinearMap.snd K (U×V) C)))
 let D:((U×V)×C)→ₗ[K](akd B s JB T H d-> K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (O r.1))
 let wg:=M.prod (o.prod D)
 have bz (uvz:(U×V)×C) (h:D uvz=0) (i:B):O i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let wp:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have wa:0< w:=by omega
 have wn:=wm ▸ height
 have hf r j:Pl ((bf r).coeff (j+1)) (3*(j+1)) 5 H:=
  dtN (by omega) _ _ (hy (N r)) Q F wm height wk j
 have wf:∀ u,wg u=0->wp u=0->u=0:=by
  rintro⟨⟨u,v⟩,z⟩ eq eu
  have p:primary c k x y Q (KW.extend w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:KW.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=brp c k x y Q wa hs hH hy wn ws P
   (KW.extend w W s q T J u,v) p uu
  have ez:D ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (S i)
   have e:m ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.aiJ (bf i) (a i) (L i) g
    (m ((u,v),z),A i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Pl ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact(awo _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.ej0 (bf i) (a i) (L i) g (0,A i z)
    hH (hd i) (wl i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K c s q T ×
    (((r:R)-> DG.acV (c (n r)) s (f r) J (T+s*H)-> K)×(akd B s JB T H d-> K)))+
    Module.finrank K (Tg w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-5)-> K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using wc
 have wt:Module.finrank K (Rows K c s q T ×
    (((r:R)-> DG.acV (c (n r)) s (f r) J (T+s*H)-> K)×(akd B s JB T H d-> K)))+
    Module.finrank K (Tg w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
     (J-totalDegree F)-> K)<Module.finrank K ((U×V)×C):=by
  rw[wb,wi]
  exact sz
 obtain⟨⟨⟨u,v⟩,z⟩,zero,wd⟩:=co5 wg wp
  (cOX F w W s q T J) wf wt
 let U':=KW.extend w W s q T J u
 have hp:primary c k x y Q (U',v)=0:=congrArg Prod.fst zero
 have we:=ehp F w W s q T J wa wo (by omega) wr wh u wd
 refine⟨U',v,wb ▸ we,u5o wa u,?_,?_,?_⟩
 ·exact uyy c k x y Q wa hs hH hy wn (U',v) hp
 ·have er:o ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:DG.equations F (x (n i)) (y (n i)) (c (n i)) (f i) J (T+s*H) U'=0:=
   congrFun er i
  exact DG.dti F (x (n i)) (y (n i)) (c (n i)) (f i) J H wa
   (hy (n i)) height U' eo l j hl lo hi
 ·have eb:D ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (S i)
  change ug8.aiJ (bf i) (a i) (L i) g (U',A i z)=0 at e
  have gr j:Pl ((g U').coeff j) (s+3*j) JB T:=
   (ekS hw (bx i) (S i) (hy (N i)) U' j).mono le_rfl wq le_rfl
  exact ug8.ej5 (bf i) (a i) (L i) g (U',A i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
lemma uq4 (F G:ContactPoly (Polynomial K)) (s J:ℕ)
  (a:(F.coeff 0).natDegree<=5) (b:(F.coeff 1).natDegree<=4)
  (cap:totalDegree G<=J):(resultant F G 1 s).natDegree<=J+4*s:=by
 apply ul7.mkC F G s J a b
 intro j _ c
 exact u5n (upw.mp cap) j c
end ProximityPrize.SubmissionBinaryLower.udj
end
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucZ
open ucK ucz ujb
open LA Sc ufW Fa
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubx (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma ukE {d h:I-> K} {q H:ℕ} (f:Model d h q)
  (height:mixed q f.F<=H) (i:I) (l:ueK.exceptional f i):
  ∃ L:Nu K,L≠0/\Pl L 0 (5-(2*f.k i-1)) H /\
   (localized (BinaryIRSProfile.domain i) (linePow d h q i) f.fc).coeff 0=
    (X:Nu K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow d h q i
 let g:=al1 x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have v:al1 x y (f.F.coeff 1)=0:=by
  change taylor y (GU (f.F.coeff 1) x)=0
  rw[show GU (f.F.coeff 1) x=0 from l,map_zero]
 have u:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,v,Polynomial.map_zero,zero_mul,add_zero]
 obtain⟨L,r,B,m⟩:=ueK.bOM f i l
 have w:L≠0:=leadingCoeff_ne_zero.mp (B ▸ ueK.leading_ne f i l)
 have A (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height l L m b
 refine⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr w,?_,?_⟩
 ·have c (a b j:ℕ) (o:c3 (L.map C:Nu K) a b j≠0):
    a=0/\b<=5-(2*f.k i-1)/\j<=H:=by
   have s:a=0:=by
    by_contra n
    apply o
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only[c3,coeff_map,coeff_C_zero,s] using o
   have t:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact⟨s,(le_natDegree_of_ne_zero t).trans r,(le_natDegree_of_ne_zero e).trans (A b)⟩
  refine⟨?_,?_,?_⟩
  ·intro a b j o
   simp[(c a b j o).1]
  ·intro a b j o
   simpa using (c a b j o).2.1
  ·intro a b j o
   simpa using (c a b j o).2.2
 ·change p=_
  rw[u,show g=X^(2*f.k i-1)*L from m,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
end ProximityPrize.SubmissionBinaryLower.MX
namespace ProximityPrize.SubmissionBinaryLower.uqb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw NQ ucZ ucK
open ukA (uep)
open uzp Ew ucb
open Fa
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
open lY ucz ujb
open LA Sc ufW
open ubx (linePow)
def elI {a b:I-> K} {q:ℕ} (f:Model a b q) (z:K):Prop:=
 ∀ i:I,(dDH f.F (BinaryIRSProfile.domain i) (linePow a b q i) 0 3 0).eval z=0 ->
  dDH f.F (BinaryIRSProfile.domain i) (linePow a b q i) 0 3 0=0
private lemma i7R {J:Type} [Fintype J] (p:J-> K[X]) (H:ℕ)
  (cap:∀ j,(p j).natDegree<=H):
  ∃ E:Finset K,E.card<=Fintype.card J*H/\∀ z∉E,∀ j,(p j).eval z=0->p j=0:=by
 classical
 let E:=(Finset.univ:Finset J).biUnion fun b=>(p b).roots.toFinset
 refine⟨E,?_,?_⟩
 ·calc
   E.card<=∑ b:J,(p b).roots.toFinset.card:=Finset.card_biUnion_le
   _<=∑ _ij:J,H:=Finset.sum_le_sum
    (fun j _=>(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (cap j)))
   _=_:=by simp
 ·intro z c j a
  by_contra n
  apply c
  apply Finset.mem_biUnion.mpr
  exact⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots n).mpr a)⟩
lemma hS3 {a b:I-> K} {q:ℕ} (f:Model a b q)
  (height:mixed q f.F<=106*q):
  ∃ E:Finset K,E.card<=1400000000*q/\∀ z∉E,elI f z:=by
 let p (i:I):=dDH f.F (BinaryIRSProfile.domain i) (linePow a b q i) 0 3 0
 have c (i:I):(p i).natDegree<=106*q:=
  mml f.F _ _ q _ _ _ _ height ((ubx.ugF a b q) _)
 obtain⟨E,d,e⟩:=i7R p (106*q) c
 refine⟨E,d.trans ?_,e⟩
 rw[ahk.ahW,ubl.N]
 omega
noncomputable def cLM (D:kA):ℕ:=
 (Finset.univ.filter fun i:I=>D.k i=2 /\
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 /\
  (D.gj 1).derivative.eval (BinaryIRSProfile.domain i)=0).card
end ProximityPrize.SubmissionBinaryLower.uqb
namespace ProximityPrize.SubmissionBinaryLower.ubQ.CQ
open Polynomial ubl lY Hv Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 850000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] jF
private lemma bWR (v:K[X]) (a:v≠0):ji v≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa using z))
lemma ltI {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (o:D.gj 1≠0) (x:A.P≠0):
  let a:ℤ:=(D.gj 2).natDegree
  let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
  let j:=jO A.lU.next
  let t:ℤ:=A.lU.den.natDegree
  let u:ℤ:=max B.num.natDegree B.den.natDegree
  let f:=jO B.next
  let y:=jO A.P
  let H:=jO (Hj A.lU.next)
  4*(u+t)<=a+h-2*j+2*(H-f)\/2*f+4*(u+t)<=2*y:=by
 have w:jF≠0:=by
  intro z
  have d:=UZ
  rw[z,natDegree_zero] at d
  omega
 have k:ji A.Y≠0:=
  bWR _ (uic (c:=C A.eta) A.lU.coprime).ne_zero
 have l:St D=A.lU.next^2*ji A.Y:=A.lU.factor
 have b:=congrArg jO l
 unfold St at b
 rw[ufz (bWR _ (mul_ne_zero D.GV o)) (bWR _ w),
   EU (pow_ne_zero 2 A.lU.next_ne) k,El A.lU.next_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.GV o,UZ] at b
 have g:4*max A.lU.num.natDegree A.lU.den.natDegree<=A.Y.natDegree:=
  dsa (C A.eta) A.lU.num A.lU.den (natDegree_C _) A.lU.abU
 have N:=congrArg jO B.odd_eq
 rw[EU B.next_ne (pow_ne_zero _ (bWR _ B.abU)),
   El (bWR _ B.abU),spatialDegree_algebraMap] at N
 dsimp only
 by_cases n:max B.num.natDegree B.den.natDegree+A.lU.den.natDegree <=
   max A.lU.num.natDegree A.lU.den.natDegree+B.den.natDegree
 ·left
  omega
 right
 have e:B.den.natDegree<B.num.natDegree:=by omega
 have v:B.num≠0:=by
  intro z
  rw[z,natDegree_zero] at e
  omega
 have J:=natDegree_mul v A.lU.abU
 have M:(A.lU.num*B.den).natDegree<(B.num*A.lU.den).natDegree:=by
  apply lt_of_le_of_lt (natDegree_mul_le)
  omega
 have ab7:=A.aIC B
 have r:ji (A.ab7 B)≠0:=by
  intro z
  apply x
  rw[ab7,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
 have m:=congrArg jO ab7
 rw[EU B.next_ne (pow_ne_zero _ r),El r,
   spatialDegree_algebraMap] at m
 unfold CQ.ab7 at m
 rw[natDegree_add_eq_right_of_natDegree_lt M,J] at m
 omega
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] jF
variable {D:kA} {s:pX D} {p q:K[X]} {R T:E}
private lemma eco (A:CQ s p q R T):524288<=A.nu.natDegree:=by
 let L:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have right:((C A.gamma)^4*L).natDegree<=2:=by
  have t:L.natDegree<=2:=by
   have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
   have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
   simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
   exact a.trans (max_le (by decide) b)
  have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=L)
  rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
  exact d.trans t
 have c:jF=A.nu^4+(C A.gamma)^4*L:=A.loc
 have d:=natDegree_add_le (A.nu^4) ((C A.gamma)^4*L)
 rw[<-c,UZ,natDegree_pow] at d
 omega
lemma lrb (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (r:R≠0) (g:T≠0) (w:A.ag5 B≠0)
  (f:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (n:aea D s-2097152<4*jO R):
  jO T+524288<=jO R/\4*jO R<=aea D s:=by
 have e:=A.u2l g f
 have J:jO T+524288<=jO R:=by
  have h:=eco A
  have nu:A.nu≠0:=fun z=>by rw[z,natDegree_zero] at h;omega
  have l:ji A.nu≠0:=
   fun z=>nu ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
  by_contra v
  have k:jO R<jO (ji A.nu*T):=by
   rw[EU l g,spatialDegree_algebraMap]
   omega
  obtain⟨m,u⟩:=usV r (mul_ne_zero l g) k
  have o:=e.2.resolve_left m
  omega
 have c:A.nu.natDegree=524288:=by
  have x:=eco A
  let L:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have right:((C A.gamma)^4*L).natDegree<=2:=by
   have t:L.natDegree<=2:=by
    have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
    have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
    simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
    exact a.trans (max_le (by decide) b)
   have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=L)
   rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
   exact d.trans t
  have j:jF=A.nu^4+(C A.gamma)^4*L:=A.loc
  have k:((C A.gamma)^4*L).natDegree<(A.nu^4).natDegree:=by rw[natDegree_pow];omega
  have d:=natDegree_add_eq_left_of_natDegree_lt k
  rw[<-j,UZ,natDegree_pow] at d
  omega
 have l:ji A.nu≠0:=by
  intro z
  have nu:A.nu=0:=(IsFractionRing.injective K[X] E) (by simpa [ji] using z)
  rw[nu,natDegree_zero] at c
  omega
 have y:jO R<=jO T+524288:=by
  by_contra! h
  have k:jO (ji A.nu*T)<jO R:=by
   rw[EU l g,spatialDegree_algebraMap,c]
   omega
  obtain⟨m,u⟩:=usV (mul_ne_zero l g) r k
  rw[add_comm] at m u
  have o:=e.2.resolve_left m
  omega
 have H:=e.1
 omega
lemma mHe (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (x:R≠0) (k:T≠0) (c:A.ag5 B≠0)
  (e:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (v:aea D s-2097152<4*jO R):
  2097152-aea D s-4*(B.den.natDegree:ℤ) <=-4*jO (A.ag5 B) \/
  524288-jO R-(max B.num.natDegree B.den.natDegree:ℤ) <=-jO (A.ag5 B):=by
 let u:=R+ji A.nu*T
 let d:=ji B.den
 let n:=ji B.num
 let g:=ji (C A.gamma)
 let o:ℤ:=max B.num.natDegree B.den.natDegree
 have f:=A.u2l k e
 have M:jO T+524288<=jO R:=by
  have h:=eco A
  have nu:A.nu≠0:=fun z=>by rw[z,natDegree_zero] at h;omega
  have w:ji A.nu≠0:=
   fun z=>nu ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
  by_contra y
  have H:jO R<jO (ji A.nu*T):=by
   rw[EU w k,spatialDegree_algebraMap]
   omega
  obtain⟨un,eq⟩:=usV x (mul_ne_zero w k) H
  have J:=f.2.resolve_left un
  omega
 have eq:A.ag5 B=d*u+g*n*T:=by
  unfold ag5 tA aDT
  rw[map_add,map_mul,map_mul]
  unfold d u g n
  ring
 have first (hn:d*u≠0):4*jO (d*u)<=aea D s-2097152+4*(B.den.natDegree:ℤ):=by
  have un:=right_ne_zero_of_mul hn
  rw[EU (left_ne_zero_of_mul hn) un]
  change 4*(jO (ji B.den)+jO u)<=_
  rw[spatialDegree_algebraMap]
  have b:=f.2.resolve_left un
  change 4*jO u<=aea D s-2097152 at b
  omega
 have a (hn:g*n*T≠0):jO (g*n*T)<=jO R+o-524288:=by
  have j:=left_ne_zero_of_mul hn
  rw[EU j k,EU (left_ne_zero_of_mul j) (right_ne_zero_of_mul j)]
  change jO (ji (C A.gamma))+jO (ji B.num)+jO T<=_
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  have m:(B.num.natDegree:ℤ)<=o:=le_max_left _ _
  omega
 rw[eq] at c ⊢
 by_cases l:d*u=0
 ·rw[l,zero_add] at c ⊢
  have t:=a c
  change _\/524288-jO R-o<=_
  omega
 by_cases r:g*n*T=0
 ·rw[r,add_zero] at c ⊢
  have t:=first c
  omega
 rcases le_max_iff.mp (ukm c) with z|z
 ·have t:=first l
  omega
 ·have t:=a r
  change _\/524288-jO R-o<=_
  omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.CQ
end
end UnitGroupOfNativeCompanionInfinity6434
section UnitGroupOfNativeCompanionNormalized6432
section
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
open ucK uck ucz DG ujb
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
def UL (m k s:ℕ):ℕ:=if k=0 then 2*m-s else 2*m+s*(2*k-1)
lemma lkt {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1<=s)
  (x:I↪K) (y:I-> K[X]) (f:R-> I) (M:E-> I)
  (k m b:I->ℕ) (br c:R->ℕ) (be er:E->ℕ)
  (wi: ∀ i,b i≠0 ->
   (∃ r:R,f r=i/\br r=b i)\/(∃ r:E,M r=i/\be r=b i))
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (O:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (wo:Irreducible F) (g:F.natDegree=1) (wn:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (wq: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (A: ∀ r,2*c r+3*s<=UL (m (f r)) (k (f r)) s)
  (t: ∀ r,al1 (x (f r)) (y (f r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (f r))))
  (wb: ∀ r,GU (F.coeff 1) (x (f r))≠0)
  (u:afD K w W s q T) (v:Aux K m k s 1 q T H)
  (wm:resultant F (source q T u) 1 s≠0)
  (wj:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (o: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (m i))
  (B: ∀ r,∀ l< br r,∀ j,2*c r+3*s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (f r)) (y (f r)) u).coeff j).coeff (2*l)=0)
  (L:E-> Nu K)
  (N: ∀ r,(localized (x (M r)) (y (M r)) fc).coeff 0=
   (X:Nu K)^(er r)*L r)
  (D: ∀ r,ato (localized (x (M r)) (y (M r)) fc)
   ((X:Nu K)^(er r)) (L r) (be r) (ug8.alc (x (M r)) (y (M r)) u)):
  ∃ afx:Finset K,afx.card<=Fintype.card R*H /\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H) /\
   (∀ i,ahY (resultant F (source q T u) 1 s) (x i) (y i) (UL (m i) (k i) s)) /\
   ∀ z∉afx,∀ P:K[X],P.natDegree<=w->evalContact (ubu F z) P=0 ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have wg:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI wg u
 have wf:F.coeff 1≠0:=by rw[<-g,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wo.ne_zero
 have wa (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[O]
  have p:=u2Y wg hs (x i) (y i) fc (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (O ▸ wf) (wq i) (o i)
  simpa only[G,source,UL] using p
 have U (r:R):ahY Q (x (f r)) (y (f r)) (2*c r+3*s):=by
  intro a j we
  exact wa (f r) a j (we.trans_le (A r))
 obtain⟨afx,wc,wk⟩:=u1O.afx F q H height
  (fun r:R=> x (f r)) Finset.univ
  (fun r _=> u1O.cpE F _ _ (wb r) (t r))
 have wp (r:R):C ((X:(Polynomial K)[X])-C (C (x (f r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (f r)) (y (f r)) (c r) (br r) s J
   g.le Gs wn Gi _ wj (U r) (B r)
  rintro⟨a,h⟩
  exact wb r (by simp[GU,h])
 have wl (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=DG.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 refine⟨afx,by simpa only[Finset.card_univ] using wc,wl,wa,?_⟩
 intro z hz P pd S wh
 let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have wr (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  ·simp only[n,ite_eq_left h]
   exact urK.al6 (x i) (y i) z P fc (decode (width q T) u)
    (akf (decode (alw q (T-H)) (v i))) (m i) (o i) (O ▸ S) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  ·simp[d]
  rcases wi i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  ·have wd:br r=b (f r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-wd]
   exact und.cpF F G (x (f r)) (y (f r)) z P s (br r)
    g.le Gs S (t r) (wk z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (wp r)
  ·have wd:be r=b (M r):=dE.trans (congrArg b hr).symm
   rw[<-hr,<-wd]
   exact u9N.cpB (x (M r)) (y (M r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (N r) (D r) (O ▸ S) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ubu G z) P pd
  (urK.uzR w W G Gw z)
 have V:=ueP.cNe x _ n wr (dG.trans_lt wh)
 exact uxP F G 1 s g.le Gs (by omega) z P S V
lemma lku {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1<=s)
  (x:I↪K) (y:I-> K[X]) (c:R-> I) (B:E-> I)
  (k m b:I->ℕ) (br:R->ℕ) (V er:E->ℕ)
  (O: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\br r=b i)\/(∃ r:E,B r=i/\V r=b i))
  (D:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (M:F=∑ e,cC (D e)*ucS e.1) (height:mixed q F<=H)
  (wb:Irreducible F) (p:F.natDegree=1) (N:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (Q: ∀ i,twOrdGE (localized (x i) (y i) D) (k i))
  (C: ∀ r,k (c r)=2)
  (U: ∀ r,GU (F.coeff 1) (x (c r))≠0)
  (u:afD K w W s q T) (v:Aux K m k s 1 q T H)
  (A:resultant F (source q T u) 1 s≠0)
  (S:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (n: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) D*akf (decode (alw q (T-H)) (v i))) (m i))
  (f: ∀ r,∀ l< br r,∀ j,2*m (c r)+3*s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (c r)) (y (c r)) u).coeff j).coeff (2*l)=0)
  (L:E-> Nu K)
  (t: ∀ r,(localized (x (B r)) (y (B r)) D).coeff 0=
   (X:Nu K)^(er r)*L r)
  (g: ∀ r,ato (localized (x (B r)) (y (B r)) D)
   ((X:Nu K)^(er r)) (L r) (V r) (ug8.alc (x (B r)) (y (B r)) u)):
  ∃ afx:Finset K,afx.card<=Fintype.card R*H /\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H) /\
   (∀ i,ahY (resultant F (source q T u) 1 s) (x i) (y i) (UL (m i) (k i) s)) /\
   ∀ z∉afx,∀ P:K[X],P.natDegree<=w->evalContact (ubu F z) P=0 ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 have wa:0< w:=by omega
 have d (r:R):2*m (c r)+3*s<=UL (m (c r)) (k (c r)) s:=by
  rw[C r]
  simp only[UL,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
 have o (r:R):al1 (x (c r)) (y (c r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (c r))):=by
  have h:=Q (c r)
  rw[C r] at h
  simpa only[und.top F _ _ quartic.le] using
   u9P.form wa (x (c r)) (y (c r)) D F M h p N quartic.le
 exact lkt hw hs x y c B k m b br (fun r=> m (c r)) V er O
  D F M height wb p N quartic Q d o U
  u v A S n f L t g
end ProximityPrize.SubmissionBinaryLower.MX
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY)
open ubi ubw lY ucZ
open BCHKSSubstitutionVanish ukB uwP
open ubx (A ufs uhQ)
open udD (PjZ CjZ BjZ uvj uvi uvh
 dhP ur6 uqg
 utk di1 di0 diZ dqO)
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private lemma mKH {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  {e c a f d b p1 j g p2 k h:R}
  (lW:p1*e+j*c+g*a=0) (qG:p1*f+j*d+g*b=0)
  (lJ:p2*e+k*c+h*a=0) (BT:p2*f+k*d+h*b=0)
  (l:c*b+d*a≠0):
  p1*k=p2*j/\p1*h=p2*g:=by
 have m:(2:R)=0:=CharTwo.two_eq_zero
 have p:j*(c*b+d*a)=p1*(e*b+f*a):=by
  linear_combination b*lW+a*qG-(p1*(e*b+f*a)+g*a*b)*m
 have q:k*(c*b+d*a)=p2*(e*b+f*a):=by
  linear_combination b*lJ+a*BT-(p2*(e*b+f*a)+h*a*b)*m
 have n:g*(c*b+d*a)=p1*(e*d+f*c):=by
  linear_combination d*lW+c*qG-(p1*(e*d+f*c)+j*c*d)*m
 have o:h*(c*b+d*a)=p2*(e*d+f*c):=by
  linear_combination d*lJ+c*BT-(p2*(e*d+f*c)+k*c*d)*m
 constructor
 ·apply mul_right_cancel₀ l
  calc
   p1*k*(c*b+d*a)=p1*(k*(c*b+d*a)):=by ring
   _=p1*(p2*(e*b+f*a)):=by rw[q]
   _=p2*(p1*(e*b+f*a)):=by ring
   _=p2*(j*(c*b+d*a)):=by rw[<- p]
   _=p2*j*(c*b+d*a):=by ring
 ·apply mul_right_cancel₀ l
  calc
   p1*h*(c*b+d*a)=p1*(h*(c*b+d*a)):=by ring
   _=p1*(p2*(e*d+f*c)):=by rw[o]
   _=p2*(p1*(e*d+f*c)):=by ring
   _=p2*(g*(c*b+d*a)):=by rw[<- n]
   _=p2*g*(c*b+d*a):=by ring
private lemma uBbv {R:Type*} [CommRing R] [CharP R 2]
  (o p q l m n g h k:R)
  (d:o*m*k+l*h*q+g*p*n+q*m*g+n*h*o+k*p*l=0):
  let P:Fin 3->R:= ![o,p,q]
  let C:Fin 3->R:= ![l,m,n]
  let B:Fin 3->R:= ![g,h,k]
  ∀ a b j:Fin 3,
   (C a*B b+C b*B a)*P j +
   (P a*B b+P b*B a)*C j +
   (P a*C b+P b*C a)*B j=0:=by
 have r:(2:R)=0:=CharTwo.two_eq_zero
 intro P C B a b j
 by_cases c:a=b
 ·subst c;simp only[CharTwo.add_self_eq_zero,zero_mul,add_zero]
 ·by_cases e:j=a
  ·rw[e]
   linear_combination (P a*C a*B b+P a*C b*B a+P b*C a*B a)*r
  ·by_cases f:j=b
   ·rw[f]
    linear_combination (P b*C a*B b+P b*C b*B a+P a*C b*B b)*r
   ·fin_cases a<;>fin_cases b<;>fin_cases j <;>
     try (exfalso;first | exact c rfl | exact e rfl | exact f rfl)
    all_goals (dsimp[P,C,B];linear_combination d)
private lemma ln1 {R:Type*} [CommRing R] [CharP R 2] (M:Matrix (Fin 3) (Fin 3) R):
  M.det =
   M 0 0*M 1 1*M 2 2+M 0 1*M 1 2*M 2 0+M 0 2*M 1 0*M 2 1 +
   M 2 0*M 1 1*M 0 2+M 2 1*M 1 2*M 0 0+M 2 2*M 1 0*M 0 1:=by
 rw[Matrix.det_fin_three]
 have a:(2:R)=0:=CharTwo.two_eq_zero
 linear_combination -(M 0 0*M 1 2*M 2 1+M 0 1*M 1 0*M 2 2+M 0 2*M 1 1*M 2 0)*a
private lemma l5L (D:kA)
  (m:2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i):
  ∃ j:Fin 3,D.Cj j*D.Bj 2+D.Cj 2*D.Bj j≠0:=by
 by_contra! h
 have f:D.Bj 2≠0\/D.Cj 2≠0:=by
  by_contra! l
  apply D.GV
  unfold kA.gj
  rw[l.1,l.2,Polynomial.zero_comp,mul_zero,add_zero]
 let g:=EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
 have a:g≠0:=by
  intro B
  have e:=EuclideanDomain.gcd_eq_zero_iff.mp B
  exact f.elim (fun x=> x e.1) (fun x=> x e.2)
 obtain⟨c,p⟩:=EuclideanDomain.gcd_dvd_left (D.Bj 2) (D.Cj 2)
 obtain⟨b,o⟩:=EuclideanDomain.gcd_dvd_right (D.Bj 2) (D.Cj 2)
 have C:c≠0\/b≠0:=by
  rcases f with w|y
  ·left;intro z;exact w (by rw[p,z,mul_zero])
  ·right;intro z;exact y (by rw[o,z,mul_zero])
 have n: ∀ d:K[X],d∣c->d∣b->IsUnit d:=by
  intro d u t
  have r:g*d∣D.Bj 2:=by rw[p];exact mul_dvd_mul_left g u
  have s:g*d∣D.Cj 2:=by rw[o];exact mul_dvd_mul_left g t
  obtain⟨v,A⟩:=EuclideanDomain.dvd_gcd r s
  exact isUnit_iff_exists_inv.mpr ⟨v,mul_left_cancel₀ a (by
   calc
    g*(d*v)=g*d*v:=by ring
    _=g:=A.symm
    _=g*1:=(mul_one g).symm)⟩
 have q: ∀ j:Fin 3,c*D.Cj j+b*D.Bj j=0:=by
  intro j
  apply mul_left_cancel₀ a
  rw[mul_zero]
  calc
   _=(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
   _=D.Cj j*D.Bj 2+D.Cj 2*D.Bj j:=by rw[<-p,<-o];ring
   _=0:=h j
 exact uzq.fwZ D m C n q
private lemma lsa {b c:I-> K} {q:ℕ} (f:Model b c q)
  (a:wYZ q f.F<=1902):
  ∀ e:KerDIdx wY f.WF 1,(f.fc e).natDegree<=1902:=by
 intro e
 by_cases d:f.fc e=0
 ·simp[d]
 have h:=cLd (by decide:0< wY) f.fc
  (show wYZ q (∑ e,cC (f.fc e)*ucS e.1)<=1902 by rw[<-f.eq];exact a) e d
 omega
lemma mkf {t u:I-> K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model t u q) (we:wYZ q f.F<=1902)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (d: ∀ z∈S,Hz f z (P z) (Az z))
  (W:3*f.WF-8*wY+1<2*(∑ i:I,kA.a2u (f.k i)))
  (m: ∃ (z:K) (g:z∈S),2*(d z g).D.W_F-6*wY+2<∑ i∈(d z g).D.Az,2*(d z g).D.k i)
  (pd: ∀ z∈S,(P z).natDegree<=wY)
  (U: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=t i+z^q*u i)
  (wg: ∀ z∈S,ufs t u (Az z)):
  ∃ E:Finset K,E.card<=20000000000*q /\
   ∀ z (g:z∈S),z∉E -> ¬cPt (d z g).D:=by
 classical
 let x:Matrix (Fin 3) (Fin 3) (K[X][X]):=Matrix.of fun j c=>
  match c with
  | ⟨0,_⟩=> PjZ f.fc j
  | ⟨1,_⟩=> CjZ f.fc j
  | ⟨2,_⟩=> BjZ f.fc j
 have r:=lsa f we
 have O (z:K) (g:z∈S) (j:Fin 3):=
  f2n f.fc j z (d z g).D (d z g).weight (d z g).coord
 have A (z:K) (g:z∈S) (j:Fin 3):=
  f2m f.fc j z (d z g).D (d z g).weight (d z g).coord
 have y (z:K) (g:z∈S) (j:Fin 3):=
  f2l f.fc j z (d z g).D (d z g).weight (d z g).coord
 have wb (z:K) (g:z∈S):x.det.map (evalRingHom z)=(d z g).D.bbc:=by
  rw[<-Polynomial.coe_mapRingHom,RingHom.map_det (mapRingHom (evalRingHom z)) x]
  unfold kA.bbc kA.ccA
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases j
  ·exact O z g i
  ·exact A z g i
  ·exact y z g i
 have H (z:K) (g:z∈S):(d z g).D.bbc=0:=by
  apply uzq.epb
  rwa [(d z g).weight,(d z g).orders]
 by_cases det:x.det≠0
 ·have wh (a:ℕ):(x.det.coeff a).natDegree<=3*1902:=by
   rw[Matrix.det_apply,finsetSum_coeff]
   refine(natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
   dsimp only[Function.comp_apply]
   have sm (v:ℤˣ) (p:K[X][X]):((v•p).coeff a).natDegree<=(p.coeff a).natDegree:=by
    rw[Units.smul_def]
    rcases Int.units_eq_one_or v with rfl|rfl<;>simp
   refine(sm _ _).trans ?_
   refine(dhP Finset.univ (fun i=> x (σ i) i) 1902 (fun i _ b=> ?_) a).trans (by simp)
   dsimp only[x,Matrix.of_apply]
   fin_cases i
   ·exact uvj f.fc r _ b
   ·exact uvi f.fc r _ b
   ·exact uvh f.fc r _ b
  have wi:=uqg x.det det wh S
  have wd:(S.filter fun z=> x.det.map (evalRingHom z)=0)=S:=by
   ext z
   simp only[Finset.mem_filter,and_iff_left_iff_imp]
   intro g
   exact(wb z g).trans (H z g)
  rw[wd] at wi
  exact⟨S,by omega,fun z g hn=> (hn g).elim⟩
 have wa:x.det=0:=by simpa using det
 obtain⟨T,B,wn⟩:=m
 obtain⟨l,V⟩:=l5L (d T B).D wn
 let o:=CjZ f.fc l*BjZ f.fc 2+CjZ f.fc 2*BjZ f.fc l
 let M:=PjZ f.fc l*BjZ f.fc 2+PjZ f.fc 2*BjZ f.fc l
 let J:=PjZ f.fc l*CjZ f.fc 2+PjZ f.fc 2*CjZ f.fc l
 have C (z:K) (g:z∈S):o.map (evalRingHom z)=
   (d z g).D.Cj l*(d z g).D.Bj 2+(d z g).D.Cj 2*(d z g).D.Bj l:=by
  simp only[o,Polynomial.map_add,Polynomial.map_mul,A z g,y z g]
 have pn:o≠0:=by
  intro z
  have e:=C T B
  rw[z,Polynomial.map_zero] at e
  exact V e.symm
 have pb (i:ℕ):(o.coeff i).natDegree<=2*1902:=by
  unfold o
  rw[Polynomial.coeff_add]
  exact(natDegree_add_le _ _).trans (max_le
   (ur6 (uvi f.fc r l) (uvh f.fc r 2) i)
   (ur6 (uvi f.fc r 2) (uvh f.fc r l) i))
 have cb (i:ℕ):(M.coeff i).natDegree<=2*1902:=by
  unfold M
  rw[Polynomial.coeff_add]
  exact(natDegree_add_le _ _).trans (max_le
   (ur6 (uvj f.fc r l) (uvh f.fc r 2) i)
   (ur6 (uvj f.fc r 2) (uvh f.fc r l) i))
 have bb (i:ℕ):(J.coeff i).natDegree<=2*1902:=by
  unfold J
  rw[Polynomial.coeff_add]
  exact(natDegree_add_le _ _).trans (max_le
   (ur6 (uvj f.fc r l) (uvi f.fc r 2) i)
   (ur6 (uvj f.fc r 2) (uvi f.fc r l) i))
 have wo (j:Fin 3):o*PjZ f.fc j+M*CjZ f.fc j+J*BjZ f.fc j=0:=by
  have wf:=ln1 x
  rw[wa] at wf
  have h:=uBbv
   (PjZ f.fc 0) (PjZ f.fc 1) (PjZ f.fc 2)
   (CjZ f.fc 0) (CjZ f.fc 1) (CjZ f.fc 2)
   (BjZ f.fc 0) (BjZ f.fc 1) (BjZ f.fc 2) (by simpa [x] using wf.symm) l 2
  have pe (i:Fin 3):(![PjZ f.fc 0,PjZ f.fc 1,PjZ f.fc 2]:Fin 3->_) i=PjZ f.fc i:=by
   fin_cases i<;>rfl
  have ce (i:Fin 3):(![CjZ f.fc 0,CjZ f.fc 1,CjZ f.fc 2]:Fin 3->_) i=CjZ f.fc i:=by
   fin_cases i<;>rfl
  have be (i:Fin 3):(![BjZ f.fc 0,BjZ f.fc 1,BjZ f.fc 2]:Fin 3->_) i=BjZ f.fc i:=by
   fin_cases i<;>rfl
  simpa [o,M,J,pe,ce,be] using h j
 let Q:=utk o M J
 let w:=S.filter fun z=> o.map (evalRingHom z)=0
 let N:=S.filter fun z=> triEval Q z (P z)=0
 have ep:w.card<=2*1902:=uqg o pn pb S
 have qp:1<=q:=by omega
 have wj:=ubx.un4 t u q qp Q 1 (2*1902)
  (di1 pn) (di0 o M J) (diZ pb cb bb)
  N P Az (fun z g=> pd z (Finset.mem_filter.mp g).1)
  (fun z g=> (Finset.mem_filter.mp g).2)
  (fun z g=> (d z (Finset.mem_filter.mp g).1).fitSet ▸ (d z (Finset.mem_filter.mp g).1).D.hAz_card)
  (fun z g=> U z (Finset.mem_filter.mp g).1)
  (fun z g=> wg z (Finset.mem_filter.mp g).1)
 have wk:max ((2*1902:ℕ):ℚ) (uhQ q 1 (2*1902))<=((q*19999990000:ℕ):ℚ):=by
  rcases hq with rfl|rfl<;>decide +kernel
 have ec:=(Nat.cast_le (α:=ℚ)).mp (wj.trans wk)
 refine⟨w∪N,(Finset.card_union_le _ _).trans (by omega),?_⟩
 intro z g wc es
 obtain⟨p,c,b,wl,_,s,zero⟩:=es
 have wm:o.map (evalRingHom z)≠0:=fun h=>
  wc (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨g,h⟩))
 apply wc
 apply Finset.mem_union_right w
 apply Finset.mem_filter.mpr
 refine⟨g,?_⟩
 change triEval (utk o M J) z (P z)=0
 rw[dqO]
 have ms (j:Fin 3):o.map (evalRingHom z)*(d z g).D.Pj j+
   M.map (evalRingHom z)*(d z g).D.Cj j+J.map (evalRingHom z)*(d z g).D.Bj j=0:=by
  have h:=congrArg (Polynomial.map (evalRingHom z)) (wo j)
  simpa only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_zero,O z g,A z g,y z g] using h
 have⟨cp,bp⟩:=mKH (ms l) (ms 2) (s l) (s 2)
  (by rwa [C z g] at wm)
 have n:p.comp (X^2)≠0:=fun e=> wl ((uhb _).mp e)
 apply mul_left_cancel₀ n
 rw[mul_zero]
 have c2:(o.map (evalRingHom z)).comp (X^2)*c.comp (X^2)=
   p.comp (X^2)*(M.map (evalRingHom z)).comp (X^2):=by
  rw[<-mul_comp,<-mul_comp,cp]
 have b2:(o.map (evalRingHom z)).comp (X^2)*b.comp (X^2)=
   p.comp (X^2)*(J.map (evalRingHom z)).comp (X^2):=by
  rw[<-mul_comp,<-mul_comp,bp]
 have e:p.comp (X^2)*P z+b.comp (X^2)+X*c.comp (X^2)=0:=by
  rw[<-(d z g).message]
  exact zero
 linear_combination (o.map (evalRingHom z)).comp (X^2)*e-b2-X*c2
lemma eeM (D:kA) (b:D.W_F<5872020)
  (c:udD.G_val D.W_F D.k D.Az<86001):
  2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i:=by
 have g:=udD.mJn D.W_F D.k D.Az
 have h:=D.hWF_lo
 have a:=D.hAz_card
 change 1476421<=D.Az.card at a
 rw[Finset.sum_sub_distrib,Finset.sum_const] at g
 simp only[nsmul_eq_mul,Nat.cast_id,mul_one] at g
 have cast:((∑ i∈D.Az,2*D.k i:ℕ):ℤ)=∑ i∈D.Az,2*(D.k i:ℤ):=by
  push_cast
  rfl
 rw[<-cast] at g
 norm_num[wY] at h g ⊢
 omega
lemma mkg {b c:I-> K} {q:ℕ} (o:q=1\/q=2)
  (f:Model b c q) (l:wYZ q f.F<=1902) (j:f.WF<5872020)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (d: ∀ z∈S,Hz f z (P z) (Az z))
  (a:3*f.WF-8*wY+1<2*(∑ i:I,kA.a2u (f.k i)))
  (n: ∀ z∈S,udD.G_val f.WF f.k (Az z)<86001)
  (p: ∀ z∈S,(P z).natDegree<=wY)
  (h: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=b i+z^q*c i)
  (m: ∀ z∈S,ufs b c (Az z)):
  ∃ E:Finset K,E.card<=20000000000*q /\
   ∀ z (e:z∈S),z∉E -> ¬cPt (d z e).D:=by
 by_cases g:S.Nonempty
 ·obtain⟨z,e⟩:=g
  refine mkf o f l S P Az d a ?_ p h m
  refine⟨z,e,?_⟩
  apply eeM
  ·rw[(d z e).weight]
   exact j
  ·rw[(d z e).weight,(d z e).orders,(d z e).fitSet]
   exact n z e
 ·exact⟨∅,by simp,fun z e _=> (g ⟨z,e⟩).elim⟩
end
section
open ubl (wY jF)
open Fl (ji Ec)
open ubi ucZ lY
open ubx (A ufs)
open udD (G_val)
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
abbrev acI (q:ℕ):=20000000000*q
end
end ProximityPrize.SubmissionBinaryLower.ucb
section
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ueK (exceptional)
open Fa (GU)
open ucK uck ucz LA
open ucb KW MX
open ubx (A linePow uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def regular {a b:I-> K} {q:ℕ} (f:Model a b q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2/\¬ exceptional f i
noncomputable def three {a b:I-> K} {q:ℕ} (f:Model a b q):Finset I:=
 Finset.univ.filter fun i=> f.k i=3
end ProximityPrize.SubmissionBinaryLower.udj
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ef
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ueK (exceptional)
open Fa (GU)
open ucK uck ucz LA
open ucb KW MX
open ubx (A linePow uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open udj (regular three)
end ProximityPrize.SubmissionBinaryLower.Ef
end
namespace ProximityPrize.SubmissionBinaryLower.Ef
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ucZ ucb lY
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def tM {a b:I-> K} {q:ℕ} (f:Model a b q):ℕ:=
 count f.k 2-(regular f).card
noncomputable def HV (D:kA):ℕ:=
 (Finset.univ.filter fun i:I=> D.k i=2 /\
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card
lemma uss {a b:I-> K} {q:ℕ} {f:Model a b q}
  {z:K} {P:K[X]} {Az:Finset I} (d:Hz f z P Az):
  tM f=HV d.D:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have c:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 have e:(B.filter (exceptional f)).card=HV d.D:=by
  unfold HV
  apply congrArg Finset.card
  ext i
  simp only[B,Finset.mem_filter,Finset.mem_univ,true_and,d.orders,d.slopeFibre]
 rw[s,e] at c
 change B.card-(regular f).card=HV d.D
 omega
end ProximityPrize.SubmissionBinaryLower.Ef
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
open Polynomial
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "∂" => rationalDerivative
local notation "deg" => jO
omit [CharP F 2] [PerfectRing F 2] in
lemma aIF {u v:E} {m:ℤ}
  (a:u≠0->deg u<=m) (b:v≠0->deg v<=m) (n:u+v≠0):
  deg (u+v)<=m:=by
 by_cases c:u=0
 ·rw[c,zero_add] at n ⊢
  exact b n
 by_cases d:v=0
 ·rw[d,add_zero] at n ⊢
  exact a n
 exact(ukm n).trans (max_le (a c) (b d))
omit [PerfectRing F 2] in
private lemma uiX (g M m l:E) (k:ℕ)
  (split:M=l+(m^k)^4):
  (g+m^k)^4=(g^4+M)+l:=by
 rw[show (g+m^k)^4=g^4+(m^k)^4 from add_pow_char_pow _ _ 2 2,split]
 rw[add_assoc,add_comm l,add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma iMU {g M m l:E} {s:ℤ} (s0:0<=s)
  (a:deg l<8) (split:M=l+m^8) (source:deg (g^4+M)<=s)
  (n: ∂ g≠0):4*deg (∂ g)<=s:=by
 let v:=g+m^2
 have b:v^4=(g^4+M)+l:=uiX g M m l 2 (by rw[split,<-pow_mul])
 have d: ∂ v = ∂ g:=by unfold v;rw[ufR,uhJ,add_zero]
 have e:v≠0:=by
  intro h
  apply n
  rw[<-d,h]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have f:=ukm (b ▸ pow_ne_zero 4 e)
 rw[<-b,El e] at f
 have c:=ujh v (d ▸ n)
 rw[d] at c
 omega
lemma mgE (R T ν:E) (n:ℤ) (c:T≠0)
  (b: ∂ ν≠0->deg (∂ ν)<=0)
  (m:4*deg T<=n)
  (l:R+ν*T=0\/4*deg (R+ν*T)<=n)
  (d: ∂ (R*T)≠0):
  2*deg (∂ (R*T))<=n:=by
 have a: ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2:=by
  have h:R*T=(R+ν*T)*T+ν*T^2:=by
   linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
  rw[h,ufR,TA ν,uhJ,mul_zero,add_zero]
 rw[a] at d ⊢
 suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2)<=n/2 by omega
 refine aIF ?_ ?_ d
 ·intro dn
  have f:R+ν*T≠0:=by
   intro e
   apply dn
   exact(uh9 _).mpr ⟨0,by rw[e,zero_mul];simp⟩
  have j:=ujh _ dn
  rw[EU f c] at j
  have g:=l.resolve_left f
  omega
 ·intro z
  have dn:=left_ne_zero_of_mul z
  rw[EU dn (pow_ne_zero 2 c),El c]
  have k:=b dn
  omega
lemma hDj (R T ν:E) (n:ℤ) (c:T≠0)
  (b: ∂ ν≠0->deg (∂ ν)<=0)
  (m:4*deg T<=n)
  (l:R+ν*T=0\/4*deg (R+ν*T)<=n)
  (d: ∂ (R*T)≠0):
  2*deg (∂ (R*T))<=n/2+2*deg T:=by
 have a: ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2:=by
  have h:R*T=(R+ν*T)*T+ν*T^2:=by
   linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
  rw[h,ufR,TA ν,uhJ,mul_zero,add_zero]
 rw[a] at d ⊢
 suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2)<=(n/2+2*deg T)/2 by omega
 refine aIF ?_ ?_ d
 ·intro dn
  have f:R+ν*T≠0:=by
   intro e
   apply dn
   exact(uh9 _).mpr ⟨0,by rw[e,zero_mul];simp⟩
  have j:=ujh _ dn
  rw[EU f c] at j
  have g:=l.resolve_left f
  omega
 ·intro z
  have dn:=left_ne_zero_of_mul z
  rw[EU dn (pow_ne_zero 2 c),El c]
  have k:=b dn
  omega
lemma hSZ (R T ν U:E) (n:ℤ) (c:T≠0)
  (q:4*deg T<=n) (l:R+ν*T=0\/4*deg (R+ν*T)<=n)
  (low: ∃ h:E,deg (ν+h^4)<4)
  (k:R/T=U^2) (a: ∂ U≠0):
  8*deg (T*∂ U)<=n+4*deg T:=by
 obtain⟨h,o⟩:=low
 let V:=U+h^2
 have d: ∂ V = ∂ U:=by unfold V;rw[ufR,uhJ,add_zero]
 have f:V≠0:=by
  intro z
  apply a
  rw[<-d,z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have low:2*deg V<=max 3 ((n-4*deg T)/4):=by
  have m:V^2=(R+ν*T)/T+(ν+h^4):=by
   unfold V
   rw[add_pow_char _ _ 2,<-pow_mul,add_div,k,mul_div_cancel_right₀ _ c]
   rw[add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have e:=pow_ne_zero 2 f
  have b:deg (V^2)<=max 3 ((n-4*deg T)/4):=by
   rw[m] at e ⊢
   refine aIF ?_ (fun _=> by omega) e
   intro x
   have g:R+ν*T≠0:=fun z=> x (by rw[z,zero_div])
   rw[ufz g c]
   have p:=l.resolve_left g
   omega
  rw[El f] at b
  exact b
 have j:=ujh V (d ▸ a)
 rw[d] at j
 rw[EU c a]
 omega
inductive VG where
 | product
 | quotient
 | even
 | GW
 | eighth52
 | root41
 | bgU
 | a8j
def VG.cap (t:VG) (n u a:ℤ):ℤ:=
 match t with
 | .product=> n/2
 | .quotient=> u
 | .even=> n/4
 | .root41=> u+3
 | .bgU=> n/4
 | .GW=> n/2+7
 | .eighth52=> a
 | _=> 0
def VG.DJ (t:VG) (G J W R T v:ℤ):Prop:=
 match t with
 | .product=> R+T-(R+T)%2<=v
 | .quotient=> (R+T)%2=0/\G-G%2<=v
 | .even=> W%2=0/\(R+T)%2=0/\G%2=0/\J%2=0/\∃ U:ℤ,2*U=R-T/\T+U-U%2<=v
 | .GW=> W%2=0/\(R+T)%2=0/\(R-T)%4=0/\R+T-(R-T)%8<=v/\G%4=0/\(W-2*R)%4=0/\(G+J-2*R)%4=0
 | .eighth52=> W%2=0/\(R+T)%2=0/\(R-T)%4=0/\(R-T)%8=0/\G%4=0/\(W-2*R)%4=0/\(G+J-2*R)%4=0
 | .root41=> W%2=0/\(R-T)%4=0/\G%2=0/\G-G%4<=v
 | .bgU=> W%2=0/\(R-T)%4=0/\G%4=0 /\
  ∃ ξ ψ:ℤ,2*ξ=W-2*R/\2*ψ=G+J-2*R /\
   T-ψ%2<=v/\T+ξ-ξ%2-ψ<= v
 | .a8j=> G%2=0/\W-W%2-J-G<=v/\-(J%2)<=v
lemma aCB {v:E} (a:v≠0) (d: ∂ v=0) (x:F):
  ord x v % 2=0:=by
 by_contra b
 exact(uq2 x a (by omega)).1 d
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial VE
open scoped BigOperators Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
lemma liY {d e:F[X]} (a:e≠0) [PerfectRing F 2]:
  rationalDerivative (ι d/ι e)=0↔(d*e).derivative=0:=by
 have m (p:F[X]) (pn:p≠0):ι p≠0:=fun z=> pn
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 rw[uv8 _ _ (m _ a)]
 constructor
 ·intro h
  by_contra! z
  exact div_ne_zero (m _ z) (pow_ne_zero 2 (m _ a)) h
 ·intro z
  rw[z,map_zero,zero_div]
lemma hIx {d e:F[X]} (b:IsCoprime d e):
  (d*e).derivative=0↔d.derivative=0/\e.derivative=0:=by
 constructor
 ·intro h
  have a (f g:F[X]) (c:IsCoprime f g) (z:(f*g).derivative=0):f.derivative=0:=by
   rw[derivative_mul] at z
   have l:f∣f.derivative*g:=by
    refine⟨-g.derivative,?_⟩
    linear_combination z
   have d:=c.dvd_of_dvd_mul_right l
   by_cases k:f.natDegree=0
   ·exact derivative_of_natDegree_zero k
   ·by_contra! j
    exact(not_le_of_gt (natDegree_derivative_lt k)) (natDegree_le_of_dvd d j)
  exact⟨a _ _ b h,a _ _ b.symm (by rwa [mul_comm])⟩
 ·rintro⟨m,n⟩
  simp[derivative_mul,m,n]
lemma liU [IsAlgClosed F] (d e:F[X])
  (f:d≠0) (g:e≠0) (c:(d*e).derivative≠0):
  d.natDegree<=d.roots.toFinset.card+(d*e).derivative.natDegree:=by
 let roots:=d.roots.toFinset
 have a (x:F) (_:x∈roots):d.rootMultiplicity x<=(d*e).derivative.rootMultiplicity x+1:=by
  have h:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (d*e) x c
  rw[rootMultiplicity_mul (mul_ne_zero f g)] at h
  omega
 have s:=Finset.sum_le_sum (s:=roots) a
 rw[Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,
  ujo d roots Finset.Subset.rfl] at s
 have b:=uj9 (d*e).derivative roots
 change d.natDegree<=roots.card+_
 omega
lemma edX (j:ℕ) (M b a d e k:F[X])
  (g:0< b.natDegree/\b.natDegree<2^j) (w:e≠0)
  (q:a.derivative.natDegree<=0) (split:M=b+a^(2^j))
  (source:k=M*e^(2^j)+d^(2^j)):
  (d*e).derivative.natDegree<=e.natDegree+k.natDegree/(2^j):=by
 let P:=d+a*e
 have o:0<(2:ℕ)^j:=by positivity
 have x:b≠0:=fun z=> (Nat.ne_of_gt g.1) (by rw[z,natDegree_zero])
 have c:(b*e^(2^j)).natDegree=b.natDegree+2^j*e.natDegree:=by
  rw[natDegree_mul x (pow_ne_zero _ w),natDegree_pow]
 have A:k=b*e^(2^j)+P^(2^j):=by
  rw[source,split]
  unfold P
  rw[add_pow_char_pow _ _ 2 j,mul_pow]
  ring
 have m:2^j*P.natDegree<=k.natDegree/\2^j*e.natDegree<=k.natDegree:=by
  have m:=natDegree_pow P (2^j)
  have B:(b*e^(2^j)).natDegree≠(P^(2^j)).natDegree:=by
   intro eq
   have p:=congrArg (fun n:ℕ=> n%(2^j)) eq
   rw[c,m,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g.2,Nat.mul_mod_right] at p
   exact(Nat.ne_of_gt g.1) p
  rw[A,<- m]
  by_cases l:(P^(2^j)).natDegree<(b*e^(2^j)).natDegree
  ·rw[natDegree_add_eq_left_of_natDegree_lt l]
   omega
  ·have y:(b*e^(2^j)).natDegree<(P^(2^j)).natDegree:=by omega
   rw[natDegree_add_eq_right_of_natDegree_lt y]
   omega
 have v:P.natDegree<=k.natDegree/(2^j):=(Nat.le_div_iff_mul_le o).mpr (by simpa only[mul_comm] using m.1)
 have u:e.natDegree<=k.natDegree/(2^j):=(Nat.le_div_iff_mul_le o).mpr (by simpa only[mul_comm] using m.2)
 have eq:(d*e).derivative=a.derivative*e^2+(P*e).derivative:=by
  have r:P*e=d*e+a*e^2:=by unfold P;ring
  rw[r,derivative_add,derivative_mul (f:=a),RA,mul_zero,add_zero]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*a.derivative*e^2
 have h:(a.derivative*e^2).natDegree<=2*e.natDegree:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have t:(P*e).derivative.natDegree<=P.natDegree+e.natDegree:=
  (natDegree_derivative_le (P*e)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have s:=natDegree_add_le (a.derivative*e^2) (P*e).derivative
 rw[<-eq] at s
 omega
section Ra
open lY Hv ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
lemma hzQ [PerfectRing F 2] (j:ℕ) (J:0< j) (M:F[X])
  (f: ∀ n:ℕ,M.coeff n≠0 -> ∃ j:ℕ,n=2^j) (lc:M.coeff 1≠0):
  ∃ low high:F[X],0< low.natDegree/\low.natDegree<2^j/\high.derivative.natDegree<=0 /\
   M=low+high^(2^j):=by
 have x:0<(2:ℕ)^j:=by positivity
 have N:1<(2:ℕ)^j:=Nat.one_lt_pow (Nat.ne_of_gt J) (by decide)
 let c:=M.support.filter (fun n=> n<2^j)
 let d:=M.support.filter (fun n=> 2^j<=n)
 let A (n:ℕ):=((frobeniusEquiv F 2).symm^[j]) (M.coeff n)
 let low:= ∑ n∈c,monomial n (M.coeff n)
 let high:= ∑ n∈d,monomial (n/(2^j)) (A n)
 have r (n:ℕ) (m:n∈d): ∃ k:ℕ,n=2^j*2^k:=by
  change n∈M.support.filter (fun n=> 2^j<=n) at m
  obtain⟨m,B⟩:=Finset.mem_filter.mp m
  obtain⟨k,q⟩:=f n (mem_support_iff.mp m)
  have O:j<=k:=by
   by_contra! c
   rw[q] at B
   exact(not_le_of_gt (pow_lt_pow_right₀ (by decide:1<(2:ℕ)) c)) B
  exact⟨k-j,by rw[q,<- pow_add,show j+(k-j)=k by omega]⟩
 have y:low.natDegree<=2^j-1:=by
  unfold low
  apply natDegree_sum_le_of_forall_le
  intro n m
  change n∈M.support.filter (fun n=> n<2^j) at m
  have S:=(Finset.mem_filter.mp m).2
  exact(natDegree_monomial_le _).trans (by omega)
 have s:1∈c:=by
  change 1∈M.support.filter (fun n=> n<2^j)
  exact Finset.mem_filter.mpr ⟨mem_support_iff.mpr lc,N⟩
 have o:low.coeff 1=M.coeff 1:=by
  unfold low
  rw[finsetSum_coeff,Finset.sum_eq_single 1]
  ·rw[coeff_monomial,Finsupp.single_eq_same]
  ·intro n _ m
   rw[coeff_monomial,Finsupp.single_eq_of_ne m.symm]
  ·exact fun h=> (h s).elim
 have t:0< low.natDegree:=by
  by_contra! P
  have e:=natDegree_le_iff_coeff_eq_zero.mp P 1 (by decide)
  exact lc (o.symm.trans e)
 have p:high.derivative.natDegree<=0:=by
  unfold high
  rw[map_sum]
  apply natDegree_sum_le_of_forall_le
  intro n m
  obtain⟨k,rfl⟩:=r n m
  rw[Nat.mul_div_cancel_left _ x,derivative_monomial]
  by_cases h:k=0
  ·subst k
   exact natDegree_monomial_le _
  ·have v:2∣2^k:=by
    simpa only[pow_one] using (pow_dvd_pow (2:ℕ) (Nat.pos_of_ne_zero h))
   have z:((2^k:ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr v
   simp[z]
 have w:high^(2^j)=∑ n∈d,monomial n (M.coeff n):=by
  unfold high
  rw[sum_pow_char_pow]
  apply Finset.sum_congr rfl
  intro n m
  obtain⟨k,H⟩:=r n m
  have g:(A n)^2^j=M.coeff n:=
   iterate_frobeniusEquiv_symm_pow_p_pow F 2 (M.coeff n) j
  have D:n/(2^j)*2^j=n:=by
   rw[H,Nat.mul_div_cancel_left _ x]
   ring
  rw[monomial_pow,D,g]
 have u:Disjoint c d:=Finset.disjoint_left.mpr (fun n a b=> by
  change n∈M.support.filter (fun n=> n<2^j) at a
  change n∈M.support.filter (fun n=> 2^j<=n) at b
  have C:=(Finset.mem_filter.mp a).2
  have Q:=(Finset.mem_filter.mp b).2
  omega)
 have l:c∪d=M.support:=by
  ext n
  simp only[c,d,Finset.mem_union,Finset.mem_filter]
  constructor
  ·rintro(⟨h,_⟩|⟨h,_⟩)<;>exact h
  ·intro h
   by_cases C:n<2^j
   ·exact Or.inl ⟨h,C⟩
   ·exact Or.inr ⟨h,by omega⟩
 refine⟨low,high,t,by omega,p,?_⟩
 rw[w]
 unfold low
 rw[<- Finset.sum_union u,l]
 exact M.sum_monomial_eq.symm
lemma dgL: ∃ low high:K[X],
  0< low.natDegree/\low.natDegree<8/\high.derivative.natDegree<=0/\jF=low+high^8:=by
 obtain⟨a,b⟩:=uzT 21 le_rfl
 rw[upX] at a b
 exact hzQ 3 (by decide) jF a b
lemma usP (j:ℕ) (c:0< j): ∃ low high:K[X],
  0< low.natDegree/\low.natDegree<2^j/\high.derivative.natDegree<=0/\jF=low+high^(2^j):=by
 obtain⟨a,b⟩:=uzT 21 le_rfl
 rw[upX] at a b
 exact hzQ j c jF a b
end Ra
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => jO
attribute [local irreducible] jF
private lemma nz (p:K[X]) (a:p≠0):ji p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
lemma ext_deriv {v:E} {m:ℤ} (h: ∂ v≠0->deg (∂ v)<=m)
  (n: ∂ (ext v)≠0):deg (∂ (ext v))<=m:=by
 rw[uh8] at n ⊢
 have a:=(_root_.map_ne_zero ext).mp n
 rw[uec jK _ a]
 exact h a
private lemma cxF (u v:K[X]):(u*v).natDegree<=u.natDegree+v.natDegree:=natDegree_mul_le
private lemma eAR (u v:K[X]):(u+v).natDegree<=max u.natDegree v.natDegree:=natDegree_add_le _ _
lemma eCg {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  (n: ∂ (ji A.nu)≠0):deg (∂ (ji A.nu))<=0:=by
 obtain⟨l,m,_,g,_,split⟩:=dgL
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have j:P.natDegree<=2:=by
  have r:=cxF (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=eAR (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=cxF ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have a:(ji A.nu)^4+ji jF=ji P:=by
  have q:A.nu^4+jF=P:=by
   have h:jF=A.nu^4+P:=A.loc
   rw[h,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw[<-map_pow,<-map_add,q]
 have b:ji jF=ji l+(ji m)^8:=by rw[split,map_add,map_pow]
 have f:deg (ji l)<8:=by rw[spatialDegree_algebraMap];omega
 have d:deg ((ji A.nu)^4+ji jF)<=2:=by
  rw[a,spatialDegree_algebraMap]
  exact_mod_cast j
 have c:=iMU (by decide:(0:ℤ)<=2) f b d n
 omega
lemma dgO {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  : ∃ h:G,deg (ext (ji A.nu)+h^4)<4:=by
 obtain⟨l,m,_,a,_,split⟩:=usP 4 (by decide)
 change l.natDegree<16 at a
 change jF=l+m^16 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have f:P.natDegree<=2:=by
  have r:=cxF (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=eAR (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=cxF ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have b:(A.nu+m^4)^4=l+P:=by
  have h:jF=A.nu^4+P:=A.loc
  rw[show (A.nu+m^4)^4=A.nu^4+(m^4)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul]
  rw[split] at h
  linear_combination -h+((m^16)-P)*CharTwo.two_eq_zero (R:=K[X])
 have d:(A.nu+m^4).natDegree<4:=by
  have c:=natDegree_add_le l P
  rw[<- b,natDegree_pow] at c
  omega
 refine⟨ext (ji m),?_⟩
 rw[<-map_pow,<-map_add,<-map_pow,<-map_add]
 by_cases z:A.nu+m^4=0
 ·rw[z,map_zero,map_zero]
  simp[jO]
 rw[uec jK _ (nz _ z),spatialDegree_algebraMap]
 exact_mod_cast d
lemma flE {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  : ∃ h:G,deg (ext (ji A.nu)+h^8)<8:=by
 obtain⟨l,m,_,a,_,split⟩:=usP 5 (by decide)
 change l.natDegree<32 at a
 change jF=l+m^32 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have f:P.natDegree<=2:=by
  have r:=cxF (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=eAR (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=cxF ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have b:(A.nu+m^8)^4=l+P:=by
  have h:jF=A.nu^4+P:=A.loc
  rw[show (A.nu+m^8)^4=A.nu^4+(m^8)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul]
  rw[split] at h
  linear_combination -h+((m^32)-P)*CharTwo.two_eq_zero (R:=K[X])
 have d:(A.nu+m^8).natDegree<8:=by
  have c:=natDegree_add_le l P
  rw[<- b,natDegree_pow] at c
  omega
 refine⟨ext (ji m),?_⟩
 rw[<-map_pow,<-map_add,<-map_pow,<-map_add]
 by_cases z:A.nu+m^8=0
 ·rw[z,map_zero,map_zero]
  simp[jO]
 rw[uec jK _ (nz _ z),spatialDegree_algebraMap]
 exact_mod_cast d
