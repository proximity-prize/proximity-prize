import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
set_option Elab.async false
set_option linter.all false
section UnitGroupOfGradedShearCapture6407
section
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T
open ucF hiding ABY
open scoped BigOperators Classical
set_option maxHeartbeats 1800000
abbrev EpZ (w W s q T d:ℕ):=
 {i:Bmd w W s q T//ABY i.1.val=d}
variable {K:Type*} [Field K]
noncomputable def extend (w W s q T d:ℕ):
  (EpZ w W s q T d->K)→ₗ[K](Bmd w W s q T->K) where
 toFun u i:=if h:ABY i.1.val=d then u ⟨i,h⟩ else 0
 map_add' u v:=by
  funext i
  let pos:=ABY i.1.val=d
  change (if h:pos then (u+v) ⟨i,h⟩ else 0)=
   (if h:pos then u ⟨i,h⟩ else 0)+(if h:pos then v ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
 map_smul' a u:=by
  funext i
  let pos:=ABY i.1.val=d
  change (if h:pos then (a • u) ⟨i,h⟩ else 0)=
   a • (if h:pos then u ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
noncomputable def restrict (w W s q T d:ℕ):
  (Bmd w W s q T->K)→ₗ[K](EpZ w W s q T d->K) where
 toFun u i:=u i.val
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
theorem G4D (w W s q T d:ℕ) (u:EpZ w W s q T d->K):
  restrict w W s q T d (extend w W s q T d u)=u:=by
 funext ⟨i,hi⟩
 change (if h:ABY i.1.val=d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩
 rw[dif_pos hi]
private theorem G1z {w W s q T d:ℕ} (u:EpZ w W s q T d->K)
  (e:UK w W s) (h:¬ABY e.val=d):
  decode (width q T) (extend w W s q T d u) e=0:=by
 unfold decode
 have ex:(fun t:Fin (width q T e)=>extend w W s q T d u ⟨e,t⟩)=0:=by
  funext i
  change (if hi:ABY e.val=d then u ⟨⟨e,i⟩,hi⟩ else 0)=0
  rw[dif_neg h]
 rw[ex,map_zero]
 rfl
private theorem Lg {R:Type*} [CommRing R] (e:ℕ×ℕ×ℕ×ℕ) (hr:e.2.1<2):
  Homogeneous (ABY e) (ucS (A:=R) e):=by
 rcases e with ⟨k,r,b,a⟩
 change r<2 at hr
 intro l j hj
 apply Polynomial.ext
 intro i
 rw[Jjt k r b a hr,coeff_zero]
 change l+j≠2*b+r+k at hj
 by_cases r0:r=0
 .rw[if_pos r0]
  have e:¬ (l=k/\j=2*b/\i=2*a):=by
   rintro ⟨lh,jh,_⟩
   omega
  rw[if_neg e]
 .rw[if_neg r0]
  have r1:r=1:=by omega
  have e:¬ ((l=k/\j=2*b+1/\i=2*a) \/
    (l=k+1/\j=2*b/\i=2*a+1)):=by
   rintro (⟨lh,jh,_⟩|⟨lh,jh,_⟩)<;>omega
  rw[if_neg e]
theorem Mwz {w W s q T d:ℕ} (hw:0<w) (u:EpZ w W s q T d->K):
  Homogeneous d (source q T (extend w W s q T d u)):=by
 intro k j ZU
 unfold source
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro e _
 by_cases h:ABY e.val=d
 .simp only[cC,coeff_C_mul]
  have r:=((uew _ _ _ hw _ _ _ _).mp e.property).1
  rw[Lg e.val r k j (fun g=>ZU (g.trans h)),mul_zero]
 .rw[G1z u e h]
  simp[cC]
theorem Sxz [CharP K 2] {w W s q T d:ℕ} (hw:0<w)
  (P:Wa (Polynomial K)) (inv:ADM P=0) (sp:P.natDegree<=s)
  (wg:AAE w P<=W) (AAq:UT q P<=T) (yc:Homogeneous d P):
  ∃ u:EpZ w W s q T d->K,source q T (extend w W s q T d u)=P:=by
 obtain ⟨v,hv⟩:=IDu hw P inv sp wg AAq
 let u:=restrict w W s q T d v
 have e:extend w W s q T d u=v:=by
  funext i
  change (if hi:ABY i.1.val=d then v i else 0)=v i
  split_ifs with hi
  .rfl
  .have rd:=u5N hw v
   rw[hv] at rd
   rw[<-congrFun rd i]
   unfold uf8.read coord
   have top:i.1.val.1+(2*i.1.val.2.2.1+i.1.val.2.1)≠d:=by
    unfold ABY at hi
    omega
   have e:=yc i.1.val.1 _ top
   rw[e]
   simp
 exact ⟨u,by rw[e];exact hv⟩
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw
open uck uf8 ucK ucF
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K => Wa (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
abbrev DPo (w W s q T J t h:ℕ):=
 {d:Fin (W+1)//tax w t J d.val<=W/\MG J d.val<=s/\MG J d.val*(q+h)<=T}
abbrev AJh (w W s q T J t h:ℕ):=
 (d:DPo w W s q T J t h) ×
  EpZ w (W-tax w t J d.val.val) (s-MG J d.val.val) q
   (T-MG J d.val.val*(q+h)) (d.val.val-MG J d.val.val)
noncomputable def Sku (w W s q T:ℕ):
  (uf8.Bmd w W s q T->K)→ₗ[K] CP K where
 toFun:=source q T
 map_add':=FEP
 map_smul' b u:=by rw[GAj,Algebra.smul_def];rfl
noncomputable def CWQ (a:R K) (w W s q T J:ℕ)
  (u:AJh w W s q T J a.natDegree (AND a)->K)
  (d:DPo w W s q T J a.natDegree (AND a)):CP K:=
 source q (T-MG J d.val.val*(q+AND a))
  (extend w (W-tax w a.natDegree J d.val.val) (s-MG J d.val.val) q
   (T-MG J d.val.val*(q+AND a)) (d.val.val-MG J d.val.val) (fun i=>u ⟨d,i⟩))
noncomputable def CcY (a:R K) (w W s q T J:ℕ):
  (AJh w W s q T J a.natDegree (AND a)->K)→ₗ[K] CP K where
 toFun u:=∑ d:DPo w W s q T J a.natDegree (AND a),
  BAs a a.derivative^(MG J d.val.val)*CWQ a w W s q T J u d
 map_add' u v:=by
  change (∑ d,BAs a a.derivative^MG J d.val.val*CWQ a w W s q T J (u+v) d)=
   (∑ d,BAs a a.derivative^MG J d.val.val*CWQ a w W s q T J u d)+
   (∑ d,BAs a a.derivative^MG J d.val.val*CWQ a w W s q T J v d)
  rw[<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold CWQ
  rw[show (fun i=>(u+v) ⟨d,i⟩)=(fun i=>u ⟨d,i⟩)+(fun i=>v ⟨d,i⟩) from rfl,
   map_add,FEP,mul_add]
 map_smul' b u:=by
  change (∑ d,BAs a a.derivative^MG J d.val.val*CWQ a w W s q T J (b • u) d)=
   b • (∑ d,BAs a a.derivative^MG J d.val.val*CWQ a w W s q T J u d)
  rw[Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold CWQ
  rw[show (fun i=>(b • u) ⟨d,i⟩)=b • (fun i=>u ⟨d,i⟩) from rfl,
   map_smul]
  rw[show source q _ (b • _)=b • source q _ _ from (Sku _ _ _ _ _).map_smul b _]
  exact mul_smul_comm _ _ _
theorem GSz (a:R K) (w W s q T J:ℕ) (hw:0<w)
  (u:AJh w W s q T J a.natDegree (AND a)->K)
  (d:DPo w W s q T J a.natDegree (AND a)):
  Homogeneous d.val.val
   (BAs a a.derivative^(MG J d.val.val)*CWQ a w W s q T J u d):=by
 have hd:=Mwz hw (fun i=>u ⟨d,i⟩)
 have h:=u7S (Jor (Mrx a a.derivative)
  (MG J d.val.val)) hd
 simp only[Nat.mul_one] at h
 rw[show MG J d.val.val+(d.val.val-MG J d.val.val)=d.val.val from by unfold MG;omega] at h
 exact h
theorem M1N (a:R K) (w W s q T J:ℕ) (hw:0<w)
  (u:AJh w W s q T J a.natDegree (AND a)->K)
  (d:DPo w W s q T J a.natDegree (AND a)):
  Bmo d.val.val (CcY a w W s q T J u)=
   BAs a a.derivative^(MG J d.val.val)*CWQ a w W s q T J u d:=by
 change Bmo d.val.val (∑ d':DPo w W s q T J a.natDegree (AND a),
  BAs a a.derivative^MG J d'.val.val*CWQ a w W s q T J u d')=_
 rw[JqN,Finset.sum_eq_single d]
 .exact ICV (GSz a w W s q T J hw u d)
 .intro e _ ne
  rw[ICU (GSz a w W s q T J hw u e),if_neg]
  exact fun h=>ne (Subtype.ext (Fin.ext h.symm))
 .simp
theorem Jny {a:R K} (an:a≠0) (w W s q T J:ℕ) (hw:0<w):
  Function.Injective (CcY a w W s q T J):=by
 have lin:=G2x (b:=a.derivative) an
 have ne:BAs a a.derivative≠0:=by
  intro z
  rw[z,natDegree_zero] at lin
  contradiction
 intro u v eq
 funext ⟨d,i⟩
 have e:=congrArg (Bmo d.val.val) eq
 rw[M1N a w W s q T J hw u d,M1N a w W s q T J hw v d] at e
 have sl:=mul_left_cancel₀ (pow_ne_zero _ ne) e
 unfold CWQ at sl
 have K8:=congrArg (uf8.read w
  (W-tax w a.natDegree J d.val.val) (s-MG J d.val.val) q
  (T-MG J d.val.val*(q+AND a))) sl
 rw[u5N hw,u5N hw] at K8
 have re:=congrArg (restrict (K:=K) w (W-tax w a.natDegree J d.val.val)
  (s-MG J d.val.val) q (T-MG J d.val.val*(q+AND a))
  (d.val.val-MG J d.val.val)) K8
 rw[G4D,G4D] at re
 exact congrFun re i
theorem M1O {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1<w) (P:CP K) (inv:ADM P=0)
  (wt:AAE w P<=W) (sl:P.natDegree<=s) (md:UT q P<=T)
  (Kw:(BAr (A3Q a) P).natDegree<=J):
  ∃ u,CcY a w W s q T J u=P:=by
 obtain ⟨Q,props,total⟩:=SKv an ab w W s q T J hw inv wt sl md Kw
 have AwS (d:DPo w W s q T J a.natDegree (AND a)):
   ∃ u:EpZ w (W-tax w a.natDegree J d.val.val) (s-MG J d.val.val) q
     (T-MG J d.val.val*(q+AND a)) (d.val.val-MG J d.val.val)->K,
    source q (T-MG J d.val.val*(q+AND a)) (extend _ _ _ _ _ _ u)=Q d.val.val:=by
  obtain ⟨h,z,s,w,t,_,_⟩:=props d.val.val (Nat.lt_succ_iff.mp d.val.isLt)
  exact Sxz (by omega) _ z s w t h
 choose u eu using AwS
 refine ⟨fun d=>u d.1 d.2,?_⟩
 let g (d:Fin (W+1)):=BAs a a.derivative^(MG J d.val)*Q d.val
 have e:CcY a w W s q T J (fun d=>u d.1 d.2)=
   ∑ d:DPo w W s q T J a.natDegree (AND a),g d.val:=by
  change (∑ d,BAs a a.derivative^MG J d.val.val*
    CWQ a w W s q T J (fun d=>u d.1 d.2) d)=_
  apply Finset.sum_congr rfl
  intro d _
  unfold CWQ g
  rw[eu d]
 rw[e]
 have LR:=Fintype.sum_of_injective
  (Subtype.val:DPo w W s q T J a.natDegree (AND a)->Fin (W+1))
  Subtype.val_injective (fun d=>g d.val) g (fun d dh=>by
   have hz:Q d.val=0:=by
    by_contra hn
    have IvM:=(props d.val (Nat.lt_succ_iff.mp d.isLt)).2.2.2.2.2.1 hn
    exact dh ⟨⟨d,IvM⟩,rfl⟩
   simp[g,hz]) (fun _=>rfl)
 rw[LR]
 change (∑ d:Fin (W+1),BAs a a.derivative^(MG J d.val)*Q d.val)=P
 rw[Fin.sum_univ_eq_sum_range (fun d=>BAs a a.derivative^(MG J d)*Q d)]
 exact total
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw
open uck uf8 ucK ucF
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K => Wa (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
private theorem FnQ {a:R K} (an:a≠0):BAs a a.derivative≠0:=by
 intro z
 have h:=G2x (b:=a.derivative) an
 rw[z,natDegree_zero] at h
 contradiction
theorem Seg {a:R K} (an:a≠0) (w:ℕ) (hw:1<=w) (n:ℕ):
  AAE w (BAs a a.derivative^n)=n*(w-1+a.natDegree):=by
 have Ln:=FnQ an
 induction n with
 | zero=>
  simp only[pow_zero,zero_mul]
  apply Nat.eq_zero_of_le_zero
  apply (ug4 _ _ _).mpr
  intro k j i h
  have kz:k=0:=by by_contra nk;simp[coeff_one,nk] at h
  subst k
  have jz:j=0:=by by_contra nj;simp[coeff_one,nj] at h
  subst j
  have iz:i=0:=by by_contra ni;simp[coeff_one,ni] at h
  simp[iz]
 | succ n ih=>
  rw[pow_succ,CCt w (pow_ne_zero _ Ln) Ln,ih,Mp8 w hw an,Nat.succ_mul]
theorem SQP {a:R K} (an:a≠0) (q n:ℕ):
  UT q (BAs a a.derivative^n)=n*(q+AND a):=by
 have Ln:=FnQ an
 induction n with
 | zero=>
  simp only[pow_zero,zero_mul]
  apply Nat.eq_zero_of_le_zero
  apply (ujW _ _ _).mpr
  intro k j i hz
  have kz:k=0:=by by_contra nk;simp[coeff_one,nk] at hz
  subst k
  have jz:j=0:=by by_contra nj;simp[coeff_one,nj] at hz
  subst j
  have iz:i=0:=by by_contra ni;simp[coeff_one,ni] at hz
  subst i
  simp
 | succ n ih=>rw[pow_succ,Ep9 q (pow_ne_zero _ Ln) Ln,ih,Mp7 q an,Nat.succ_mul]
theorem u4c {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1<w)
  (u:AJh w W s q T J a.natDegree (AND a)->K):
  let P:=CcY a w W s q T J u
  ADM P=0/\P.natDegree<=s/\AAE w P<=W/\UT q P<=T/\
   (BAr (A3Q a) P).natDegree<=J:=by
 let D:=DPo w W s q T J a.natDegree (AND a)
 let LinePow (d:D):CP K:=BAs a a.derivative^MG J d.val.val
 let Q (d:D):CP K:=CWQ a w W s q T J u d
 let term (d:D):=LinePow d*Q d
 have AwS (d:D):ADM (term d)=0/\(term d).natDegree<=s/\
    AAE w (term d)<=W/\UT q (term d)<=T:=by
  obtain ⟨qi,qs,qw,qt⟩:=unI (show 0<w by omega)
   (extend w (W-tax w a.natDegree J d.val.val) (s-MG J d.val.val) q
    (T-MG J d.val.val*(q+AND a)) (d.val.val-MG J d.val.val) (fun i=>u ⟨d,i⟩))
  change ADM (Q d)=0 at qi
  change (Q d).natDegree<=_ at qs
  change AAE w (Q d)<=_ at qw
  change UT q (Q d)<=_ at qt
  have di:ADM (LinePow d)=0:=F9V _ _ (Mp5 a)
  have rn:LinePow d≠0:=pow_ne_zero _ (FnQ an)
  have sl:(LinePow d).natDegree=MG J d.val.val:=by
   unfold LinePow
   rw[natDegree_pow,G2x (b:=a.derivative) an,mul_one]
  have M5:AAE w (LinePow d)=tax w a.natDegree J d.val.val:=
   Seg an w hw.le _
  have rt:UT q (LinePow d)=MG J d.val.val*(q+AND a):=
   SQP an q _
  obtain ⟨O1,ss,tt⟩:=d.property
  refine ⟨by simp[term,urS,di,qi],natDegree_mul_le.trans (by omega),?_,?_⟩
  .by_cases zero:Q d=0
   .simp[term,zero,AAE]
   .unfold term
    rw[CCt _ rn zero,M5]
    omega
  .by_cases zero:Q d=0
   .apply (ujW _ _ _).mpr
    simp[term,zero]
   .unfold term
    rw[Ep9 _ rn zero,rt]
    omega
 have oI (d:D):∀ k,
   ((shift (A3Q a) (baseChange (F:=FractionRing (R K)) (term d))).coeff k).natDegree<=J:=by
  have hom:=GSz a w W s q T J (by omega) u d
  change Homogeneous d.val.val (term d) at hom
  apply (M07
   (IBx (IBv (F:=FractionRing (R K)) hom) (A3Q a))).mpr
  rw[Mv1,Mvw]
  apply (M2Y (F:=FractionRing (R K)) an ab _ _).mp
  change line a a.derivative^MG J d.val.val∣CRt (LinePow d*Q d)
  unfold LinePow
  rw[map_mul,map_pow,Mv0]
  exact dvd_mul_right _ _
 change ADM (∑ d:D,term d)=0/\(∑ d:D,term d).natDegree<=s/\
   AAE w (∑ d:D,term d)<=W/\UT q (∑ d:D,term d)<=T/\
   (BAr (A3Q a) (∑ d:D,term d)).natDegree<=J
 refine ⟨?_,natDegree_sum_le_of_forall_le _ _ (fun d _=>(AwS d).2.1),?_,?_,?_⟩
 .have e (A:Finset D):ADM (∑ d∈A,term d)=0:=by
   induction A using Finset.induction_on with
   | empty=>simp[ADM]
   | insert d A h ih=>rw[Finset.sum_insert h,u37,(AwS d).1,ih,zero_add]
  exact e _
 .apply (ug4 _ _ _).mpr
  intro k j i hz
  simp only[finsetSum_coeff] at hz
  obtain ⟨d,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
  exact (ug4 _ _ _).mp (AwS d).2.2.1 k j i hs
 .apply (ujW _ _ _).mpr
  intro k j i hz
  simp only[finsetSum_coeff] at hz
  obtain ⟨d,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
  have h:=(ujW _ _ _).mp (AwS d).2.2.2 k j i hs
  simp only[finsetSum_coeff]
  have LJ1:(∑ e:D,(((term e).coeff k).coeff j).coeff i).natDegree<=T-q*(j+k):=by
   apply natDegree_sum_le_of_forall_le
   intro e _
   by_cases es:(((term e).coeff k).coeff j).coeff i=0
   .rw[es,natDegree_zero]
    exact Nat.zero_le _
   .have:=(ujW _ _ _).mp (AwS e).2.2.2 k j i es
    omega
  omega
 .apply (u97 _ _ _).mpr
  intro k
  rw[map_sum,map_sum,finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun d _=>oI d k
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T ucF
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K => Wa (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def IdD (a:R K) (w W s q T J:ℕ) (F:CP K):
  Submodule K (AJh w W s q T J a.natDegree (AND a)->K):=
 (LinearMap.range (LinearMap.mulLeft K F)).comap (CcY a w W s q T J)
theorem Rnj (a:R K) (F G:CP K):
  BAr (A3Q a) (F*G)=
   BAr (A3Q a) F*BAr (A3Q a) G:=by
 unfold BAr
 simp only[map_mul]
theorem MvT (a:R K) {F:CP K} (fn:F≠0):
  BAr (A3Q a) F≠0:=by
 intro eq
 apply fn
 have L9:Polynomial.Bivariate.swap
   (shift (A3Q a) (baseChange (F:=FractionRing (R K)) F))=0:=eq
 have AHX:shift (A3Q a) (baseChange (F:=FractionRing (R K)) F)=0:=
  Polynomial.Bivariate.swap.injective (L9.trans (map_zero _).symm)
 have Lcz:baseChange (F:=FractionRing (R K)) F=0:=
  (taylorEquiv (C (A3Q a)*Polynomial.X)).injective
   (AHX.trans (map_zero _).symm)
 ext k j
 have e:=congrArg (fun P=>P.coeff k) Lcz
 rw[Icw,coeff_zero] at e
 have ee:F.coeff k=0:=(Polynomial.map_injective
  (algebraMap (R K) (FractionRing (R K)))
  (IsFractionRing.injective (R K) (FractionRing (R K)))) (by simpa using e)
 simp[ee]
attribute [local irreducible] CcY BAr
theorem FWx {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1<w) (F:CP K)
  (fn:F≠0) (lin:F.natDegree=1) (inv:ADM F=0)
  (Kw:(BAr (A3Q a) F).natDegree=4):
  ∃ f:IdD a w W s q T J F→ₗ[K]
    (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) a.natDegree (AND a)->K),
   Function.Injective f:=by
 let KG:=IdD a w W s q T J F
 let src:=CcY a w W s q T J
 let K5:=LinearMap.mulLeft K F
 have mi:Function.Injective K5:=fun _ _ e=>mul_left_cancel₀ fn e
 let inside:KG→ₗ[K]LinearMap.range K5:=
  LinearMap.codRestrict (LinearMap.range K5) (src.comp KG.subtype) fun u=>u.property
 let H:KG→ₗ[K]CP K:=(LinearEquiv.ofInjective K5 mi).symm.toLinearMap.comp inside
 have e (u:KG):src u.val=F*H u:=by
  have h:=(LinearEquiv.ofInjective K5 mi).apply_symm_apply (inside u)
  exact (congrArg Subtype.val h).symm
 let co:=CcY a w (W-AAE w F) (s-1) q (T-UT q F) (J-4)
 have ci:Function.Injective co:=Jny an w (W-AAE w F) (s-1) q (T-UT q F) (J-4) (by omega)
 have mem (u:KG):H u∈LinearMap.range co:=by
  by_cases hz:H u=0
  .rw[hz]
   exact Submodule.zero_mem _
  obtain ⟨gi,gs,gw,gm,gy⟩:=u4c an ab w W s q T J hw u.val
  change ADM (src u.val)=0 at gi
  change (src u.val).natDegree<=s at gs
  change AAE w (src u.val)<=W at gw
  change UT q (src u.val)<=T at gm
  change (BAr (A3Q a) (src u.val)).natDegree<=J at gy
  rw[e u,urS,inv,zero_mul,zero_add] at gi
  rw[e u,natDegree_mul fn hz,lin] at gs
  rw[e u,CCt _ fn hz] at gw
  rw[e u,Ep9 _ fn hz] at gm
  rw[e u,Rnj,
   natDegree_mul (MvT a fn) (MvT a hz),Kw] at gy
  obtain ⟨v,hv⟩:=M1O an ab w (W-AAE w F) (s-1) q (T-UT q F) (J-4) hw (H u)
   ((mul_eq_zero.mp gi).resolve_left fn) (by omega) (by omega) (by omega) (by omega)
  exact ⟨v,hv⟩
 let K4:=LinearMap.codRestrict (LinearMap.range co) H mem
 let out:=(LinearEquiv.ofInjective co ci).symm.toLinearMap
 refine ⟨out.comp K4,?_⟩
 intro u v h
 change out (K4 u)=out (K4 v) at h
 have hin:K4 u=K4 v:=(LinearEquiv.ofInjective co ci).symm.injective h
 have Kj:H u=H v:=congrArg Subtype.val hin
 have seq:src u.val=src v.val:=by rw[e u,e v,Kj]
 have si:Function.Injective src:=Jny an w W s q T J (by omega)
 exact Subtype.ext (si seq)
theorem FWy {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1<w) (F:CP K)
  (ADE:Irreducible F) (LP:Irreducible (AZy F))
  (lin:F.natDegree=1) (inv:ADM F=0)
  (u:AJh w W s q T J a.natDegree (AND a)->K)
  (AOM:u∉IdD a w W s q T J F):
  resultant F (CcY a w W s q T J u) 1 s≠0:=by
 let G:=CcY a w W s q T J u
 have uni:=Jny an w W s q T J (by omega)
 have Gne:G≠0:=by
  intro e
  have u0:u=0:=uni (e.trans (map_zero _).symm)
  exact AOM (u0 ▸ Submodule.zero_mem _)
 obtain ⟨gi,gs,gw,gm,_⟩:=u4c an ab w W s q T J hw u
 apply GAb F G 1 s LP lin (by decide) gs Gne
 rintro ⟨c,h⟩
 obtain ⟨P,e,_,_,_,_⟩:=JjN ADE (by omega) Gne inv gi q T w W s gs gw gm ⟨c,h⟩
 exact AOM ⟨P,e.symm⟩
end ProximityPrize.SubmissionBinaryLower.udR
end
namespace ProximityPrize.SubmissionBinaryLower.uBQx
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ubo ujb
open uACu ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X
section
end
section
end
end ProximityPrize.SubmissionBinaryLower.uBQx
namespace ProximityPrize.SubmissionBinaryLower.udH
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ubo ujb
open ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.udH
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ubo ujb
open ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
end ProximityPrize.SubmissionBinaryLower.udR
end
end UnitGroupOfGradedShearCapture6407
section UnitGroupOfNativeCompanionInfinity6434
section
namespace ProximityPrize.SubmissionBinaryLower.udR
section
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ubo ujb uby
open ucV
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
local notation "CP" K => Wa (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
noncomputable def Oex (w W s q T:ℕ):(CP K)→ₗ[K]Ajn K w W s q T where
 toFun:=uf8.read w W s q T
 map_add' _ _:=by funext i;simp[uf8.read,coord]
 map_smul' _ _:=by funext i;simp[uf8.read,coord,Polynomial.coeff_smul]
noncomputable def BJn (a:R K) (w W s q T J:ℕ):
  (AJh w W s q T J a.natDegree (AND a)->K)→ₗ[K] Ajn K w W s q T:=
 (Oex w W s q T).comp (CcY a w W s q T J)
attribute [local irreducible] CcY
theorem u8S {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1<w)
  (u:AJh w W s q T J a.natDegree (AND a)->K):
  source q T (BJn a w W s q T J u)=CcY a w W s q T J u:=by
 obtain ⟨gi,gs,gw,gm,_⟩:=u4c an ab w W s q T J hw u
 obtain ⟨v,e⟩:=IDu (by omega:0<w) _ gi gs gw gm
 change source q T (uf8.read w W s q T
  (CcY a w W s q T J u))=_
 rw[<-e,u5N (by omega)]
attribute [local irreducible] BJn
end
section
open Polynomial ubi ubw uck uf8
open ucK ueF ug8 ucF
open udC
open scoped BigOperators
variable {K:Type} [Field K] [CharP K 2]
theorem M1P (a:K[X][X]) (w W s q T J:ℕ) (hw:0<w)
  (u:AJh w W s q T J a.natDegree (AND a)->K)
  (k j:ℕ) (hj:J+s<j):((CcY a w W s q T J u).coeff k).coeff j=0:=by
 change ((∑ d:DPo w W s q T J a.natDegree (AND a),
  BAs a a.derivative^MG J d.val.val*CWQ a w W s q T J u d).coeff k).coeff j=0
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro d _
 apply GSz a w W s q T J hw u d k j
 have h:=d.property.2.1
 unfold MG at h
 omega
theorem M5C {a:K[X][X]} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ} (hw:1<w) (x:K) (y:K[X]) (hy:y.natDegree<=q)
  (u:AJh w W s q T J a.natDegree (AND a)->K) (j:ℕ):
  Bounds ((A4t x y (BJn a w W s q T J u)).coeff j) (s+3*j) (J+s) T:=by
 let v:=BJn a w W s q T J u
 have hw0:0<w:=by omega
 have h:=ukd.sum (J:=J+s) (T:=T) x y q hy hw0 (decode (width q T) v)
 have wt (e:UK w W s) (hn:decode (width q T) v e≠0):
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T:=by
  have hg:=u0F (fun e:UK w W s=>q*uck.ABY e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*uck.ABY e.1<=T at hg
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  unfold uck.ABY at hg
  omega
 have wy (e:UK w W s) (hn:decode (width q T) v e≠0):
   2*e.1.2.2.1+e.1.2.1<=J+s:=by
  have identity:coord (CcY a w W s q T J u) e=decode (width q T) v e:=by
   rw[<-u8S an ab w W s q T J hw u]
   change coord (∑ e',cC (decode (width q T) v e')*ucS e'.1) e=_
   exact EGl hw0 _ _
  by_contra! he
  apply hn
  rw[<-identity]
  unfold coord
  rw[M1P a w W s q T J hw0 u _ _ he,coeff_zero]
 exact (h wt wy j).mono (by omega) le_rfl le_rfl
end
end ProximityPrize.SubmissionBinaryLower.udR
section
namespace ProximityPrize.SubmissionBinaryLower.udH
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
noncomputable abbrev Eqd (B:Type*) (s m b J T H:ℕ):=
 OrZ Empty B s m b J T H
end ProximityPrize.SubmissionBinaryLower.udH
end
section
namespace ProximityPrize.SubmissionBinaryLower.uBQu
open Polynomial ubi ubw ucq
open uck uf8 ucz ucK ubo
open udC uAYJ uf4 uAYK
open und ujb ut1 ucV urJ
open udH ucT.Weighted umc up3
open scoped BigOperators Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I] [DecidableEq I]
end ProximityPrize.SubmissionBinaryLower.uBQu
end
section
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (Eqd)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
abbrev AyE (B:Type*) (s JB T H:ℕ) (depth degree:B->ℕ):=
 Σ i:B,Σ j:Fin (depth i),↥(EHp s JB T H (degree i) j.val)
abbrev Aua (B:Type*) (s JB T H:ℕ) (depth:B->ℕ):=
 Σ i:B,Σ j:Fin (depth i),↥(EHW s JB T H j.val)
theorem SMg {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv regularPrimary:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (regularPrimary r) s (AJv r) J (T+s*H)))+
    Fintype.card (Aua B s JB T H AWH)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (AyE B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*regularPrimary r+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=by
 classical
 let U:=AJh w W s q T J d.natDegree (AND d)->K
 let V:=Aux K AJg orders s 1 q T H
 let C:=AyE B s JB T H AWH db->K
 let bx:=x ∘ KG
 let byv:=y ∘ KG
 let bf (r:B):=localized (bx r) (byv r) fc
 let At7:(U×V)→ₗ[K](Ajn K w W s q T×V):=
  ((BJn d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let BAt:=(BJn d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let CWS:=(ABd AJg orders x y fc).comp
  (At7.comp (LinearMap.fst K (U×V) C))
 let Boy:((U×V)×C)→ₗ[K]((r:R)->ubo.ATL (regularPrimary r) s (AJv r) J (T+s*H)->K):=
  LinearMap.pi (fun i=>
   (ubo.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H)).comp BAt)
 let zread (i:B):C→ₗ[K] D2M K s JB T H (db i) (AWH i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (AWH i):=
  (ug8.Acf (bf i) (a i) (L i) (A4t (bx i) (byv i))).comp
   (BAt.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BDt:((U×V)×C)→ₗ[K](Aua B s JB T H AWH->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=CWS.prod (Boy.prod BDt)
 have bz (uvz:(U×V)×C) (h:BDt uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0<w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H:=
  G4N (by omega) _ _ (hy (KG r)) fc F heq height AY6 j
 have unique:∀ u,rows u=0 ->out u=0 ->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:ABd AJg orders x y fc (BJn d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:BJn d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=D0n AJg orders x y fc hw0 hs hH hy hfc ord ATb
   (BJn d w W s q T J u,v) p uu
  have ez:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:BAt ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.Acf (bf i) (a i) (L i) g
    (BAt ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (B5D _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.HTO (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (A6n i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K AJg s q T ×
    (((r:R)->ubo.ATL (regularPrimary r) s (AJv r) J (T+s*H)->K)×(Aua B s JB T H AWH->K)))+
    Module.finrank K (AJh w (W-AAE w F) (s-1) q (T-UT q F)
     (J-4) d.natDegree (AND d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using AN3
 obtain ⟨co,inj⟩:=FWx dn dp w W s q T J hw F ADE.ne_zero slope inv Kw
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=FWt rows out _ co inj unique sz
 let U':=BJn d w W s q T J u
 have hp:ABd AJg orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=FWy dn dp w W s q T J hw F ADE Ai0 slope inv u notBad
 have Bbg:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ Bbg,?_,?_,?_⟩
 .exact uyy AJg orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have er:Boy ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.GTI F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 .have eb:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.Acf (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T:=by
   rcases hJB with h | h
   .exact (IC6 hw (bx i) (byv i) (hy (KG i)) U' j).mono le_rfl h le_rfl
   .exact (M5C dn dp hw (bx i) (byv i) (hy (KG i)) u j).mono le_rfl h le_rfl
  exact ug8.HW1 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem SMk {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (AJg (reg r)) s (AJv r) J (T+s*H)))+
    Fintype.card (Aua B s JB T H AWH)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (AyE B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*AJg (reg r)+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=
 SMg hw hs hH hJB x y hy orders AJg reg KG AJv
  (fun r=>AJg (reg r)) AWH fc F heq height ADE slope inv Ai0 d dn dp
  Kw AY6 ord ATb a L db hd A6n ha hL AN3
end ProximityPrize.SubmissionBinaryLower.uda
end
section
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH uda
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem interpolate {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (total:totalDegree F=5)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (AJg (reg r)) s (AJv r) J (T+s*H)))+
    Fintype.card (Aua B s JB T H AWH)+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (AyE B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\totalDegree (source q T u)<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*AJg (reg r)+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=by
 classical
 let U:=AMF w W s q T J->K
 let V:=Aux K AJg orders s 1 q T H
 let C:=AyE B s JB T H AWH db->K
 let bx:=x ∘ KG
 let byv:=y ∘ KG
 let bf (r:B):=localized (bx r) (byv r) fc
 let At7:(U×V)→ₗ[K](Ajn K w W s q T×V):=
  ((udH.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let BAt:=(udH.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let CWS:=(ABd AJg orders x y fc).comp
  (At7.comp (LinearMap.fst K (U×V) C))
 let Boy:((U×V)×C)→ₗ[K]((r:R)->ubo.ATL (AJg (reg r)) s (AJv r) J (T+s*H)->K):=
  LinearMap.pi (fun i=>
   (ubo.equations F (x (reg i)) (y (reg i)) (AJg (reg i)) (AJv i) J (T+s*H)).comp BAt)
 let zread (i:B):C→ₗ[K] D2M K s JB T H (db i) (AWH i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (AWH i):=
  (ug8.Acf (bf i) (a i) (L i) (A4t (bx i) (byv i))).comp
   (BAt.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BDt:((U×V)×C)→ₗ[K](Aua B s JB T H AWH->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=CWS.prod (Boy.prod BDt)
 have bz (uvz:(U×V)×C) (h:BDt uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0<w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H:=
  G4N (by omega) _ _ (hy (KG r)) fc F heq height AY6 j
 have unique:∀ u,rows u=0 ->out u=0 ->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:ABd AJg orders x y fc (udH.extend w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:udH.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=D0n AJg orders x y fc hw0 hs hH hy hfc ord ATb
   (udH.extend w W s q T J u,v) p uu
  have ez:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:BAt ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.Acf (bf i) (a i) (L i) g
    (BAt ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (B5D _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.HTO (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (A6n i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K AJg s q T ×
    (((r:R)->ubo.ATL (AJg (reg r)) s (AJv r) J (T+s*H)->K)×(Aua B s JB T H AWH->K)))+
    Module.finrank K (AMF w (W-AAE w F) (s-1) q (T-UT q F)
     (J-5)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using AN3
 have sz':Module.finrank K (Rows K AJg s q T ×
    (((r:R)->ubo.ATL (AJg (reg r)) s (AJv r) J (T+s*H)->K)×(Aua B s JB T H AWH->K)))+
    Module.finrank K (AMF w (W-AAE w F) (s-F.natDegree) q (T-UT q F)
     (J-totalDegree F)->K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=F9k rows out
  (GRs F w W s q T J) unique sz'
 let U':=udH.extend w W s q T J u
 have hp:ABd AJg orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=IDI F w W s q T J hw0 ADE (by omega) inv Ai0 u notBad
 refine ⟨U',v,slope ▸ proper,u5o hw0 u,?_,?_,?_⟩
 .exact uyy AJg orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have er:Boy ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (reg i)) (y (reg i)) (AJg (reg i)) (AJv i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.GTI F (x (reg i)) (y (reg i)) (AJg (reg i)) (AJv i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 .have eb:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.Acf (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T:=
   (IC6 hw (bx i) (byv i) (hy (KG i)) U' j).mono le_rfl hJB le_rfl
  exact ug8.HW1 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem uq4 (F G:Wa (Polynomial K)) (s J:ℕ)
  (f0:(F.coeff 0).natDegree<=5) (f1:(F.coeff 1).natDegree<=4)
  (Kw:totalDegree G<=J):(resultant F G 1 s).natDegree<=J+4*s:=by
 apply ul7.Sjj F G s J f0 f1
 intro j _ ne
 exact u5n (upw.mp Kw) j ne
end ProximityPrize.SubmissionBinaryLower.udj
end
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucZ
open ucK ucz ujb
open udC ueF ufW ucV
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubx (Tg)
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ukE {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (i:I) (KG:ueK.yY f i):
  ∃ L:AEG K,L≠0/\Bounds L 0 (5-(2*f.k i-1)) H/\
   (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=
    (X:AEG K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=Tg Kc Kl q i
 let g:=A3P x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:A3P x y (f.F.coeff 1)=0:=by
  change taylor y (yN (f.F.coeff 1) x)=0
  rw[show yN (f.F.coeff 1) x=0 from KG,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.EWU f i KG
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.B4r f i KG)
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height KG L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 .have support (a b j:ℕ) (nz:c3 (L.map C:AEG K) a b j≠0):
    a=0/\b<=5-(2*f.k i-1)/\j<=H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  .intro a b j nz
   simp[(support a b j nz).1]
  .intro a b j nz
   simpa using (support a b j nz).2.1
  .intro a b j nz
   simpa using (support a b j nz).2.2
 .change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.uqb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw ucn ucZ ucK
open ukA (uep)
open uzp ucD ucb
open ucV
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
open ubY ucz ujb
open udC ueF ufW
open ubx (Tg)
def IZj {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (z:K):Prop:=
 ∀ i:I,(HXb f.F (BinaryIRSProfile.domain i) (Tg Kc Kl q i) 0 3 0).eval z=0 ->
  HXb f.F (BinaryIRSProfile.domain i) (Tg Kc Kl q i) 0 3 0=0
private theorem LC {J:Type} [Fintype J] (p:J->K[X]) (H:ℕ)
  (Kw:∀ j,(p j).natDegree<=H):
  ∃ E:Finset K,E.card<=Fintype.card J*H/\∀ z∉E,∀ j,(p j).eval z=0 ->p j=0:=by
 classical
 let E:=(Finset.univ:Finset J).biUnion fun ij=>(p ij).roots.toFinset
 refine ⟨E,?_,?_⟩
 .calc
   E.card<=∑ ij:J,(p ij).roots.toFinset.card:=Finset.card_biUnion_le
   _<=∑ _ij:J,H:=Finset.sum_le_sum
    (fun j _=>(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (Kw j)))
   _=_:=by simp
 .intro z hz j root
  by_contra n
  apply hz
  apply Finset.mem_biUnion.mpr
  exact ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots n).mpr root)⟩
theorem M5r {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=106*q):
  ∃ E:Finset K,E.card<=1400000000*q/\∀ z∉E,IZj f z:=by
 let p (i:I):=HXb f.F (BinaryIRSProfile.domain i) (Tg Kc Kl q i) 0 3 0
 have degree (i:I):(p i).natDegree<=106*q:=
  Skt f.F _ _ q _ _ _ _ height ((ubx.ugF Kc Kl q) _)
 obtain ⟨E,XC,prop⟩:=LC p (106*q) degree
 refine ⟨E,XC.trans ?_,prop⟩
 rw[BinaryLargeGap.AsL,ubl.N]
 omega
noncomputable def GAG (D:Mt):ℕ:=
 (Finset.univ.filter fun i:I=>D.k i=2/\
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0/\
  (D.gj 1).derivative.eval (BinaryIRSProfile.domain i)=0).card
end ProximityPrize.SubmissionBinaryLower.uqb
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Ym
open Polynomial ubl ubY ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 850000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] LY
private theorem Dtb (v:K[X]) (vn:v≠0):KT v≠0:=
 fun z=>vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem RsI {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (bn:D.gj 1≠0) (Pn:A.P≠0):
  let a:ℤ:=(D.gj 2).natDegree
  let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
  let AHl:=Mb A.Ow.next
  let dy:ℤ:=A.Ow.den.natDegree
  let dz:ℤ:=max B.num.natDegree B.den.natDegree
  let AHT:=Mb B.next
  let dp:=Mb A.P
  let fo:=Mb (ABB A.Ow.next)
  4*(dz+dy)<=a+h-2*AHl+2*(fo-AHT)\/2*AHT+4*(dz+dy)<=2*dp:=by
 have Mn:LY≠0:=by
  intro z
  have d:=udu
  rw[z,natDegree_zero] at d
  omega
 have Yne:KT A.Y≠0:=
  Dtb _ (uic (c:=C A.eta) A.Ow.coprime).ne_zero
 have fac:udN D=A.Ow.next^2*KT A.Y:=A.Ow.factor
 have degree:=congrArg Mb fac
 unfold udN at degree
 rw[ufz (Dtb _ (mul_ne_zero D.ucc bn)) (Dtb _ Mn),
   uc8 (pow_ne_zero 2 A.Ow.next_ne) Yne,udA A.Ow.next_ne,
   AAJ,AAJ,AAJ,
   natDegree_mul D.ucc bn,udu] at degree
 have Opx:4*max A.Ow.num.natDegree A.Ow.den.natDegree<=A.Y.natDegree:=
  HC2 (C A.eta) A.Ow.num A.Ow.den (natDegree_C _) A.Ow.ASI
 have od:=congrArg Mb B.odd_eq
 rw[uc8 B.next_ne (pow_ne_zero _ (Dtb _ B.ASI)),
   udA (Dtb _ B.ASI),AAJ] at od
 dsimp only
 by_cases small:max B.num.natDegree B.den.natDegree+A.Ow.den.natDegree<=
   max A.Ow.num.natDegree A.Ow.den.natDegree+B.den.natDegree
 .left
  omega
 right
 have FpV:B.den.natDegree<B.num.natDegree:=by omega
 have Bn:B.num≠0:=by
  intro z
  rw[z,natDegree_zero] at FpV
  omega
 have hi:=natDegree_mul Bn A.Ow.ASI
 have lt:(A.Ow.num*B.den).natDegree<(B.num*A.Ow.den).natDegree:=by
  apply lt_of_le_of_lt (natDegree_mul_le)
  omega
 have AFX:=A.B07 B
 have cn:KT (A.AFX B)≠0:=by
  intro z
  apply Pn
  rw[AFX,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
 have pc:=congrArg Mb AFX
 rw[uc8 B.next_ne (pow_ne_zero _ cn),udA cn,
   AAJ] at pc
 unfold Ym.AFX at pc
 rw[natDegree_add_eq_right_of_natDegree_lt lt,hi] at pc
 omega
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
private theorem G2l (A:Ym s p q R T):524288<=A.nu.natDegree:=by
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
 have form:LY=A.nu^4+(C A.gamma)^4*L:=A.loc
 have d:=natDegree_add_le (A.nu^4) ((C A.gamma)^4*L)
 rw[<-form,udu,natDegree_pow] at d
 omega
theorem Rp3 (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (Rn:R≠0) (Tn:T≠0) (phi:A.Akq B≠0)
  (normal:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (ZU:Aaa D s-2097152<4*Mb R):
  Mb T+524288<=Mb R/\4*Mb R<=Aaa D s:=by
 have pair:=A.u2l Tn normal
 have ts:Mb T+524288<=Mb R:=by
  have h:=G2l A
  have nu:A.nu≠0:=fun z=>by rw[z,natDegree_zero] at h;omega
  have nn:KT A.nu≠0:=
   fun z=>nu ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
  by_contra KG
  have hi:Mb R<Mb (KT A.nu*T):=by
   rw[uc8 nn Tn,AAJ]
   omega
  obtain ⟨un,eq⟩:=usV Rn (mul_ne_zero nn Tn) hi
  have low:=pair.2.resolve_left un
  omega
 have GTZ:A.nu.natDegree=524288:=by
  have hb:=G2l A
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
  have form:LY=A.nu^4+(C A.gamma)^4*L:=A.loc
  have hi:((C A.gamma)^4*L).natDegree<(A.nu^4).natDegree:=by rw[natDegree_pow];omega
  have d:=natDegree_add_eq_left_of_natDegree_lt hi
  rw[<-form,udu,natDegree_pow] at d
  omega
 have nn:KT A.nu≠0:=by
  intro z
  have nu:A.nu=0:=(IsFractionRing.injective K[X] E) (by simpa [KT] using z)
  rw[nu,natDegree_zero] at GTZ
  omega
 have lo:Mb R<=Mb T+524288:=by
  by_contra! h
  have hi:Mb (KT A.nu*T)<Mb R:=by
   rw[uc8 nn Tn,AAJ,GTZ]
   omega
  obtain ⟨un,eq⟩:=usV (mul_ne_zero nn Tn) Rn hi
  rw[add_comm] at un eq
  have low:=pair.2.resolve_left un
  omega
 have tb:=pair.1
 omega
theorem SyN (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (Rn:R≠0) (Tn:T≠0) (phi:A.Akq B≠0)
  (normal:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (ZU:Aaa D s-2097152<4*Mb R):
  2097152-Aaa D s-4*(B.den.natDegree:ℤ)<= -4*Mb (A.Akq B) \/
  524288-Mb R-(max B.num.natDegree B.den.natDegree:ℤ)<= -Mb (A.Akq B):=by
 let u:=R+KT A.nu*T
 let d:=KT B.den
 let n:=KT B.num
 let g:=KT (C A.gamma)
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 have pair:=A.u2l Tn normal
 have ts:Mb T+524288<=Mb R:=by
  have h:=G2l A
  have nu:A.nu≠0:=fun z=>by rw[z,natDegree_zero] at h;omega
  have nn:KT A.nu≠0:=
   fun z=>nu ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
  by_contra KG
  have hi:Mb R<Mb (KT A.nu*T):=by
   rw[uc8 nn Tn,AAJ]
   omega
  obtain ⟨un,eq⟩:=usV Rn (mul_ne_zero nn Tn) hi
  have low:=pair.2.resolve_left un
  omega
 have eq:A.Akq B=d*u+g*n*T:=by
  unfold Akq WT Brl
  rw[map_add,map_mul,map_mul]
  unfold d u g n
  ring
 have first (hn:d*u≠0):4*Mb (d*u)<=Aaa D s-2097152+4*(B.den.natDegree:ℤ):=by
  have un:=right_ne_zero_of_mul hn
  rw[uc8 (left_ne_zero_of_mul hn) un]
  change 4*(Mb (KT B.den)+Mb u)<=_
  rw[AAJ]
  have b:=pair.2.resolve_left un
  change 4*Mb u<=Aaa D s-2097152 at b
  omega
 have second (hn:g*n*T≠0):Mb (g*n*T)<=Mb R+dz-524288:=by
  have gn':=left_ne_zero_of_mul hn
  rw[uc8 gn' Tn,uc8 (left_ne_zero_of_mul gn') (right_ne_zero_of_mul gn')]
  change Mb (KT (C A.gamma))+Mb (KT B.num)+Mb T<=_
  rw[AAJ,AAJ,natDegree_C]
  have m:(B.num.natDegree:ℤ)<=dz:=le_max_left _ _
  omega
 rw[eq] at phi ⊢
 by_cases l:d*u=0
 .rw[l,zero_add] at phi ⊢
  have hb:=second phi
  change _\/524288-Mb R-dz<=_
  omega
 by_cases r:g*n*T=0
 .rw[r,add_zero] at phi ⊢
  have hb:=first phi
  omega
 rcases le_max_iff.mp (ukm phi) with z|z
 .have hb:=first l
  omega
 .have hb:=second r
  change _\/524288-Mb R-dz<=_
  omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Ym
end
end UnitGroupOfNativeCompanionInfinity6434
section UnitGroupOfNativeCompanionNormalized6432
section
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
def ALw (m k s:ℕ):ℕ:=if k=0 then 2*m-s else 2*m+s*(2*k-1)
theorem Rk2 {w W WF s q T H J:ℕ}
  (hw:1<w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (k m b:I->ℕ) (br regularPrimary:R->ℕ) (be er:E->ℕ)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (FEz:∀ r,2*regularPrimary r+3*s<=ALw (m (reg r)) (k (reg r)) s)
  (CWo:∀ r,A3P (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.Uu F (x (reg r))))
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (u:Ajn K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (AjB:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (ABd:∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (m i))
  (Buh:∀ r,∀ l<br r,∀ j,2*regularPrimary r+3*s<=2*l+j->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->AEG K)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (CWg:∀ r,BW5 (localized (x (ex r)) (y (ex r)) fc)
   ((X:AEG K)^(er r)) (L r) (be r) (ug8.A4t (x (ex r)) (y (ex r)) u)):
  ∃ AkO:Finset K,AkO.card<=Fintype.card R*H/\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H)/\
   (∀ i,Asn (resultant F (source q T u) 1 s) (x i) (y i) (ALw (m i) (k i) s))/\
   ∀ z∉AkO,∀ P:K[X],P.natDegree<=w->ABm (ZG F z) P=0 ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) ->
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
 have regOrd (r:R):Asn Q (x (reg r)) (y (reg r)) (2*regularPrimary r+3*s):=by
  intro a j small
  exact BSt (reg r) a j (small.trans_le (FEz r))
 obtain ⟨AkO,count,safe⟩:=u1O.AkO F q H height
  (fun r:R=>x (reg r)) Finset.univ
  (fun r _=>u1O.GBb F _ _ (AsA r) (CWo r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (regularPrimary r) (br r) s J
   slope.le Gs inv Gi _ AjB (regOrd r) (Buh r)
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
 intro z hz P pd onF load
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
   exact und.GBd F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (CWo r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  .have dep:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact u9N.GBT (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (BTn r) (CWg r) (heq ▸ onF) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ZG G z) P pd
  (urK.uzR w W G Gw z)
 have Adi:=ueP.HC1 x _ n pow (dG.trans_lt load)
 exact uxP F G 1 s slope.le Gs (by omega) z P onF Adi
theorem Rk3 {w W WF s q T H J:ℕ}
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
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (u:Ajn K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (AjB:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (ABd:∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (m i))
  (Buh:∀ r,∀ l<br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->AEG K)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (CWg:∀ r,BW5 (localized (x (ex r)) (y (ex r)) fc)
   ((X:AEG K)^(er r)) (L r) (be r) (ug8.A4t (x (ex r)) (y (ex r)) u)):
  ∃ AkO:Finset K,AkO.card<=Fintype.card R*H/\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H)/\
   (∀ i,Asn (resultant F (source q T u) 1 s) (x i) (y i) (ALw (m i) (k i) s))/\
   ∀ z∉AkO,∀ P:K[X],P.natDegree<=w->ABm (ZG F z) P=0 ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 have hw0:0<w:=by omega
 have FEz (r:R):2*m (reg r)+3*s<=ALw (m (reg r)) (k (reg r)) s:=by
  rw[AsU r]
  simp only[ALw,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
 have CWo (r:R):A3P (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.Uu F (x (reg r))):=by
  have h:=ord (reg r)
  rw[AsU r] at h
  simpa only [und.top F _ _ Uu.le] using
   u9P.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv Uu.le
 exact Rk2 hw hs x y reg ex k m b br (fun r=>m (reg r)) be er Ya
  fc F heq height irr slope inv Uu ord FEz CWo AsA
  u v proper AjB ABd Buh L BTn CWg
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY)
open ubi ubw ubY ucZ
open BCHKSSubstitutionVanish ukB uwP
open ubx (A ufs uhQ)
open udD (PjZ CjZ BjZ uvj uvi uvh
 G2A ur6 uqg
 utk G3C G3B G3A HB5)
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private lemma Lx {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  {P1 C1 B1 P2 C2 B2 p1 c1 b1 p2 c2 b2:R}
  (Qr:p1*P1+c1*C1+b1*B1=0) (UJ:p1*P2+c1*C2+b1*B2=0)
  (Pb:p2*P1+c2*C1+b2*B1=0) (YH:p2*P2+c2*C2+b2*B2=0)
  (hΔ:C1*B2+C2*B1≠0):
  p1*c2=p2*c1/\p1*b2=p2*b1:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 have hc1:c1*(C1*B2+C2*B1)=p1*(P1*B2+P2*B1):=by
  linear_combination B2*Qr+B1*UJ-(p1*(P1*B2+P2*B1)+b1*B1*B2)*h2
 have hc2:c2*(C1*B2+C2*B1)=p2*(P1*B2+P2*B1):=by
  linear_combination B2*Pb+B1*YH-(p2*(P1*B2+P2*B1)+b2*B1*B2)*h2
 have hb1:b1*(C1*B2+C2*B1)=p1*(P1*C2+P2*C1):=by
  linear_combination C2*Qr+C1*UJ-(p1*(P1*C2+P2*C1)+c1*C1*C2)*h2
 have hb2:b2*(C1*B2+C2*B1)=p2*(P1*C2+P2*C1):=by
  linear_combination C2*Pb+C1*YH-(p2*(P1*C2+P2*C1)+c2*C1*C2)*h2
 constructor
 .apply mul_right_cancel₀ hΔ
  calc
   p1*c2*(C1*B2+C2*B1)=p1*(c2*(C1*B2+C2*B1)):=by ring
   _=p1*(p2*(P1*B2+P2*B1)):=by rw[hc2]
   _=p2*(p1*(P1*B2+P2*B1)):=by ring
   _=p2*(c1*(C1*B2+C2*B1)):=by rw[<-hc1]
   _=p2*c1*(C1*B2+C2*B1):=by ring
 .apply mul_right_cancel₀ hΔ
  calc
   p1*b2*(C1*B2+C2*B1)=p1*(b2*(C1*B2+C2*B1)):=by ring
   _=p1*(p2*(P1*C2+P2*C1)):=by rw[hb2]
   _=p2*(p1*(P1*C2+P2*C1)):=by ring
   _=p2*(b1*(C1*B2+C2*B1)):=by rw[<-hb1]
   _=p2*b1*(C1*B2+C2*B1):=by ring
private lemma Lo {R:Type*} [CommRing R] [CharP R 2]
  (P0 P1 P2 C0 C1 C2 B0 B1 B2:R)
  (CfD:P0*C1*B2+C0*B1*P2+B0*P1*C2+P2*C1*B0+C2*B1*P0+B2*P1*C0=0):
  let P:Fin 3->R:=![P0,P1,P2]
  let C:Fin 3->R:=![C0,C1,C2]
  let B:Fin 3->R:=![B0,B1,B2]
  ∀ r1 r2 j:Fin 3,
   (C r1*B r2+C r2*B r1)*P j+
   (P r1*B r2+P r2*B r1)*C j+
   (P r1*C r2+P r2*C r1)*B j=0:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 intro P C B r1 r2 j
 by_cases UJ:r1=r2
 .subst UJ;simp only[CharTwo.add_self_eq_zero,zero_mul,add_zero]
 .by_cases hj1:j=r1
  .rw[hj1]
   linear_combination (P r1*C r1*B r2+P r1*C r2*B r1+P r2*C r1*B r1)*h2
  .by_cases hj2:j=r2
   .rw[hj2]
    linear_combination (P r2*C r1*B r2+P r2*C r2*B r1+P r1*C r2*B r2)*h2
   .fin_cases r1<;>fin_cases r2<;>fin_cases j<;>
     try (exfalso;first | exact UJ rfl | exact hj1 rfl | exact hj2 rfl)
    all_goals (dsimp[P,C,B];linear_combination CfD)
private lemma Lq {R:Type*} [CommRing R] [CharP R 2] (M:Matrix (Fin 3) (Fin 3) R):
  M.det=
   M 0 0*M 1 1*M 2 2+M 0 1*M 1 2*M 2 0+M 0 2*M 1 0*M 2 1+
   M 2 0*M 1 1*M 0 2+M 2 1*M 1 2*M 0 0+M 2 2*M 1 0*M 0 1:=by
 rw[Matrix.det_fin_three]
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 linear_combination -(M 0 0*M 1 2*M 2 1+M 0 1*M 1 0*M 2 2+M 0 2*M 1 1*M 2 0)*h2
private theorem Lw (D:Mt)
  (load:2*D.Mg-6*wY+2<∑ i∈D.Az,2*D.k i):
  ∃ j:Fin 3,D.Cj j*D.Bj 2+D.Cj 2*D.Bj j≠0:=by
 by_contra! h
 have Gpl:D.Bj 2≠0\/D.Cj 2≠0:=by
  by_contra! A3f
  apply D.ucc
  unfold Mt.gj
  rw[A3f.1,A3f.2,Polynomial.zero_comp,mul_zero,add_zero]
 let g:=EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
 have BML:g≠0:=by
  intro hz
  have e:=EuclideanDomain.gcd_eq_zero_iff.mp hz
  exact Gpl.elim (fun x=>x e.1) (fun x=>x e.2)
 obtain ⟨c,hc⟩:=EuclideanDomain.gcd_dvd_left (D.Bj 2) (D.Cj 2)
 obtain ⟨b,hb⟩:=EuclideanDomain.gcd_dvd_right (D.Bj 2) (D.Cj 2)
 have ne:c≠0\/b≠0:=by
  rcases Gpl with hB|hC
  .left;intro z;exact hB (by rw[hc,z,mul_zero])
  .right;intro z;exact hC (by rw[hb,z,mul_zero])
 have WU:∀ d:K[X],d∣c→d∣b->IsUnit d:=by
  intro d dc db
  have d1:g*d∣D.Bj 2:=by rw[hc];exact mul_dvd_mul_left g dc
  have d2:g*d∣D.Cj 2:=by rw[hb];exact mul_dvd_mul_left g db
  obtain ⟨v,hv⟩:=EuclideanDomain.dvd_gcd d1 d2
  exact isUnit_iff_exists_inv.mpr ⟨v,mul_left_cancel₀ BML (by
   calc
    g*(d*v)=g*d*v:=by ring
    _=g:=hv.symm
    _=g*1:=(mul_one g).symm)⟩
 have syz:∀ j:Fin 3,c*D.Cj j+b*D.Bj j=0:=by
  intro j
  apply mul_left_cancel₀ BML
  rw[mul_zero]
  calc
   _=(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
   _=D.Cj j*D.Bj 2+D.Cj 2*D.Bj j:=by rw[<-hc,<-hb];ring
   _=0:=h j
 exact uzq.Jsq D load ne WU syz
private theorem Ls {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (AAq:wYZ q f.F<=1902):
  ∀ e:UK wY f.WF 1,(f.fc e).natDegree<=1902:=by
 intro e
 by_cases nz:f.fc e=0
 .simp[nz]
 have h:=F9W (by decide:0<wY) f.fc
  (show wYZ q (∑ e,cC (f.fc e)*ucS e.1)<=1902 by rw[<-f.eq];exact AAq) e nz
 omega
theorem SjQ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (AAq:wYZ q f.F<=1902)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (d:∀ z∈S,yK f z (P z) (Az z))
  (GWL:3*f.WF-8*wY+1<2*(∑ i:I,Mt.CWu (f.k i)))
  (LEt:∃ (z:K) (hz:z∈S),2*(d z hz).D.Mg-6*wY+2<∑ i∈(d z hz).D.Az,2*(d z hz).D.k i)
  (pd:∀ z∈S,(P z).natDegree<=wY)
  (agree:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (KG:∀ z∈S,ufs Kc Kl (Az z)):
  ∃ E:Finset K,E.card<=20000000000*q/\
   ∀ z (hz:z∈S),z∉E ->¬GSJ (d z hz).D:=by
 classical
 let MZ:Matrix (Fin 3) (Fin 3) (K[X][X]):=Matrix.of fun j c=>
  match c with
  | ⟨0,_⟩=>PjZ f.fc j
  | ⟨1,_⟩=>CjZ f.fc j
  | ⟨2,_⟩=>BjZ f.fc j
 have cc:=Ls f AAq
 have pmap (z:K) (hz:z∈S) (j:Fin 3):=
  LRw f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have cmap (z:K) (hz:z∈S) (j:Fin 3):=
  LRv f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have bmap (z:K) (hz:z∈S) (j:Fin 3):=
  LRu f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have mmap (z:K) (hz:z∈S):MZ.det.map (evalRingHom z)=(d z hz).D.DIL:=by
  rw[<-Polynomial.coe_mapRingHom,RingHom.map_det (mapRingHom (evalRingHom z)) MZ]
  unfold Mt.DIL Mt.EqK
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases j
  .exact pmap z hz i
  .exact cmap z hz i
  .exact bmap z hz i
 have allDet (z:K) (hz:z∈S):(d z hz).D.DIL=0:=by
  apply uzq.Ibv
  rwa [(d z hz).weight,(d z hz).orders]
 by_cases det:MZ.det≠0
 .have Kw (a:ℕ):(MZ.det.coeff a).natDegree<=3*1902:=by
   rw[Matrix.det_apply,finsetSum_coeff]
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=>?_)
   dsimp only[Function.comp_apply]
   have sm (v:ℤˣ) (p:K[X][X]):((v•p).coeff a).natDegree<=(p.coeff a).natDegree:=by
    rw[Units.smul_def]
    rcases Int.units_eq_one_or v with rfl|rfl<;>simp
   refine (sm _ _).trans ?_
   refine (G2A Finset.univ (fun i=>MZ (σ i) i) 1902 (fun i _ b=>?_) a).trans (by simp)
   dsimp only[MZ,Matrix.of_apply]
   fin_cases i
   .exact uvj f.fc cc _ b
   .exact uvi f.fc cc _ b
   .exact uvh f.fc cc _ b
  have cnt:=uqg MZ.det det Kw S
  have oY:(S.filter fun z=>MZ.det.map (evalRingHom z)=0)=S:=by
   ext z
   simp only[Finset.mem_filter,and_iff_left_iff_imp]
   intro hz
   exact (mmap z hz).trans (allDet z hz)
  rw[oY] at cnt
  exact ⟨S,by omega,fun z hz hn=>(hn hz).elim⟩
 have I7U:MZ.det=0:=by simpa using det
 obtain ⟨AF7,BIn,rep⟩:=LEt
 obtain ⟨AIo,minor⟩:=Lw (d AF7 BIn).D rep
 let pZ:=CjZ f.fc AIo*BjZ f.fc 2+CjZ f.fc 2*BjZ f.fc AIo
 let cZ:=PjZ f.fc AIo*BjZ f.fc 2+PjZ f.fc 2*BjZ f.fc AIo
 let bZ:=PjZ f.fc AIo*CjZ f.fc 2+PjZ f.fc 2*CjZ f.fc AIo
 have map_p (z:K) (hz:z∈S):pZ.map (evalRingHom z)=
   (d z hz).D.Cj AIo*(d z hz).D.Bj 2+(d z hz).D.Cj 2*(d z hz).D.Bj AIo:=by
  simp only[pZ,Polynomial.map_add,Polynomial.map_mul,cmap z hz,bmap z hz]
 have pn:pZ≠0:=by
  intro z
  have e:=map_p AF7 BIn
  rw[z,Polynomial.map_zero] at e
  exact minor e.symm
 have pb (i:ℕ):(pZ.coeff i).natDegree<=2*1902:=by
  unfold pZ
  rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvi f.fc cc AIo) (uvh f.fc cc 2) i)
   (ur6 (uvi f.fc cc 2) (uvh f.fc cc AIo) i))
 have cb (i:ℕ):(cZ.coeff i).natDegree<=2*1902:=by
  unfold cZ
  rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvj f.fc cc AIo) (uvh f.fc cc 2) i)
   (ur6 (uvj f.fc cc 2) (uvh f.fc cc AIo) i))
 have bb (i:ℕ):(bZ.coeff i).natDegree<=2*1902:=by
  unfold bZ
  rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvj f.fc cc AIo) (uvi f.fc cc 2) i)
   (ur6 (uvj f.fc cc 2) (uvi f.fc cc AIo) i))
 have syz (j:Fin 3):pZ*PjZ f.fc j+cZ*CjZ f.fc j+bZ*BjZ f.fc j=0:=by
  have sum:=Lq MZ
  rw[I7U] at sum
  have h:=Lo
   (PjZ f.fc 0) (PjZ f.fc 1) (PjZ f.fc 2)
   (CjZ f.fc 0) (CjZ f.fc 1) (CjZ f.fc 2)
   (BjZ f.fc 0) (BjZ f.fc 1) (BjZ f.fc 2) (by simpa [MZ] using sum.symm) AIo 2
  have pe (i:Fin 3):(![PjZ f.fc 0,PjZ f.fc 1,PjZ f.fc 2]:Fin 3->_) i=PjZ f.fc i:=by
   fin_cases i<;>rfl
  have ce (i:Fin 3):(![CjZ f.fc 0,CjZ f.fc 1,CjZ f.fc 2]:Fin 3->_) i=CjZ f.fc i:=by
   fin_cases i<;>rfl
  have be (i:Fin 3):(![BjZ f.fc 0,BjZ f.fc 1,BjZ f.fc 2]:Fin 3->_) i=BjZ f.fc i:=by
   fin_cases i<;>rfl
  simpa [pZ,cZ,bZ,pe,ce,be] using h j
 let Q:=utk pZ cZ bZ
 let AS6:=S.filter fun z=>pZ.map (evalRingHom z)=0
 let ByY:=S.filter fun z=>triEval Q z (P z)=0
 have ep:AS6.card<=2*1902:=uqg pZ pn pb S
 have qp:1<=q:=by omega
 have esc:=ubx.un4 Kc Kl q qp Q 1 (2*1902)
  (G3C pn) (G3B pZ cZ bZ) (G3A pb cb bb)
  ByY P Az (fun z hz=>pd z (Finset.mem_filter.mp hz).1)
  (fun z hz=>(Finset.mem_filter.mp hz).2)
  (fun z hz=>(d z (Finset.mem_filter.mp hz).1).ARs ▸ (d z (Finset.mem_filter.mp hz).1).D.A5a)
  (fun z hz=>agree z (Finset.mem_filter.mp hz).1)
  (fun z hz=>KG z (Finset.mem_filter.mp hz).1)
 have MO:max ((2*1902:ℕ):ℚ) (uhQ q 1 (2*1902))<=((q*19999990000:ℕ):ℚ):=by
  rcases hq with rfl|rfl<;>decide+kernel
 have ec:=(Nat.cast_le (α:=ℚ)).mp (esc.trans MO)
 refine ⟨AS6∪ByY,(Finset.card_union_le _ _).trans (by omega),?_⟩
 intro z hz out es
 obtain ⟨p,c,b,pne,_,s,zero⟩:=es
 have pzn:pZ.map (evalRingHom z)≠0:=fun h=>
  out (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩))
 apply out
 apply Finset.mem_union_right AS6
 apply Finset.mem_filter.mpr
 refine ⟨hz,?_⟩
 change triEval (utk pZ cZ bZ) z (P z)=0
 rw[HB5]
 have ms (j:Fin 3):pZ.map (evalRingHom z)*(d z hz).D.Pj j+
   cZ.map (evalRingHom z)*(d z hz).D.Cj j+bZ.map (evalRingHom z)*(d z hz).D.Bj j=0:=by
  have h:=congrArg (Polynomial.map (evalRingHom z)) (syz j)
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_zero,pmap z hz,cmap z hz,bmap z hz] using h
 have ⟨cp,bp⟩:=Lx (ms AIo) (ms 2) (s AIo) (s 2)
  (by rwa [map_p z hz] at pzn)
 have n:p.comp (X^2)≠0:=fun e=>pne ((uhb _).mp e)
 apply mul_left_cancel₀ n
 rw[mul_zero]
 have c2:(pZ.map (evalRingHom z)).comp (X^2)*c.comp (X^2)=
   p.comp (X^2)*(cZ.map (evalRingHom z)).comp (X^2):=by
  rw[<-mul_comp,<-mul_comp,cp]
 have b2:(pZ.map (evalRingHom z)).comp (X^2)*b.comp (X^2)=
   p.comp (X^2)*(bZ.map (evalRingHom z)).comp (X^2):=by
  rw[<-mul_comp,<-mul_comp,bp]
 have e:p.comp (X^2)*P z+b.comp (X^2)+X*c.comp (X^2)=0:=by
  rw[<-(d z hz).message]
  exact zero
 linear_combination (pZ.map (evalRingHom z)).comp (X^2)*e-b2-X*c2
theorem IBX (D:Mt) (upper:D.Mg<5872020)
  (O1:udD.VJ D.Mg D.k D.Az<82995):
  2*D.Mg-6*wY+2<∑ i∈D.Az,2*D.k i:=by
 have g:=udD.S0c D.Mg D.k D.Az
 have h:=D.ARc
 have many:=D.A5a
 change 1476660<=D.Az.card at many
 rw[Finset.sum_sub_distrib,Finset.sum_const] at g
 simp only[nsmul_eq_mul,Nat.cast_id,mul_one] at g
 have cast:((∑ i∈D.Az,2*D.k i:ℕ):ℤ)=∑ i∈D.Az,2*(D.k i:ℤ):=by
  push_cast
  rfl
 rw[<-cast] at g
 norm_num[wY] at h g ⊢
 omega
theorem SjR {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (AAq:wYZ q f.F<=1902) (upper:f.WF<5872020)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (d:∀ z∈S,yK f z (P z) (Az z))
  (GWL:3*f.WF-8*wY+1<2*(∑ i:I,Mt.CWu (f.k i)))
  (O1:∀ z∈S,udD.VJ f.WF f.k (Az z)<82995)
  (pd:∀ z∈S,(P z).natDegree<=wY)
  (agree:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (KG:∀ z∈S,ufs Kc Kl (Az z)):
  ∃ E:Finset K,E.card<=20000000000*q/\
   ∀ z (hz:z∈S),z∉E ->¬GSJ (d z hz).D:=by
 by_cases AMp:S.Nonempty
 .obtain ⟨z,hz⟩:=AMp
  refine SjQ hq f AAq S P Az d GWL ?_ pd agree KG
  refine ⟨z,hz,?_⟩
  apply IBX
  .rw[(d z hz).weight]
   exact upper
  .rw[(d z hz).weight,(d z hz).orders,(d z hz).ARs]
   exact O1 z hz
 .exact ⟨∅,by simp,fun z hz _=>(AMp ⟨z,hz⟩).elim⟩
end
section
open ubl (wY LY)
open ucB (KT iV)
open ubi ucZ ubY
open ubx (A ufs)
open udD (VJ)
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
abbrev ASq (q:ℕ):=20000000000*q
end
end ProximityPrize.SubmissionBinaryLower.ucb
section
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ueK (yY)
open ucV (yN)
open ucK uck ucz udC
open ucb udH uda
open ubx (A Tg uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def regular {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\¬ yY f i
noncomputable def three {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i=>f.k i=3
end ProximityPrize.SubmissionBinaryLower.udj
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucu
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ueK (yY)
open ucV (yN)
open ucK uck ucz udC
open ucb udH uda
open ubx (A Tg uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open udj (regular three)
end ProximityPrize.SubmissionBinaryLower.ucu
end
namespace ProximityPrize.SubmissionBinaryLower.ucu
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ucZ ucb ubY
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def VF {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 count f.k 2-(regular f).card
noncomputable def sK (D:Mt):ℕ:=
 (Finset.univ.filter fun i:I=>D.k i=2/\
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card
theorem uss {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az):
  VF f=sK d.D:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (yY f)
 have s:B.filter (fun i=>¬yY f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 have e:(B.filter (yY f)).card=sK d.D:=by
  unfold sK
  apply congrArg Finset.card
  ext i
  simp only[B,Finset.mem_filter,Finset.mem_univ,true_and,d.orders,d.CiL]
 rw[s,e] at eq
 change B.card-(regular f).card=sK d.D
 omega
end ProximityPrize.SubmissionBinaryLower.ucu
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
open Polynomial
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "∂" => Ou
local notation "deg" => Mb
omit [CharP F 2] [PerfectRing F 2] in
theorem CRR {u v:E} {m:ℤ}
  (a:u≠0->deg u<=m) (b:v≠0->deg v<=m) (n:u+v≠0):
  deg (u+v)<=m:=by
 by_cases un:u=0
 .rw[un,zero_add] at n ⊢
  exact b n
 by_cases vn:v=0
 .rw[vn,add_zero] at n ⊢
  exact a n
 exact (ukm n).trans (max_le (a un) (b vn))
omit [PerfectRing F 2] in
private theorem uiX (g M m l:E) (k:ℕ)
  (split:M=l+(m^k)^4):
  (g+m^k)^4=(g^4+M)+l:=by
 rw[show (g+m^k)^4=g^4+(m^k)^4 from add_pow_char_pow _ _ 2 2,split]
 rw[add_assoc,add_comm l,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem Ond {g M m l:E} {s:ℤ} (s0:0<=s)
  (small:deg l<8) (split:M=l+m^8) (source:deg (g^4+M)<=s)
  (n:∂ g≠0):4*deg (∂ g)<=s:=by
 let v:=g+m^2
 have v4:v^4=(g^4+M)+l:=uiX g M m l 2 (by rw[split,<-pow_mul])
 have d:∂ v=∂ g:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro h
  apply n
  rw[<-d,h]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have le:=ukm (v4 ▸ pow_ne_zero 4 vn)
 rw[<-v4,udA vn] at le
 have c:=ujh v (d ▸ n)
 rw[d] at c
 omega
theorem Sfd (R T ν:E) (n:ℤ) (tn:T≠0)
  (K7:∂ ν≠0->deg (∂ ν)<=0)
  (td:4*deg T<=n)
  (rd:R+ν*T=0\/4*deg (R+ν*T)<=n)
  (nz:∂ (R*T)≠0):
  2*deg (∂ (R*T))<=n:=by
 have form:∂ (R*T)=∂ ((R+ν*T)*T)+∂ ν*T^2:=by
  have h:R*T=(R+ν*T)*T+ν*T^2:=by
   linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
  rw[h,ufR,ugO ν,uhJ,mul_zero,add_zero]
 rw[form] at nz ⊢
 suffices deg (∂ ((R+ν*T)*T)+∂ ν*T^2)<=n/2 by omega
 refine CRR ?_ ?_ nz
 .intro dn
  have vn:R+ν*T≠0:=by
   intro e
   apply dn
   exact (uh9 _).mpr ⟨0,by rw[e,zero_mul];simp⟩
  have hd:=ujh _ dn
  rw[uc8 vn tn] at hd
  have Kw:=rd.resolve_left vn
  omega
 .intro z
  have dn:=left_ne_zero_of_mul z
  rw[uc8 dn (pow_ne_zero 2 tn),udA tn]
  have low:=K7 dn
  omega
theorem Msb (R T ν:E) (n:ℤ) (tn:T≠0)
  (K7:∂ ν≠0->deg (∂ ν)<=0)
  (td:4*deg T<=n)
  (rd:R+ν*T=0\/4*deg (R+ν*T)<=n)
  (nz:∂ (R*T)≠0):
  2*deg (∂ (R*T))<=n/2+2*deg T:=by
 have form:∂ (R*T)=∂ ((R+ν*T)*T)+∂ ν*T^2:=by
  have h:R*T=(R+ν*T)*T+ν*T^2:=by
   linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
  rw[h,ufR,ugO ν,uhJ,mul_zero,add_zero]
 rw[form] at nz ⊢
 suffices deg (∂ ((R+ν*T)*T)+∂ ν*T^2)<=(n/2+2*deg T)/2 by omega
 refine CRR ?_ ?_ nz
 .intro dn
  have vn:R+ν*T≠0:=by
   intro e
   apply dn
   exact (uh9 _).mpr ⟨0,by rw[e,zero_mul];simp⟩
  have hd:=ujh _ dn
  rw[uc8 vn tn] at hd
  have Kw:=rd.resolve_left vn
  omega
 .intro z
  have dn:=left_ne_zero_of_mul z
  rw[uc8 dn (pow_ne_zero 2 tn),udA tn]
  have low:=K7 dn
  omega
theorem M5o (R T ν U:E) (n:ℤ) (tn:T≠0)
  (td:4*deg T<=n) (rd:R+ν*T=0\/4*deg (R+ν*T)<=n)
  (low:∃ h:E,deg (ν+h^4)<4)
  (eq:R/T=U^2) (dn:∂ U≠0):
  8*deg (T*∂ U)<=n+4*deg T:=by
 obtain ⟨h,hh⟩:=low
 let V:=U+h^2
 have d:∂ V=∂ U:=by unfold V;rw[ufR,uhJ,add_zero]
 have vn:V≠0:=by
  intro z
  apply dn
  rw[<-d,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have low:2*deg V<=max 3 ((n-4*deg T)/4):=by
  have vv:V^2=(R+ν*T)/T+(ν+h^4):=by
   unfold V
   rw[add_pow_char _ _ 2,<-pow_mul,add_div,eq,mul_div_cancel_right₀ _ tn]
   rw[add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have v2:=pow_ne_zero 2 vn
  have b:deg (V^2)<=max 3 ((n-4*deg T)/4):=by
   rw[vv] at v2 ⊢
   refine CRR ?_ (fun _=>by omega) v2
   intro x
   have xn:R+ν*T≠0:=fun z=>x (by rw[z,zero_div])
   rw[ufz xn tn]
   have lo:=rd.resolve_left xn
   omega
  rw[udA vn] at b
  exact b
 have d0:=ujh V (d ▸ dn)
 rw[d] at d0
 rw[uc8 tn dn]
 omega
inductive AML where
 | product
 | quotient
 | even
 | mX
 | eighth52
 | root41
 | DFG
 | logarithm
def AML.Kw (t:AML) (n u rho:ℤ):ℤ:=
 match t with
 | .product=>n/2
 | .quotient=>u
 | .even=>n/4
 | .root41=>u+3
 | .DFG=>n/4
 | .mX=>n/2+7
 | .eighth52=>rho
 | _=>0
def AML.jJ (t:AML) (G J W R T v:ℤ):Prop:=
 match t with
 | .product=>R+T-(R+T)%2<=v
 | .quotient=>(R+T)%2=0/\G-G%2<=v
 | .even=>W%2=0/\(R+T)%2=0/\G%2=0/\J%2=0/\∃ U:ℤ,2*U=R-T/\T+U-U%2<=v
 | .mX=>W%2=0/\(R+T)%2=0/\(R-T)%4=0/\R+T-(R-T)%8<=v/\G%4=0/\(W-2*R)%4=0/\(G+J-2*R)%4=0
 | .eighth52=>W%2=0/\(R+T)%2=0/\(R-T)%4=0/\(R-T)%8=0/\G%4=0/\(W-2*R)%4=0/\(G+J-2*R)%4=0
 | .root41=>W%2=0/\(R-T)%4=0/\G%2=0/\G-G%4<=v
 | .DFG=>W%2=0/\(R-T)%4=0/\G%4=0/\
   ∃ ξ ψ:ℤ,2*ξ=W-2*R/\2*ψ=G+J-2*R/\
    T-ψ%2<=v/\T+ξ-ξ%2-ψ<=v
 | .logarithm=>G%2=0/\W-W%2-J-G<=v/\ -(J%2)<=v
theorem Bxu {v:E} (vn:v≠0) (d:∂ v=0) (x:F):
  ord x v % 2=0:=by
 by_contra b
 exact (uq2 x vn (by omega)).1 d
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial udk
open scoped BigOperators Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
theorem RjP {d e:F[X]} (en:e≠0) [PerfectRing F 2]:
  Ou (ι d/ι e)=0↔(d*e).derivative=0:=by
 have m (p:F[X]) (pn:p≠0):ι p≠0:=fun z=>pn
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 rw[uv8 _ _ (m _ en)]
 constructor
 .intro h
  by_contra! z
  exact div_ne_zero (m _ z) (pow_ne_zero 2 (m _ en)) h
 .intro z
  rw[z,map_zero,zero_div]
theorem Mwq {d e:F[X]} (WU:IsCoprime d e):
  (d*e).derivative=0↔d.derivative=0/\e.derivative=0:=by
 constructor
 .intro h
  have side (f g:F[X]) (c:IsCoprime f g) (z:(f*g).derivative=0):f.derivative=0:=by
   rw[derivative_mul] at z
   have dv:f∣f.derivative*g:=by
    refine ⟨-g.derivative,?_⟩
    linear_combination z
   have d:=c.dvd_of_dvd_mul_right dv
   by_cases fd:f.natDegree=0
   .exact derivative_of_natDegree_zero fd
   .by_contra! non
    exact (not_le_of_gt (natDegree_derivative_lt fd)) (natDegree_le_of_dvd d non)
  exact ⟨side _ _ WU h,side _ _ WU.symm (by rwa [mul_comm])⟩
 .rintro ⟨hd,he⟩
  simp[derivative_mul,hd,he]
theorem RjL [IsAlgClosed F] (d e:F[X])
  (dn:d≠0) (en:e≠0) (diff:(d*e).derivative≠0):
  d.natDegree<=d.roots.toFinset.card+(d*e).derivative.natDegree:=by
 let roots:=d.roots.toFinset
 have localOrder (x:F) (_:x∈roots):d.rootMultiplicity x<=(d*e).derivative.rootMultiplicity x+1:=by
  have lo:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (d*e) x diff
  rw[rootMultiplicity_mul (mul_ne_zero dn en)] at lo
  omega
 have s:=Finset.sum_le_sum (s:=roots) localOrder
 rw[Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,
  ujo d roots Finset.Subset.rfl] at s
 have b:=uj9 (d*e).derivative roots
 change d.natDegree<=roots.card+_
 omega
theorem IAe (j:ℕ) (M low high d e Mn:F[X])
  (small:0<low.natDegree/\low.natDegree<2^j) (en:e≠0)
  (linear:high.derivative.natDegree<=0) (split:M=low+high^(2^j))
  (source:Mn=M*e^(2^j)+d^(2^j)):
  (d*e).derivative.natDegree<=e.natDegree+Mn.natDegree/(2^j):=by
 let P:=d+high*e
 have pos:0<(2:ℕ)^j:=by positivity
 have lo:low≠0:=fun z=>(Nat.ne_of_gt small.1) (by rw[z,natDegree_zero])
 have FEo:(low*e^(2^j)).natDegree=low.natDegree+2^j*e.natDegree:=by
  rw[natDegree_mul lo (pow_ne_zero _ en),natDegree_pow]
 have re:Mn=low*e^(2^j)+P^(2^j):=by
  rw[source,split]
  unfold P
  rw[add_pow_char_pow _ _ 2 j,mul_pow]
  ring
 have pd:2^j*P.natDegree<=Mn.natDegree/\2^j*e.natDegree<=Mn.natDegree:=by
  have pd:=natDegree_pow P (2^j)
  have ne:(low*e^(2^j)).natDegree≠(P^(2^j)).natDegree:=by
   intro eq
   have rem:=congrArg (fun n:ℕ=>n%(2^j)) eq
   rw[FEo,pd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small.2,Nat.mul_mod_right] at rem
   exact (Nat.ne_of_gt small.1) rem
  rw[re,<-pd]
  by_cases order:(P^(2^j)).natDegree<(low*e^(2^j)).natDegree
  .rw[natDegree_add_eq_left_of_natDegree_lt order]
   omega
  .have lt:(low*e^(2^j)).natDegree<(P^(2^j)).natDegree:=by omega
   rw[natDegree_add_eq_right_of_natDegree_lt lt]
   omega
 have EOP:P.natDegree<=Mn.natDegree/(2^j):=(Nat.le_div_iff_mul_le pos).mpr (by simpa only [mul_comm] using pd.1)
 have MM:e.natDegree<=Mn.natDegree/(2^j):=(Nat.le_div_iff_mul_le pos).mpr (by simpa only [mul_comm] using pd.2)
 have eq:(d*e).derivative=high.derivative*e^2+(P*e).derivative:=by
  have exp:P*e=d*e+high*e^2:=by unfold P;ring
  rw[exp,derivative_add,derivative_mul (f:=high),uc9,mul_zero,add_zero]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*high.derivative*e^2
 have h:(high.derivative*e^2).natDegree<=2*e.natDegree:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have t:(P*e).derivative.natDegree<=P.natDegree+e.natDegree:=
  (natDegree_derivative_le (P*e)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have sum:=natDegree_add_le (high.derivative*e^2) (P*e).derivative
 rw[<-eq] at sum
 omega
section Native
open ubY ucP ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
theorem Mp9 [PerfectRing F 2] (j:ℕ) (jp:0<j) (M:F[X])
  (K2:∀ n:ℕ,M.coeff n≠0 ->∃ j:ℕ,n=2^j) (lc:M.coeff 1≠0):
  ∃ low high:F[X],0<low.natDegree/\low.natDegree<2^j/\high.derivative.natDegree<=0/\
   M=low+high^(2^j):=by
 have K9:0<(2:ℕ)^j:=by positivity
 have jt:1<(2:ℕ)^j:=Nat.one_lt_pow (Nat.ne_of_gt jp) (by decide)
 let small:=M.support.filter (fun n=>n<2^j)
 let ZU:=M.support.filter (fun n=>2^j<=n)
 let co (n:ℕ):=((frobeniusEquiv F 2).symm^[j]) (M.coeff n)
 let low:=∑ n∈small,monomial n (M.coeff n)
 let high:=∑ n∈ZU,monomial (n/(2^j)) (co n)
 have AEK (n:ℕ) (hn:n∈ZU):∃ k:ℕ,n=2^j*2^k:=by
  change n∈M.support.filter (fun n=>2^j<=n) at hn
  obtain ⟨hn,ge⟩:=Finset.mem_filter.mp hn
  obtain ⟨k,nform⟩:=K2 n (mem_support_iff.mp hn)
  have MN:j<=k:=by
   by_contra! small
   rw[nform] at ge
   exact (not_le_of_gt (pow_lt_pow_right₀ (by decide:1<(2:ℕ)) small)) ge
  exact ⟨k-j,by rw[nform,<-pow_add,show j+(k-j)=k by omega]⟩
 have M9:low.natDegree<=2^j-1:=by
  unfold low
  apply natDegree_sum_le_of_forall_le
  intro n hn
  change n∈M.support.filter (fun n=>n<2^j) at hn
  have lt:=(Finset.mem_filter.mp hn).2
  exact (natDegree_monomial_le _).trans (by omega)
 have LI:1∈small:=by
  change 1∈M.support.filter (fun n=>n<2^j)
  exact Finset.mem_filter.mpr ⟨mem_support_iff.mpr lc,jt⟩
 have L7:low.coeff 1=M.coeff 1:=by
  unfold low
  rw[finsetSum_coeff,Finset.sum_eq_single 1]
  .rw[coeff_monomial,Finsupp.single_eq_same]
  .intro n _ hn
   rw[coeff_monomial,Finsupp.single_eq_of_ne hn.symm]
  .exact fun h=>(h LI).elim
 have LL:0<low.natDegree:=by
  by_contra! ld
  have e:=natDegree_le_iff_coeff_eq_zero.mp ld 1 (by decide)
  exact lc (L7.symm.trans e)
 have L8:high.derivative.natDegree<=0:=by
  unfold high
  rw[map_sum]
  apply natDegree_sum_le_of_forall_le
  intro n hn
  obtain ⟨k,rfl⟩:=AEK n hn
  rw[Nat.mul_div_cancel_left _ K9,derivative_monomial]
  by_cases h:k=0
  .subst k
   exact natDegree_monomial_le _
  .have even:2∣2^k:=by
    simpa only [pow_one] using (pow_dvd_pow (2:ℕ) (Nat.pos_of_ne_zero h))
   have z:((2^k:ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr even
   simp[z]
 have hPow:high^(2^j)=∑ n∈ZU,monomial n (M.coeff n):=by
  unfold high
  rw[sum_pow_char_pow]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨k,hk⟩:=AEK n hn
  have L5:(co n)^2^j=M.coeff n:=
   iterate_frobeniusEquiv_symm_pow_p_pow F 2 (M.coeff n) j
  have ex:n/(2^j)*2^j=n:=by
   rw[hk,Nat.mul_div_cancel_left _ K9]
   ring
  rw[monomial_pow,ex,L5]
 have EIp:Disjoint small ZU:=Finset.disjoint_left.mpr (fun n a b=>by
  change n∈M.support.filter (fun n=>n<2^j) at a
  change n∈M.support.filter (fun n=>2^j<=n) at b
  have lo:=(Finset.mem_filter.mp a).2
  have hi:=(Finset.mem_filter.mp b).2
  omega)
 have L6:small∪ZU=M.support:=by
  ext n
  simp only[small,ZU,Finset.mem_union,Finset.mem_filter]
  constructor
  .rintro (⟨h,_⟩|⟨h,_⟩)<;>exact h
  .intro h
   by_cases lo:n<2^j
   .exact Or.inl ⟨h,lo⟩
   .exact Or.inr ⟨h,by omega⟩
 refine ⟨low,high,LL,by omega,L8,?_⟩
 rw[hPow]
 unfold low
 rw[<-Finset.sum_union EIp,L6]
 exact M.sum_monomial_eq.symm
theorem G01:∃ low high:K[X],
  0<low.natDegree/\low.natDegree<8/\high.derivative.natDegree<=0/\LY=low+high^8:=by
 obtain ⟨K2,lc⟩:=uzT 21 le_rfl
 rw[upX] at K2 lc
 exact Mp9 3 (by decide) LY K2 lc
theorem usP (j:ℕ) (jp:0<j):∃ low high:K[X],
  0<low.natDegree/\low.natDegree<2^j/\high.derivative.natDegree<=0/\LY=low+high^(2^j):=by
 obtain ⟨K2,lc⟩:=uzT 21 le_rfl
 rw[upX] at K2 lc
 exact Mp9 j jp LY K2 lc
end Native
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
open Polynomial ubl ubY ucB ucP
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
local notation "∂" => Ou
local notation "deg" => Mb
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
theorem Ic9 {v:E} {m:ℤ} (h:∂ v≠0->deg (∂ v)<=m)
  (n:∂ (ext v)≠0):deg (∂ (ext v))<=m:=by
 rw[uh8] at n ⊢
 have dn:=(_root_.map_ne_zero ext).mp n
 rw[uec jK _ dn]
 exact h dn
private theorem K3 (u v:K[X]):(u*v).natDegree<=u.natDegree+v.natDegree:=natDegree_mul_le
private theorem K6 (u v:K[X]):(u+v).natDegree<=max u.natDegree v.natDegree:=natDegree_add_le _ _
theorem ImG {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (n:∂ (KT A.nu)≠0):deg (∂ (KT A.nu))<=0:=by
 obtain ⟨l,m,_,low,_,split⟩:=G01
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree<=2:=by
  have r:=K3 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=K6 (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=K3 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have form:(KT A.nu)^4+KT LY=KT P:=by
  have q:A.nu^4+LY=P:=by
   have h:LY=A.nu^4+P:=A.loc
   rw[h,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw[<-map_pow,<-map_add,q]
 have M8:KT LY=KT l+(KT m)^8:=by rw[split,map_add,map_pow]
 have lo:deg (KT l)<8:=by rw[AAJ];omega
 have hi:deg ((KT A.nu)^4+KT LY)<=2:=by
  rw[form,AAJ]
  exact_mod_cast sd
 have c:=Ond (by decide:(0:ℤ)<=2) lo M8 hi n
 omega
theorem G02 {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  :∃ h:G,deg (ext (KT A.nu)+h^4)<4:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 4 (by decide)
 change l.natDegree<16 at bound
 change LY=l+m^16 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree<=2:=by
  have r:=K3 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=K6 (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=K3 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have form:(A.nu+m^4)^4=l+P:=by
  have h:LY=A.nu^4+P:=A.loc
  rw[show (A.nu+m^4)^4=A.nu^4+(m^4)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul]
  rw[split] at h
  linear_combination -h+((m^16)-P)*CharTwo.two_eq_zero (R:=K[X])
 have sm:(A.nu+m^4).natDegree<4:=by
  have dc:=natDegree_add_le l P
  rw[<-form,natDegree_pow] at dc
  omega
 refine ⟨ext (KT m),?_⟩
 rw[<-map_pow,<-map_add,<-map_pow,<-map_add]
 by_cases z:A.nu+m^4=0
 .rw[z,map_zero,map_zero]
  simp[Mb]
 rw[uec jK _ (nz _ z),AAJ]
 exact_mod_cast sm
theorem JiB {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  :∃ h:G,deg (ext (KT A.nu)+h^8)<8:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 5 (by decide)
 change l.natDegree<32 at bound
 change LY=l+m^32 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree<=2:=by
  have r:=K3 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=K6 (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=K3 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have form:(A.nu+m^8)^4=l+P:=by
  have h:LY=A.nu^4+P:=A.loc
  rw[show (A.nu+m^8)^4=A.nu^4+(m^8)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul]
  rw[split] at h
  linear_combination -h+((m^32)-P)*CharTwo.two_eq_zero (R:=K[X])
 have sm:(A.nu+m^8).natDegree<8:=by
  have dc:=natDegree_add_le l P
  rw[<-form,natDegree_pow] at dc
  omega
 refine ⟨ext (KT m),?_⟩
 rw[<-map_pow,<-map_add,<-map_pow,<-map_add]
 by_cases z:A.nu+m^8=0
 .rw[z,map_zero,map_zero]
  simp[Mb]
 rw[uec jK _ (nz _ z),AAJ]
 exact_mod_cast sm
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
end UnitGroupOfNativeCompanionNormalized6432
