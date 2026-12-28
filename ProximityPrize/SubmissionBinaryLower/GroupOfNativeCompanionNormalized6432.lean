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
open ucF hiding grade
open scoped BigOperators Classical
set_option maxHeartbeats 1800000
abbrev zvg (w W s q T d:ℕ):=
 {i:YMX w W s q T // grade i.1.val=d}
variable {K:Type*} [Field K]
noncomputable def extend (w W s q T d:ℕ) :
  (zvg w W s q T d->K)→ₗ[K](YMX w W s q T->K) where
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
noncomputable def restrict (w W s q T d:ℕ) :
  (YMX w W s q T->K)→ₗ[K](zvg w W s q T d->K) where
 toFun u i:=u i.val
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
theorem uAHj (w W s q T d:ℕ) (u:zvg w W s q T d->K) :
  restrict w W s q T d (extend w W s q T d u)=u:=by
 funext ⟨i,hi⟩
 change (if h:grade i.1.val=d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩
 rw[dif_pos hi]
private theorem uAEd {w W s q T d:ℕ} (u:zvg w W s q T d->K)
  (e:Jsx w W s) (h:¬grade e.val=d) :
  decode (width q T) (extend w W s q T d u) e=0:=by
 unfold decode
 have ex:(fun t:Fin (width q T e) => extend w W s q T d u ⟨e,t⟩)=0:=by
  funext i
  change (if hi:grade e.val=d then u ⟨⟨e,i⟩,hi⟩ else 0)=0
  rw[dif_neg h]
 rw[ex,map_zero]
 rfl
private theorem ai {R:Type*} [CommRing R] (e:ℕ×ℕ×ℕ×ℕ) (hr:e.2.1<2) :
  kgO (grade e) (ucS (A:=R) e):=by
 rcases e with ⟨k,r,b,a⟩
 change r<2 at hr
 intro l j hj
 apply Polynomial.ext
 intro i
 rw[wlz k r b a hr,coeff_zero]
 change l+j≠2*b+r+k at hj
 by_cases r0:r=0
 ·rw[if_pos r0]
  have e:¬ (l=k/\j=2*b/\i=2*a):=by
   rintro ⟨lh,jh,_⟩
   omega
  rw[if_neg e]
 ·rw[if_neg r0]
  have r1:r=1:=by omega
  have e:¬ ((l=k/\j=2*b+1/\i=2*a)\/
    (l=k+1/\j=2*b/\i=2*a+1)):=by
   rintro (⟨lh,jh,_⟩|⟨lh,jh,_⟩)<;>omega
  rw[if_neg e]
theorem YJS {w W s q T d:ℕ} (hw:0< w) (u:zvg w W s q T d->K) :
  kgO d (source q T (extend w W s q T d u)):=by
 intro k j large
 unfold source
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro e _
 by_cases h:grade e.val=d
 ·simp only[cC,coeff_C_mul]
  have r:=((uew _ _ _ hw _ _ _ _).mp e.property).1
  rw[ai e.val r k j (fun g => large (g.trans h)),mul_zero]
 ·rw[uAEd u e h]
  simp[cC]
theorem zvn [CharP K 2] {w W s q T d:ℕ} (hw:0< w)
  (P:Jf9 (Polynomial K)) (inv:JfU P=0) (sp:P.natDegree<=s)
  (wg:wdeg w P<=W) (seed:mixed q P<=T) (yc:kgO d P) :
  ∃ u:zvg w W s q T d->K,source q T (extend w W s q T d u)=P:=by
 obtain ⟨v,hv⟩:=kHa hw P inv sp wg seed
 let u:=restrict w W s q T d v
 have e:extend w W s q T d u=v:=by
  funext i
  change (if hi:grade i.1.val=d then v i else 0)=v i
  split_ifs with hi
  ·rfl
  ·have rd:=u5N hw v
   rw[hv] at rd
   rw[←congrFun rd i]
   unfold uf8.read coord
   have top:i.1.val.1+(2*i.1.val.2.2.1+i.1.val.2.1)≠d:=by
    unfold grade at hi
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
local notation "CP" K => Jf9 (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
abbrev VYT (w W s q T J t h:ℕ):=
 {d:Fin (W+1) // tax w t J d.val<=W/\cut J d.val<=s/\cut J d.val*(q+h)<=T}
abbrev yR4 (w W s q T J t h:ℕ):=
 (d:VYT w W s q T J t h) ×
  zvg w (W-tax w t J d.val.val) (s-cut J d.val.val) q
   (T-cut J d.val.val*(q+h)) (d.val.val-cut J d.val.val)
noncomputable def zvo (w W s q T:ℕ) :
  (uf8.YMX w W s q T->K) →ₗ[K] CP K where
 toFun:=source q T
 map_add':=source_add
 map_smul' b u:=by rw[kGV,Algebra.smul_def];rfl
noncomputable def VTc (a:R K) (w W s q T J:ℕ)
  (u:yR4 w W s q T J a.natDegree (YPr a)->K)
  (d:VYT w W s q T J a.natDegree (YPr a)):CP K:=
 source q (T-cut J d.val.val*(q+YPr a))
  (extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
   (T-cut J d.val.val*(q+YPr a)) (d.val.val-cut J d.val.val) (fun i => u ⟨d,i⟩))
noncomputable def VTb (a:R K) (w W s q T J:ℕ) :
  (yR4 w W s q T J a.natDegree (YPr a)->K) →ₗ[K] CP K where
 toFun u:= ∑ d:VYT w W s q T J a.natDegree (YPr a),
  YPx a a.derivative^(cut J d.val.val)*VTc a w W s q T J u d
 map_add' u v:=by
  change (∑ d,YPx a a.derivative^cut J d.val.val*VTc a w W s q T J (u+v) d) =
   (∑ d,YPx a a.derivative^cut J d.val.val*VTc a w W s q T J u d)+
   (∑ d,YPx a a.derivative^cut J d.val.val*VTc a w W s q T J v d)
  rw[←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold VTc
  rw[show (fun i => (u+v) ⟨d,i⟩)=(fun i => u ⟨d,i⟩)+(fun i => v ⟨d,i⟩) from rfl,
   map_add,source_add,mul_add]
 map_smul' b u:=by
  change (∑ d,YPx a a.derivative^cut J d.val.val*VTc a w W s q T J (b • u) d)=
   b • (∑ d,YPx a a.derivative^cut J d.val.val*VTc a w W s q T J u d)
  rw[Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold VTc
  rw[show (fun i => (b • u) ⟨d,i⟩)=b • (fun i => u ⟨d,i⟩) from rfl,
   map_smul]
  rw[show source q _ (b • _)=b • source q _ _ from (zvo _ _ _ _ _).map_smul b _]
  exact mul_smul_comm _ _ _
theorem grade_term (a:R K) (w W s q T J:ℕ) (hw:0< w)
  (u:yR4 w W s q T J a.natDegree (YPr a)->K)
  (d:VYT w W s q T J a.natDegree (YPr a)) :
  kgO d.val.val
   (YPx a a.derivative^(cut J d.val.val)*VTc a w W s q T J u d):=by
 have hd:=YJS hw (fun i => u ⟨d,i⟩)
 have h:=u7S (YPP (YPU a a.derivative)
  (cut J d.val.val)) hd
 simp only[Nat.mul_one] at h
 rw[show cut J d.val.val+(d.val.val-cut J d.val.val)=d.val.val from by unfold cut;omega] at h
 exact h
theorem zvk (a:R K) (w W s q T J:ℕ) (hw:0< w)
  (u:yR4 w W s q T J a.natDegree (YPr a)->K)
  (d:VYT w W s q T J a.natDegree (YPr a)) :
  piece d.val.val (VTb a w W s q T J u) =
   YPx a a.derivative^(cut J d.val.val)*VTc a w W s q T J u d:=by
 change piece d.val.val (∑ d':VYT w W s q T J a.natDegree (YPr a),
  YPx a a.derivative^cut J d'.val.val*VTc a w W s q T J u d')=_
 rw[yQx,Finset.sum_eq_single d]
 ·exact J_6 (grade_term a w W s q T J hw u d)
 ·intro e _ ne
  rw[J_7 (grade_term a w W s q T J hw u e),if_neg]
  exact fun h => ne (Subtype.ext (Fin.ext h.symm))
 ·simp
theorem zvj {a:R K} (an:a≠0) (w W s q T J:ℕ) (hw:0< w) :
  Function.Injective (VTb a w W s q T J):=by
 have lin:=YPC (b:=a.derivative) an
 have ne:YPx a a.derivative≠0:=by
  intro z
  rw[z,natDegree_zero] at lin
  contradiction
 intro u v eq
 funext ⟨d,i⟩
 have e:=congrArg (piece d.val.val) eq
 rw[zvk a w W s q T J hw u d,zvk a w W s q T J hw v d] at e
 have sl:=mul_left_cancel₀ (pow_ne_zero _ ne) e
 unfold VTc at sl
 have readE:=congrArg (uf8.read w
  (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
  (T-cut J d.val.val*(q+YPr a))) sl
 rw[u5N hw,u5N hw] at readE
 have re:=congrArg (restrict (K:=K) w (W-tax w a.natDegree J d.val.val)
  (s-cut J d.val.val) q (T-cut J d.val.val*(q+YPr a))
  (d.val.val-cut J d.val.val)) readE
 rw[uAHj,uAHj] at re
 exact congrFun re i
theorem YJT {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1< w) (P:CP K) (inv:JfU P=0)
  (wt:wdeg w P<=W) (sl:P.natDegree<=s) (md:mixed q P<=T)
  (cap:(kkV (YNP a) P).natDegree<=J) :
  ∃ u,VTb a w W s q T J u=P:=by
 obtain ⟨Q,props,total⟩:=kHN an ab w W s q T J hw inv wt sl md cap
 have each (d:VYT w W s q T J a.natDegree (YPr a)) :
   ∃ u:zvg w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
     (T-cut J d.val.val*(q+YPr a)) (d.val.val-cut J d.val.val)->K,
    source q (T-cut J d.val.val*(q+YPr a)) (extend _ _ _ _ _ _ u)=Q d.val.val:=by
  obtain ⟨h,z,s,w,t,_,_⟩:=props d.val.val (Nat.lt_succ_iff.mp d.val.isLt)
  exact zvn (by omega) _ z s w t h
 choose u eu using each
 refine ⟨fun d => u d.1 d.2,?_⟩
 let g (d:Fin (W+1)):=YPx a a.derivative^(cut J d.val)*Q d.val
 have e:VTb a w W s q T J (fun d => u d.1 d.2)=
   ∑ d:VYT w W s q T J a.natDegree (YPr a),g d.val:=by
  change (∑ d,YPx a a.derivative^cut J d.val.val*
    VTc a w W s q T J (fun d => u d.1 d.2) d)=_
  apply Finset.sum_congr rfl
  intro d _
  unfold VTc g
  rw[eu d]
 rw[e]
 have sumE:=Fintype.sum_of_injective
  (Subtype.val:VYT w W s q T J a.natDegree (YPr a)->Fin (W+1))
  Subtype.val_injective (fun d => g d.val) g (fun d dh => by
   have hz:Q d.val=0:=by
    by_contra hn
    have legal:=(props d.val (Nat.lt_succ_iff.mp d.isLt)).2.2.2.2.2.1 hn
    exact dh ⟨⟨d,legal⟩,rfl⟩
   simp[g,hz]) (fun _ => rfl)
 rw[sumE]
 change (∑ d:Fin (W+1),YPx a a.derivative^(cut J d.val)*Q d.val)=P
 rw[Fin.sum_univ_eq_sum_range (fun d => YPx a a.derivative^(cut J d)*Q d)]
 exact total
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw
open uck uf8 ucK ucF
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K => Jf9 (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
private theorem line_ne {a:R K} (an:a≠0):YPx a a.derivative≠0:=by
 intro z
 have h:=YPC (b:=a.derivative) an
 rw[z,natDegree_zero] at h
 contradiction
theorem zvp {a:R K} (an:a≠0) (w:ℕ) (hw:1<=w) (n:ℕ) :
  wdeg w (YPx a a.derivative^n)=n*(w-1+a.natDegree):=by
 have Ln:=line_ne an
 induction n with
 | zero =>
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
 | succ n ih =>
  rw[pow_succ,wdeg_mul w (pow_ne_zero _ Ln) Ln,ih,YPX w hw an,Nat.succ_mul]
theorem zvq {a:R K} (an:a≠0) (q n:ℕ) :
  mixed q (YPx a a.derivative^n)=n*(q+YPr a):=by
 have Ln:=line_ne an
 induction n with
 | zero =>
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
 | succ n ih => rw[pow_succ,mixed_mul q (pow_ne_zero _ Ln) Ln,ih,YPY q an,Nat.succ_mul]
theorem u4c {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1< w)
  (u:yR4 w W s q T J a.natDegree (YPr a)->K) :
  let P:=VTb a w W s q T J u
  JfU P=0/\P.natDegree<=s/\wdeg w P<=W/\mixed q P<=T/\
   (kkV (YNP a) P).natDegree<=J:=by
 let D:=VYT w W s q T J a.natDegree (YPr a)
 let LinePow (d:D):CP K:=YPx a a.derivative^cut J d.val.val
 let Q (d:D):CP K:=VTc a w W s q T J u d
 let term (d:D):=LinePow d*Q d
 have each (d:D):JfU (term d)=0/\(term d).natDegree<=s/\
    wdeg w (term d)<=W/\mixed q (term d)<=T:=by
  obtain ⟨qi,qs,qw,qt⟩:=unI (show 0< w by omega)
   (extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
    (T-cut J d.val.val*(q+YPr a)) (d.val.val-cut J d.val.val) (fun i => u ⟨d,i⟩))
  change JfU (Q d)=0 at qi
  change (Q d).natDegree<=_ at qs
  change wdeg w (Q d)<=_ at qw
  change mixed q (Q d)<=_ at qt
  have di:JfU (LinePow d)=0:=JXP _ _ (YPZ a)
  have rn:LinePow d≠0:=pow_ne_zero _ (line_ne an)
  have sl:(LinePow d).natDegree=cut J d.val.val:=by
   unfold LinePow
   rw[natDegree_pow,YPC (b:=a.derivative) an,mul_one]
  have rw':wdeg w (LinePow d)=tax w a.natDegree J d.val.val:=
   zvp an w hw.le _
  have rt:mixed q (LinePow d)=cut J d.val.val*(q+YPr a):=
   zvq an q _
  obtain ⟨gap,ss,tt⟩:=d.property
  refine ⟨by simp[term,urS,di,qi],natDegree_mul_le.trans (by omega),?_,?_⟩
  ·by_cases zero:Q d=0
   ·simp[term,zero,wdeg]
   ·unfold term
    rw[wdeg_mul _ rn zero,rw']
    omega
  ·by_cases zero:Q d=0
   ·apply (ujW _ _ _).mpr
    simp[term,zero]
   ·unfold term
    rw[mixed_mul _ rn zero,rt]
    omega
 have jet (d:D):∀ k,
   ((shift (YNP a) (YPB (F:=FractionRing (R K)) (term d))).coeff k).natDegree<=J:=by
  have hom:=grade_term a w W s q T J (by omega) u d
  change kgO d.val.val (term d) at hom
  apply (YPR
   (YPF (YPH (F:=FractionRing (R K)) hom) (YNP a))).mpr
  rw[YPQ,YPS]
  apply (YPT (F:=FractionRing (R K)) an ab _ _).mp
  change line a a.derivative^cut J d.val.val∣dehom (LinePow d*Q d)
  unfold LinePow
  rw[map_mul,map_pow,YPV]
  exact dvd_mul_right _ _
 change JfU (∑ d:D,term d)=0/\(∑ d:D,term d).natDegree<=s/\
   wdeg w (∑ d:D,term d)<=W/\mixed q (∑ d:D,term d)<=T/\
   (kkV (YNP a) (∑ d:D,term d)).natDegree<=J
 refine ⟨?_,natDegree_sum_le_of_forall_le _ _ (fun d _ => (each d).2.1),?_,?_,?_⟩
 ·have e (A:Finset D):JfU (∑ d∈A,term d)=0:=by
   induction A using Finset.induction_on with
   | empty => simp[JfU]
   | insert d A h ih => rw[Finset.sum_insert h,u37,(each d).1,ih,zero_add]
  exact e _
 ·apply (ug4 _ _ _).mpr
  intro k j i hz
  simp only[finsetSum_coeff] at hz
  obtain ⟨d,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
  exact (ug4 _ _ _).mp (each d).2.2.1 k j i hs
 ·apply (ujW _ _ _).mpr
  intro k j i hz
  simp only[finsetSum_coeff] at hz
  obtain ⟨d,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
  have h:=(ujW _ _ _).mp (each d).2.2.2 k j i hs
  simp only[finsetSum_coeff]
  have degBound:(∑ e:D,(((term e).coeff k).coeff j).coeff i).natDegree<=T-q*(j+k):=by
   apply natDegree_sum_le_of_forall_le
   intro e _
   by_cases es:(((term e).coeff k).coeff j).coeff i=0
   ·rw[es,natDegree_zero]
    exact Nat.zero_le _
   ·have:=(ujW _ _ _).mp (each e).2.2.2 k j i es
    omega
  omega
 ·apply (u97 _ _ _).mpr
  intro k
  rw[map_sum,map_sum,finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun d _ => jet d k
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T ucF
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K => Jf9 (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def zvh (a:R K) (w W s q T J:ℕ) (F:CP K) :
  Submodule K (yR4 w W s q T J a.natDegree (YPr a)->K):=
 (LinearMap.range (LinearMap.mulLeft K F)).comap (VTb a w W s q T J)
theorem zvr (a:R K) (F G:CP K) :
  kkV (YNP a) (F*G)=
   kkV (YNP a) F*kkV (YNP a) G:=by
 unfold kkV
 simp only[map_mul]
theorem zvl (a:R K) {F:CP K} (fn:F≠0) :
  kkV (YNP a) F≠0:=by
 intro eq
 apply fn
 have swapped:Polynomial.Bivariate.swap
   (shift (YNP a) (YPB (F:=FractionRing (R K)) F))=0:=eq
 have shifted:shift (YNP a) (YPB (F:=FractionRing (R K)) F)=0:=
  Polynomial.Bivariate.swap.injective (swapped.trans (map_zero _).symm)
 have based:YPB (F:=FractionRing (R K)) F=0:=
  (taylorEquiv (C (YNP a)*Polynomial.X)).injective
   (shifted.trans (map_zero _).symm)
 ext k j
 have e:=congrArg (fun P => P.coeff k) based
 rw[kkW,coeff_zero] at e
 have ee:F.coeff k=0:=(Polynomial.map_injective
  (algebraMap (R K) (FractionRing (R K)))
  (IsFractionRing.injective (R K) (FractionRing (R K)))) (by simpa using e)
 simp[ee]
attribute [local irreducible] VTb kkV
theorem YJI {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1< w) (F:CP K)
  (fn:F≠0) (lin:F.natDegree=1) (inv:JfU F=0)
  (cap:(kkV (YNP a) F).natDegree=4) :
  ∃ f:zvh a w W s q T J F→ₗ[K]
    (yR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (YPr a)->K),
   Function.Injective f:=by
 let bad:=zvh a w W s q T J F
 let src:=VTb a w W s q T J
 let mulF:=LinearMap.mulLeft K F
 have mi:Function.Injective mulF:=fun _ _ e => mul_left_cancel₀ fn e
 let inside:bad→ₗ[K]LinearMap.range mulF:=
  LinearMap.codRestrict (LinearMap.range mulF) (src.comp bad.subtype) fun u => u.property
 let H:bad→ₗ[K]CP K:=(LinearEquiv.ofInjective mulF mi).symm.toLinearMap.comp inside
 have e (u:bad):src u.val=F*H u:=by
  have h:=(LinearEquiv.ofInjective mulF mi).apply_symm_apply (inside u)
  exact (congrArg Subtype.val h).symm
 let co:=VTb a w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4)
 have ci:Function.Injective co:=zvj an w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) (by omega)
 have mem (u:bad):H u∈LinearMap.range co:=by
  by_cases hz:H u=0
  ·rw[hz]
   exact Submodule.zero_mem _
  obtain ⟨gi,gs,gw,gm,gy⟩:=u4c an ab w W s q T J hw u.val
  change JfU (src u.val)=0 at gi
  change (src u.val).natDegree<=s at gs
  change wdeg w (src u.val)<=W at gw
  change mixed q (src u.val)<=T at gm
  change (kkV (YNP a) (src u.val)).natDegree<=J at gy
  rw[e u,urS,inv,zero_mul,zero_add] at gi
  rw[e u,natDegree_mul fn hz,lin] at gs
  rw[e u,wdeg_mul _ fn hz] at gw
  rw[e u,mixed_mul _ fn hz] at gm
  rw[e u,zvr,
   natDegree_mul (zvl a fn) (zvl a hz),cap] at gy
  obtain ⟨v,hv⟩:=YJT an ab w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) hw (H u)
   ((mul_eq_zero.mp gi).resolve_left fn) (by omega) (by omega) (by omega) (by omega)
  exact ⟨v,hv⟩
 let into:=LinearMap.codRestrict (LinearMap.range co) H mem
 let out:=(LinearEquiv.ofInjective co ci).symm.toLinearMap
 refine ⟨out.comp into,?_⟩
 intro u v h
 change out (into u)=out (into v) at h
 have ap:into u=into v:=(LinearEquiv.ofInjective co ci).symm.injective h
 have underlying:H u=H v:=congrArg Subtype.val ap
 have seq:src u.val=src v.val:=by rw[e u,e v,underlying]
 have si:Function.Injective src:=zvj an w W s q T J (by omega)
 exact Subtype.ext (si seq)
theorem YJJ {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1< w) (F:CP K)
  (aq:Irreducible F) (ap:Irreducible (kd2 F))
  (lin:F.natDegree=1) (inv:JfU F=0)
  (u:yR4 w W s q T J a.natDegree (YPr a)->K)
  (outside:u∉zvh a w W s q T J F) :
  resultant F (VTb a w W s q T J u) 1 s≠0:=by
 let G:=VTb a w W s q T J u
 have uni:=zvj an w W s q T J (by omega)
 have Gne:G≠0:=by
  intro e
  have u0:u=0:=uni (e.trans (map_zero _).symm)
  exact outside (u0 ▸ Submodule.zero_mem _)
 obtain ⟨gi,gs,gw,gm,_⟩:=u4c an ab w W s q T J hw u
 apply kd4 F G 1 s ap lin (by decide) gs Gne
 rintro ⟨c,h⟩
 obtain ⟨P,e,_,_,_,_⟩:=kHc aq (by omega) Gne inv gi q T w W s gs gw gm ⟨c,h⟩
 exact outside ⟨P,e.symm⟩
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
local notation (priority:=high) "X" => Polynomial.X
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
local notation (priority:=high) "X" => Polynomial.X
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
local notation "CP" K => Jf9 (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
noncomputable def zvi (w W s q T:ℕ):(CP K)→ₗ[K]YMW K w W s q T where
 toFun:=uf8.read w W s q T
 map_add' _ _:=by funext i;simp[uf8.read,coord]
 map_smul' _ _:=by funext i;simp[uf8.read,coord,Polynomial.coeff_smul]
noncomputable def VTa (a:R K) (w W s q T J:ℕ) :
  (yR4 w W s q T J a.natDegree (YPr a)->K) →ₗ[K] YMW K w W s q T:=
 (zvi w W s q T).comp (VTb a w W s q T J)
attribute [local irreducible] VTb
theorem u8S {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1< w)
  (u:yR4 w W s q T J a.natDegree (YPr a)->K) :
  source q T (VTa a w W s q T J u)=VTb a w W s q T J u:=by
 obtain ⟨gi,gs,gw,gm,_⟩:=u4c an ab w W s q T J hw u
 obtain ⟨v,e⟩:=kHa (by omega:0< w) _ gi gs gw gm
 change source q T (uf8.read w W s q T
  (VTb a w W s q T J u))=_
 rw[←e,u5N (by omega)]
attribute [local irreducible] VTa
end
section
open Polynomial ubi ubw uck uf8
open ucK ueF ug8 ucF
open udC
open scoped BigOperators
variable {K:Type} [Field K] [CharP K 2]
theorem YJU (a:K[X][X]) (w W s q T J:ℕ) (hw:0< w)
  (u:yR4 w W s q T J a.natDegree (YPr a)->K)
  (k j:ℕ) (hj:J+s< j):((VTb a w W s q T J u).coeff k).coeff j=0:=by
 change ((∑ d:VYT w W s q T J a.natDegree (YPr a),
  YPx a a.derivative^cut J d.val.val*VTc a w W s q T J u d).coeff k).coeff j=0
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro d _
 apply grade_term a w W s q T J hw u d k j
 have h:=d.property.2.1
 unfold cut at h
 omega
theorem YJV {a:K[X][X]} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree<=q)
  (u:yR4 w W s q T J a.natDegree (YPr a)->K) (j:ℕ) :
  Bounds ((YMI x y (VTa a w W s q T J u)).coeff j) (s+3*j) (J+s) T:=by
 let v:=VTa a w W s q T J u
 have ap:0< w:=by omega
 have h:=ukd.sum (J:=J+s) (T:=T) x y q hy ap (decode (width q T) v)
 have wt (e:Jsx w W s) (hn:decode (width q T) v e≠0) :
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T:=by
  have hg:=u0F (fun e:Jsx w W s => q*uck.grade e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*uck.grade e.1<=T at hg
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  unfold uck.grade at hg
  omega
 have wy (e:Jsx w W s) (hn:decode (width q T) v e≠0) :
   2*e.1.2.2.1+e.1.2.1<=J+s:=by
  have identity:coord (VTb a w W s q T J u) e=decode (width q T) v e:=by
   rw[←u8S an ab w W s q T J hw u]
   change coord (∑ e',cC (decode (width q T) v e')*ucS e'.1) e=_
   exact coord_sum ap _ _
  by_contra! he
  apply hn
  rw[←identity]
  unfold coord
  rw[YJU a w W s q T J ap u _ _ he,coeff_zero]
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
noncomputable abbrev BadRows (B:Type*) (s m b J T H:ℕ):=
 wlv Empty B s m b J T H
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
open udH (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
abbrev yR7 (B:Type*) (s JB T H:ℕ) (depth degree:B->ℕ):=
 Σ i:B,Σ j:Fin (depth i),↥(YNf s JB T H (degree i) j.val)
abbrev yRD (B:Type*) (s JB T H:ℕ) (depth:B->ℕ):=
 Σ i:B,Σ j:Fin (depth i),↥(YNd s JB T H j.val)
theorem zvs {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<=s) (hH:H<=T) (aC:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders JQV:I->ℕ) (reg:R->I) (bad:B->I) (regularDepth regularPrimary:R->ℕ) (exceptionalDepth:B->ℕ)
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (aA:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (ap:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (av:Irreducible (kd2 F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(kkV (YNP d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,JsG (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\JQK (localized (x i) (y i) fc) a b≠0)
  (a L:B->YN4 K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (aB:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (surplus:(∑ i,Fintype.card (YMB (JQV i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)))+
    Fintype.card (yRD B s JB T H exceptionalDepth)+
    Fintype.card (yR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (YPr d)) <
   Fintype.card (yR4 w W s q T J d.natDegree (YPr d))+
    (∑ i,Fintype.card (YMB (JQV i-orders i) (s-1) q (T-H)))+
    Fintype.card (yR7 B s JB T H exceptionalDepth db)) :
  ∃ (u:YMW K w W s q T) (v:Aux K JQV orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(kkV (YNP d) (source q T u)).natDegree<=J/\
   (∀ i,JsG (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (YML q (T-H)) (v i))) (JQV i))/\
   (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s<=2*l+j->j<=J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,YN7 (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (YMI (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=yR4 w W s q T J d.natDegree (YPr d)->K
 let V:=Aux K JQV orders s 1 q T H
 let C:=yR7 B s JB T H exceptionalDepth db->K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](YMW K w W s q T×V):=
  ((VTa d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(VTa d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary JQV orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)->ubo.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (ubo.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] YN3 K s JB T H (db i) (exceptionalDepth i):=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i):=
  (ug8.tests (bf i) (a i) (L i) (YMI (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](yRD B s JB T H exceptionalDepth->K):=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have aq:0< w:=by omega
 have aw:=aA ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H:=
  YN9 (by omega) _ _ (hy (bad r)) fc F aA height fdeg j
 have unique:∀ u,rows u=0->out u=0->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary JQV orders x y fc (VTa d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:VTa d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux JQV orders x y fc aq hs hH hy aw ord exactOrd
   (VTa d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=YMI (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.tests (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.unique_aux (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (aB i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K JQV s q T ×
    (((r:R)->ubo.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)->K)×(yRD B s JB T H exceptionalDepth->K)))+
    Module.finrank K (yR4 w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (YPr d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 obtain ⟨co,inj⟩:=YJI dn dp w W s q T J hw F ap.ne_zero slope inv cap
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=K2t rows out _ co inj unique sz
 let U':=VTa d w W s q T J u
 have hp:primary JQV orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=YJJ dn dp w W s q T J hw F ap av slope inv u notBad
 have cap':=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact uyy JQV orders x y fc aq hs hH hy aw (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.tests_zero F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H aq
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=YMI (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T:=by
   rcases aC with h|h
   ·exact (YNc hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (YJV dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact ug8.detects (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem YJZ {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<=s) (hH:H<=T) (aw:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders JQV:I->ℕ) (reg:R->I) (bad:B->I) (regularDepth:R->ℕ) (exceptionalDepth:B->ℕ)
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (aA:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (av:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (ap:Irreducible (kd2 F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(kkV (YNP d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,JsG (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\JQK (localized (x i) (y i) fc) a b≠0)
  (a L:B->YN4 K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (aq:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (surplus:(∑ i,Fintype.card (YMB (JQV i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (JQV (reg r)) s (regularDepth r) J (T+s*H)))+
    Fintype.card (yRD B s JB T H exceptionalDepth)+
    Fintype.card (yR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (YPr d)) <
   Fintype.card (yR4 w W s q T J d.natDegree (YPr d))+
    (∑ i,Fintype.card (YMB (JQV i-orders i) (s-1) q (T-H)))+
    Fintype.card (yR7 B s JB T H exceptionalDepth db)) :
  ∃ (u:YMW K w W s q T) (v:Aux K JQV orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(kkV (YNP d) (source q T u)).natDegree<=J/\
   (∀ i,JsG (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (YML q (T-H)) (v i))) (JQV i))/\
   (∀ r:R,∀ l< regularDepth r,∀ j,2*JQV (reg r)+3*s<=2*l+j->j<=J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,YN7 (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (YMI (x (bad r)) (y (bad r)) u)):=
 zvs hw hs hH aw x y hy orders JQV reg bad regularDepth
  (fun r => JQV (reg r)) exceptionalDepth fc F aA height av slope inv ap d dn dp
  cap fdeg ord exactOrd a L db hd aq ha hL surplus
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
  (hw:1< w) (hs:1<=s) (hH:H<=T) (aC:W/(w-1)<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders JQV:I->ℕ) (reg:R->I) (bad:B->I) (regularDepth:R->ℕ) (exceptionalDepth:B->ℕ)
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (aw:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (aB:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (aq:Irreducible (kd2 F))
  (total:JXy F=5)
  (fdeg:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,JsG (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\JQK (localized (x i) (y i) fc) a b≠0)
  (a L:B->YN4 K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (aA:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (surplus:(∑ i,Fintype.card (YMB (JQV i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (JQV (reg r)) s (regularDepth r) J (T+s*H)))+
    Fintype.card (yRD B s JB T H exceptionalDepth)+
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J)+
    (∑ i,Fintype.card (YMB (JQV i-orders i) (s-1) q (T-H)))+
    Fintype.card (yR7 B s JB T H exceptionalDepth db)) :
  ∃ (u:YMW K w W s q T) (v:Aux K JQV orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\JXy (source q T u)<=J/\
   (∀ i,JsG (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (YML q (T-H)) (v i))) (JQV i))/\
   (∀ r:R,∀ l< regularDepth r,∀ j,2*JQV (reg r)+3*s<=2*l+j->j<=J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,YN7 (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (YMI (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=JR4 w W s q T J->K
 let V:=Aux K JQV orders s 1 q T H
 let C:=yR7 B s JB T H exceptionalDepth db->K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](YMW K w W s q T×V):=
  ((udH.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(udH.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary JQV orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)->ubo.Tests (JQV (reg r)) s (regularDepth r) J (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (ubo.equations F (x (reg i)) (y (reg i)) (JQV (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] YN3 K s JB T H (db i) (exceptionalDepth i):=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i):=
  (ug8.tests (bf i) (a i) (L i) (YMI (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](yRD B s JB T H exceptionalDepth->K):=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have ap:0< w:=by omega
 have av:=aw ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H:=
  YN9 (by omega) _ _ (hy (bad r)) fc F aw height fdeg j
 have unique:∀ u,rows u=0->out u=0->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary JQV orders x y fc (udH.extend w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:udH.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux JQV orders x y fc ap hs hH hy av ord exactOrd
   (udH.extend w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=YMI (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.tests (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.unique_aux (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (aA i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K JQV s q T ×
    (((r:R)->ubo.Tests (JQV (reg r)) s (regularDepth r) J (T+s*H)->K)×(yRD B s JB T H exceptionalDepth->K)))+
    Module.finrank K (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-5)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 have sz':Module.finrank K (Rows K JQV s q T ×
    (((r:R)->ubo.Tests (JQV (reg r)) s (regularDepth r) J (T+s*H)->K)×(yRD B s JB T H exceptionalDepth->K)))+
    Module.finrank K (JR4 w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
     (J-JXy F)->K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=K2s rows out
  (JY0 F w W s q T J) unique sz'
 let U':=udH.extend w W s q T J u
 have hp:primary JQV orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=yQt F w W s q T J ap aB (by omega) inv aq u notBad
 refine ⟨U',v,slope ▸ proper,u5o ap u,?_,?_,?_⟩
 ·exact uyy JQV orders x y fc ap hs hH hy av (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (reg i)) (y (reg i)) (JQV (reg i)) (regularDepth i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.tests_zero F (x (reg i)) (y (reg i)) (JQV (reg i)) (regularDepth i) J H ap
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=YMI (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T:=
   (YNc hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl aC le_rfl
  exact ug8.detects (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem uq4 (F G:Jf9 (Polynomial K)) (s J:ℕ)
  (f0:(F.coeff 0).natDegree<=5) (f1:(F.coeff 1).natDegree<=4)
  (cap:JXy G<=J):(resultant F G 1 s).natDegree<=J+4*s:=by
 apply ul7.YNl F G s J f0 f1
 intro j _ ne
 exact u5n (upw.mp cap) j ne
end ProximityPrize.SubmissionBinaryLower.udj
end
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucZ
open ucK ucz ujb
open udC ueF ufW ucV
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubx (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ukE {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (bad:ueK.exceptional f i) :
  ∃ L:YN4 K,L≠0/\Bounds L 0 (5-(2*f.k i-1)) H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:YN4 K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=kdp x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:kdp x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:YN4 K) a b j≠0) :
    a=0/\b<=5-(2*f.k i-1)/\j<=H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z => e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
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
local notation (priority:=high) "X" => Polynomial.X
open ubY ucz ujb
open udC ueF ufW
open ubx (linePow)
def Y0b {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (z:K):Prop:=
 ∀ i:I,(kHF f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0).eval z=0 →
  kHF f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0=0
private theorem a9 {J:Type} [Fintype J] (p:J->K[X]) (H:ℕ)
  (cap:∀ j,(p j).natDegree<=H) :
  ∃ E:Finset K,E.card<=Fintype.card J*H/\∀ z∉E,∀ j,(p j).eval z=0->p j=0:=by
 classical
 let E:=(Finset.univ:Finset J).biUnion fun ij => (p ij).roots.toFinset
 refine ⟨E,?_,?_⟩
 ·calc
   E.card<=∑ ij:J,(p ij).roots.toFinset.card:=Finset.card_biUnion_le
   _<=∑ _ij:J,H:=Finset.sum_le_sum
    (fun j _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (cap j)))
   _=_:=by simp
 ·intro z hz j root
  by_contra n
  apply hz
  apply Finset.mem_biUnion.mpr
  exact ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots n).mpr root)⟩
theorem YJW {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=106*q) :
  ∃ E:Finset K,E.card<=1400000000*q/\∀ z∉E,Y0b f z:=by
 let p (i:I):=kHF f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0
 have degree (i:I):(p i).natDegree<=106*q:=
  kHO f.F _ _ q _ _ _ _ height ((ubx.ugF u₀ u₁ q) _)
 obtain ⟨E,loss,prop⟩:=a9 p (106*q) degree
 refine ⟨E,loss.trans ?_,prop⟩
 rw[BinaryLargeGap.index_card,ubl.N]
 omega
noncomputable def Y9h (D:ubN):ℕ :=
 (Finset.univ.filter fun i:I => D.k i=2/\
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0/\
  (D.gj 1).derivative.eval (BinaryIRSProfile.domain i)=0).card
end ProximityPrize.SubmissionBinaryLower.uqb
namespace ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
open Polynomial ubl ubY ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 850000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
private theorem a7 (v:K[X]) (vn:v≠0):planeMap v≠0:=
 fun z => vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem uBjT {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (Pn:A.P≠0) :
  let a:ℤ:=(D.gj 2).natDegree
  let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
  let d₁:=xdc A.layer.next
  let dy:ℤ:=A.layer.den.natDegree
  let dz:ℤ:=max B.num.natDegree B.den.natDegree
  let d₂:=xdc B.next
  let dp:=xdc A.P
  let fo:=xdc (xvp A.layer.next)
  4*(dz+dy)<=a+h-2*d₁+2*(fo-d₂)\/2*d₂+4*(dz+dy)<=2*dp:=by
 have Mn:Ndom≠0:=by
  intro z
  have d:=udu
  rw[z,natDegree_zero] at d
  omega
 have Yne:planeMap A.Y≠0:=
  a7 _ (uic (c:=C A.eta) A.layer.coprime).ne_zero
 have fac:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have degree:=congrArg xdc fac
 unfold udN at degree
 rw[ufz (a7 _ (mul_ne_zero D.ucc bn)) (a7 _ Mn),
   uc8 (pow_ne_zero 2 A.layer.next_ne) Yne,udA A.layer.next_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.ucc bn,udu] at degree
 have ybound38:4*max A.layer.num.natDegree A.layer.den.natDegree<=A.Y.natDegree:=
  kqu (C A.eta) A.layer.num A.layer.den (natDegree_C _) A.layer.den_ne
 have od:=congrArg xdc B.odd_eq
 rw[uc8 B.next_ne (pow_ne_zero _ (a7 _ B.den_ne)),
   udA (a7 _ B.den_ne),spatialDegree_algebraMap] at od
 dsimp only
 by_cases small:max B.num.natDegree B.den.natDegree+A.layer.den.natDegree<=
   max A.layer.num.natDegree A.layer.den.natDegree+B.den.natDegree
 ·left
  omega
 right
 have taller:B.den.natDegree<B.num.natDegree:=by omega
 have Bn:B.num≠0:=by
  intro z
  rw[z,natDegree_zero] at taller
  omega
 have hi:=natDegree_mul Bn A.layer.den_ne
 have lt:(A.layer.num*B.den).natDegree<(B.num*A.layer.den).natDegree:=by
  apply lt_of_le_of_lt (natDegree_mul_le)
  omega
 have cross:=A.cross_eq B
 have cn:planeMap (A.cross B)≠0:=by
  intro z
  apply Pn
  rw[cross,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
 have pc:=congrArg xdc cross
 rw[uc8 B.next_ne (pow_ne_zero _ cn),udA cn,
   spatialDegree_algebraMap] at pc
 unfold NativeAlphaData.cross at pc
 rw[natDegree_add_eq_right_of_natDegree_lt lt,hi] at pc
 omega
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem a8 (A:NativeAlphaData s p q R T):524288<=A.nu.natDegree:=by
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
 have form:Ndom=A.nu^4+(C A.gamma)^4*L:=A.loc
 have d:=natDegree_add_le (A.nu^4) ((C A.gamma)^4*L)
 rw[←form,udu,natDegree_pow] at d
 omega
theorem uBgi (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Rn:R≠0) (Tn:T≠0) (phi:A.secondPhi B≠0)
  (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (large:kqq D s-2097152<4*xdc R) :
  xdc T+524288<=xdc R/\4*xdc R<=kqq D s:=by
 have pair:=A.u2l Tn normal
 have ts:xdc T+524288<=xdc R:=by
  have h:=a8 A
  have nu:A.nu≠0:=fun z => by rw[z,natDegree_zero] at h;omega
  have nn:planeMap A.nu≠0:=
   fun z => nu ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
  by_contra bad
  have hi:xdc R<xdc (planeMap A.nu*T):=by
   rw[uc8 nn Tn,spatialDegree_algebraMap]
   omega
  obtain ⟨un,eq⟩:=usV Rn (mul_ne_zero nn Tn) hi
  have low:=pair.2.resolve_left un
  omega
 have exactHigh:A.nu.natDegree=524288:=by
  have hb:=a8 A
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
  have form:Ndom=A.nu^4+(C A.gamma)^4*L:=A.loc
  have hi:((C A.gamma)^4*L).natDegree<(A.nu^4).natDegree:=by rw[natDegree_pow];omega
  have d:=natDegree_add_eq_left_of_natDegree_lt hi
  rw[←form,udu,natDegree_pow] at d
  omega
 have nn:planeMap A.nu≠0:=by
  intro z
  have nu:A.nu=0:=(IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)
  rw[nu,natDegree_zero] at exactHigh
  omega
 have lo:xdc R<=xdc T+524288:=by
  by_contra! h
  have hi:xdc (planeMap A.nu*T)<xdc R:=by
   rw[uc8 nn Tn,spatialDegree_algebraMap,exactHigh]
   omega
  obtain ⟨un,eq⟩:=usV (mul_ne_zero nn Tn) Rn hi
  rw[add_comm] at un eq
  have low:=pair.2.resolve_left un
  omega
 have tb:=pair.1
 omega
theorem uDdZ (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Rn:R≠0) (Tn:T≠0) (phi:A.secondPhi B≠0)
  (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (large:kqq D s-2097152<4*xdc R) :
  2097152-kqq D s-4*(B.den.natDegree:ℤ)<= -4*xdc (A.secondPhi B)\/
  524288-xdc R-(max B.num.natDegree B.den.natDegree:ℤ)<= -xdc (A.secondPhi B):=by
 let u:=R+planeMap A.nu*T
 let d:=planeMap B.den
 let n:=planeMap B.num
 let g:=planeMap (C A.gamma)
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 have pair:=A.u2l Tn normal
 have ts:xdc T+524288<=xdc R:=by
  have h:=a8 A
  have nu:A.nu≠0:=fun z => by rw[z,natDegree_zero] at h;omega
  have nn:planeMap A.nu≠0:=
   fun z => nu ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
  by_contra bad
  have hi:xdc R<xdc (planeMap A.nu*T):=by
   rw[uc8 nn Tn,spatialDegree_algebraMap]
   omega
  obtain ⟨un,eq⟩:=usV Rn (mul_ne_zero nn Tn) hi
  have low:=pair.2.resolve_left un
  omega
 have eq:A.secondPhi B=d*u+g*n*T:=by
  unfold secondPhi secondG k3u
  rw[map_add,map_mul,map_mul]
  unfold d u g n
  ring
 have first (hn:d*u≠0):4*xdc (d*u)<=kqq D s-2097152+4*(B.den.natDegree:ℤ):=by
  have un:=right_ne_zero_of_mul hn
  rw[uc8 (left_ne_zero_of_mul hn) un]
  change 4*(xdc (planeMap B.den)+xdc u)<=_
  rw[spatialDegree_algebraMap]
  have b:=pair.2.resolve_left un
  change 4*xdc u<=kqq D s-2097152 at b
  omega
 have second (hn:g*n*T≠0):xdc (g*n*T)<=xdc R+dz-524288:=by
  have gn':=left_ne_zero_of_mul hn
  rw[uc8 gn' Tn,uc8 (left_ne_zero_of_mul gn') (right_ne_zero_of_mul gn')]
  change xdc (planeMap (C A.gamma))+xdc (planeMap B.num)+xdc T<=_
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  have m:(B.num.natDegree:ℤ)<=dz:=le_max_left _ _
  omega
 rw[eq] at phi ⊢
 by_cases l:d*u=0
 ·rw[l,zero_add] at phi ⊢
  have hb:=second phi
  change _\/524288-xdc R-dz<=_
  omega
 by_cases r:g*n*T=0
 ·rw[r,add_zero] at phi ⊢
  have hb:=first phi
  omega
 rcases le_max_iff.mp (ukm phi) with z|z
 ·have hb:=first l
  omega
 ·have hb:=second r
  change _\/524288-xdc R-dz<=_
  omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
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
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
def resultantOrder (m k s:ℕ):ℕ:=if k=0 then 2*m-s else 2*m+s*(2*k-1)
theorem zvt {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (k m b:I->ℕ) (br regularPrimary:R->ℕ) (be er:E->ℕ)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (ap:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,JsG (localized (x i) (y i) fc) (k i))
  (testOrder: ∀ r,2*regularPrimary r+3*s<=resultantOrder (m (reg r)) (k (reg r)) s)
  (regForm: ∀ r,kdp (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (reg r))))
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:YMW K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (primary: ∀ i,JsG (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (YML q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*regularPrimary r+3*s<=2*l+j->j<=J+4*s →
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->YN4 K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:YN4 K)^(er r)*L r)
  (exTests: ∀ r,YN7 (localized (x (ex r)) (y (ex r)) fc)
   ((X:YN4 K)^(er r)) (L r) (be r) (ug8.YMI (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card<=Fintype.card R*H/\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H)/\
   (∀ i,YQB (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s))/\
   ∀ z∉excluded,∀ P:K[X],P.natDegree<=w->Jsy (ubu F z) P=0 →
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) →
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have aq:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI aq u
 have Ftop:F.coeff 1≠0:=by rw[←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):YQB Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change YQB (resultant F G 1 s) (x i) (y i) _
  rw[ap]
  have p:=u2Y aq hs (x i) (y i) fc (decode (width q T) u)
   (decode (YML q (T-H)) (v i)) (ap ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have regOrd (r:R):YQB Q (x (reg r)) (y (reg r)) (2*regularPrimary r+3*s):=by
  intro a j small
  exact ordR (reg r) a j (small.trans_le (testOrder r))
 obtain ⟨excluded,count,safe⟩:=u1O.excluded F q H height
  (fun r:R=> x (reg r)) Finset.univ
  (fun r _=> u1O.kdS F _ _ (regF r) (regForm r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (regularPrimary r) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 refine ⟨excluded,by simpa only [Finset.card_univ] using count,zcap,ordR,?_⟩
 intro z hz P pd onF load
 let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have pow (i:I):(X-C (x i))^(n i)∣Jsy (ubu G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  ·simp only[n,ite_eq_left h]
   exact urK.fitted (x i) (y i) z P fc (decode (width q T) u)
    (multiplier (decode (YML q (T-H)) (v i))) (m i) (primary i) (ap ▸ onF) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  ·simp[d]
  rcases mark i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  ·have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact und.kdR F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  ·have dep:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact u9N.YPN (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (exForm r) (exTests r) (ap ▸ onF) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ubu G z) P pd
  (urK.uzR w W G Gw z)
 have vanish:=ueP.YPO x _ n pow (dG.trans_lt load)
 exact uxP F G 1 s slope.le Gs (by omega) z P onF vanish
theorem YK0 {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (ap:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,JsG (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:YMW K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (primary: ∀ i,JsG (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (YML q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s →
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->YN4 K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:YN4 K)^(er r)*L r)
  (exTests: ∀ r,YN7 (localized (x (ex r)) (y (ex r)) fc)
   ((X:YN4 K)^(er r)) (L r) (be r) (ug8.YMI (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card<=Fintype.card R*H/\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H)/\
   (∀ i,YQB (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s))/\
   ∀ z∉excluded,∀ P:K[X],P.natDegree<=w->Jsy (ubu F z) P=0 →
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) →
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 have aq:0< w:=by omega
 have testOrder (r:R):2*m (reg r)+3*s<=resultantOrder (m (reg r)) (k (reg r)) s:=by
  rw[kreg r]
  simp only[resultantOrder,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
 have regForm (r:R):kdp (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (reg r))):=by
  have h:=ord (reg r)
  rw[kreg r] at h
  simpa only [und.top F _ _ quartic.le] using
   u9P.form aq (x (reg r)) (y (reg r)) fc F ap h slope inv quartic.le
 exact zvt hw hs x y reg ex k m b br (fun r=> m (reg r)) be er mark
  fc F ap height irr slope inv quartic ord testOrder regForm regF
  u v proper qcap primary regTests L exForm exTests
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY)
open ubi ubw ubY ucZ
open BCHKSSubstitutionVanish ukB uwP
open ubx (A ufs uhQ)
open udD (PjZ CjZ BjZ uvj uvi uvh
 kdJ ur6 uqg
 utk kdK kdL kdM kdN)
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private lemma aj {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  {P1 C1 B1 P2 C2 B2 p1 c1 b1 p2 c2 b2:R}
  (h11:p1*P1+c1*C1+b1*B1=0) (h12:p1*P2+c1*C2+b1*B2=0)
  (h21:p2*P1+c2*C1+b2*B1=0) (h22:p2*P2+c2*C2+b2*B2=0)
  (hΔ:C1*B2+C2*B1≠0):
  p1*c2=p2*c1/\p1*b2=p2*b1:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 have aw:c1*(C1*B2+C2*B1)=p1*(P1*B2+P2*B1):=by
  linear_combination B2*h11+B1*h12-(p1*(P1*B2+P2*B1)+b1*B1*B2)*h2
 have aq:c2*(C1*B2+C2*B1)=p2*(P1*B2+P2*B1):=by
  linear_combination B2*h21+B1*h22-(p2*(P1*B2+P2*B1)+b2*B1*B2)*h2
 have ap:b1*(C1*B2+C2*B1)=p1*(P1*C2+P2*C1):=by
  linear_combination C2*h11+C1*h12-(p1*(P1*C2+P2*C1)+c1*C1*C2)*h2
 have av:b2*(C1*B2+C2*B1)=p2*(P1*C2+P2*C1):=by
  linear_combination C2*h21+C1*h22-(p2*(P1*C2+P2*C1)+c2*C1*C2)*h2
 constructor
 ·apply mul_right_cancel₀ hΔ
  calc
   p1*c2*(C1*B2+C2*B1)=p1*(c2*(C1*B2+C2*B1)):=by ring
   _=p1*(p2*(P1*B2+P2*B1)):=by rw[aq]
   _=p2*(p1*(P1*B2+P2*B1)):=by ring
   _=p2*(c1*(C1*B2+C2*B1)):=by rw[← aw]
   _=p2*c1*(C1*B2+C2*B1):=by ring
 ·apply mul_right_cancel₀ hΔ
  calc
   p1*b2*(C1*B2+C2*B1)=p1*(b2*(C1*B2+C2*B1)):=by ring
   _=p1*(p2*(P1*C2+P2*C1)):=by rw[av]
   _=p2*(p1*(P1*C2+P2*C1)):=by ring
   _=p2*(b1*(C1*B2+C2*B1)):=by rw[← ap]
   _=p2*b1*(C1*B2+C2*B1):=by ring
private lemma ak {R:Type*} [CommRing R] [CharP R 2]
  (P0 P1 P2 C0 C1 C2 B0 B1 B2:R)
  (ap:P0*C1*B2+C0*B1*P2+B0*P1*C2+P2*C1*B0+C2*B1*P0+B2*P1*C0=0):
  let P:Fin 3->R:= ![P0,P1,P2]
  let C:Fin 3->R:= ![C0,C1,C2]
  let B:Fin 3->R:= ![B0,B1,B2]
  ∀ r1 r2 j:Fin 3,
   (C r1*B r2+C r2*B r1)*P j +
   (P r1*B r2+P r2*B r1)*C j +
   (P r1*C r2+P r2*C r1)*B j=0:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 intro P C B r1 r2 j
 by_cases h12:r1=r2
 ·subst h12;simp only[CharTwo.add_self_eq_zero,zero_mul,add_zero]
 ·by_cases hj1:j=r1
  ·rw[hj1]
   linear_combination (P r1*C r1*B r2+P r1*C r2*B r1+P r2*C r1*B r1)*h2
  ·by_cases hj2:j=r2
   ·rw[hj2]
    linear_combination (P r2*C r1*B r2+P r2*C r2*B r1+P r1*C r2*B r2)*h2
   ·fin_cases r1<;>fin_cases r2<;>fin_cases j <;>
     try (exfalso;first|exact h12 rfl|exact hj1 rfl|exact hj2 rfl)
    all_goals (dsimp[P,C,B];linear_combination ap)
private lemma al {R:Type*} [CommRing R] [CharP R 2] (M:Matrix (Fin 3) (Fin 3) R):
  M.det =
   M 0 0*M 1 1*M 2 2+M 0 1*M 1 2*M 2 0+M 0 2*M 1 0*M 2 1 +
   M 2 0*M 1 1*M 0 2+M 2 1*M 1 2*M 0 0+M 2 2*M 1 0*M 0 1:=by
 rw[Matrix.det_fin_three]
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 linear_combination -(M 0 0*M 1 2*M 2 1+M 0 1*M 1 0*M 2 2+M 0 2*M 1 1*M 2 0)*h2
private theorem am (D:ubN)
  (load:2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i):
  ∃ j:Fin 3,D.Cj j*D.Bj 2+D.Cj 2*D.Bj j≠0:=by
 by_contra! h
 have aq:D.Bj 2≠0\/D.Cj 2≠0:=by
  by_contra! hall
  apply D.ucc
  unfold ubN.gj
  rw[hall.1,hall.2,Polynomial.zero_comp,mul_zero,add_zero]
 let g:=EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
 have ap:g≠0:=by
  intro hz
  have e:=EuclideanDomain.gcd_eq_zero_iff.mp hz
  exact aq.elim (fun x=> x e.1) (fun x=> x e.2)
 obtain ⟨c,hc⟩:=EuclideanDomain.gcd_dvd_left (D.Bj 2) (D.Cj 2)
 obtain ⟨b,hb⟩:=EuclideanDomain.gcd_dvd_right (D.Bj 2) (D.Cj 2)
 have ne:c≠0\/b≠0:=by
  rcases aq with hB|hC
  ·left;intro z;exact hB (by rw[hc,z,mul_zero])
  ·right;intro z;exact hC (by rw[hb,z,mul_zero])
 have cop: ∀ d:K[X],d∣c->d∣b->IsUnit d:=by
  intro d dc db
  have d1:g*d∣D.Bj 2:=by rw[hc];exact mul_dvd_mul_left g dc
  have d2:g*d∣D.Cj 2:=by rw[hb];exact mul_dvd_mul_left g db
  obtain ⟨v,hv⟩:=EuclideanDomain.dvd_gcd d1 d2
  exact isUnit_iff_exists_inv.mpr ⟨v,mul_left_cancel₀ ap (by
   calc
    g*(d*v)=g*d*v:=by ring
    _=g:=hv.symm
    _=g*1:=(mul_one g).symm)⟩
 have syz: ∀ j:Fin 3,c*D.Cj j+b*D.Bj j=0:=by
  intro j
  apply mul_left_cancel₀ ap
  rw[mul_zero]
  calc
   _=(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
   _=D.Cj j*D.Bj 2+D.Cj 2*D.Bj j:=by rw[←hc,←hb];ring
   _=0:=h j
 exact uzq.YOh D load ne cop syz
private theorem ao {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (seed:wYZ q f.F<=1902):
  ∀ e:Jsx wY f.WF 1,(f.fc e).natDegree<=1902:=by
 intro e
 by_cases nz:f.fc e=0
 ·simp[nz]
 have h:=JXU (by decide:0< wY) f.fc
  (show wYZ q (∑ e,cC (f.fc e)*ucS e.1)<=1902 by rw[←f.eq];exact seed) e nz
 omega
theorem zvu {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (d: ∀ z∈S,NativeAt f z (P z) (Az z))
  (detLoad:3*f.WF-8*wY+1<2*(∑ i:I,ubN.kuU (f.k i)))
  (representative: ∃ (z:K) (hz:z∈S),2*(d z hz).D.W_F-6*wY+2<∑ i∈(d z hz).D.Az,2*(d z hz).D.k i)
  (pd: ∀ z∈S,(P z).natDegree<=wY)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  ∃ E:Finset K,E.card<=20000000000*q/\
   ∀ z (hz:z∈S),z∉E-> ¬kv8 (d z hz).D:=by
 classical
 let MZ:Matrix (Fin 3) (Fin 3) (K[X][X]):=Matrix.of fun j c=>
  match c with
  | ⟨0,_⟩=> PjZ f.fc j
  | ⟨1,_⟩=> CjZ f.fc j
  | ⟨2,_⟩=> BjZ f.fc j
 have cc:=ao f seed
 have pmap (z:K) (hz:z∈S) (j:Fin 3):=
  YOc f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have cmap (z:K) (hz:z∈S) (j:Fin 3):=
  YOd f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have bmap (z:K) (hz:z∈S) (j:Fin 3):=
  YOe f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have mmap (z:K) (hz:z∈S):MZ.det.map (evalRingHom z)=(d z hz).D.detM:=by
  rw[←Polynomial.coe_mapRingHom,RingHom.map_det (mapRingHom (evalRingHom z)) MZ]
  unfold ubN.detM ubN.coeffMat
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases j
  ·exact pmap z hz i
  ·exact cmap z hz i
  ·exact bmap z hz i
 have allDet (z:K) (hz:z∈S):(d z hz).D.detM=0:=by
  apply uzq.det_excess
  rwa [(d z hz).weight,(d z hz).orders]
 by_cases det:MZ.det≠0
 ·have cap (a:ℕ):(MZ.det.coeff a).natDegree<=3*1902:=by
   rw[Matrix.det_apply,finsetSum_coeff]
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
   dsimp only[Function.comp_apply]
   have sm (v:ℤˣ) (p:K[X][X]):((v•p).coeff a).natDegree<=(p.coeff a).natDegree:=by
    rw[Units.smul_def]
    rcases Int.units_eq_one_or v with rfl|rfl<;>simp
   refine (sm _ _).trans ?_
   refine (kdJ Finset.univ (fun i=> MZ (σ i) i) 1902 (fun i _ b=> ?_) a).trans (by simp)
   dsimp only[MZ,Matrix.of_apply]
   fin_cases i
   ·exact uvj f.fc cc _ b
   ·exact uvi f.fc cc _ b
   ·exact uvh f.fc cc _ b
  have cnt:=uqg MZ.det det cap S
  have same:(S.filter fun z=> MZ.det.map (evalRingHom z)=0)=S:=by
   ext z
   simp only[Finset.mem_filter,and_iff_left_iff_imp]
   intro hz
   exact (mmap z hz).trans (allDet z hz)
  rw[same] at cnt
  exact ⟨S,by omega,fun z hz hn=> (hn hz).elim⟩
 have detZ:MZ.det=0:=by simpa using det
 obtain ⟨z₀,hz₀,rep⟩:=representative
 obtain ⟨r₁,minor⟩:=am (d z₀ hz₀).D rep
 let pZ:=CjZ f.fc r₁*BjZ f.fc 2+CjZ f.fc 2*BjZ f.fc r₁
 let cZ:=PjZ f.fc r₁*BjZ f.fc 2+PjZ f.fc 2*BjZ f.fc r₁
 let bZ:=PjZ f.fc r₁*CjZ f.fc 2+PjZ f.fc 2*CjZ f.fc r₁
 have map_p (z:K) (hz:z∈S):pZ.map (evalRingHom z)=
   (d z hz).D.Cj r₁*(d z hz).D.Bj 2+(d z hz).D.Cj 2*(d z hz).D.Bj r₁:=by
  simp only[pZ,Polynomial.map_add,Polynomial.map_mul,cmap z hz,bmap z hz]
 have pn:pZ≠0:=by
  intro z
  have e:=map_p z₀ hz₀
  rw[z,Polynomial.map_zero] at e
  exact minor e.symm
 have pb (i:ℕ):(pZ.coeff i).natDegree<=2*1902:=by
  unfold pZ
  rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvi f.fc cc r₁) (uvh f.fc cc 2) i)
   (ur6 (uvi f.fc cc 2) (uvh f.fc cc r₁) i))
 have cb (i:ℕ):(cZ.coeff i).natDegree<=2*1902:=by
  unfold cZ
  rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvj f.fc cc r₁) (uvh f.fc cc 2) i)
   (ur6 (uvj f.fc cc 2) (uvh f.fc cc r₁) i))
 have bb (i:ℕ):(bZ.coeff i).natDegree<=2*1902:=by
  unfold bZ
  rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvj f.fc cc r₁) (uvi f.fc cc 2) i)
   (ur6 (uvj f.fc cc 2) (uvi f.fc cc r₁) i))
 have syz (j:Fin 3):pZ*PjZ f.fc j+cZ*CjZ f.fc j+bZ*BjZ f.fc j=0:=by
  have sum:=al MZ
  rw[detZ] at sum
  have h:=ak
   (PjZ f.fc 0) (PjZ f.fc 1) (PjZ f.fc 2)
   (CjZ f.fc 0) (CjZ f.fc 1) (CjZ f.fc 2)
   (BjZ f.fc 0) (BjZ f.fc 1) (BjZ f.fc 2) (by simpa [MZ] using sum.symm) r₁ 2
  have pe (i:Fin 3):(![PjZ f.fc 0,PjZ f.fc 1,PjZ f.fc 2]:Fin 3→_) i=PjZ f.fc i:=by
   fin_cases i<;>rfl
  have ce (i:Fin 3):(![CjZ f.fc 0,CjZ f.fc 1,CjZ f.fc 2]:Fin 3→_) i=CjZ f.fc i:=by
   fin_cases i<;>rfl
  have be (i:Fin 3):(![BjZ f.fc 0,BjZ f.fc 1,BjZ f.fc 2]:Fin 3→_) i=BjZ f.fc i:=by
   fin_cases i<;>rfl
  simpa [pZ,cZ,bZ,pe,ce,be] using h j
 let Q:=utk pZ cZ bZ
 let E₀:=S.filter fun z=> pZ.map (evalRingHom z)=0
 let E₁:=S.filter fun z=> triEval Q z (P z)=0
 have ep:E₀.card<=2*1902:=uqg pZ pn pb S
 have qp:1<=q:=by omega
 have esc:=ubx.un4 u₀ u₁ q qp Q 1 (2*1902)
  (kdK pn) (kdL pZ cZ bZ) (kdM pb cb bb)
  E₁ P Az (fun z hz=> pd z (Finset.mem_filter.mp hz).1)
  (fun z hz=> (Finset.mem_filter.mp hz).2)
  (fun z hz=> (d z (Finset.mem_filter.mp hz).1).fitSet ▸ (d z (Finset.mem_filter.mp hz).1).D.hAz_card)
  (fun z hz=> agree z (Finset.mem_filter.mp hz).1)
  (fun z hz=> bad z (Finset.mem_filter.mp hz).1)
 have fee:max ((2*1902:ℕ):ℚ) (uhQ q 1 (2*1902))<=((q*19999990000:ℕ):ℚ):=by
  rcases hq with rfl|rfl<;>decide +kernel
 have ec:=(Nat.cast_le (α:=ℚ)).mp (esc.trans fee)
 refine ⟨E₀∪E₁,(Finset.card_union_le _ _).trans (by omega),?_⟩
 intro z hz out es
 obtain ⟨p,c,b,pne,_,s,zero⟩:=es
 have pzn:pZ.map (evalRingHom z)≠0:=fun h=>
  out (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩))
 apply out
 apply Finset.mem_union_right E₀
 apply Finset.mem_filter.mpr
 refine ⟨hz,?_⟩
 change triEval (utk pZ cZ bZ) z (P z)=0
 rw[kdN]
 have ms (j:Fin 3):pZ.map (evalRingHom z)*(d z hz).D.Pj j+
   cZ.map (evalRingHom z)*(d z hz).D.Cj j+bZ.map (evalRingHom z)*(d z hz).D.Bj j=0:=by
  have h:=congrArg (Polynomial.map (evalRingHom z)) (syz j)
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_zero,pmap z hz,cmap z hz,bmap z hz] using h
 have ⟨cp,bp⟩:=aj (ms r₁) (ms 2) (s r₁) (s 2)
  (by rwa [map_p z hz] at pzn)
 have n:p.comp (X^2)≠0:=fun e=> pne ((uhb _).mp e)
 apply mul_left_cancel₀ n
 rw[mul_zero]
 have c2:(pZ.map (evalRingHom z)).comp (X^2)*c.comp (X^2)=
   p.comp (X^2)*(cZ.map (evalRingHom z)).comp (X^2):=by
  rw[←mul_comp,←mul_comp,cp]
 have b2:(pZ.map (evalRingHom z)).comp (X^2)*b.comp (X^2)=
   p.comp (X^2)*(bZ.map (evalRingHom z)).comp (X^2):=by
  rw[←mul_comp,←mul_comp,bp]
 have e:p.comp (X^2)*P z+b.comp (X^2)+X*c.comp (X^2)=0:=by
  rw[←(d z hz).message]
  exact zero
 linear_combination (pZ.map (evalRingHom z)).comp (X^2)*e-b2-X*c2
theorem YJL (D:ubN) (upper:D.W_F<5872020)
  (gap:udD.G_val D.W_F D.k D.Az<80501):
  2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i:=by
 have g:=udD.ke1 D.W_F D.k D.Az
 have h:=D.hWF_lo
 have many:=D.hAz_card
 change 1476900<=D.Az.card at many
 rw[Finset.sum_sub_distrib,Finset.sum_const] at g
 simp only[nsmul_eq_mul,Nat.cast_id,mul_one] at g
 have cast:((∑ i∈D.Az,2*D.k i:ℕ):ℤ)=∑ i∈D.Az,2*(D.k i:ℤ):=by
  push_cast
  rfl
 rw[←cast] at g
 norm_num[wY] at h g ⊢
 omega
theorem YK1 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902) (upper:f.WF<5872020)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (d: ∀ z∈S,NativeAt f z (P z) (Az z))
  (detLoad:3*f.WF-8*wY+1<2*(∑ i:I,ubN.kuU (f.k i)))
  (gap: ∀ z∈S,udD.G_val f.WF f.k (Az z)<80501)
  (pd: ∀ z∈S,(P z).natDegree<=wY)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  ∃ E:Finset K,E.card<=20000000000*q/\
   ∀ z (hz:z∈S),z∉E-> ¬kv8 (d z hz).D:=by
 by_cases live:S.Nonempty
 ·obtain ⟨z,hz⟩:=live
  refine zvu hq f seed S P Az d detLoad ?_ pd agree bad
  refine ⟨z,hz,?_⟩
  apply YJL
  ·rw[(d z hz).weight]
   exact upper
  ·rw[(d z hz).weight,(d z hz).orders,(d z hz).fitSet]
   exact gap z hz
 ·exact ⟨∅,by simp,fun z hz _=> (live ⟨z,hz⟩).elim⟩
end
section
open ubl (wY Ndom)
open ucB (planeMap planeValue)
open ubi ucZ ubY
open ubx (A ufs)
open udD (G_val)
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
abbrev VSY (q:ℕ):=20000000000*q
end
end ProximityPrize.SubmissionBinaryLower.ucb
section
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ueK (exceptional)
open ucV (evalXAt)
open ucK uck ucz udC
open ucb udH uda
open ubx (A linePow uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def regular {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2/\¬ exceptional f i
noncomputable def three {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=3
end ProximityPrize.SubmissionBinaryLower.udj
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucu
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ueK (exceptional)
open ucV (evalXAt)
open ucK uck ucz udC
open ucb udH uda
open ubx (A linePow uhQ)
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
open ueK (exceptional)
open ucg (count ueQ)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def exceptionalCount {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 count f.k 2-(regular f).card
noncomputable def nativeExceptional (D:ubN):ℕ:=
 (Finset.univ.filter fun i:I=> D.k i=2/\
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card
theorem uss {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  exceptionalCount f=nativeExceptional d.D:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 have e:(B.filter (exceptional f)).card=nativeExceptional d.D:=by
  unfold nativeExceptional
  apply congrArg Finset.card
  ext i
  simp only[B,Finset.mem_filter,Finset.mem_univ,true_and,d.orders,d.slopeFibre]
 rw[s,e] at eq
 change B.card-(regular f).card=nativeExceptional d.D
 omega
end ProximityPrize.SubmissionBinaryLower.ucu
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
open Polynomial
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "∂" => xmE
local notation "deg" => xdc
omit [CharP F 2] [PerfectRing F 2] in
theorem cap_add {u v:E} {m:ℤ}
  (a:u≠0->deg u<=m) (b:v≠0->deg v<=m) (n:u+v≠0):
  deg (u+v)<=m:=by
 by_cases un:u=0
 ·rw[un,zero_add] at n ⊢
  exact b n
 by_cases vn:v=0
 ·rw[vn,add_zero] at n ⊢
  exact a n
 exact (ukm n).trans (max_le (a un) (b vn))
omit [PerfectRing F 2] in
private theorem uiX (g M m l:E) (k:ℕ)
  (split:M=l+(m^k)^4):
  (g+m^k)^4=(g^4+M)+l:=by
 rw[show (g+m^k)^4=g^4+(m^k)^4 from add_pow_char_pow _ _ 2 2,split]
 rw[add_assoc,add_comm l,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem g_degree {g M m l:E} {s:ℤ} (s0:0<=s)
  (small:deg l<8) (split:M=l+m^8) (source:deg (g^4+M)<=s)
  (n: ∂ g≠0):4*deg (∂ g)<=s:=by
 let v:=g+m^2
 have v4:v^4=(g^4+M)+l:=uiX g M m l 2 (by rw[split,←pow_mul])
 have d: ∂ v = ∂ g:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro h
  apply n
  rw[←d,h]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have le:=ukm (v4 ▸ pow_ne_zero 4 vn)
 rw[←v4,udA vn] at le
 have c:=ujh v (d ▸ n)
 rw[d] at c
 omega
theorem YK2 (R T ν:E) (n:ℤ) (tn:T≠0)
  (dν: ∂ ν≠0->deg (∂ ν)<=0)
  (td:4*deg T<=n)
  (rd:R+ν*T=0\/4*deg (R+ν*T)<=n)
  (nz: ∂ (R*T)≠0):
  2*deg (∂ (R*T))<=n:=by
 have form: ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2:=by
  have h:R*T=(R+ν*T)*T+ν*T^2:=by
   linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
  rw[h,ufR,ugO ν,uhJ,mul_zero,add_zero]
 rw[form] at nz ⊢
 suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2)<=n/2 by omega
 refine cap_add ?_ ?_ nz
 ·intro dn
  have vn:R+ν*T≠0:=by
   intro e
   apply dn
   exact (uh9 _).mpr ⟨0,by rw[e,zero_mul];simp⟩
  have hd:=ujh _ dn
  rw[uc8 vn tn] at hd
  have cap:=rd.resolve_left vn
  omega
 ·intro z
  have dn:=left_ne_zero_of_mul z
  rw[uc8 dn (pow_ne_zero 2 tn),udA tn]
  have low:=dν dn
  omega
theorem YJP (R T ν:E) (n:ℤ) (tn:T≠0)
  (dν: ∂ ν≠0->deg (∂ ν)<=0)
  (td:4*deg T<=n)
  (rd:R+ν*T=0\/4*deg (R+ν*T)<=n)
  (nz: ∂ (R*T)≠0):
  2*deg (∂ (R*T))<=n/2+2*deg T:=by
 have form: ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2:=by
  have h:R*T=(R+ν*T)*T+ν*T^2:=by
   linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
  rw[h,ufR,ugO ν,uhJ,mul_zero,add_zero]
 rw[form] at nz ⊢
 suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2)<=(n/2+2*deg T)/2 by omega
 refine cap_add ?_ ?_ nz
 ·intro dn
  have vn:R+ν*T≠0:=by
   intro e
   apply dn
   exact (uh9 _).mpr ⟨0,by rw[e,zero_mul];simp⟩
  have hd:=ujh _ dn
  rw[uc8 vn tn] at hd
  have cap:=rd.resolve_left vn
  omega
 ·intro z
  have dn:=left_ne_zero_of_mul z
  rw[uc8 dn (pow_ne_zero 2 tn),udA tn]
  have low:=dν dn
  omega
theorem YJX (R T ν U:E) (n:ℤ) (tn:T≠0)
  (td:4*deg T<=n) (rd:R+ν*T=0\/4*deg (R+ν*T)<=n)
  (low: ∃ h:E,deg (ν+h^4)<4)
  (eq:R/T=U^2) (dn: ∂ U≠0):
  8*deg (T*∂ U)<=n+4*deg T:=by
 obtain ⟨h,hh⟩:=low
 let V:=U+h^2
 have d: ∂ V = ∂ U:=by unfold V;rw[ufR,uhJ,add_zero]
 have vn:V≠0:=by
  intro z
  apply dn
  rw[←d,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have low:2*deg V<=max 3 ((n-4*deg T)/4):=by
  have vv:V^2=(R+ν*T)/T+(ν+h^4):=by
   unfold V
   rw[add_pow_char _ _ 2,←pow_mul,add_div,eq,mul_div_cancel_right₀ _ tn]
   rw[add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have v2:=pow_ne_zero 2 vn
  have b:deg (V^2)<=max 3 ((n-4*deg T)/4):=by
   rw[vv] at v2 ⊢
   refine cap_add ?_ (fun _=> by omega) v2
   intro x
   have xn:R+ν*T≠0:=fun z=> x (by rw[z,zero_div])
   rw[ufz xn tn]
   have lo:=rd.resolve_left xn
   omega
  rw[udA vn] at b
  exact b
 have d0:=ujh V (d ▸ dn)
 rw[d] at d0
 rw[uc8 tn dn]
 omega
inductive Route where
 | product
 | quotient
 | even
 | fourth
 | eighth52
 | root41
 | tilt41
 | logarithm
def Route.cap (t:Route) (n u rho:ℤ):ℤ:=
 match t with
 | .product=> n/2
 | .quotient=> u
 | .even=> n/4
 | .root41=> u+3
 | .tilt41=> n/4
 | .fourth=> n/2+7
 | .eighth52=> rho
 | _=> 0
def Route.point (t:Route) (G J W R T v:ℤ):Prop:=
 match t with
 | .product=> R+T-(R+T)%2<=v
 | .quotient=> (R+T)%2=0/\G-G%2<=v
 | .even=> W%2=0/\(R+T)%2=0/\G%2=0/\J%2=0/\∃ U:ℤ,2*U=R-T/\T+U-U%2<=v
 | .fourth=> W%2=0/\(R+T)%2=0/\(R-T)%4=0/\R+T-(R-T)%8<=v/\G%4=0/\(W-2*R)%4=0/\(G+J-2*R)%4=0
 | .eighth52=> W%2=0/\(R+T)%2=0/\(R-T)%4=0/\(R-T)%8=0/\G%4=0/\(W-2*R)%4=0/\(G+J-2*R)%4=0
 | .root41=> W%2=0/\(R-T)%4=0/\G%2=0/\G-G%4<=v
 | .tilt41=> W%2=0/\(R-T)%4=0/\G%4=0/\
   ∃ ξ ψ:ℤ,2*ξ=W-2*R/\2*ψ=G+J-2*R/\
    T-ψ%2<=v/\T+ξ-ξ%2-ψ<=v
 | .logarithm=> G%2=0/\W-W%2-J-G<=v/\ -(J%2)<=v
theorem flat_order {v:E} (vn:v≠0) (d: ∂ v=0) (x:F):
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
theorem YK3 {d e:F[X]} (en:e≠0) [PerfectRing F 2]:
  xmE (ι d/ι e)=0↔(d*e).derivative=0:=by
 have m (p:F[X]) (pn:p≠0):ι p≠0:=fun z=> pn
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 rw[uv8 _ _ (m _ en)]
 constructor
 ·intro h
  by_contra! z
  exact div_ne_zero (m _ z) (pow_ne_zero 2 (m _ en)) h
 ·intro z
  rw[z,map_zero,zero_div]
theorem YJY {d e:F[X]} (cop:IsCoprime d e):
  (d*e).derivative=0↔d.derivative=0/\e.derivative=0:=by
 constructor
 ·intro h
  have side (f g:F[X]) (c:IsCoprime f g) (z:(f*g).derivative=0):f.derivative=0:=by
   rw[derivative_mul] at z
   have dv:f∣f.derivative*g:=by
    refine ⟨-g.derivative,?_⟩
    linear_combination z
   have d:=c.dvd_of_dvd_mul_right dv
   by_cases fd:f.natDegree=0
   ·exact derivative_of_natDegree_zero fd
   ·by_contra! non
    exact (not_le_of_gt (natDegree_derivative_lt fd)) (natDegree_le_of_dvd d non)
  exact ⟨side _ _ cop h,side _ _ cop.symm (by rwa [mul_comm])⟩
 ·rintro ⟨hd,he⟩
  simp[derivative_mul,hd,he]
theorem YK4 [IsAlgClosed F] (d e:F[X])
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
theorem YJM (j:ℕ) (M low high d e Mn:F[X])
  (small:0< low.natDegree/\low.natDegree<2^j) (en:e≠0)
  (linear:high.derivative.natDegree<=0) (split:M=low+high^(2^j))
  (source:Mn=M*e^(2^j)+d^(2^j)):
  (d*e).derivative.natDegree<=e.natDegree+Mn.natDegree/(2^j):=by
 let P:=d+high*e
 have pos:0<(2:ℕ)^j:=by positivity
 have lo:low≠0:=fun z=> (Nat.ne_of_gt small.1) (by rw[z,natDegree_zero])
 have lowDegree:(low*e^(2^j)).natDegree=low.natDegree+2^j*e.natDegree:=by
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
   have rem:=congrArg (fun n:ℕ=> n%(2^j)) eq
   rw[lowDegree,pd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small.2,Nat.mul_mod_right] at rem
   exact (Nat.ne_of_gt small.1) rem
  rw[re,← pd]
  by_cases order:(P^(2^j)).natDegree<(low*e^(2^j)).natDegree
  ·rw[natDegree_add_eq_left_of_natDegree_lt order]
   omega
  ·have lt:(low*e^(2^j)).natDegree<(P^(2^j)).natDegree:=by omega
   rw[natDegree_add_eq_right_of_natDegree_lt lt]
   omega
 have pCap:P.natDegree<=Mn.natDegree/(2^j):=(Nat.le_div_iff_mul_le pos).mpr (by simpa only [mul_comm] using pd.1)
 have eCap:e.natDegree<=Mn.natDegree/(2^j):=(Nat.le_div_iff_mul_le pos).mpr (by simpa only [mul_comm] using pd.2)
 have eq:(d*e).derivative=high.derivative*e^2+(P*e).derivative:=by
  have exp:P*e=d*e+high*e^2:=by unfold P;ring
  rw[exp,derivative_add,derivative_mul (f:=high),uc9,mul_zero,add_zero]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*high.derivative*e^2
 have h:(high.derivative*e^2).natDegree<=2*e.natDegree:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have t:(P*e).derivative.natDegree<=P.natDegree+e.natDegree:=
  (natDegree_derivative_le (P*e)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have sum:=natDegree_add_le (high.derivative*e^2) (P*e).derivative
 rw[←eq] at sum
 omega
section Native
open ubY ucP ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
theorem zvm [PerfectRing F 2] (j:ℕ) (jp:0< j) (M:F[X])
  (linearized: ∀ n:ℕ,M.coeff n≠0-> ∃ j:ℕ,n=2^j) (lc:M.coeff 1≠0):
  ∃ low high:F[X],0< low.natDegree/\low.natDegree<2^j/\high.derivative.natDegree<=0/\
   M=low+high^(2^j):=by
 have jp':0<(2:ℕ)^j:=by positivity
 have jt:1<(2:ℕ)^j:=Nat.one_lt_pow (Nat.ne_of_gt jp) (by decide)
 let small:=M.support.filter (fun n=> n<2^j)
 let large:=M.support.filter (fun n=> 2^j<=n)
 let co (n:ℕ):=((frobeniusEquiv F 2).symm^[j]) (M.coeff n)
 let low:= ∑ n∈small,monomial n (M.coeff n)
 let high:= ∑ n∈large,monomial (n/(2^j)) (co n)
 have power (n:ℕ) (hn:n∈large): ∃ k:ℕ,n=2^j*2^k:=by
  change n∈M.support.filter (fun n=> 2^j<=n) at hn
  obtain ⟨hn,ge⟩:=Finset.mem_filter.mp hn
  obtain ⟨k,nform⟩:=linearized n (mem_support_iff.mp hn)
  have kge:j<=k:=by
   by_contra! small
   rw[nform] at ge
   exact (not_le_of_gt (pow_lt_pow_right₀ (by decide:1<(2:ℕ)) small)) ge
  exact ⟨k-j,by rw[nform,← pow_add,show j+(k-j)=k by omega]⟩
 have lowCap:low.natDegree<=2^j-1:=by
  unfold low
  apply natDegree_sum_le_of_forall_le
  intro n hn
  change n∈M.support.filter (fun n=> n<2^j) at hn
  have lt:=(Finset.mem_filter.mp hn).2
  exact (natDegree_monomial_le _).trans (by omega)
 have aq:1∈small:=by
  change 1∈M.support.filter (fun n=> n<2^j)
  exact Finset.mem_filter.mpr ⟨mem_support_iff.mpr lc,jt⟩
 have oneCoeff:low.coeff 1=M.coeff 1:=by
  unfold low
  rw[finsetSum_coeff,Finset.sum_eq_single 1]
  ·rw[coeff_monomial,Finsupp.single_eq_same]
  ·intro n _ hn
   rw[coeff_monomial,Finsupp.single_eq_of_ne hn.symm]
  ·exact fun h=> (h aq).elim
 have lowPos:0< low.natDegree:=by
  by_contra! ld
  have e:=natDegree_le_iff_coeff_eq_zero.mp ld 1 (by decide)
  exact lc (oneCoeff.symm.trans e)
 have ap:high.derivative.natDegree<=0:=by
  unfold high
  rw[map_sum]
  apply natDegree_sum_le_of_forall_le
  intro n hn
  obtain ⟨k,rfl⟩:=power n hn
  rw[Nat.mul_div_cancel_left _ jp',derivative_monomial]
  by_cases h:k=0
  ·subst k
   exact natDegree_monomial_le _
  ·have even:2∣2^k:=by
    simpa only [pow_one] using (pow_dvd_pow (2:ℕ) (Nat.pos_of_ne_zero h))
   have z:((2^k:ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr even
   simp[z]
 have av:high^(2^j)=∑ n∈large,monomial n (M.coeff n):=by
  unfold high
  rw[sum_pow_char_pow]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨k,hk⟩:=power n hn
  have coeffPow:(co n)^2^j=M.coeff n:=
   iterate_frobeniusEquiv_symm_pow_p_pow F 2 (M.coeff n) j
  have ex:n/(2^j)*2^j=n:=by
   rw[hk,Nat.mul_div_cancel_left _ jp']
   ring
  rw[monomial_pow,ex,coeffPow]
 have apart:Disjoint small large:=Finset.disjoint_left.mpr (fun n a b=> by
  change n∈M.support.filter (fun n=> n<2^j) at a
  change n∈M.support.filter (fun n=> 2^j<=n) at b
  have lo:=(Finset.mem_filter.mp a).2
  have hi:=(Finset.mem_filter.mp b).2
  omega)
 have coverage:small∪large=M.support:=by
  ext n
  simp only[small,large,Finset.mem_union,Finset.mem_filter]
  constructor
  ·rintro (⟨h,_⟩|⟨h,_⟩)<;>exact h
  ·intro h
   by_cases lo:n<2^j
   ·exact Or.inl ⟨h,lo⟩
   ·exact Or.inr ⟨h,by omega⟩
 refine ⟨low,high,lowPos,by omega,ap,?_⟩
 rw[av]
 unfold low
 rw[← Finset.sum_union apart,coverage]
 exact M.sum_monomial_eq.symm
theorem YJQ: ∃ low high:K[X],
  0< low.natDegree/\low.natDegree<8/\high.derivative.natDegree<=0/\Ndom=low+high^8:=by
 obtain ⟨linearized,lc⟩:=uzT 21 le_rfl
 rw[upX] at linearized lc
 exact zvm 3 (by decide) Ndom linearized lc
theorem usP (j:ℕ) (jp:0< j): ∃ low high:K[X],
  0< low.natDegree/\low.natDegree<2^j/\high.derivative.natDegree<=0/\Ndom=low+high^(2^j):=by
 obtain ⟨linearized,lc⟩:=uzT 21 le_rfl
 rw[upX] at linearized lc
 exact zvm j jp Ndom linearized lc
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
local notation "∂" => xmE
local notation "deg" => xdc
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
theorem ext_deriv {v:E} {m:ℤ} (h: ∂ v≠0->deg (∂ v)<=m)
  (n: ∂ (ext v)≠0):deg (∂ (ext v))<=m:=by
 rw[uh8] at n ⊢
 have dn:=(_root_.map_ne_zero ext).mp n
 rw[uec jK _ dn]
 exact h dn
private theorem muldeg (u v:K[X]):(u*v).natDegree<=u.natDegree+v.natDegree:=natDegree_mul_le
private theorem adddeg (u v:K[X]):(u+v).natDegree<=max u.natDegree v.natDegree:=natDegree_add_le _ _
theorem nu_low {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (n: ∂ (planeMap A.nu)≠0):deg (∂ (planeMap A.nu))<=0:=by
 obtain ⟨l,m,_,low,_,split⟩:=YJQ
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree<=2:=by
  have r:=muldeg (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=adddeg (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=muldeg ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have form:(planeMap A.nu)^4+planeMap Ndom=planeMap P:=by
  have q:A.nu^4+Ndom=P:=by
   have h:Ndom=A.nu^4+P:=A.loc
   rw[h,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw[←map_pow,←map_add,q]
 have spl:planeMap Ndom=planeMap l+(planeMap m)^8:=by rw[split,map_add,map_pow]
 have lo:deg (planeMap l)<8:=by rw[spatialDegree_algebraMap];omega
 have hi:deg ((planeMap A.nu)^4+planeMap Ndom)<=2:=by
  rw[form,spatialDegree_algebraMap]
  exact_mod_cast sd
 have c:=g_degree (by decide:(0:ℤ)<=2) lo spl hi n
 omega
theorem YJK {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^4)<4:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 4 (by decide)
 change l.natDegree<16 at bound
 change Ndom=l+m^16 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree<=2:=by
  have r:=muldeg (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=adddeg (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=muldeg ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have form:(A.nu+m^4)^4=l+P:=by
  have h:Ndom=A.nu^4+P:=A.loc
  rw[show (A.nu+m^4)^4=A.nu^4+(m^4)^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
  rw[split] at h
  linear_combination -h+((m^16)-P)*CharTwo.two_eq_zero (R:=K[X])
 have sm:(A.nu+m^4).natDegree<4:=by
  have dc:=natDegree_add_le l P
  rw[← form,natDegree_pow] at dc
  omega
 refine ⟨ext (planeMap m),?_⟩
 rw[←map_pow,←map_add,←map_pow,←map_add]
 by_cases z:A.nu+m^4=0
 ·rw[z,map_zero,map_zero]
  simp[xdc]
 rw[uec jK _ (nz _ z),spatialDegree_algebraMap]
 exact_mod_cast sm
theorem YJR {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^8)<8:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 5 (by decide)
 change l.natDegree<32 at bound
 change Ndom=l+m^32 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree<=2:=by
  have r:=muldeg (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=adddeg (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=muldeg ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have form:(A.nu+m^8)^4=l+P:=by
  have h:Ndom=A.nu^4+P:=A.loc
  rw[show (A.nu+m^8)^4=A.nu^4+(m^8)^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
  rw[split] at h
  linear_combination -h+((m^32)-P)*CharTwo.two_eq_zero (R:=K[X])
 have sm:(A.nu+m^8).natDegree<8:=by
  have dc:=natDegree_add_le l P
  rw[← form,natDegree_pow] at dc
  omega
 refine ⟨ext (planeMap m),?_⟩
 rw[←map_pow,←map_add,←map_pow,←map_add]
 by_cases z:A.nu+m^8=0
 ·rw[z,map_zero,map_zero]
  simp[xdc]
 rw[uec jK _ (nz _ z),spatialDegree_algebraMap]
 exact_mod_cast sm
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
end UnitGroupOfNativeCompanionNormalized6432
