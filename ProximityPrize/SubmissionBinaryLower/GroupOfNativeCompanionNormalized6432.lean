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
abbrev DiagonalSlots (w W s q T d:ℕ) :=
 {i:Slots w W s q T // grade i.1.val=d}
variable {K:Type*} [Field K]
noncomputable def extend (w W s q T d:ℕ) :
  (DiagonalSlots w W s q T d-> K)→ₗ[K](Slots w W s q T-> K) where
 toFun u i:=if h:grade i.1.val=d then u ⟨i,h⟩ else 0
 map_add' u v:=by
  funext i;let pos:=grade i.1.val=d
  change (if h:pos then (u+v) ⟨i,h⟩ else 0) =
   (if h:pos then u ⟨i,h⟩ else 0)+(if h:pos then v ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
 map_smul' a u:=by
  funext i;let pos:=grade i.1.val=d
  change (if h:pos then (a • u) ⟨i,h⟩ else 0) =
   a • (if h:pos then u ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
noncomputable def restrict (w W s q T d:ℕ) :
  (Slots w W s q T-> K)→ₗ[K](DiagonalSlots w W s q T d-> K) where
 toFun u i:=u i.val
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma uAHj (w W s q T d:ℕ)(u:DiagonalSlots w W s q T d-> K) :
  restrict w W s q T d (extend w W s q T d u)=u:=by funext ⟨i,hi⟩;change (if h:grade i.1.val=d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩;rw[dif_pos hi]
private lemma uAEd {w W s q T d:ℕ}(u:DiagonalSlots w W s q T d-> K)(e:KerDIdx w W s)(h:¬grade e.val=d) :
  decode (width q T) (extend w W s q T d u) e=0:=by
 unfold decode
 have ex:(fun t:Fin (width q T e)=>extend w W s q T d u ⟨e,t⟩)=0:=by
  funext i;change (if hi:grade e.val=d then u ⟨⟨e,i⟩,hi⟩ else 0)=0;rw[dif_neg h]
 rw[ex,map_zero]
 rfl
private lemma uBU0 {R:Type*} [CommRing R](e:ℕ×ℕ×ℕ×ℕ)(c:e.2.1<2) :
  Homogeneous (grade e) (ucS (A:=R) e):=by
 rcases e with ⟨k,r,b,a⟩;change r<2 at c;intro l j hj;apply Polynomial.ext;intro i;rw[uAas k r b a c,coeff_zero];change l+j≠2*b+r+k at hj
 by_cases d:r=0
 .rw[if_pos d]
  have e:¬ (l=k/\j=2*b/\i=2*a):=by
   rintro ⟨lh,jh,_⟩;omega
  rw[if_neg e]
 .rw[if_neg d]
  have f:r=1:=by omega
  have e:¬ ((l=k/\j=2*b+1/\i=2*a) \/
    (l=k+1/\j=2*b/\i=2*a+1)):=by
   rintro (⟨lh,jh,_⟩|⟨lh,jh,_⟩)<;>omega
  rw[if_neg e]
lemma uAtT {w W s q T d:ℕ}(a:0< w)(u:DiagonalSlots w W s q T d-> K) :
  Homogeneous d (source q T (extend w W s q T d u)):=by intro k j large;unfold source;simp only[finsetSum_coeff];apply Finset.sum_eq_zero;intro e _;by_cases h:grade e.val=d;{simp only[cC,coeff_C_mul];have r:=((uew _ _ _ a _ _ _ _).mp e.property).1;rw[uBU0 e.val r k j (fun g=>large (g.trans h)),mul_zero]};{rw[uAEd u e h];simp[cC]}
lemma uDcu [CharP K 2] {w W s q T d:ℕ}(a:0< w)(P:ContactPoly (Polynomial K))(f:contactDeriv P=0)(sp:P.natDegree<= s)(g:wdeg w P<= W)(c:mixed q P<= T)(h:Homogeneous d P) :
  ∃ u:DiagonalSlots w W s q T d-> K,source q T (extend w W s q T d u)=P:=by
 obtain ⟨v,hv⟩:=uAXN a P f sp g c;let u:=restrict w W s q T d v
 have e:extend w W s q T d u=v:=by
  funext i;change (if hi:grade i.1.val=d then v i else 0)=v i;split_ifs with hi
  .rfl
  .have b:=u5N a v
   rw[hv] at b;rw[<-congrFun b i];unfold uf8.read coord
   have top:i.1.val.1+(2*i.1.val.2.2.1+i.1.val.2.1)≠d:=by
    unfold grade at hi;omega
   have e:=h i.1.val.1 _ top;rw[e];simp
 exact ⟨u,by rw[e];exact hv⟩
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw
open uck uf8 ucK ucF
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
abbrev Grades (w W s q T J t h:ℕ) :=
 {d:Fin (W+1) // tax w t J d.val<= W/\cut J d.val<= s/\cut J d.val*(q+h)<= T}
abbrev GradedSlots (w W s q T J t h:ℕ) :=
 (d:Grades w W s q T J t h) ×
  DiagonalSlots w (W-tax w t J d.val.val) (s-cut J d.val.val) q
   (T-cut J d.val.val*(q+h)) (d.val.val-cut J d.val.val)
noncomputable def uDKl (w W s q T:ℕ) :
  (uf8.Slots w W s q T-> K) →ₗ[K] CP K where
 toFun:=source q T
 map_add':=source_add
 map_smul' b u:=by rw[uACE,Algebra.smul_def];rfl
noncomputable def gradedSlice (a:R K)(w W s q T J:ℕ)(u:GradedSlots w W s q T J a.natDegree (seedDegree a)-> K)(d:Grades w W s q T J a.natDegree (seedDegree a)):CP K :=
 source q (T-cut J d.val.val*(q+seedDegree a))
  (extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
   (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i=>u ⟨d,i⟩))
noncomputable def gradedSource (a:R K)(w W s q T J:ℕ) :
  (GradedSlots w W s q T J a.natDegree (seedDegree a)-> K) →ₗ[K] CP K where
 toFun u:=∑ d:Grades w W s q T J a.natDegree (seedDegree a),
  nativeLinear a a.derivative^(cut J d.val.val)*gradedSlice a w W s q T J u d
 map_add' u v:=by
  change (∑ d,nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J (u+v) d) =
   (∑ d,nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J u d)+
   (∑ d,nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J v d)
  rw[<-Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro d _;unfold gradedSlice
  rw[show (fun i=>(u+v) ⟨d,i⟩)=(fun i=>u ⟨d,i⟩)+(fun i=>v ⟨d,i⟩) from rfl,
   map_add,source_add,mul_add]
 map_smul' b u:=by
  change (∑ d,nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J (b • u) d)=
   b • (∑ d,nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J u d)
  rw[Finset.smul_sum];apply Finset.sum_congr rfl;intro d _;unfold gradedSlice
  rw[show (fun i=>(b • u) ⟨d,i⟩)=b • (fun i=>u ⟨d,i⟩) from rfl,
   map_smul]
  rw[show source q _ (b • _)=b • source q _ _ from (uDKl _ _ _ _ _).map_smul b _];exact mul_smul_comm _ _ _
lemma grade_term (a:R K)(w W s q T J:ℕ)(c:0< w)(u:GradedSlots w W s q T J a.natDegree (seedDegree a)-> K)(d:Grades w W s q T J a.natDegree (seedDegree a)) :
  Homogeneous d.val.val
   (nativeLinear a a.derivative^(cut J d.val.val)*gradedSlice a w W s q T J u d):=by
 have b:=uAtT c (fun i=>u ⟨d,i⟩)
 have h:=u7S (uAhI (uA9W a a.derivative)
  (cut J d.val.val)) b
 simp only[Nat.mul_one] at h;rw[show cut J d.val.val+(d.val.val-cut J d.val.val)=d.val.val from by unfold cut;omega] at h
 exact h
lemma uAza (a:R K)(w W s q T J:ℕ)(b:0< w)(u:GradedSlots w W s q T J a.natDegree (seedDegree a)-> K)(d:Grades w W s q T J a.natDegree (seedDegree a)) :
  piece d.val.val (gradedSource a w W s q T J u) =
   nativeLinear a a.derivative^(cut J d.val.val)*gradedSlice a w W s q T J u d:=by
 change piece d.val.val (∑ d':Grades w W s q T J a.natDegree (seedDegree a),
  nativeLinear a a.derivative^cut J d'.val.val*gradedSlice a w W s q T J u d')=_
 rw[uAjp,Finset.sum_eq_single d]
 .exact uAV9 (grade_term a w W s q T J b u d)
 .intro e _ ne
  rw[uAV8 (grade_term a w W s q T J b u e),if_neg];exact fun h=>ne (Subtype.ext (Fin.ext h.symm))
 .simp
lemma uAg2 {a:R K}(j:a≠0)(w W s q T J:ℕ)(c:0< w) :
  Function.Injective (gradedSource a w W s q T J):=by
 have h:=uAGA (b:=a.derivative) j
 have k:nativeLinear a a.derivative≠0:=by
  intro z;rw[z,natDegree_zero] at h;contradiction
 intro u v eq;funext ⟨d,i⟩;have e:=congrArg (piece d.val.val) eq;rw[uAza a w W s q T J c u d,uAza a w W s q T J c v d] at e;have g:=mul_left_cancel₀ (pow_ne_zero _ k) e;unfold gradedSlice at g
 have f:=congrArg (uf8.read w
  (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
  (T-cut J d.val.val*(q+seedDegree a))) g
 rw[u5N c,u5N c] at f
 have re:=congrArg (restrict (K:=K) w (W-tax w a.natDegree J d.val.val)
  (s-cut J d.val.val) q (T-cut J d.val.val*(q+seedDegree a))
  (d.val.val-cut J d.val.val)) f
 rw[uAHj,uAHj] at re;exact congrFun re i
lemma uAzb {a:R K}(k:a≠0)(j:(line a a.derivative).IsPrimitive)(w W s q T J:ℕ)(l:1< w)(P:CP K)(i:contactDeriv P=0)(p:wdeg w P<= W)(o:P.natDegree<= s)(n:mixed q P<= T)(cap:(changedOrdinate (shearRatio a) P).natDegree<= J) :
  ∃ u,gradedSource a w W s q T J u=P:=by
 obtain ⟨Q,props,total⟩:=uCMr k j w W s q T J l i p o n cap
 have c (d:Grades w W s q T J a.natDegree (seedDegree a)) :
   ∃ u:DiagonalSlots w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
     (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val)-> K,
    source q (T-cut J d.val.val*(q+seedDegree a)) (extend _ _ _ _ _ _ u)=Q d.val.val:=by
  obtain ⟨h,z,s,w,t,_,_⟩:=props d.val.val (Nat.lt_succ_iff.mp d.val.isLt);exact uDcu (by omega) _ z s w t h
 choose u eu using c
 refine ⟨fun d=>u d.1 d.2,?_⟩
 let g (d:Fin (W+1)):=nativeLinear a a.derivative^(cut J d.val)*Q d.val
 have e:gradedSource a w W s q T J (fun d=>u d.1 d.2)=
   ∑ d:Grades w W s q T J a.natDegree (seedDegree a),g d.val:=by
  change (∑ d,nativeLinear a a.derivative^cut J d.val.val*
    gradedSlice a w W s q T J (fun d=>u d.1 d.2) d)=_
  apply Finset.sum_congr rfl;intro d _;unfold gradedSlice g;rw[eu d]
 rw[e]
 have f:=Fintype.sum_of_injective
  (Subtype.val:Grades w W s q T J a.natDegree (seedDegree a)-> Fin (W+1))
  Subtype.val_injective (fun d=>g d.val) g (fun d dh=>by
   have m:Q d.val=0:=by
    by_contra hn
    have b:=(props d.val (Nat.lt_succ_iff.mp d.isLt)).2.2.2.2.2.1 hn;exact dh ⟨⟨d,b⟩,rfl⟩
   simp[g,m]) (fun _=>rfl)
 rw[f];change (∑ d:Fin (W+1),nativeLinear a a.derivative^(cut J d.val)*Q d.val)=P;rw[Fin.sum_univ_eq_sum_range (fun d=>nativeLinear a a.derivative^(cut J d)*Q d)]
 exact total
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw
open uck uf8 ucK ucF
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
private lemma line_ne {a:R K}(c:a≠0):nativeLinear a a.derivative≠0:=by intro z;have h:=uAGA (b:=a.derivative) c;rw[z,natDegree_zero] at h;contradiction
lemma uD1O {a:R K}(c:a≠0)(w:ℕ)(d:1<= w)(n:ℕ) :
  wdeg w (nativeLinear a a.derivative^n)=n*(w-1+a.natDegree):=by
 have b:=line_ne c
 induction n with
 | zero =>
  simp only[pow_zero,zero_mul];apply Nat.eq_zero_of_le_zero;apply (ug4 _ _ _).mpr;intro k j i h;have g:k=0:=by by_contra nk;simp[coeff_one,nk] at h
  subst k;have f:j=0:=by by_contra nj;simp[coeff_one,nj] at h
  subst j;have e:i=0:=by by_contra ni;simp[coeff_one,ni] at h
  simp[e]
 | succ n ih =>
  rw[pow_succ,wdeg_mul w (pow_ne_zero _ b) b,ih,uA3L w d c,Nat.succ_mul]
lemma uCXh {a:R K}(c:a≠0)(q n:ℕ) :
  mixed q (nativeLinear a a.derivative^n)=n*(q+seedDegree a):=by
 have b:=line_ne c
 induction n with
 | zero =>
  simp only[pow_zero,zero_mul];apply Nat.eq_zero_of_le_zero;apply (ujW _ _ _).mpr;intro k j i hz;have f:k=0:=by by_contra nk;simp[coeff_one,nk] at hz
  subst k;have e:j=0:=by by_contra nj;simp[coeff_one,nj] at hz
  subst j;have d:i=0:=by by_contra ni;simp[coeff_one,ni] at hz
  subst i;simp
 | succ n ih=>rw[pow_succ,mixed_mul q (pow_ne_zero _ b) b,ih,uA3K q c,Nat.succ_mul]
lemma u4c {a:R K}(l:a≠0)(r:(line a a.derivative).IsPrimitive)(w W s q T J:ℕ)(t:1< w)(u:GradedSlots w W s q T J a.natDegree (seedDegree a)-> K) :
  let P:=gradedSource a w W s q T J u
  contactDeriv P=0/\P.natDegree<= s/\wdeg w P<= W/\mixed q P<= T /\
   (changedOrdinate (shearRatio a) P).natDegree<= J:=by
 let D:=Grades w W s q T J a.natDegree (seedDegree a);let f (d:D):CP K:=nativeLinear a a.derivative^cut J d.val.val;let Q (d:D):CP K:=gradedSlice a w W s q T J u d;let c (d:D):=f d*Q d
 have g (d:D):contactDeriv (c d)=0/\(c d).natDegree<= s /\
    wdeg w (c d)<= W/\mixed q (c d)<= T:=by
  obtain ⟨qi,qs,qw,qt⟩:=unI (show 0< w by omega)
   (extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
    (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i=>u ⟨d,i⟩))
  change contactDeriv (Q d)=0 at qi;change (Q d).natDegree<=_ at qs;change wdeg w (Q d)<=_ at qw;change mixed q (Q d)<=_ at qt;have di:contactDeriv (f d)=0:=uAAN _ _ (uA3I a);have n:f d≠0:=pow_ne_zero _ (line_ne l)
  have y:(f d).natDegree=cut J d.val.val:=by
   unfold f;rw[natDegree_pow,uAGA (b:=a.derivative) l,mul_one]
  have p:wdeg w (f d)=tax w a.natDegree J d.val.val :=
   uD1O l w t.le _
  have v:mixed q (f d)=cut J d.val.val*(q+seedDegree a) :=
   uCXh l q _
  obtain ⟨gap,ss,tt⟩:=d.property;refine ⟨by simp[c,urS,di,qi],natDegree_mul_le.trans (by omega),?_,?_⟩
  .by_cases zero:Q d=0
   .simp[c,zero,wdeg]
   .unfold c
    rw[wdeg_mul _ n zero,p];omega
  .by_cases zero:Q d=0
   .apply (ujW _ _ _).mpr
    simp[c,zero]
   .unfold c
    rw[mixed_mul _ n zero,v];omega
 have o (d:D):∀ k,
   ((shift (shearRatio a) (baseChange (F:=FractionRing (R K)) (c d))).coeff k).natDegree<= J:=by
  have m:=grade_term a w W s q T J (by omega) u d
  change Homogeneous d.val.val (c d) at m
  apply (uAz0
   (uAUP (uAUN (F:=FractionRing (R K)) m) (shearRatio a))).mpr
  rw[uAs7,uAs2];apply (uBCJ (F:=FractionRing (R K)) l r _ _).mp;change line a a.derivative^cut J d.val.val∣dehom (f d*Q d);unfold f;rw[map_mul,map_pow,uAs6];exact dvd_mul_right _ _
 change contactDeriv (∑ d:D,c d)=0/\(∑ d:D,c d).natDegree<= s /\
   wdeg w (∑ d:D,c d)<= W/\mixed q (∑ d:D,c d)<= T /\
   (changedOrdinate (shearRatio a) (∑ d:D,c d)).natDegree<= J
 refine ⟨?_,natDegree_sum_le_of_forall_le _ _ (fun d _=>(g d).2.1),?_,?_,?_⟩
 .have e (A:Finset D):contactDeriv (∑ d∈A,c d)=0:=by
   induction A using Finset.induction_on with
   | empty=>simp[contactDeriv]
   | insert d A h ih=>rw[Finset.sum_insert h,u37,(g d).1,ih,zero_add]
  exact e _
 .apply (ug4 _ _ _).mpr
  intro k j i hz;simp only[finsetSum_coeff] at hz;obtain ⟨d,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz;exact (ug4 _ _ _).mp (g d).2.2.1 k j i hs
 .apply (ujW _ _ _).mpr
  intro k j i hz;simp only[finsetSum_coeff] at hz;obtain ⟨d,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz;have h:=(ujW _ _ _).mp (g d).2.2.2 k j i hs;simp only[finsetSum_coeff]
  have x:(∑ e:D,(((c e).coeff k).coeff j).coeff i).natDegree<= T-q*(j+k):=by
   apply natDegree_sum_le_of_forall_le;intro e _
   by_cases es:(((c e).coeff k).coeff j).coeff i=0
   .rw[es,natDegree_zero]
    exact Nat.zero_le _
   .have:=(ujW _ _ _).mp (g e).2.2.2 k j i es
    omega
  omega
 .apply (u97 _ _ _).mpr
  intro k;rw[map_sum,map_sum,finsetSum_coeff];exact natDegree_sum_le_of_forall_le _ _ fun d _=>o d k
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T ucF
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def gradedBad (a:R K)(w W s q T J:ℕ)(F:CP K) :
  Submodule K (GradedSlots w W s q T J a.natDegree (seedDegree a)-> K) :=
 (LinearMap.range (LinearMap.mulLeft K F)).comap (gradedSource a w W s q T J)
lemma uBbr (a:R K)(F G:CP K) :
  changedOrdinate (shearRatio a) (F*G)=
   changedOrdinate (shearRatio a) F*changedOrdinate (shearRatio a) G:=by unfold changedOrdinate;simp only[map_mul]
lemma uArQ (a:R K) {F:CP K}(h:F≠0) :
  changedOrdinate (shearRatio a) F≠0:=by
 intro g;apply h
 have c:Polynomial.Bivariate.swap
   (shift (shearRatio a) (baseChange (F:=FractionRing (R K)) F))=0:=g
 have b:shift (shearRatio a) (baseChange (F:=FractionRing (R K)) F)=0 :=
  Polynomial.Bivariate.swap.injective (c.trans (map_zero _).symm)
 have d:baseChange (F:=FractionRing (R K)) F=0 :=
  (taylorEquiv (C (shearRatio a)*Polynomial.X)).injective
   (b.trans (map_zero _).symm)
 ext k j;have e:=congrArg (fun P=>P.coeff k) d
 rw[baseCoeff,coeff_zero] at e
 have f:F.coeff k=0:=(Polynomial.map_injective
  (algebraMap (R K) (FractionRing (R K)))
  (IsFractionRing.injective (R K) (FractionRing (R K)))) (by simpa using e)
 simp[f]
attribute [local irreducible] gradedSource changedOrdinate
lemma uAFj {a:R K}(k:a≠0)(n:(line a a.derivative).IsPrimitive)(w W s q T J:ℕ)(p:1< w)(F:CP K)(c:F≠0)(x:F.natDegree=1)(t:contactDeriv F=0)(cap:(changedOrdinate (shearRatio a) F).natDegree=4) :
  ∃ f:gradedBad a w W s q T J F→ₗ[K]
    (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (seedDegree a)-> K),
   Function.Injective f:=by
 let i:=gradedBad a w W s q T J F;let b:=gradedSource a w W s q T J;let g:=LinearMap.mulLeft K F;have mi:Function.Injective g:=fun _ _ e=>mul_left_cancel₀ c e
 let m:i→ₗ[K]LinearMap.range g :=
  LinearMap.codRestrict (LinearMap.range g) (b.comp i.subtype) fun u=>u.property
 let H:i→ₗ[K]CP K:=(LinearEquiv.ofInjective g mi).symm.toLinearMap.comp m
 have e (u:i):b u.val=F*H u:=by
  have h:=(LinearEquiv.ofInjective g mi).apply_symm_apply (m u);exact (congrArg Subtype.val h).symm
 let co:=gradedSource a w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4);have o:Function.Injective co:=uAg2 k w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) (by omega)
 have y (u:i):H u∈LinearMap.range co:=by
  by_cases j:H u=0
  .rw[j]
   exact Submodule.zero_mem _
  obtain ⟨gi,gs,gw,gm,gy⟩:=u4c k n w W s q T J p u.val;change contactDeriv (b u.val)=0 at gi;change (b u.val).natDegree<= s at gs;change wdeg w (b u.val)<= W at gw;change mixed q (b u.val)<= T at gm;change (changedOrdinate (shearRatio a) (b u.val)).natDegree<= J at gy;rw[e u,urS,t,zero_mul,zero_add] at gi;rw[e u,natDegree_mul c j,x] at gs;rw[e u,wdeg_mul _ c j] at gw;rw[e u,mixed_mul _ c j] at gm
  rw[e u,uBbr,
   natDegree_mul (uArQ a c) (uArQ a j),cap] at gy
  obtain ⟨v,hv⟩:=uAzb k n w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) p (H u)
   ((mul_eq_zero.mp gi).resolve_left c) (by omega) (by omega) (by omega) (by omega)
  exact ⟨v,hv⟩
 let d:=LinearMap.codRestrict (LinearMap.range co) H y;let l:=(LinearEquiv.ofInjective co o).symm.toLinearMap;refine ⟨l.comp d,?_⟩;intro u v h;change l (d u)=l (d v) at h;have r:d u=d v:=(LinearEquiv.ofInjective co o).symm.injective h;have underlying:H u=H v:=congrArg Subtype.val r;have z:b u.val=b v.val:=by rw[e u,e v,underlying]
 have si:Function.Injective b:=uAg2 k w W s q T J (by omega)
 exact Subtype.ext (si z)
lemma uAFk {a:R K}(f:a≠0)(l:(line a a.derivative).IsPrimitive)(w W s q T J:ℕ)(m:1< w)(F:CP K)(i:Irreducible F)(g:Irreducible (liftCRat F))(k:F.natDegree=1)(j:contactDeriv F=0)(u:GradedSlots w W s q T J a.natDegree (seedDegree a)-> K)(b:u∉gradedBad a w W s q T J F) :
  resultant F (gradedSource a w W s q T J u) 1 s≠0:=by
 let G:=gradedSource a w W s q T J u;have uni:=uAg2 f w W s q T J (by omega)
 have d:G≠0:=by
  intro e;have u0:u=0:=uni (e.trans (map_zero _).symm);exact b (u0 ▸ Submodule.zero_mem _)
 obtain ⟨gi,gs,gw,gm,_⟩:=u4c f l w W s q T J m u;apply uABr F G 1 s g k (by decide) gs d
 rintro ⟨c,h⟩;obtain ⟨P,e,_,_,_,_⟩:=uAaA i (by omega) d j gi q T w W s gs gw gm ⟨c,h⟩
 exact b ⟨P,e.symm⟩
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
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
noncomputable def nativeRead (w W s q T:ℕ) : (CP K)→ₗ[K]Global K w W s q T where
 toFun:=uf8.read w W s q T
 map_add' _ _:=by funext i;simp[uf8.read,coord]
 map_smul' _ _:=by funext i;simp[uf8.read,coord,Polynomial.coeff_smul]
noncomputable def gradedNative (a:R K)(w W s q T J:ℕ) :
  (GradedSlots w W s q T J a.natDegree (seedDegree a)-> K) →ₗ[K] Global K w W s q T :=
 (nativeRead w W s q T).comp (gradedSource a w W s q T J)
attribute [local irreducible] gradedSource
lemma u8S {a:R K}(c:a≠0)(b:(line a a.derivative).IsPrimitive)(w W s q T J:ℕ)(d:1< w)(u:GradedSlots w W s q T J a.natDegree (seedDegree a)-> K) :
  source q T (gradedNative a w W s q T J u)=gradedSource a w W s q T J u:=by
 obtain ⟨gi,gs,gw,gm,_⟩:=u4c c b w W s q T J d u;obtain ⟨v,e⟩:=uAXN (by omega:0< w) _ gi gs gw gm
 change source q T (uf8.read w W s q T
  (gradedSource a w W s q T J u))=_
 rw[<-e,u5N (by omega)]
attribute [local irreducible] gradedNative
end
section
open Polynomial ubi ubw uck uf8
open ucK ueF ug8 ucF
open udC
open scoped BigOperators
variable {K:Type} [Field K] [CharP K 2]
lemma uAzc (a:K[X][X])(w W s q T J:ℕ)(b:0< w)(u:GradedSlots w W s q T J a.natDegree (seedDegree a)-> K)(k j:ℕ)(c:J+s< j):((gradedSource a w W s q T J u).coeff k).coeff j=0:=by
 change ((∑ d:Grades w W s q T J a.natDegree (seedDegree a),
  nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J u d).coeff k).coeff j=0
 simp only[finsetSum_coeff];apply Finset.sum_eq_zero;intro d _;apply grade_term a w W s q T J b u d k j;have h:=d.property.2.1;unfold cut at h;omega
lemma uBGB {a:K[X][X]}(g:a≠0)(f:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ}(i:1< w)(x:K)(y:K[X])(k:y.natDegree<= q)(u:GradedSlots w W s q T J a.natDegree (seedDegree a)-> K)(j:ℕ) :
  Bounds ((localSource x y (gradedNative a w W s q T J u)).coeff j) (s+3*j) (J+s) T:=by
 let v:=gradedNative a w W s q T J u;have b:0< w:=by omega
 have h:=ukd.sum (J:=J+s) (T:=T) x y q k b (decode (width q T) v)
 have l (e:KerDIdx w W s) (hn:decode (width q T) v e≠0) :
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<= T:=by
  have c:=u0F (fun e:KerDIdx w W s=>q*uck.grade e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*uck.grade e.1<= T at c;have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1);unfold uck.grade at c;omega
 have m (e:KerDIdx w W s) (hn:decode (width q T) v e≠0) :
   2*e.1.2.2.1+e.1.2.1<= J+s:=by
  have d:coord (gradedSource a w W s q T J u) e=decode (width q T) v e:=by
   rw[<-u8S g f w W s q T J i u];change coord (∑ e',cC (decode (width q T) v e')*ucS e'.1) e=_;exact coord_sum b _ _
  by_contra! he
  apply hn;rw[<-d];unfold coord;rw[uAzc a w W s q T J b u _ _ he,coeff_zero]
 exact (h l m j).mono (by omega) le_rfl le_rfl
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
noncomputable abbrev BadRows (B:Type*)(s m b J T H:ℕ) :=
 Targets Empty B s m b J T H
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
abbrev ExceptionalColumns (B:Type*)(s JB T H:ℕ)(depth a:B->ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(auxBox s JB T H (a i) j.val)
abbrev ExceptionalRows (B:Type*)(s JB T H:ℕ)(depth:B->ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(testBox s JB T H j.val)
lemma uCPM {w W WF s q T H J JB:ℕ}(hw:1< w)(hs:1<= s)(hH:H<= T)(aB:W/(w-1)<= JB\/J+s<= JB)(x:I-> K)(y:I-> K[X])(hy:∀ i,(y i).natDegree<= q)(k f:I->ℕ)(n:R-> I)(m:B-> I)(ac ab:R->ℕ)(aa:B->ℕ)(c:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(am:F=∑ e,cC (c e)*ucS e.1)(height:mixed q F<= H)(al:Irreducible F)(ak:F.natDegree=1)(ao:contactDeriv F=0)(aw:Irreducible (liftCRat F))(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(az:∀ j,(F.coeff j).natDegree<=5)(aC:∀ i,twOrdGE (localized (x i) (y i) c) (k i))(ar:∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) c) a b≠0)(a L:B-> Fibre K)(db:B->ℕ)(hd:∀ i,db i<= JB)(aA:∀ i,L i≠0)(ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)(au:(∑ i,Fintype.card (Seeds (f i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (ab r) s (ac r) J (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H aa)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (f i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H aa db)) :
  ∃ (u:Global K w W s q T)(v:Aux K f k s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) c*multiplier (decode (localWidth q (T-H)) (v i))) (f i)) /\
   (∀ r:R,∀ l< ac r,∀ j,2*ab r+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (n r)) (y (n r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (m r)) (y (m r)) c) (a r) (L r) (aa r)
    (localSource (x (m r)) (y (m r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)-> K;let V:=Aux K f k s 1 q T H;let C:=ExceptionalColumns B s JB T H aa db-> K;let bx:=x ∘ m;let ad:=y ∘ m;let bf (r:B):=localized (bx r) (ad r) c
 let ax : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let af:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let aq:=(primary f k x y c).comp
  (ax.comp (LinearMap.fst K (U×V) C))
 let ai : ((U×V)×C)→ₗ[K]((r:R)-> ubo.Tests (ab r) s (ac r) J (T+s*H)-> K) :=
  LinearMap.pi (fun i =>
   (ubo.equations F (x (n i)) (y (n i)) (ab i) (ac i) J (T+s*H)).comp af)
 let ae (i:B) : C→ₗ[K] ACols K s JB T H (db i) (aa i) :=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let aj (i:B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (aa i) :=
  (ug8.tests (bf i) (a i) (L i) (localSource (bx i) (ad i))).comp
   (af.prod ((ae i).comp (LinearMap.snd K (U×V) C)))
 let ag : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H aa-> K) :=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (aj r.1))
 let rows:=aq.prod (ai.prod ag)
 have bz (uvz:(U×V)×C) (h:ag uvz=0) (i:B):aj i uvz=0:=by
  funext j t;exact congrFun h ⟨i,j,t⟩
 let ap:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C);have ah:0< w:=by omega
 have an:=am ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
  uAHy (by omega) _ _ (hy (m r)) c F am height az j
 have unique:∀ u,rows u=0 -> ap u=0 -> u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary f k x y c (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu;have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux f k x y c ah hs hH hy an aC ar
   (gradedNative d w W s q T J u,v) p uu
  have ez:ag ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ad i);have e:af ((u,v),z)=0:=uu;have et:=bz ((u,v),z) ez i
   change ug8.tests (bf i) (a i) (L i) g
    (af ((u,v),z),ae i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero];exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.unique_aux (bf i) (a i) (L i) g (0,ae i z)
    hH (hd i) (aA i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K f s q T ×
    (((r:R)-> ubo.Tests (ab r) s (ac r) J (T+s*H)-> K)×(ExceptionalRows B s JB T H aa-> K)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)-> K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using au
 obtain ⟨co,inj⟩:=uAFj dn dp w W s q T J hw F al.ne_zero ak ao cap;obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAEv rows ap _ co inj unique sz;let o:=gradedNative d w W s q T J u;have hp:primary f k x y c (o,v)=0:=congrArg Prod.fst zero;have av:=uAFk dn dp w W s q T J hw F al aw ak ao u notBad;have ay:=(u4c dn dp w W s q T J hw u).2.2.2.2;have r:=u8S dn dp w W s q T J hw u;refine ⟨o,v,r.symm ▸ av,r.symm ▸ ay,?_,?_,?_⟩
 .exact uyy f k x y c ah hs hH hy an (o,v) hp
 .have er:ai ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (n i)) (y (n i)) (ab i) (ac i) J (T+s*H) o=0 :=
   congrFun er i
  exact ubo.tests_zero F (x (n i)) (y (n i)) (ab i) (ac i) J H ah
   (hy (n i)) height o eo l j hl lo hi
 .have eb:ag ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i;have e:=bz ((u,v),z) eb i;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ad i);change ug8.tests (bf i) (a i) (L i) g (o,ae i z)=0 at e
  have gr j:Bounds ((g o).coeff j) (s+3*j) JB T:=by
   rcases aB with h | h
   .exact (uAW8 hw (bx i) (ad i) (hy (m i)) o j).mono le_rfl h le_rfl
   .exact (uBGB dn dp hw (bx i) (ad i) (hy (m i)) u j).mono le_rfl h le_rfl
  exact ug8.detects (bf i) (a i) (L i) g (o,ae i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
lemma uCPQ {w W WF s q T H J JB:ℕ}(hw:1< w)(hs:1<= s)(hH:H<= T)(ad:W/(w-1)<= JB\/J+s<= JB)(x:I-> K)(y:I-> K[X])(hy:∀ i,(y i).natDegree<= q)(h c:I->ℕ)(f:R-> I)(k:B-> I)(n:R->ℕ)(m:B->ℕ)(g:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(ae:F=∑ e,cC (g e)*ucS e.1)(height:mixed q F<= H)(ac:Irreducible F)(z:F.natDegree=1)(af:contactDeriv F=0)(t:Irreducible (liftCRat F))(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(aa:∀ j,(F.coeff j).natDegree<=5)(ag:∀ i,twOrdGE (localized (x i) (y i) g) (h i))(o:∀ i,∃ a b,a+b=h i/\twCoeff (localized (x i) (y i) g) a b≠0)(a L:B-> Fibre K)(db:B->ℕ)(hd:∀ i,db i<= JB)(ab:∀ i,L i≠0)(ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)(p:(∑ i,Fintype.card (Seeds (c i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (c (f r)) s (n r) J (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H m)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (c i-h i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H m db)) :
  ∃ (u:Global K w W s q T)(v:Aux K c h s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) g*multiplier (decode (localWidth q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< n r,∀ j,2*c (f r)+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (f r)) (y (f r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (k r)) (y (k r)) g) (a r) (L r) (m r)
    (localSource (x (k r)) (y (k r)) u)) :=
 uCPM hw hs hH ad x y hy h c f k n
  (fun r=>c (f r)) m g F ae height ac z af t d dn dp
  cap aa ag o a L db hd ab ha hL p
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
lemma interpolate {w W WF s q T H J JB:ℕ}(hw:1< w)(hs:1<= s)(hH:H<= T)(ay:W/(w-1)<= JB)(x:I-> K)(y:I-> K[X])(hy:∀ i,(y i).natDegree<= q)(k c:I->ℕ)(d:R-> I)(aa:B-> I)(o:R->ℕ)(m:B->ℕ)(f:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(aj:F=∑ e,cC (f e)*ucS e.1)(height:mixed q F<= H)(ax:Irreducible F)(ai:F.natDegree=1)(az:contactDeriv F=0)(aq:Irreducible (liftCRat F))(ar:totalDegree F=5)(av:∀ j,(F.coeff j).natDegree<=5)(aA:∀ i,twOrdGE (localized (x i) (y i) f) (k i))(an:∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) f) a b≠0)(a L:B-> Fibre K)(db:B->ℕ)(hd:∀ i,db i<= JB)(aw:∀ i,L i≠0)(ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)(ao:(∑ i,Fintype.card (Seeds (c i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (c (d r)) s (o r) J (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H m)+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Seeds (c i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H m db)) :
  ∃ (u:Global K w W s q T)(v:Aux K c k s 1 q T H),
   resultant F (source q T u) 1 s≠0/\totalDegree (source q T u)<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) f*multiplier (decode (localWidth q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< o r,∀ j,2*c (d r)+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (d r)) (y (d r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (aa r)) (y (aa r)) f) (a r) (L r) (m r)
    (localSource (x (aa r)) (y (aa r)) u)):=by
 classical
 let U:=TotalSlots w W s q T J-> K;let V:=Aux K c k s 1 q T H;let C:=ExceptionalColumns B s JB T H m db-> K;let bx:=x ∘ aa;let ac:=y ∘ aa;let bf (r:B):=localized (bx r) (ac r) f
 let au : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((udH.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let ae:=(udH.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let am:=(primary c k x y f).comp
  (au.comp (LinearMap.fst K (U×V) C))
 let ag : ((U×V)×C)→ₗ[K]((r:R)-> ubo.Tests (c (d r)) s (o r) J (T+s*H)-> K) :=
  LinearMap.pi (fun i =>
   (ubo.equations F (x (d i)) (y (d i)) (c (d i)) (o i) J (T+s*H)).comp ae)
 let ab (i:B) : C→ₗ[K] ACols K s JB T H (db i) (m i) :=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let ah (i:B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (m i) :=
  (ug8.tests (bf i) (a i) (L i) (localSource (bx i) (ac i))).comp
   (ae.prod ((ab i).comp (LinearMap.snd K (U×V) C)))
 let af : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H m-> K) :=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (ah r.1))
 let rows:=am.prod (ag.prod af)
 have bz (uvz:(U×V)×C) (h:af uvz=0) (i:B):ah i uvz=0:=by
  funext j t;exact congrFun h ⟨i,j,t⟩
 let al:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C);have ad:0< w:=by omega
 have ak:=aj ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
  uAHy (by omega) _ _ (hy (aa r)) f F aj height av j
 have unique:∀ u,rows u=0 -> al u=0 -> u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary c k x y f (udH.extend w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu;have uu:udH.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux c k x y f ad hs hH hy ak aA an
   (udH.extend w W s q T J u,v) p uu
  have ez:af ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ac i);have e:ae ((u,v),z)=0:=uu;have et:=bz ((u,v),z) ez i
   change ug8.tests (bf i) (a i) (L i) g
    (ae ((u,v),z),ab i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero];exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.unique_aux (bf i) (a i) (L i) g (0,ab i z)
    hH (hd i) (aw i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K c s q T ×
    (((r:R)-> ubo.Tests (c (d r)) s (o r) J (T+s*H)-> K)×(ExceptionalRows B s JB T H m-> K)))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-5)-> K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using ao
 have aB:Module.finrank K (Rows K c s q T ×
    (((r:R)-> ubo.Tests (c (d r)) s (o r) J (T+s*H)-> K)×(ExceptionalRows B s JB T H m-> K)))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
     (J-totalDegree F)-> K)<Module.finrank K ((U×V)×C):=by
  rw[ai,ar];exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAAh rows al
  (totalMultiples F w W s q T J) unique aB
 let n:=udH.extend w W s q T J u;have hp:primary c k x y f (n,v)=0:=congrArg Prod.fst zero;have ap:=uAWX F w W s q T J ad ax (by omega) az aq u notBad
 refine ⟨n,v,ai ▸ ap,u5o ad u,?_,?_,?_⟩
 .exact uyy c k x y f ad hs hH hy ak (n,v) hp
 .have er:ag ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (d i)) (y (d i)) (c (d i)) (o i) J (T+s*H) n=0 :=
   congrFun er i
  exact ubo.tests_zero F (x (d i)) (y (d i)) (c (d i)) (o i) J H ad
   (hy (d i)) height n eo l j hl lo hi
 .have eb:af ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i;have e:=bz ((u,v),z) eb i;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ac i);change ug8.tests (bf i) (a i) (L i) g (n,ab i z)=0 at e
  have gr j:Bounds ((g n).coeff j) (s+3*j) JB T :=
   (uAW8 hw (bx i) (ac i) (hy (aa i)) n j).mono le_rfl ay le_rfl
  exact ug8.detects (bf i) (a i) (L i) g (n,ab i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
lemma uq4 (F G:ContactPoly (Polynomial K))(s J:ℕ)(a:(F.coeff 0).natDegree<=5)(b:(F.coeff 1).natDegree<=4)(cap:totalDegree G<= J):(resultant F G 1 s).natDegree<= J+4*s:=by apply ul7.uDHj F G s J a b;intro j _ ne;exact u5n (upw.mp cap) j ne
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
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma ukE {u₀ u₁:I-> K} {q H:ℕ}(f:Model u₀ u₁ q)(height:mixed q f.F<= H)(i:I)(c:ueK.exceptional f i) :
  ∃ L:Fibre K,L≠0/\Bounds L 0 (5-(2*f.k i-1)) H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i;let y:=linePow u₀ u₁ q i;let g:=ordinateHom x y (f.F.coeff 0);let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0;rw[show evalXAt (f.F.coeff 1) x=0 from c,map_zero]
 have ep:p=g.map C:=by
  unfold p g;rw[u2N,<-f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.tail_data f i c;have m:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i c)
 have o (b:ℕ):(L.coeff b).natDegree<= H :=
  ueK.u1F f i height c L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr m,?_,?_⟩
 .have d (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0) :
    a=0/\b<=5-(2*f.k i-1)/\j<= H:=by
   have h:a=0:=by
    by_contra n
    apply nz;simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only[c3,coeff_map,coeff_C_zero,h] using nz
   have l:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact ⟨h,(le_natDegree_of_ne_zero l).trans deg,(le_natDegree_of_ne_zero e).trans (o b)⟩
  refine ⟨?_,?_,?_⟩
  .intro a b j nz
   simp[(d a b j nz).1]
  .intro a b j nz
   simpa using (d a b j nz).2.1
  .intro a b j nz
   simpa using (d a b j nz).2.2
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
open ubx (linePow)
def CubicJetsStable {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(z:K):Prop :=
 ∀ i:I,(seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0).eval z=0 ->
  seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0=0
private lemma drop40 {J:Type} [Fintype J](p:J-> K[X])(H:ℕ)(cap:∀ j,(p j).natDegree<= H) :
  ∃ E:Finset K,E.card<= Fintype.card J*H/\∀ z∉E,∀ j,(p j).eval z=0 -> p j=0:=by
 classical
 let E:=(Finset.univ:Finset J).biUnion fun ij=>(p ij).roots.toFinset
 refine ⟨E,?_,?_⟩
 .calc
   E.card<=∑ ij:J,(p ij).roots.toFinset.card:=Finset.card_biUnion_le
   _<=∑ _ij:J,H:=Finset.sum_le_sum
    (fun j _=>(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (cap j)))
   _=_:=by simp
 .intro z hz j root
  by_contra n
  apply hz
  apply Finset.mem_biUnion.mpr
  exact ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots n).mpr root)⟩
lemma uBOS {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(height:mixed q f.F<=106*q) :
  ∃ E:Finset K,E.card<=1400000000*q/\∀ z∉E,CubicJetsStable f z:=by
 let p (i:I):=seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0
 have a (i:I):(p i).natDegree<=106*q :=
  uDKk f.F _ _ q _ _ _ _ height ((ubx.ugF u₀ u₁ q) _)
 obtain ⟨E,loss,prop⟩:=drop40 p (106*q) a;refine ⟨E,loss.trans ?_,prop⟩;rw[BinaryLargeGap.index_card,ubl.N];omega
noncomputable def uABL (D:ubN):ℕ :=
 (Finset.univ.filter fun i:I=>D.k i=2 /\
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 /\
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
private lemma nz38 (v:K[X])(a:v≠0):planeMap v≠0 :=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa using z))
lemma uBjT {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(f:D.gj 1≠0)(o:A.P≠0) :
  let a:ℤ:=(D.gj 2).natDegree;let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152;let d₁:=spatialDegree A.layer.next;let dy:ℤ:=A.layer.den.natDegree;let i:ℤ:=max B.num.natDegree B.den.natDegree;let d₂:=spatialDegree B.next;let r:=spatialDegree A.P;let t:=spatialDegree (rationalOdd A.layer.next)
  4*(i+dy)<=a+h-2*d₁+2*(t-d₂)\/2*d₂+4*(i+dy)<=2*r:=by
 have n:Ndom≠0:=by
  intro z;have d:=udu;rw[z,natDegree_zero] at d;omega
 have k:planeMap A.Y≠0 :=
  nz38 _ (uic (c:=C A.eta) A.layer.coprime).ne_zero
 have l:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor;have e:=congrArg spatialDegree l;unfold udN at e
 rw[ufz (nz38 _ (mul_ne_zero D.ucc f)) (nz38 _ n),
   uc8 (pow_ne_zero 2 A.layer.next_ne) k,udA A.layer.next_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.ucc f,udu] at e
 have y:4*max A.layer.num.natDegree A.layer.den.natDegree<= A.Y.natDegree :=
  uAZZ (C A.eta) A.layer.num A.layer.den (natDegree_C _) A.layer.den_ne
 have x:=congrArg spatialDegree B.odd_eq
 rw[uc8 B.next_ne (pow_ne_zero _ (nz38 _ B.den_ne)),
   udA (nz38 _ B.den_ne),spatialDegree_algebraMap] at x
 dsimp only
 by_cases aa:max B.num.natDegree B.den.natDegree+A.layer.den.natDegree <=
   max A.layer.num.natDegree A.layer.den.natDegree+B.den.natDegree
 .left
  omega
 right
 have j:B.den.natDegree<B.num.natDegree:=by omega
 have m:B.num≠0:=by
  intro z;rw[z,natDegree_zero] at j;omega
 have v:=natDegree_mul m A.layer.den_ne
 have w:(A.layer.num*B.den).natDegree<(B.num*A.layer.den).natDegree:=by
  apply lt_of_le_of_lt (natDegree_mul_le);omega
 have cross:=A.cross_eq B
 have g:planeMap (A.cross B)≠0:=by
  intro z;apply o;rw[cross,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
 have b:=congrArg spatialDegree cross
 rw[uc8 B.next_ne (pow_ne_zero _ g),udA g,
   spatialDegree_algebraMap] at b
 unfold NativeAlphaData.cross at b;rw[natDegree_add_eq_right_of_natDegree_lt w,v] at b;omega
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private lemma uAFs (A:NativeAlphaData s p q R T):524288<=A.nu.natDegree:=by
 let L:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have e:((C A.gamma)^4*L).natDegree<=2:=by
  have t:L.natDegree<=2:=by
   have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2);have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2);simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b;exact a.trans (max_le (by decide) b)
  have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=L);rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d;exact d.trans t
 have c:Ndom=A.nu^4+(C A.gamma)^4*L:=A.loc;have d:=natDegree_add_le (A.nu^4) ((C A.gamma)^4*L);rw[<-c,udu,natDegree_pow] at d;omega
lemma uBgi (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(i:R≠0)(c:T≠0)(o:A.secondPhi B≠0)(j:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(m:bound4 D s-2097152<4*spatialDegree R) :
  spatialDegree T+524288 <= spatialDegree R/\4*spatialDegree R<=bound4 D s:=by
 have f:=A.u2l c j
 have w:spatialDegree T+524288 <= spatialDegree R:=by
  have h:=uAFs A;have nu:A.nu≠0:=fun z=>by rw[z,natDegree_zero] at h;omega
  have e:planeMap A.nu≠0 :=
   fun z=>nu ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
  by_contra bad
  have hi:spatialDegree R<spatialDegree (planeMap A.nu*T):=by
   rw[uc8 e c,spatialDegree_algebraMap];omega
  obtain ⟨un,eq⟩:=usV i (mul_ne_zero e c) hi;have l:=f.2.resolve_left un;omega
 have g:A.nu.natDegree=524288:=by
  have r:=uAFs A;let L:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have n:((C A.gamma)^4*L).natDegree<=2:=by
   have t:L.natDegree<=2:=by
    have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2);have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2);simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b;exact a.trans (max_le (by decide) b)
   have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=L);rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d;exact d.trans t
  have k:Ndom=A.nu^4+(C A.gamma)^4*L:=A.loc;have hi:((C A.gamma)^4*L).natDegree<(A.nu^4).natDegree:=by rw[natDegree_pow];omega
  have d:=natDegree_add_eq_left_of_natDegree_lt hi;rw[<-k,udu,natDegree_pow] at d;omega
 have e:planeMap A.nu≠0:=by
  intro z;have nu:A.nu=0:=(IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)
  rw[nu,natDegree_zero] at g;omega
 have lo:spatialDegree R <= spatialDegree T+524288:=by
  by_contra! h
  have hi:spatialDegree (planeMap A.nu*T)<spatialDegree R:=by
   rw[uc8 e c,spatialDegree_algebraMap,g];omega
  obtain ⟨un,eq⟩:=usV (mul_ne_zero e c) i hi;rw[add_comm] at un eq;have l:=f.2.resolve_left un;omega
 have v:=f.1;omega
lemma uDdZ (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(v:R≠0)(c:T≠0)(a:A.secondPhi B≠0)(t:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(w:bound4 D s-2097152<4*spatialDegree R) :
  2097152-bound4 D s-4*(B.den.natDegree:ℤ) <= -4*spatialDegree (A.secondPhi B) \/
  524288-spatialDegree R-(max B.num.natDegree B.den.natDegree:ℤ) <= -spatialDegree (A.secondPhi B):=by
 let u:=R+planeMap A.nu*T;let d:=planeMap B.den;let n:=planeMap B.num;let g:=planeMap (C A.gamma);let e:ℤ:=max B.num.natDegree B.den.natDegree;have k:=A.u2l c t
 have y:spatialDegree T+524288 <= spatialDegree R:=by
  have h:=uAFs A;have nu:A.nu≠0:=fun z=>by rw[z,natDegree_zero] at h;omega
  have o:planeMap A.nu≠0 :=
   fun z=>nu ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
  by_contra bad
  have hi:spatialDegree R<spatialDegree (planeMap A.nu*T):=by
   rw[uc8 o c,spatialDegree_algebraMap];omega
  obtain ⟨un,eq⟩:=usV v (mul_ne_zero o c) hi;have x:=k.2.resolve_left un;omega
 have eq:A.secondPhi B=d*u+g*n*T:=by
  unfold secondPhi secondG alphaG;rw[map_add,map_mul,map_mul];unfold d u g n;ring
 have j (hn:d*u≠0):4*spatialDegree (d*u)<= bound4 D s-2097152+4*(B.den.natDegree:ℤ):=by
  have un:=right_ne_zero_of_mul hn;rw[uc8 (left_ne_zero_of_mul hn) un];change 4*(spatialDegree (planeMap B.den)+spatialDegree u)<=_;rw[spatialDegree_algebraMap];have b:=k.2.resolve_left un;change 4*spatialDegree u<= bound4 D s-2097152 at b;omega
 have second (hn:g*n*T≠0):spatialDegree (g*n*T)<= spatialDegree R+e-524288:=by
  have f:=left_ne_zero_of_mul hn;rw[uc8 f c,uc8 (left_ne_zero_of_mul f) (right_ne_zero_of_mul f)];change spatialDegree (planeMap (C A.gamma))+spatialDegree (planeMap B.num)+spatialDegree T<=_;rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C];have m:(B.num.natDegree:ℤ)<= e:=le_max_left _ _;omega
 rw[eq] at a ⊢
 by_cases l:d*u=0
 .rw[l,zero_add] at a ⊢
  have i:=second a;change _\/524288-spatialDegree R-e<=_;omega
 by_cases r:g*n*T=0
 .rw[r,add_zero] at a ⊢
  have i:=j a;omega
 rcases le_max_iff.mp (ukm a) with z|z
 .have i:=j l
  omega
 .have i:=second r
  change _\/524288-spatialDegree R-e<=_;omega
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
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
def resultantOrder (m k s:ℕ):ℕ:=if k=0 then 2*m-s else 2*m+s*(2*k-1)
lemma uBXL {w W WF s q T H J:ℕ}(hw:1< w)(hs:1<= s)(x:I↪K)(y:I-> K[X])(c:R-> I)(ex:E-> I)(k m b:I->ℕ)(g o:R->ℕ)(be er:E->ℕ)(ao: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\g r=b i)\/(∃ r:E,ex r=i/\be r=b i))(f:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(aa:F=∑ e,cC (f e)*ucS e.1)(height:mixed q F<= H)(au:Irreducible F)(t:F.natDegree=1)(ar:contactDeriv F=0)(quartic:(F.coeff 1).natDegree=4)(av: ∀ i,twOrdGE (localized (x i) (y i) f) (k i))(ah: ∀ r,2*o r+3*s<= resultantOrder (m (c r)) (k (c r)) s)(ad: ∀ r,ordinateHom (x (c r)) (y (c r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (c r))))(af: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(u:Global K w W s q T)(v:Aux K m k s 1 q T H)(ax:resultant F (source q T u) 1 s≠0)(ap:(resultant F (source q T u) 1 s).natDegree<= J+4*s)(ac: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) f*multiplier (decode (localWidth q (T-H)) (v i))) (m i))(ai: ∀ r,∀ l< g r,∀ j,2*o r+3*s<=2*l+j->j<= J+4*s ->
   ((ubo.phi F (x (c r)) (y (c r)) u).coeff j).coeff (2*l)=0)(L:E-> Fibre K)(ak: ∀ r,(localized (x (ex r)) (y (ex r)) f).coeff 0=
   (X:Fibre K)^(er r)*L r)(aj: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) f)
   ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card<= Fintype.card R*H /\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<= T+s*H) /\
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) /\
   ∀ z∉excluded,∀ P:K[X],P.natDegree<= w->evalContact (ubu F z) P=0 ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u;let Q:=resultant F G 1 s;have ag:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI ag u;have an:F.coeff 1≠0:=by rw[<-t,coeff_natDegree];exact leadingCoeff_ne_zero.mpr au.ne_zero
 have ae (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _;rw[aa]
  have p:=u2Y ag hs (x i) (y i) f (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (aa ▸ an) (av i) (ac i)
  simpa only[G,source,resultantOrder] using p
 have al (r:R):OrdGE Q (x (c r)) (y (c r)) (2*o r+3*s):=by
  intro a j small;exact ae (c r) a j (small.trans_le (ah r))
 obtain ⟨excluded,count,safe⟩:=u1O.excluded F q H height
  (fun r:R=> x (c r)) Finset.univ
  (fun r _=> u1O.uAVn F _ _ (af r) (ad r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (c r))))^(2*g r)∣Q:=by
  apply ut1.u5O F G (x (c r)) (y (c r)) (o r) (g r) s J
   t.le Gs ar Gi _ ap (al r) (ai r)
  rintro ⟨a,h⟩;exact af r (by simp[evalXAt,h])
 have aq (j a:ℕ):((Q.coeff j).coeff a).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne;simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h;omega
 refine ⟨excluded,by simpa only[Finset.card_univ] using count,aq,ae,?_⟩
 intro z hz P pd onF load;let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have aw (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  .simp only[n,ite_eq_left h]
   exact urK.fitted (x i) (y i) z P f (decode (width q T) u)
    (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (ac i) (aa ▸ onF) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  .simp[d]
  rcases ao i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  .have ab:g r=b (c r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-ab]
   exact und.uAWl F G (x (c r)) (y (c r)) z P s (g r)
    t.le Gs onF (ad r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  .have ab:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[<-hr,<-ab]
   exact u9N.uATK (x (ex r)) (y (ex r)) z P f (decode (width q T) u)
    (er r) (be r) (L r) (ak r) (aj r) (aa ▸ onF) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ubu G z) P pd
  (urK.uzR w W G Gw z)
 have am:=ueP.uAYC x _ n aw (dG.trans_lt load);exact uxP F G 1 s t.le Gs (by omega) z P onF am
lemma uBXM {w W WF s q T H J:ℕ}(hw:1< w)(hs:1<= s)(x:I↪K)(y:I-> K[X])(c:R-> I)(ex:E-> I)(k m b:I->ℕ)(g:R->ℕ)(f n:E->ℕ)(aj: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\g r=b i)\/(∃ r:E,ex r=i/\f r=b i))(d:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(t:F=∑ e,cC (d e)*ucS e.1)(height:mixed q F<= H)(an:Irreducible F)(o:F.natDegree=1)(aa:contactDeriv F=0)(quartic:(F.coeff 1).natDegree=4)(ab: ∀ i,twOrdGE (localized (x i) (y i) d) (k i))(p: ∀ r,k (c r)=2)(al: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(u:Global K w W s q T)(v:Aux K m k s 1 q T H)(ai:resultant F (source q T u) 1 s≠0)(ak:(resultant F (source q T u) 1 s).natDegree<= J+4*s)(af: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) d*multiplier (decode (localWidth q (T-H)) (v i))) (m i))(ad: ∀ r,∀ l< g r,∀ j,2*m (c r)+3*s<=2*l+j->j<= J+4*s ->
   ((ubo.phi F (x (c r)) (y (c r)) u).coeff j).coeff (2*l)=0)(L:E-> Fibre K)(ah: ∀ r,(localized (x (ex r)) (y (ex r)) d).coeff 0=
   (X:Fibre K)^(n r)*L r)(ae: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) d)
   ((X:Fibre K)^(n r)) (L r) (f r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card<= Fintype.card R*H /\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<= T+s*H) /\
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) /\
   ∀ z∉excluded,∀ P:K[X],P.natDegree<= w->evalContact (ubu F z) P=0 ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 have am:0< w:=by omega
 have ac (r:R):2*m (c r)+3*s<= resultantOrder (m (c r)) (k (c r)) s:=by
  rw[p r];simp only[resultantOrder,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
 have ag (r:R):ordinateHom (x (c r)) (y (c r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (c r))):=by
  have h:=ab (c r);rw[p r] at h
  simpa only[und.top F _ _ quartic.le] using
   u9P.form am (x (c r)) (y (c r)) d F t h o aa quartic.le
 exact uBXL hw hs x y c ex k m b g (fun r=> m (c r)) f n aj
  d F t height an o aa quartic ab ac ag al
  u v ai ak af ad L ah ae
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY)
open ubi ubw ubY ucZ
open BCHKSSubstitutionVanish ukB uwP
open ubx (A ufs uhQ)
open udD (PjZ CjZ BjZ uvj uvi uvh
 uAEe ur6 uqg
 utk uAGT uAGS uAGR uAP3)
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private lemma uDhT {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  {e c a f d b p1 i g p2 j h:R}(h11:p1*e+i*c+g*a=0)(h12:p1*f+i*d+g*b=0)(h21:p2*e+j*c+h*a=0)(h22:p2*f+j*d+h*b=0)(k:c*b+d*a≠0):
  p1*j=p2*i/\p1*h=p2*g:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 have n:i*(c*b+d*a)=p1*(e*b+f*a):=by
  linear_combination b*h11+a*h12-(p1*(e*b+f*a)+g*a*b)*h2
 have o:j*(c*b+d*a)=p2*(e*b+f*a):=by
  linear_combination b*h21+a*h22-(p2*(e*b+f*a)+h*a*b)*h2
 have l:g*(c*b+d*a)=p1*(e*d+f*c):=by
  linear_combination d*h11+c*h12-(p1*(e*d+f*c)+i*c*d)*h2
 have m:h*(c*b+d*a)=p2*(e*d+f*c):=by
  linear_combination d*h21+c*h22-(p2*(e*d+f*c)+j*c*d)*h2
 constructor
 .apply mul_right_cancel₀ k
  calc
   p1*j*(c*b+d*a)=p1*(j*(c*b+d*a)):=by ring
   _=p1*(p2*(e*b+f*a)):=by rw[o]
   _=p2*(p1*(e*b+f*a)):=by ring
   _=p2*(i*(c*b+d*a)):=by rw[<- n]
   _=p2*i*(c*b+d*a):=by ring
 .apply mul_right_cancel₀ k
  calc
   p1*h*(c*b+d*a)=p1*(h*(c*b+d*a)):=by ring
   _=p1*(p2*(e*d+f*c)):=by rw[m]
   _=p2*(p1*(e*d+f*c)):=by ring
   _=p2*(g*(c*b+d*a)):=by rw[<- l]
   _=p2*g*(c*b+d*a):=by ring
private lemma uBbv {R:Type*} [CommRing R] [CharP R 2](g h i d e f a b c:R)(m:g*e*c+d*b*i+a*h*f+i*e*a+f*b*g+c*h*d=0):
  let P:Fin 3->R:=![g,h,i];let C:Fin 3->R:=![d,e,f];let B:Fin 3->R:=![a,b,c]
  ∀ r1 r2 j:Fin 3,
   (C r1*B r2+C r2*B r1)*P j +
   (P r1*B r2+P r2*B r1)*C j +
   (P r1*C r2+P r2*C r1)*B j=0:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero;intro P C B r1 r2 j
 by_cases h12:r1=r2
 .subst h12;simp only[CharTwo.add_self_eq_zero,zero_mul,add_zero]
 .by_cases k:j=r1
  .rw[k]
   linear_combination (P r1*C r1*B r2+P r1*C r2*B r1+P r2*C r1*B r1)*h2
  .by_cases l:j=r2
   .rw[l]
    linear_combination (P r2*C r1*B r2+P r2*C r2*B r1+P r1*C r2*B r2)*h2
   .fin_cases r1<;>fin_cases r2<;>fin_cases j <;>
     try (exfalso;first | exact h12 rfl | exact k rfl | exact l rfl)
    all_goals (dsimp[P,C,B];linear_combination m)
private lemma uBbx {R:Type*} [CommRing R] [CharP R 2](M:Matrix (Fin 3) (Fin 3) R):
  M.det =
   M 0 0*M 1 1*M 2 2+M 0 1*M 1 2*M 2 0+M 0 2*M 1 0*M 2 1 +
   M 2 0*M 1 1*M 0 2+M 2 1*M 1 2*M 0 0+M 2 2*M 1 0*M 0 1:=by rw[Matrix.det_fin_three];have h2:(2:R)=0:=CharTwo.two_eq_zero;linear_combination -(M 0 0*M 1 2*M 2 1+M 0 1*M 1 0*M 2 2+M 0 2*M 1 1*M 2 0)*h2
private lemma uCaI (D:ubN)(l:2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i):
  ∃ j:Fin 3,D.Cj j*D.Bj 2+D.Cj 2*D.Bj j≠0:=by
 by_contra! h
 have f:D.Bj 2≠0\/D.Cj 2≠0:=by
  by_contra! hall
  apply D.ucc
  unfold ubN.gj
  rw[hall.1,hall.2,Polynomial.zero_comp,mul_zero,add_zero]
 let g:=EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
 have a:g≠0:=by
  intro q
  have e:=EuclideanDomain.gcd_eq_zero_iff.mp q
  exact f.elim (fun x=> x e.1) (fun x=> x e.2)
 obtain ⟨c,hc⟩:=EuclideanDomain.gcd_dvd_left (D.Bj 2) (D.Cj 2)
 obtain ⟨b,hb⟩:=EuclideanDomain.gcd_dvd_right (D.Bj 2) (D.Cj 2)
 have ne:c≠0\/b≠0:=by
  rcases f with hB|hC
  .left;intro z;exact hB (by rw[hc,z,mul_zero])
  .right;intro z;exact hC (by rw[hb,z,mul_zero])
 have m: ∀ d:K[X],d∣c→d∣b->IsUnit d:=by
  intro d dc db
  have o:g*d∣D.Bj 2:=by rw[hc];exact mul_dvd_mul_left g dc
  have p:g*d∣D.Cj 2:=by rw[hb];exact mul_dvd_mul_left g db
  obtain ⟨v,hv⟩:=EuclideanDomain.dvd_gcd o p
  exact isUnit_iff_exists_inv.mpr ⟨v,mul_left_cancel₀ a (by
   calc
    g*(d*v)=g*d*v:=by ring
    _=g:=hv.symm
    _=g*1:=(mul_one g).symm)⟩
 have n: ∀ j:Fin 3,c*D.Cj j+b*D.Bj j=0:=by
  intro j
  apply mul_left_cancel₀ a
  rw[mul_zero]
  calc
   _=(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
   _=D.Cj j*D.Bj 2+D.Cj 2*D.Bj j:=by rw[<-hc,<-hb];ring
   _=0:=h j
 exact uzq.uAng D l ne m n
private lemma uBhq {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(b:wYZ q f.F<=1902):
  ∀ e:KerDIdx wY f.WF 1,(f.fc e).natDegree<=1902:=by
 intro e
 by_cases a:f.fc e=0
 .simp[a]
 have h:=uAAP (by decide:0< wY) f.fc
  (show wYZ q (∑ e,cC (f.fc e)*ucS e.1)<=1902 by rw[<-f.eq];exact b) e a
 omega
lemma uDHL {u₀ u₁:I-> K} {q:ℕ}(hq:q=1\/q=2)(f:Model u₀ u₁ q)(ah:wYZ q f.F<=1902)(S:Finset K)(P:K-> K[X])(Az:K-> Finset I)(d: ∀ z∈S,NativeAt f z (P z) (Az z))(an:3*f.WF-8*wY+1<2*(∑ i:I,ubN.detOrd (f.k i)))(ab: ∃ (z:K)(hz:z∈S),2*(d z hz).D.W_F-6*wY+2<∑ i∈(d z hz).D.Az,2*(d z hz).D.k i)(pd: ∀ z∈S,(P z).natDegree<= wY)(ad: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(ai: ∀ z∈S,ufs u₀ u₁ (Az z)):
  ∃ E:Finset K,E.card<=20000000000*q /\
   ∀ z (hz:z∈S),z∉E -> ¬EscapeUZero (d z hz).D:=by
 classical
 let m:Matrix (Fin 3) (Fin 3) (K[X][X]):=Matrix.of fun j c=>
  match c with
  | ⟨0,_⟩=> PjZ f.fc j
  | ⟨1,_⟩=> CjZ f.fc j
  | ⟨2,_⟩=> BjZ f.fc j
 have l:=uBhq f ah
 have aa (z:K) (hz:z∈S) (j:Fin 3):=
  map_PjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have w (z:K) (hz:z∈S) (j:Fin 3):=
  map_CjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have t (z:K) (hz:z∈S) (j:Fin 3):=
  map_BjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have af (z:K) (hz:z∈S):m.det.map (evalRingHom z)=(d z hz).D.detM:=by
  rw[<-Polynomial.coe_mapRingHom,RingHom.map_det (mapRingHom (evalRingHom z)) m];unfold ubN.detM ubN.coeffMat;congr 1;apply Matrix.ext;intro i j
  fin_cases j
  .exact aa z hz i
  .exact w z hz i
  .exact t z hz i
 have ac (z:K) (hz:z∈S):(d z hz).D.detM=0:=by
  apply uzq.det_excess;rwa[(d z hz).weight,(d z hz).orders]
 by_cases det:m.det≠0
 .have cap (a:ℕ):(m.det.coeff a).natDegree<=3*1902:=by
   rw[Matrix.det_apply,finsetSum_coeff];refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
   dsimp only[Function.comp_apply]
   have sm (v:ℤˣ) (p:K[X][X]):((v•p).coeff a).natDegree<=(p.coeff a).natDegree:=by
    rw[Units.smul_def];rcases Int.units_eq_one_or v with rfl|rfl<;>simp
   refine (sm _ _).trans ?_;refine (uAEe Finset.univ (fun i=> m (σ i) i) 1902 (fun i _ b=> ?_) a).trans (by simp)
   dsimp only[m,Matrix.of_apply]
   fin_cases i
   .exact uvj f.fc l _ b
   .exact uvi f.fc l _ b
   .exact uvh f.fc l _ b
  have aj:=uqg m.det det cap S
  have ag:(S.filter fun z=> m.det.map (evalRingHom z)=0)=S:=by
   ext z;simp only[Finset.mem_filter,and_iff_left_iff_imp];intro hz;exact (af z hz).trans (ac z hz)
  rw[ag] at aj;exact ⟨S,by omega,fun z hz hn=> (hn hz).elim⟩
 have ae:m.det=0:=by simpa using det
 obtain ⟨z₀,hz₀,rep⟩:=ab;obtain ⟨r₁,minor⟩:=uCaI (d z₀ hz₀).D rep;let g:=CjZ f.fc r₁*BjZ f.fc 2+CjZ f.fc 2*BjZ f.fc r₁;let r:=PjZ f.fc r₁*BjZ f.fc 2+PjZ f.fc 2*BjZ f.fc r₁;let o:=PjZ f.fc r₁*CjZ f.fc 2+PjZ f.fc 2*CjZ f.fc r₁
 have x (z:K) (hz:z∈S):g.map (evalRingHom z)=
   (d z hz).D.Cj r₁*(d z hz).D.Bj 2+(d z hz).D.Cj 2*(d z hz).D.Bj r₁:=by
  simp only[g,Polynomial.map_add,Polynomial.map_mul,w z hz,t z hz]
 have pn:g≠0:=by
  intro z;have e:=x z₀ hz₀;rw[z,Polynomial.map_zero] at e;exact minor e.symm
 have pb (i:ℕ):(g.coeff i).natDegree<=2*1902:=by
  unfold g;rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvi f.fc l r₁) (uvh f.fc l 2) i)
   (ur6 (uvi f.fc l 2) (uvh f.fc l r₁) i))
 have cb (i:ℕ):(r.coeff i).natDegree<=2*1902:=by
  unfold r;rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvj f.fc l r₁) (uvh f.fc l 2) i)
   (ur6 (uvj f.fc l 2) (uvh f.fc l r₁) i))
 have bb (i:ℕ):(o.coeff i).natDegree<=2*1902:=by
  unfold o;rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvj f.fc l r₁) (uvi f.fc l 2) i)
   (ur6 (uvj f.fc l 2) (uvi f.fc l r₁) i))
 have am (j:Fin 3):g*PjZ f.fc j+r*CjZ f.fc j+o*BjZ f.fc j=0:=by
  have sum:=uBbx m;rw[ae] at sum
  have h:=uBbv
   (PjZ f.fc 0) (PjZ f.fc 1) (PjZ f.fc 2)
   (CjZ f.fc 0) (CjZ f.fc 1) (CjZ f.fc 2)
   (BjZ f.fc 0) (BjZ f.fc 1) (BjZ f.fc 2) (by simpa [m] using sum.symm) r₁ 2
  have pe (i:Fin 3):(![PjZ f.fc 0,PjZ f.fc 1,PjZ f.fc 2]:Fin 3->_) i=PjZ f.fc i:=by
   fin_cases i<;>rfl
  have ce (i:Fin 3):(![CjZ f.fc 0,CjZ f.fc 1,CjZ f.fc 2]:Fin 3->_) i=CjZ f.fc i:=by
   fin_cases i<;>rfl
  have be (i:Fin 3):(![BjZ f.fc 0,BjZ f.fc 1,BjZ f.fc 2]:Fin 3->_) i=BjZ f.fc i:=by
   fin_cases i<;>rfl
  simpa [g,r,o,pe,ce,be] using h j
 let Q:=utk g r o;let E₀:=S.filter fun z=> g.map (evalRingHom z)=0
 let y:=S.filter fun z=> triEval Q z (P z)=0
 have ep:E₀.card<=2*1902:=uqg g pn pb S;have qp:1<= q:=by omega
 have ak:=ubx.un4 u₀ u₁ q qp Q 1 (2*1902)
  (uAGT pn) (uAGS g r o) (uAGR pb cb bb)
  y P Az (fun z hz=> pd z (Finset.mem_filter.mp hz).1)
  (fun z hz=> (Finset.mem_filter.mp hz).2)
  (fun z hz=> (d z (Finset.mem_filter.mp hz).1).fitSet ▸ (d z (Finset.mem_filter.mp hz).1).D.hAz_card)
  (fun z hz=> ad z (Finset.mem_filter.mp hz).1)
  (fun z hz=> ai z (Finset.mem_filter.mp hz).1)
 have fee:max ((2*1902:ℕ):ℚ) (uhQ q 1 (2*1902))<=((q*19999990000:ℕ):ℚ):=by
  rcases hq with rfl|rfl<;>decide +kernel
 have ec:=(Nat.cast_le (α:=ℚ)).mp (ak.trans fee);refine ⟨E₀∪y,(Finset.card_union_le _ _).trans (by omega),?_⟩
 intro z hz out es;obtain ⟨p,c,b,pne,_,s,zero⟩:=es
 have al:g.map (evalRingHom z)≠0:=fun h=>
  out (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩))
 apply out;apply Finset.mem_union_right E₀;apply Finset.mem_filter.mpr;refine ⟨hz,?_⟩;change triEval (utk g r o) z (P z)=0;rw[uAP3]
 have ms (j:Fin 3):g.map (evalRingHom z)*(d z hz).D.Pj j+
   r.map (evalRingHom z)*(d z hz).D.Cj j+o.map (evalRingHom z)*(d z hz).D.Bj j=0:=by
  have h:=congrArg (Polynomial.map (evalRingHom z)) (am j);simpa only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_zero,aa z hz,w z hz,t z hz] using h
 have ⟨cp,bp⟩:=uDhT (ms r₁) (ms 2) (s r₁) (s 2)
  (by rwa[x z hz] at al)
 have n:p.comp (X^2)≠0:=fun e=> pne ((uhb _).mp e)
 apply mul_left_cancel₀ n;rw[mul_zero]
 have c2:(g.map (evalRingHom z)).comp (X^2)*c.comp (X^2)=
   p.comp (X^2)*(r.map (evalRingHom z)).comp (X^2):=by
  rw[<-mul_comp,<-mul_comp,cp]
 have b2:(g.map (evalRingHom z)).comp (X^2)*b.comp (X^2)=
   p.comp (X^2)*(o.map (evalRingHom z)).comp (X^2):=by
  rw[<-mul_comp,<-mul_comp,bp]
 have e:p.comp (X^2)*P z+b.comp (X^2)+X*c.comp (X^2)=0:=by
  rw[<-(d z hz).message];exact zero
 linear_combination (g.map (evalRingHom z)).comp (X^2)*e-b2-X*c2
lemma uATU (D:ubN)(upper:D.W_F<5872020)(b:udD.G_val D.W_F D.k D.Az<83301):
  2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i:=by
 have g:=udD.uDg0 D.W_F D.k D.Az;have h:=D.hWF_lo;have a:=D.hAz_card;change 1476660<= D.Az.card at a;rw[Finset.sum_sub_distrib,Finset.sum_const] at g;simp only[nsmul_eq_mul,Nat.cast_id,mul_one] at g
 have cast:((∑ i∈D.Az,2*D.k i:ℕ):ℤ)=∑ i∈D.Az,2*(D.k i:ℤ):=by
  push_cast
  rfl
 rw[<-cast] at g;norm_num[wY] at h g ⊢;omega
lemma uDHM {u₀ u₁:I-> K} {q:ℕ}(j:q=1\/q=2)(f:Model u₀ u₁ q)(e:wYZ q f.F<=1902)(upper:f.WF<5872020)(S:Finset K)(P:K-> K[X])(Az:K-> Finset I)(d: ∀ z∈S,NativeAt f z (P z) (Az z))(b:3*f.WF-8*wY+1<2*(∑ i:I,ubN.detOrd (f.k i)))(h: ∀ z∈S,udD.G_val f.WF f.k (Az z)<83301)(l: ∀ z∈S,(P z).natDegree<= wY)(c: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(g: ∀ z∈S,ufs u₀ u₁ (Az z)):
  ∃ E:Finset K,E.card<=20000000000*q /\
   ∀ z (hz:z∈S),z∉E -> ¬EscapeUZero (d z hz).D:=by by_cases a:S.Nonempty;{obtain ⟨z,hz⟩:=a;refine uDHL j f e S P Az d b ?_ l c g;refine ⟨z,hz,?_⟩;apply uATU;{rw[(d z hz).weight];exact upper};{rw[(d z hz).weight,(d z hz).orders,(d z hz).fitSet];exact h z hz}};{exact ⟨∅,by simp,fun z hz _=> (a ⟨z,hz⟩).elim⟩}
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
abbrev escapeReserve (q:ℕ):=20000000000*q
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
noncomputable def regular {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2/\¬ exceptional f i
noncomputable def three {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q):Finset I:=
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
noncomputable def exceptionalCount {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 count f.k 2-(regular f).card
noncomputable def nativeExceptional (D:ubN):ℕ:=
 (Finset.univ.filter fun i:I=> D.k i=2 /\
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card
lemma uss {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}(d:NativeAt f z P Az):
  exceptionalCount f=nativeExceptional d.D:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have a:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by
  unfold B regular;rw[Finset.filter_filter]
 have e:(B.filter (exceptional f)).card=nativeExceptional d.D:=by
  unfold nativeExceptional;apply congrArg Finset.card;ext i;simp only[B,Finset.mem_filter,Finset.mem_univ,true_and,d.orders,d.slopeFibre]
 rw[s,e] at a;change B.card-(regular f).card=nativeExceptional d.D;omega
end ProximityPrize.SubmissionBinaryLower.ucu
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
open Polynomial
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
omit [CharP F 2] [PerfectRing F 2] in
lemma cap_add {u v:E} {m:ℤ}(a:u≠0->deg u<=m)(b:v≠0->deg v<=m)(n:u+v≠0):
  deg (u+v)<=m:=by by_cases un:u=0;{rw[un,zero_add] at n ⊢;exact b n};by_cases c:v=0;{rw[c,add_zero] at n ⊢;exact a n};exact (ukm n).trans (max_le (a un) (b c))
omit [PerfectRing F 2] in
private lemma uiX (g M m l:E)(k:ℕ)(a:M=l+(m^k)^4):
  (g+m^k)^4=(g^4+M)+l:=by rw[show (g+m^k)^4=g^4+(m^k)^4 from add_pow_char_pow _ _ 2 2,a];rw[add_assoc,add_comm l,add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma g_degree {g M m l:E} {s:ℤ}(s0:0<=s)(f:deg l<8)(e:M=l+m^8)(source:deg (g^4+M)<=s)(n: ∂ g≠0):4*deg (∂ g)<=s:=by
 let v:=g+m^2;have a:v^4=(g^4+M)+l:=uiX g M m l 2 (by rw[e,<-pow_mul])
 have d: ∂ v = ∂ g:=by unfold v;rw[ufR,uhJ,add_zero]
 have b:v≠0:=by
  intro h;apply n;rw[<-d,h];exact (uh9 _).mpr ⟨0,by simp⟩
 have le:=ukm (a ▸ pow_ne_zero 4 b);rw[<-a,udA b] at le;have c:=ujh v (d ▸ n);rw[d] at c;omega
lemma uDAI (R T ν:E)(n:ℤ)(b:T≠0)(g: ∂ ν≠0->deg (∂ ν)<=0)(l:4*deg T<=n)(j:R+ν*T=0\/4*deg (R+ν*T)<=n)(c: ∂ (R*T)≠0):
  2*deg (∂ (R*T))<=n:=by
 have f: ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2:=by
  have h:R*T=(R+ν*T)*T+ν*T^2:=by
   linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
  rw[h,ufR,ugO ν,uhJ,mul_zero,add_zero]
 rw[f] at c ⊢
 suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2)<=n/2 by omega
 refine cap_add ?_ ?_ c
 .intro a
  have d:R+ν*T≠0:=by
   intro e;apply a;exact (uh9 _).mpr ⟨0,by rw[e,zero_mul];simp⟩
  have i:=ujh _ a;rw[uc8 d b] at i;have cap:=j.resolve_left d;omega
 .intro z
  have a:=left_ne_zero_of_mul z;rw[uc8 a (pow_ne_zero 2 b),udA b];have k:=g a;omega
lemma uAki (R T ν:E)(n:ℤ)(b:T≠0)(g: ∂ ν≠0->deg (∂ ν)<=0)(l:4*deg T<=n)(j:R+ν*T=0\/4*deg (R+ν*T)<=n)(c: ∂ (R*T)≠0):
  2*deg (∂ (R*T))<=n/2+2*deg T:=by
 have f: ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2:=by
  have h:R*T=(R+ν*T)*T+ν*T^2:=by
   linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
  rw[h,ufR,ugO ν,uhJ,mul_zero,add_zero]
 rw[f] at c ⊢
 suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2)<=(n/2+2*deg T)/2 by omega
 refine cap_add ?_ ?_ c
 .intro a
  have d:R+ν*T≠0:=by
   intro e;apply a;exact (uh9 _).mpr ⟨0,by rw[e,zero_mul];simp⟩
  have i:=ujh _ a;rw[uc8 d b] at i;have cap:=j.resolve_left d;omega
 .intro z
  have a:=left_ne_zero_of_mul z;rw[uc8 a (pow_ne_zero 2 b),udA b];have k:=g a;omega
lemma uBOO (R T ν U:E)(n:ℤ)(c:T≠0)(o:4*deg T<=n)(l:R+ν*T=0\/4*deg (R+ν*T)<=n)(e: ∃ h:E,deg (ν+h^4)<4)(k:R/T=U^2)(a: ∂ U≠0):
  8*deg (T*∂ U)<=n+4*deg T:=by
 obtain ⟨h,hh⟩:=e;let V:=U+h^2;have d: ∂ V = ∂ U:=by unfold V;rw[ufR,uhJ,add_zero]
 have g:V≠0:=by
  intro z;apply a;rw[<-d,z];exact (uh9 _).mpr ⟨0,by simp⟩
 have e:2*deg V<=max 3 ((n-4*deg T)/4):=by
  have m:V^2=(R+ν*T)/T+(ν+h^4):=by
   unfold V;rw[add_pow_char _ _ 2,<-pow_mul,add_div,k,mul_div_cancel_right₀ _ c];rw[add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have f:=pow_ne_zero 2 g
  have b:deg (V^2)<=max 3 ((n-4*deg T)/4):=by
   rw[m] at f ⊢;refine cap_add ?_ (fun _=> by omega) f
   intro x;have i:R+ν*T≠0:=fun z=> x (by rw[z,zero_div])
   rw[ufz i c];have lo:=l.resolve_left i;omega
  rw[udA g] at b;exact b
 have j:=ujh V (d ▸ a);rw[d] at j;rw[uc8 c a];omega
inductive Route where
 | product
 | quotient
 | even
 | fourth
 | eighth52
 | root41
 | tilt41
 | logarithm
def Route.cap (t:Route)(n u a:ℤ):ℤ:=
 match t with
 | .product=> n/2
 | .quotient=> u
 | .even=> n/4
 | .root41=> u+3
 | .tilt41=> n/4
 | .fourth=> n/2+7
 | .eighth52=> a
 | _=> 0
def Route.point (t:Route)(G J W R T v:ℤ):Prop:=
 match t with
 | .product=> R+T-(R+T)%2<=v
 | .quotient=> (R+T)%2=0/\G-G%2<=v
 | .even=> W%2=0/\(R+T)%2=0/\G%2=0/\J%2=0/\∃ U:ℤ,2*U=R-T/\T+U-U%2<= v
 | .fourth=> W%2=0/\(R+T)%2=0/\(R-T)%4=0/\R+T-(R-T)%8<=v/\G%4=0/\(W-2*R)%4=0/\(G+J-2*R)%4=0
 | .eighth52=> W%2=0/\(R+T)%2=0/\(R-T)%4=0/\(R-T)%8=0/\G%4=0/\(W-2*R)%4=0/\(G+J-2*R)%4=0
 | .root41=> W%2=0/\(R-T)%4=0/\G%2=0/\G-G%4<=v
 | .tilt41=> W%2=0/\(R-T)%4=0/\G%4=0 /\
   ∃ ξ ψ:ℤ,2*ξ=W-2*R/\2*ψ=G+J-2*R /\
    T-ψ%2<= v/\T+ξ-ξ%2-ψ<= v
 | .logarithm=> G%2=0/\W-W%2-J-G<=v /\ -(J%2)<=v
lemma flat_order {v:E}(a:v≠0)(d: ∂ v=0)(x:F):
  ord x v % 2=0:=by
 by_contra b
 exact (uq2 x a (by omega)).1 d
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial udk
open scoped BigOperators Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
lemma uBVG {d e:F[X]}(a:e≠0) [PerfectRing F 2]:
  rationalDerivative (ι d/ι e)=0↔(d*e).derivative=0:=by
 have m (p:F[X]) (pn:p≠0):ι p≠0:=fun z=> pn
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 rw[uv8 _ _ (m _ a)];constructor
 .intro h
  by_contra! z
  exact div_ne_zero (m _ z) (pow_ne_zero 2 (m _ a)) h
 .intro z
  rw[z,map_zero,zero_div]
lemma uAtG {d e:F[X]}(b:IsCoprime d e):
  (d*e).derivative=0↔d.derivative=0/\e.derivative=0:=by
 constructor
 .intro h
  have a (f g:F[X]) (c:IsCoprime f g) (z:(f*g).derivative=0):f.derivative=0:=by
   rw[derivative_mul] at z
   have j:f∣f.derivative*g:=by
    refine ⟨-g.derivative,?_⟩;linear_combination z
   have d:=c.dvd_of_dvd_mul_right j
   by_cases i:f.natDegree=0
   .exact derivative_of_natDegree_zero i
   .by_contra! non
    exact (not_le_of_gt (natDegree_derivative_lt i)) (natDegree_le_of_dvd d non)
  exact ⟨a _ _ b h,a _ _ b.symm (by rwa[mul_comm])⟩
 .rintro ⟨hd,he⟩
  simp[derivative_mul,hd,he]
lemma uBVC [IsAlgClosed F](d e:F[X])(f:d≠0)(g:e≠0)(c:(d*e).derivative≠0):
  d.natDegree<=d.roots.toFinset.card+(d*e).derivative.natDegree:=by
 let roots:=d.roots.toFinset
 have a (x:F) (_:x∈roots):d.rootMultiplicity x<=(d*e).derivative.rootMultiplicity x+1:=by
  have lo:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (d*e) x c;rw[rootMultiplicity_mul (mul_ne_zero f g)] at lo;omega
 have s:=Finset.sum_le_sum (s:=roots) a
 rw[Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,
  ujo d roots Finset.Subset.rfl] at s
 have b:=uj9 (d*e).derivative roots;change d.natDegree<= roots.card+_;omega
lemma uASE (j:ℕ)(M a b d e c:F[X])(i:0< a.natDegree/\a.natDegree<2^j)(v:e≠0)(w:b.derivative.natDegree<=0)(q:M=a+b^(2^j))(source:c=M*e^(2^j)+d^(2^j)):
  (d*e).derivative.natDegree<= e.natDegree+c.natDegree/(2^j):=by
 let P:=d+b*e;have l:0<(2:ℕ)^j:=by positivity
 have lo:a≠0:=fun z=> (Nat.ne_of_gt i.1) (by rw[z,natDegree_zero])
 have o:(a*e^(2^j)).natDegree=a.natDegree+2^j*e.natDegree:=by
  rw[natDegree_mul lo (pow_ne_zero _ v),natDegree_pow]
 have re:c=a*e^(2^j)+P^(2^j):=by
  rw[source,q];unfold P;rw[add_pow_char_pow _ _ 2 j,mul_pow];ring
 have g:2^j*P.natDegree<= c.natDegree/\2^j*e.natDegree<= c.natDegree:=by
  have g:=natDegree_pow P (2^j)
  have ne:(a*e^(2^j)).natDegree≠(P^(2^j)).natDegree:=by
   intro k;have m:=congrArg (fun n:ℕ=> n%(2^j)) k
   rw[o,g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.2,Nat.mul_mod_right] at m;exact (Nat.ne_of_gt i.1) m
  rw[re,<- g]
  by_cases p:(P^(2^j)).natDegree<(a*e^(2^j)).natDegree
  .rw[natDegree_add_eq_left_of_natDegree_lt p]
   omega
  .have lt:(a*e^(2^j)).natDegree<(P^(2^j)).natDegree:=by omega
   rw[natDegree_add_eq_right_of_natDegree_lt lt];omega
 have y:P.natDegree<= c.natDegree/(2^j):=(Nat.le_div_iff_mul_le l).mpr (by simpa only[mul_comm] using g.1)
 have x:e.natDegree<= c.natDegree/(2^j):=(Nat.le_div_iff_mul_le l).mpr (by simpa only[mul_comm] using g.2)
 have k:(d*e).derivative=b.derivative*e^2+(P*e).derivative:=by
  have r:P*e=d*e+b*e^2:=by unfold P;ring
  rw[r,derivative_add,derivative_mul (f:=b),uc9,mul_zero,add_zero];linear_combination -CharTwo.two_eq_zero (R:=F[X])*b.derivative*e^2
 have h:(b.derivative*e^2).natDegree<=2*e.natDegree:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have t:(P*e).derivative.natDegree<= P.natDegree+e.natDegree:=
  (natDegree_derivative_le (P*e)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have s:=natDegree_add_le (b.derivative*e^2) (P*e).derivative;rw[<-k] at s;omega
section Native
open ubY ucP ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
lemma uA3M [PerfectRing F 2](j:ℕ)(w:0< j)(M:F[X])(i: ∀ n:ℕ,M.coeff n≠0 -> ∃ j:ℕ,n=2^j)(lc:M.coeff 1≠0):
  ∃ low high:F[X],0< low.natDegree/\low.natDegree<2^j/\high.derivative.natDegree<=0 /\
   M=low+high^(2^j):=by
 have g:0<(2:ℕ)^j:=by positivity
 have x:1<(2:ℕ)^j:=Nat.one_lt_pow (Nat.ne_of_gt w) (by decide)
 let c:=M.support.filter (fun n=> n<2^j)
 let d:=M.support.filter (fun n=> 2^j<= n)
 let co (n:ℕ):=((frobeniusEquiv F 2).symm^[j]) (M.coeff n);let low:=∑ n∈c,monomial n (M.coeff n);let high:=∑ n∈d,monomial (n/(2^j)) (co n)
 have f (n:ℕ) (hn:n∈d): ∃ k:ℕ,n=2^j*2^k:=by
  change n∈M.support.filter (fun n=> 2^j<= n) at hn
  obtain ⟨hn,ge⟩:=Finset.mem_filter.mp hn;obtain ⟨k,nform⟩:=i n (mem_support_iff.mp hn)
  have aa:j<= k:=by
   by_contra! c
   rw[nform] at ge;exact (not_le_of_gt (pow_lt_pow_right₀ (by decide:1<(2:ℕ)) c)) ge
  exact ⟨k-j,by rw[nform,<- pow_add,show j+(k-j)=k by omega]⟩
 have y:low.natDegree<=2^j-1:=by
  unfold low;apply natDegree_sum_le_of_forall_le;intro n hn;change n∈M.support.filter (fun n=> n<2^j) at hn
  have lt:=(Finset.mem_filter.mp hn).2;exact (natDegree_monomial_le _).trans (by omega)
 have q:1∈c:=by
  change 1∈M.support.filter (fun n=> n<2^j)
  exact Finset.mem_filter.mpr ⟨mem_support_iff.mpr lc,x⟩
 have o:low.coeff 1=M.coeff 1:=by
  unfold low;rw[finsetSum_coeff,Finset.sum_eq_single 1]
  .rw[coeff_monomial,Finsupp.single_eq_same]
  .intro n _ hn
   rw[coeff_monomial,Finsupp.single_eq_of_ne hn.symm]
  .exact fun h=> (h q).elim
 have r:0< low.natDegree:=by
  by_contra! ld
  have e:=natDegree_le_iff_coeff_eq_zero.mp ld 1 (by decide)
  exact lc (o.symm.trans e)
 have p:high.derivative.natDegree<=0:=by
  unfold high;rw[map_sum];apply natDegree_sum_le_of_forall_le;intro n hn;obtain ⟨k,rfl⟩:=f n hn;rw[Nat.mul_div_cancel_left _ g,derivative_monomial]
  by_cases h:k=0
  .subst k
   exact natDegree_monomial_le _
  .have t:2∣2^k:=by
    simpa only[pow_one] using (pow_dvd_pow (2:ℕ) (Nat.pos_of_ne_zero h))
   have z:((2^k:ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr t;simp[z]
 have v:high^(2^j)=∑ n∈d,monomial n (M.coeff n):=by
  unfold high;rw[sum_pow_char_pow];apply Finset.sum_congr rfl;intro n hn;obtain ⟨k,hk⟩:=f n hn
  have l:(co n)^2^j=M.coeff n:=
   iterate_frobeniusEquiv_symm_pow_p_pow F 2 (M.coeff n) j
  have ex:n/(2^j)*2^j=n:=by
   rw[hk,Nat.mul_div_cancel_left _ g];ring
  rw[monomial_pow,ex,l]
 have s:Disjoint c d:=Finset.disjoint_left.mpr (fun n a b=> by
  change n∈M.support.filter (fun n=> n<2^j) at a
  change n∈M.support.filter (fun n=> 2^j<= n) at b
  have lo:=(Finset.mem_filter.mp a).2;have hi:=(Finset.mem_filter.mp b).2;omega)
 have m:c∪d=M.support:=by
  ext n;simp only[c,d,Finset.mem_union,Finset.mem_filter];constructor
  .rintro (⟨h,_⟩|⟨h,_⟩)<;>exact h
  .intro h
   by_cases lo:n<2^j
   .exact Or.inl ⟨h,lo⟩
   .exact Or.inr ⟨h,by omega⟩
 refine ⟨low,high,r,by omega,p,?_⟩
 rw[v];unfold low;rw[<- Finset.sum_union s,m];exact M.sum_monomial_eq.symm
lemma uA9n: ∃ low high:K[X],
  0< low.natDegree/\low.natDegree<8/\high.derivative.natDegree<=0/\Ndom=low+high^8:=by obtain ⟨linearized,lc⟩:=uzT 21 le_rfl;rw[upX] at linearized lc;exact uA3M 3 (by decide) Ndom linearized lc
lemma usP (j:ℕ)(a:0< j): ∃ low high:K[X],
  0< low.natDegree/\low.natDegree<2^j/\high.derivative.natDegree<=0/\Ndom=low+high^(2^j):=by obtain ⟨linearized,lc⟩:=uzT 21 le_rfl;rw[upX] at linearized lc;exact uA3M j a Ndom linearized lc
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
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
lemma ext_deriv {v:E} {m:ℤ}(h: ∂ v≠0->deg (∂ v)<=m)(n: ∂ (ext v)≠0):deg (∂ (ext v))<=m:=by rw[uh8] at n ⊢;have a:=(_root_.map_ne_zero ext).mp n;rw[uec jK _ a];exact h a
private lemma muldeg (u v:K[X]):(u*v).natDegree<=u.natDegree+v.natDegree:=natDegree_mul_le
private lemma adddeg (u v:K[X]):(u+v).natDegree<=max u.natDegree v.natDegree:=natDegree_add_le _ _
lemma nu_low {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(n: ∂ (planeMap A.nu)≠0):deg (∂ (planeMap A.nu))<=0:=by
 obtain ⟨l,m,_,low,_,split⟩:=uA9n;let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have d:P.natDegree<=2:=by
  have r:=muldeg (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=adddeg (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2);have e:=muldeg ((C A.eta)^2) ((Polynomial.X:K[X])^2);simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e;exact r.trans (h.trans (max_le (by decide) e))
 have a:(planeMap A.nu)^4+planeMap Ndom=planeMap P:=by
  have q:A.nu^4+Ndom=P:=by
   have h:Ndom=A.nu^4+P:=A.loc;rw[h,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw[<-map_pow,<-map_add,q]
 have spl:planeMap Ndom=planeMap l+(planeMap m)^8:=by rw[split,map_add,map_pow]
 have lo:deg (planeMap l)<8:=by rw[spatialDegree_algebraMap];omega
 have b:deg ((planeMap A.nu)^4+planeMap Ndom)<=2:=by
  rw[a,spatialDegree_algebraMap];exact_mod_cast d
 have c:=g_degree (by decide:(0:ℤ)<=2) lo spl b n
 omega
lemma uABQ {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^4)<4:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 4 (by decide)
 change l.natDegree<16 at bound;change Ndom=l+m^16 at split;let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have d:P.natDegree<=2:=by
  have r:=muldeg (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=adddeg (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2);have e:=muldeg ((C A.eta)^2) ((Polynomial.X:K[X])^2);simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e;exact r.trans (h.trans (max_le (by decide) e))
 have a:(A.nu+m^4)^4=l+P:=by
  have h:Ndom=A.nu^4+P:=A.loc;rw[show (A.nu+m^4)^4=A.nu^4+(m^4)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul];rw[split] at h;linear_combination -h+((m^16)-P)*CharTwo.two_eq_zero (R:=K[X])
 have c:(A.nu+m^4).natDegree<4:=by
  have b:=natDegree_add_le l P;rw[<- a,natDegree_pow] at b;omega
 refine ⟨ext (planeMap m),?_⟩;rw[<-map_pow,<-map_add,<-map_pow,<-map_add]
 by_cases z:A.nu+m^4=0
 .rw[z,map_zero,map_zero]
  simp[spatialDegree]
 rw[uec jK _ (nz _ z),spatialDegree_algebraMap];exact_mod_cast c
lemma uAVp {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^8)<8:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 5 (by decide)
 change l.natDegree<32 at bound;change Ndom=l+m^32 at split;let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have d:P.natDegree<=2:=by
  have r:=muldeg (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=adddeg (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2);have e:=muldeg ((C A.eta)^2) ((Polynomial.X:K[X])^2);simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e;exact r.trans (h.trans (max_le (by decide) e))
 have a:(A.nu+m^8)^4=l+P:=by
  have h:Ndom=A.nu^4+P:=A.loc;rw[show (A.nu+m^8)^4=A.nu^4+(m^8)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul];rw[split] at h;linear_combination -h+((m^32)-P)*CharTwo.two_eq_zero (R:=K[X])
 have c:(A.nu+m^8).natDegree<8:=by
  have b:=natDegree_add_le l P;rw[<- a,natDegree_pow] at b;omega
 refine ⟨ext (planeMap m),?_⟩;rw[<-map_pow,<-map_add,<-map_pow,<-map_add]
 by_cases z:A.nu+m^8=0
 .rw[z,map_zero,map_zero]
  simp[spatialDegree]
 rw[uec jK _ (nz _ z),spatialDegree_algebraMap];exact_mod_cast c
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
