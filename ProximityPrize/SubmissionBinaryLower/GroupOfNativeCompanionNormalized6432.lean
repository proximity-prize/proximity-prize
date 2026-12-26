import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430

set_option Elab.async false

set_option linter.all false

section UnitGroupOfGradedShearCapture6407
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402Cofactor
open B6407HomogeneousShear hiding grade
open scoped BigOperators Classical
set_option maxHeartbeats 1800000
abbrev DiagonalSlots (w W s q T d:ℕ) :=
 {i:Slots w W s q T // grade i.1.val=d}
variable {K:Type*} [Field K]
noncomputable def extend (w W s q T d:ℕ) :
  (DiagonalSlots w W s q T d→ K)→ₗ[K](Slots w W s q T→ K) where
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
  (Slots w W s q T→ K)→ₗ[K](DiagonalSlots w W s q T d→ K) where
 toFun u i:=u i.val
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
theorem restrict_extend (w W s q T d:ℕ) (u:DiagonalSlots w W s q T d→ K) :
  restrict w W s q T d (extend w W s q T d u)=u:=by
 funext ⟨i,hi⟩
 change (if h:grade i.1.val=d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩
 rw[dif_pos hi]
private theorem decode_zero {w W s q T d:ℕ} (u:DiagonalSlots w W s q T d→ K)
  (e:KerDIdx w W s) (h:¬grade e.val=d) :
  decode (width q T) (extend w W s q T d u) e=0:=by
 unfold decode
 have ex:(fun t:Fin (width q T e) => extend w W s q T d u ⟨e,t⟩)=0:=by
  funext i
  change (if hi:grade e.val=d then u ⟨⟨e,i⟩,hi⟩ else 0)=0
  rw[dif_neg h]
 rw[ex,map_zero]
 rfl
private theorem basis_diagonal {R:Type*} [CommRing R] (e:ℕ×ℕ×ℕ×ℕ) (hr:e.2.1<2) :
  Homogeneous (grade e) (kerDBasisPoly (A:=R) e):=by
 rcases e with ⟨k,r,b,a⟩
 change r<2 at hr
 intro l j hj
 apply Polynomial.ext
 intro i
 rw[coeff_kerDBasisPoly k r b a hr,coeff_zero]
 change l+j≠2*b+r+k at hj
 by_cases r0:r=0
 ·rw[if_pos r0]
  have e:¬ (l=k∧j=2*b∧i=2*a):=by
   rintro ⟨lh,jh,_⟩
   omega
  rw[if_neg e]
 ·rw[if_neg r0]
  have r1:r=1:=by omega
  have e:¬ ((l=k∧j=2*b+1∧i=2*a) ∨
    (l=k+1∧j=2*b∧i=2*a+1)):=by
   rintro (⟨lh,jh,_⟩|⟨lh,jh,_⟩)<;>omega
  rw[if_neg e]
theorem diagonal_source {w W s q T d:ℕ} (hw:0< w) (u:DiagonalSlots w W s q T d→ K) :
  Homogeneous d (source q T (extend w W s q T d u)):=by
 intro k j large
 unfold source
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro e _
 by_cases h:grade e.val=d
 ·simp only[cC,coeff_C_mul]
  have r:=((mem_kerDIdxFinset_iff _ _ _ hw _ _ _ _).mp e.property).1
  rw[basis_diagonal e.val r k j (fun g => large (g.trans h)),mul_zero]
 ·rw[decode_zero u e h]
  simp[cC]
theorem span_diagonal [CharP K 2] {w W s q T d:ℕ} (hw:0< w)
  (P:ContactPoly (Polynomial K)) (inv:contactDeriv P=0) (sp:P.natDegree≤ s)
  (wg:wdeg w P≤ W) (seed:mixed q P≤ T) (yc:Homogeneous d P) :
  ∃ u:DiagonalSlots w W s q T d→ K,source q T (extend w W s q T d u)=P:=by
 obtain ⟨v,hv⟩:=source_spans hw P inv sp wg seed
 let u:=restrict w W s q T d v
 have e:extend w W s q T d u=v:=by
  funext i
  change (if hi:grade i.1.val=d then v i else 0)=v i
  split_ifs with hi
  ·rfl
  ·have rd:=read_source hw v
   rw[hv] at rd
   rw[←congrFun rd i]
   unfold B6402QuotientSpace.read coord
   have top:i.1.val.1+(2*i.1.val.2.2.1+i.1.val.2.1)≠d:=by
    unfold grade at hi
    omega
   have e:=yc i.1.val.1 _ top
   rw[e]
   simp
 exact ⟨u,by rw[e]; exact hv⟩
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open Polynomial B6401ContactKerD B6401QuotInterp
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6407HomogeneousShear
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
abbrev Grades (w W s q T J t h:ℕ) :=
 {d:Fin (W+1) // tax w t J d.val≤ W∧cut J d.val≤ s∧cut J d.val*(q+h)≤ T}
abbrev GradedSlots (w W s q T J t h:ℕ) :=
 (d:Grades w W s q T J t h) ×
  DiagonalSlots w (W-tax w t J d.val.val) (s-cut J d.val.val) q
   (T-cut J d.val.val*(q+h)) (d.val.val-cut J d.val.val)
noncomputable def seedSourceLM (w W s q T:ℕ) :
  (B6402QuotientSpace.Slots w W s q T→ K) →ₗ[K] CP K where
 toFun:=source q T
 map_add':=source_add
 map_smul' b u:=by rw[source_smul,Algebra.smul_def]; rfl
noncomputable def gradedSlice (a:R K) (w W s q T J:ℕ)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ K)
  (d:Grades w W s q T J a.natDegree (seedDegree a)):CP K :=
 source q (T-cut J d.val.val*(q+seedDegree a))
  (extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
   (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i => u ⟨d,i⟩))
noncomputable def gradedSource (a:R K) (w W s q T J:ℕ) :
  (GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) →ₗ[K] CP K where
 toFun u := ∑ d:Grades w W s q T J a.natDegree (seedDegree a),
  nativeLinear a a.derivative^(cut J d.val.val)*gradedSlice a w W s q T J u d
 map_add' u v:=by
  change (∑ d,nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J (u+v) d) =
   (∑ d,nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J u d)+
   (∑ d,nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J v d)
  rw[←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold gradedSlice
  rw[show (fun i => (u+v) ⟨d,i⟩)=(fun i => u ⟨d,i⟩)+(fun i => v ⟨d,i⟩) from rfl,
   map_add,source_add,mul_add]
 map_smul' b u:=by
  change (∑ d,nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J (b • u) d)=
   b • (∑ d,nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J u d)
  rw[Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold gradedSlice
  rw[show (fun i => (b • u) ⟨d,i⟩)=b • (fun i => u ⟨d,i⟩) from rfl,
   map_smul]
  rw[show source q _ (b • _)=b • source q _ _ from (seedSourceLM _ _ _ _ _).map_smul b _]
  exact mul_smul_comm _ _ _
theorem grade_term (a:R K) (w W s q T J:ℕ) (hw:0< w)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ K)
  (d:Grades w W s q T J a.natDegree (seedDegree a)) :
  Homogeneous d.val.val
   (nativeLinear a a.derivative^(cut J d.val.val)*gradedSlice a w W s q T J u d):=by
 have hd:=diagonal_source hw (fun i => u ⟨d,i⟩)
 have h:=homogeneous_mul (homogeneous_pow (nativeLinear_homogeneous a a.derivative)
  (cut J d.val.val)) hd
 simp only[Nat.mul_one] at h
 rw[show cut J d.val.val+(d.val.val-cut J d.val.val)=d.val.val from by unfold cut; omega] at h
 exact h
theorem grade_term_piece (a:R K) (w W s q T J:ℕ) (hw:0< w)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ K)
  (d:Grades w W s q T J a.natDegree (seedDegree a)) :
  piece d.val.val (gradedSource a w W s q T J u) =
   nativeLinear a a.derivative^(cut J d.val.val)*gradedSlice a w W s q T J u d:=by
 change piece d.val.val (∑ d':Grades w W s q T J a.natDegree (seedDegree a),
  nativeLinear a a.derivative^cut J d'.val.val*gradedSlice a w W s q T J u d')=_
 rw[piece_map_sum,Finset.sum_eq_single d]
 ·exact piece_of_homogeneous (grade_term a w W s q T J hw u d)
 ·intro e _ ne
  rw[piece_homogeneous_eq (grade_term a w W s q T J hw u e),if_neg]
  exact fun h => ne (Subtype.ext (Fin.ext h.symm))
 ·simp
theorem gradedSource_injective {a:R K} (an:a≠0) (w W s q T J:ℕ) (hw:0< w) :
  Function.Injective (gradedSource a w W s q T J):=by
 have lin:=linear_slope (b:=a.derivative) an
 have ne:nativeLinear a a.derivative≠0:=by
  intro z
  rw[z,natDegree_zero] at lin
  contradiction
 intro u v eq
 funext ⟨d,i⟩
 have e:=congrArg (piece d.val.val) eq
 rw[grade_term_piece a w W s q T J hw u d,grade_term_piece a w W s q T J hw v d] at e
 have sl:=mul_left_cancel₀ (pow_ne_zero _ ne) e
 unfold gradedSlice at sl
 have readE:=congrArg (B6402QuotientSpace.read w
  (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
  (T-cut J d.val.val*(q+seedDegree a))) sl
 rw[read_source hw,read_source hw] at readE
 have re:=congrArg (restrict (K:=K) w (W-tax w a.natDegree J d.val.val)
  (s-cut J d.val.val) q (T-cut J d.val.val*(q+seedDegree a))
  (d.val.val-cut J d.val.val)) readE
 rw[restrict_extend,restrict_extend] at re
 exact congrFun re i
theorem gradedSource_complete {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1< w) (P:CP K) (inv:contactDeriv P=0)
  (wt:wdeg w P≤ W) (sl:P.natDegree≤ s) (md:mixed q P≤ T)
  (cap:(changedOrdinate (shearRatio a) P).natDegree≤ J) :
  ∃ u,gradedSource a w W s q T J u=P:=by
 obtain ⟨Q,props,total⟩:=graded_decomposition an ab w W s q T J hw inv wt sl md cap
 have each (d:Grades w W s q T J a.natDegree (seedDegree a)) :
   ∃ u:DiagonalSlots w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
     (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val)→ K,
    source q (T-cut J d.val.val*(q+seedDegree a)) (extend _ _ _ _ _ _ u)=Q d.val.val:=by
  obtain ⟨h,z,s,w,t,_,_⟩:=props d.val.val (Nat.lt_succ_iff.mp d.val.isLt)
  exact span_diagonal (by omega) _ z s w t h
 choose u eu using each
 refine ⟨fun d => u d.1 d.2,?_⟩
 let g (d:Fin (W+1)):=nativeLinear a a.derivative^(cut J d.val)*Q d.val
 have e:gradedSource a w W s q T J (fun d => u d.1 d.2)=
   ∑ d:Grades w W s q T J a.natDegree (seedDegree a),g d.val:=by
  change (∑ d,nativeLinear a a.derivative^cut J d.val.val*
    gradedSlice a w W s q T J (fun d => u d.1 d.2) d)=_
  apply Finset.sum_congr rfl
  intro d _
  unfold gradedSlice g
  rw[eu d]
 rw[e]
 have sumE:=Fintype.sum_of_injective
  (Subtype.val:Grades w W s q T J a.natDegree (seedDegree a)→ Fin (W+1))
  Subtype.val_injective (fun d => g d.val) g (fun d dh => by
   have hz:Q d.val=0:=by
    by_contra hn
    have legal:=(props d.val (Nat.lt_succ_iff.mp d.isLt)).2.2.2.2.2.1 hn
    exact dh ⟨⟨d,legal⟩,rfl⟩
   simp[g,hz]) (fun _ => rfl)
 rw[sumE]
 change (∑ d:Fin (W+1),nativeLinear a a.derivative^(cut J d.val)*Q d.val)=P
 rw[Fin.sum_univ_eq_sum_range (fun d => nativeLinear a a.derivative^(cut J d)*Q d)]
 exact total
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open Polynomial B6401ContactKerD B6401QuotInterp
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6407HomogeneousShear
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
private theorem line_ne {a:R K} (an:a≠0):nativeLinear a a.derivative≠0:=by
 intro z
 have h:=linear_slope (b:=a.derivative) an
 rw[z,natDegree_zero] at h
 contradiction
theorem weight_power {a:R K} (an:a≠0) (w:ℕ) (hw:1≤ w) (n:ℕ) :
  wdeg w (nativeLinear a a.derivative^n)=n*(w-1+a.natDegree):=by
 have Ln:=line_ne an
 induction n with
 | zero =>
  simp only[pow_zero,zero_mul]
  apply Nat.eq_zero_of_le_zero
  apply (wdeg_le_iff _ _ _).mpr
  intro k j i h
  have kz:k=0:=by by_contra nk; simp[coeff_one,nk] at h
  subst k
  have jz:j=0:=by by_contra nj; simp[coeff_one,nj] at h
  subst j
  have iz:i=0:=by by_contra ni; simp[coeff_one,ni] at h
  simp[iz]
 | succ n ih =>
  rw[pow_succ,wdeg_mul w (pow_ne_zero _ Ln) Ln,ih,linear_weight w hw an,Nat.succ_mul]
theorem mixed_power {a:R K} (an:a≠0) (q n:ℕ) :
  mixed q (nativeLinear a a.derivative^n)=n*(q+seedDegree a):=by
 have Ln:=line_ne an
 induction n with
 | zero =>
  simp only[pow_zero,zero_mul]
  apply Nat.eq_zero_of_le_zero
  apply (mixed_le_iff _ _ _).mpr
  intro k j i hz
  have kz:k=0:=by by_contra nk; simp[coeff_one,nk] at hz
  subst k
  have jz:j=0:=by by_contra nj; simp[coeff_one,nj] at hz
  subst j
  have iz:i=0:=by by_contra ni; simp[coeff_one,ni] at hz
  subst i
  simp
 | succ n ih => rw[pow_succ,mixed_mul q (pow_ne_zero _ Ln) Ln,ih,linear_mixed q an,Nat.succ_mul]
theorem gradedSource_bounds {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1< w)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) :
  let P:=gradedSource a w W s q T J u
  contactDeriv P=0∧P.natDegree≤ s∧wdeg w P≤ W∧mixed q P≤ T ∧
   (changedOrdinate (shearRatio a) P).natDegree≤ J:=by
 let D:=Grades w W s q T J a.natDegree (seedDegree a)
 let LinePow (d:D):CP K:=nativeLinear a a.derivative^cut J d.val.val
 let Q (d:D):CP K:=gradedSlice a w W s q T J u d
 let term (d:D):=LinePow d*Q d
 have each (d:D):contactDeriv (term d)=0∧(term d).natDegree≤ s ∧
    wdeg w (term d)≤ W∧mixed q (term d)≤ T:=by
  obtain ⟨qi,qs,qw,qt⟩:=source_bounds (show 0< w by omega)
   (extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
    (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i => u ⟨d,i⟩))
  change contactDeriv (Q d)=0 at qi
  change (Q d).natDegree≤_ at qs
  change wdeg w (Q d)≤_ at qw
  change mixed q (Q d)≤_ at qt
  have di:contactDeriv (LinePow d)=0:=contactDeriv_pow _ _ (linear_contact a)
  have rn:LinePow d≠0:=pow_ne_zero _ (line_ne an)
  have sl:(LinePow d).natDegree=cut J d.val.val:=by
   unfold LinePow
   rw[natDegree_pow,linear_slope (b:=a.derivative) an,mul_one]
  have rw':wdeg w (LinePow d)=tax w a.natDegree J d.val.val :=
   weight_power an w hw.le _
  have rt:mixed q (LinePow d)=cut J d.val.val*(q+seedDegree a) :=
   mixed_power an q _
  obtain ⟨gap,ss,tt⟩:=d.property
  refine ⟨by simp[term,contactDeriv_mul,di,qi],natDegree_mul_le.trans (by omega),?_,?_⟩
  ·by_cases zero:Q d=0
   ·simp[term,zero,wdeg]
   ·unfold term
    rw[wdeg_mul _ rn zero,rw']
    omega
  ·by_cases zero:Q d=0
   ·apply (mixed_le_iff _ _ _).mpr
    simp[term,zero]
   ·unfold term
    rw[mixed_mul _ rn zero,rt]
    omega
 have jet (d:D):∀ k,
   ((shift (shearRatio a) (baseChange (F:=FractionRing (R K)) (term d))).coeff k).natDegree≤ J:=by
  have hom:=grade_term a w W s q T J (by omega) u d
  change Homogeneous d.val.val (term d) at hom
  apply (homogeneous_univariate_cap
   (homogeneous_shift (homogeneous_baseChange (F:=FractionRing (R K)) hom) (shearRatio a))).mpr
  rw[dehom_shift,dehom_baseChange]
  apply (primitive_line_power (F:=FractionRing (R K)) an ab _ _).mp
  change line a a.derivative^cut J d.val.val∣dehom (LinePow d*Q d)
  unfold LinePow
  rw[map_mul,map_pow,dehom_nativeLinear]
  exact dvd_mul_right _ _
 change contactDeriv (∑ d:D,term d)=0∧(∑ d:D,term d).natDegree≤ s ∧
   wdeg w (∑ d:D,term d)≤ W∧mixed q (∑ d:D,term d)≤ T ∧
   (changedOrdinate (shearRatio a) (∑ d:D,term d)).natDegree≤ J
 refine ⟨?_,natDegree_sum_le_of_forall_le _ _ (fun d _ => (each d).2.1),?_,?_,?_⟩
 ·have e (A:Finset D):contactDeriv (∑ d∈A,term d)=0:=by
   induction A using Finset.induction_on with
   | empty => simp[contactDeriv]
   | insert d A h ih => rw[Finset.sum_insert h,contactDeriv_add,(each d).1,ih,zero_add]
  exact e _
 ·apply (wdeg_le_iff _ _ _).mpr
  intro k j i hz
  simp only[finsetSum_coeff] at hz
  obtain ⟨d,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
  exact (wdeg_le_iff _ _ _).mp (each d).2.2.1 k j i hs
 ·apply (mixed_le_iff _ _ _).mpr
  intro k j i hz
  simp only[finsetSum_coeff] at hz
  obtain ⟨d,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
  have h:=(mixed_le_iff _ _ _).mp (each d).2.2.2 k j i hs
  simp only[finsetSum_coeff]
  have degBound:(∑ e:D,(((term e).coeff k).coeff j).coeff i).natDegree≤ T-q*(j+k):=by
   apply natDegree_sum_le_of_forall_le
   intro e _
   by_cases es:(((term e).coeff k).coeff j).coeff i=0
   ·rw[es,natDegree_zero]
    exact Nat.zero_le _
   ·have:=(mixed_le_iff _ _ _).mp (each e).2.2.2 k j i es
    omega
  omega
 ·apply (changedOrdinate_cap _ _ _).mpr
  intro k
  rw[map_sum,map_sum,finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun d _ => jet d k
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402Cofactor B6407HomogeneousShear
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def gradedBad (a:R K) (w W s q T J:ℕ) (F:CP K) :
  Submodule K (GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) :=
 (LinearMap.range (LinearMap.mulLeft K F)).comap (gradedSource a w W s q T J)
theorem changedOrdinate_mul (a:R K) (F G:CP K) :
  changedOrdinate (shearRatio a) (F*G)=
   changedOrdinate (shearRatio a) F*changedOrdinate (shearRatio a) G:=by
 unfold changedOrdinate
 simp only[map_mul]
theorem changedOrdinate_ne_zero (a:R K) {F:CP K} (fn:F≠0) :
  changedOrdinate (shearRatio a) F≠0:=by
 intro eq
 apply fn
 have swapped:Polynomial.Bivariate.swap
   (shift (shearRatio a) (baseChange (F:=FractionRing (R K)) F))=0:=eq
 have shifted:shift (shearRatio a) (baseChange (F:=FractionRing (R K)) F)=0 :=
  Polynomial.Bivariate.swap.injective (swapped.trans (map_zero _).symm)
 have based:baseChange (F:=FractionRing (R K)) F=0 :=
  (taylorEquiv (C (shearRatio a)*Polynomial.X)).injective
   (shifted.trans (map_zero _).symm)
 ext k j
 have e:=congrArg (fun P => P.coeff k) based
 rw[baseCoeff,coeff_zero] at e
 have ee:F.coeff k=0:=(Polynomial.map_injective
  (algebraMap (R K) (FractionRing (R K)))
  (IsFractionRing.injective (R K) (FractionRing (R K)))) (by simpa using e)
 simp[ee]
attribute [local irreducible] gradedSource changedOrdinate
theorem gradedBad_inj {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1< w) (F:CP K)
  (fn:F≠0) (lin:F.natDegree=1) (inv:contactDeriv F=0)
  (cap:(changedOrdinate (shearRatio a) F).natDegree=4) :
  ∃ f : gradedBad a w W s q T J F→ₗ[K]
    (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (seedDegree a)→ K),
   Function.Injective f:=by
 let bad:=gradedBad a w W s q T J F
 let src:=gradedSource a w W s q T J
 let mulF:=LinearMap.mulLeft K F
 have mi:Function.Injective mulF:=fun _ _ e => mul_left_cancel₀ fn e
 let inside : bad→ₗ[K]LinearMap.range mulF :=
  LinearMap.codRestrict (LinearMap.range mulF) (src.comp bad.subtype) fun u => u.property
 let H : bad→ₗ[K]CP K := (LinearEquiv.ofInjective mulF mi).symm.toLinearMap.comp inside
 have e (u:bad):src u.val=F*H u:=by
  have h:=(LinearEquiv.ofInjective mulF mi).apply_symm_apply (inside u)
  exact (congrArg Subtype.val h).symm
 let co:=gradedSource a w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4)
 have ci:Function.Injective co:=gradedSource_injective an w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) (by omega)
 have mem (u:bad):H u∈LinearMap.range co:=by
  by_cases hz:H u=0
  ·rw[hz]
   exact Submodule.zero_mem _
  obtain ⟨gi,gs,gw,gm,gy⟩:=gradedSource_bounds an ab w W s q T J hw u.val
  change contactDeriv (src u.val)=0 at gi
  change (src u.val).natDegree≤ s at gs
  change wdeg w (src u.val)≤ W at gw
  change mixed q (src u.val)≤ T at gm
  change (changedOrdinate (shearRatio a) (src u.val)).natDegree≤ J at gy
  rw[e u,contactDeriv_mul,inv,zero_mul,zero_add] at gi
  rw[e u,natDegree_mul fn hz,lin] at gs
  rw[e u,wdeg_mul _ fn hz] at gw
  rw[e u,mixed_mul _ fn hz] at gm
  rw[e u,changedOrdinate_mul,
   natDegree_mul (changedOrdinate_ne_zero a fn) (changedOrdinate_ne_zero a hz),cap] at gy
  obtain ⟨v,hv⟩:=gradedSource_complete an ab w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) hw (H u)
   ((mul_eq_zero.mp gi).resolve_left fn) (by omega) (by omega) (by omega) (by omega)
  exact ⟨v,hv⟩
 let into:=LinearMap.codRestrict (LinearMap.range co) H mem
 let out:=(LinearEquiv.ofInjective co ci).symm.toLinearMap
 refine ⟨out.comp into,?_⟩
 intro u v h
 change out (into u)=out (into v) at h
 have hin:into u=into v:=(LinearEquiv.ofInjective co ci).symm.injective h
 have underlying:H u=H v:=congrArg Subtype.val hin
 have seq:src u.val=src v.val:=by rw[e u,e v,underlying]
 have si:Function.Injective src:=gradedSource_injective an w W s q T J (by omega)
 exact Subtype.ext (si seq)
theorem graded_proper {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1< w) (F:CP K)
  (hirr:Irreducible F) (hLift:Irreducible (liftCRat F))
  (lin:F.natDegree=1) (inv:contactDeriv F=0)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ K)
  (outside:u∉gradedBad a w W s q T J F) :
  resultant F (gradedSource a w W s q T J u) 1 s≠0:=by
 let G:=gradedSource a w W s q T J u
 have uni:=gradedSource_injective an w W s q T J (by omega)
 have Gne:G≠0:=by
  intro e
  have u0:u=0:=uni (e.trans (map_zero _).symm)
  exact outside (u0 ▸ Submodule.zero_mem _)
 obtain ⟨gi,gs,gw,gm,_⟩:=gradedSource_bounds an ab w W s q T J hw u
 apply resultant_ne_zero_of_not_dvd F G 1 s hLift lin (by decide) gs Gne
 rintro ⟨c,h⟩
 obtain ⟨P,e,_,_,_,_⟩:=bounded_cofactor hirr (by omega) Gne inv gi q T w W s gs gw gm ⟨c,h⟩
 exact outside ⟨P,e.symm⟩
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularRegular
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open B6407RectangularOrdinate P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X
section
end
section
end
end ProximityPrize.SubmissionBinaryLower.B6407RectangularRegular
namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
end UnitGroupOfGradedShearCapture6407

section UnitGroupOfNativeCompanionInfinity6434
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
section
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice B6407ScaledShearPullback
open P64LineOrder
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
noncomputable def nativeRead (w W s q T : ℕ) : (CP K)→ₗ[K]Global K w W s q T where
 toFun:=B6402QuotientSpace.read w W s q T
 map_add' _ _:=by funext i; simp[B6402QuotientSpace.read,coord]
 map_smul' _ _:=by funext i; simp[B6402QuotientSpace.read,coord,Polynomial.coeff_smul]
noncomputable def gradedNative (a:R K) (w W s q T J:ℕ) :
  (GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) →ₗ[K] Global K w W s q T :=
 (nativeRead w W s q T).comp (gradedSource a w W s q T J)
attribute [local irreducible] gradedSource
theorem reconstructed_native {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1< w)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) :
  source q T (gradedNative a w W s q T J u)=gradedSource a w W s q T J u:=by
 obtain ⟨gi,gs,gw,gm,_⟩:=gradedSource_bounds an ab w W s q T J hw u
 obtain ⟨v,e⟩:=source_spans (by omega:0< w) _ gi gs gw gm
 change source q T (B6402QuotientSpace.read w W s q T
  (gradedSource a w W s q T J u))=_
 rw[←e,read_source (by omega)]
attribute [local irreducible] gradedNative
end
section
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402QuotientSpace
open B6402MixedDegree B6402ExceptionalSupport B6402ExceptionalInterpolation B6407HomogeneousShear
open B6402ExceptionalSystem
open scoped BigOperators
variable {K:Type} [Field K] [CharP K 2]
theorem graded_ordinate_zero (a:K[X][X]) (w W s q T J:ℕ) (hw:0< w)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ K)
  (k j:ℕ) (hj:J+s< j):((gradedSource a w W s q T J u).coeff k).coeff j=0:=by
 change ((∑ d:Grades w W s q T J a.natDegree (seedDegree a),
  nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J u d).coeff k).coeff j=0
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro d _
 apply grade_term a w W s q T J hw u d k j
 have h:=d.property.2.1
 unfold cut at h
 omega
theorem shifted_graded_native {a:K[X][X]} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree≤ q)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) (j:ℕ) :
  Bounds ((localSource x y (gradedNative a w W s q T J u)).coeff j) (s+3*j) (J+s) T:=by
 let v:=gradedNative a w W s q T J u
 have hw0:0< w:=by omega
 have h:=B6402LocalSupport.sum (J:=J+s) (T:=T) x y q hy hw0 (decode (width q T) v)
 have wt (e:KerDIdx w W s) (hn:decode (width q T) v e≠0) :
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T:=by
  have hg:=decode_with_grade (fun e:KerDIdx w W s => q*B6402SeedCoordinates.grade e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*B6402SeedCoordinates.grade e.1≤ T at hg
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  unfold B6402SeedCoordinates.grade at hg
  omega
 have wy (e:KerDIdx w W s) (hn:decode (width q T) v e≠0) :
   2*e.1.2.2.1+e.1.2.1≤ J+s:=by
  have identity:coord (gradedSource a w W s q T J u) e=decode (width q T) v e:=by
   rw[←reconstructed_native an ab w W s q T J hw u]
   change coord (∑ e',cC (decode (width q T) v e')*kerDBasisPoly e'.1) e=_
   exact coord_sum hw0 _ _
  by_contra! he
  apply hn
  rw[←identity]
  unfold coord
  rw[graded_ordinate_zero a w W s q T J hw0 u _ _ he,coeff_zero]
 exact (h wt wy j).mono (by omega) le_rfl le_rfl
end
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
section
namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
noncomputable abbrev BadRows (B:Type*) (s m b J T H:ℕ) :=
 Targets Empty B s m b J T H
end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedP64
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402PrimarySystem B6402MixedDegree B6402RegularSystem
open B6402ExceptionalSystem B6402ExceptionalQuartic B6402InterpolationPrice B6402HardAuxiliary
open B6402RegularWitness B6402FibreSlice B6402RegularLocator P64LineOrder B6402JointMissSystem
open B6407TotalDegree P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
open scoped BigOperators Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I] [DecidableEq I]
end ProximityPrize.SubmissionBinaryLower.B6407MixedP64
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
abbrev ExceptionalColumns (B:Type*) (s JB T H:ℕ) (depth degree:B→ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(auxBox s JB T H (degree i) j.val)
abbrev ExceptionalRows (B:Type*) (s JB T H:ℕ) (depth:B→ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(testBox s JB T H j.val)
theorem interpolate_with_regular_depths {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth regularPrimary:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤ J+4*s →
    ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)→ K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ExceptionalColumns B s JB T H exceptionalDepth db→ K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
  (B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
  shifted_factor (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
 have unique:∀ u,rows u=0 → out u=0 → u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (gradedNative d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=B6402ExceptionalInterpolation.unique_aux (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)→ B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K)×(ExceptionalRows B s JB T H exceptionalDepth→ K)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)→ K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 obtain ⟨co,inj⟩:=gradedBad_inj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=exists_outside_bad rows out _ co inj unique sz
 let U':=gradedNative d w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=graded_proper dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(gradedSource_bounds dn dp w W s q T J hw u).2.2.2.2
 have r:=reconstructed_native dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact kernel_contact primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact B6402RegularSystem.tests_zero F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T:=by
   rcases hJB with h | h
   ·exact (shifted_source hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (shifted_graded_native dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact B6402ExceptionalInterpolation.detects (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem interpolate_with_support {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
    ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)) :=
 interpolate_with_regular_depths hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
  (fun r => primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap fdeg ord exactOrd a L db hd hLne ha hL surplus
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree B6407MixedGradedShear
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem interpolate {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (total:totalDegree F=5)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧totalDegree (source q T u)≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
    ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=TotalSlots w W s q T J→ K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ExceptionalColumns B s JB T H exceptionalDepth db→ K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((B6407TotalDegree.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(B6407TotalDegree.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
  (B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
  shifted_factor (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
 have unique:∀ u,rows u=0 → out u=0 → u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (B6407TotalDegree.extend w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:B6407TotalDegree.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (B6407TotalDegree.extend w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=B6402ExceptionalInterpolation.unique_aux (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K)×(ExceptionalRows B s JB T H exceptionalDepth→ K)))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-5)→ K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 have sz':Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K)×(ExceptionalRows B s JB T H exceptionalDepth→ K)))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
     (J-totalDegree F)→ K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=exists_outside_multiples rows out
  (totalMultiples F w W s q T J) unique sz'
 let U':=B6407TotalDegree.extend w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=proper_total F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
 refine ⟨U',v,slope ▸ proper,total_source hw0 u,?_,?_,?_⟩
 ·exact kernel_contact primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact B6402RegularSystem.tests_zero F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T :=
   (shifted_source hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl hJB le_rfl
  exact B6402ExceptionalInterpolation.detects (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem resultant_ordinate_cap (F G:ContactPoly (Polynomial K)) (s J:ℕ)
  (f0:(F.coeff 0).natDegree≤5) (f1:(F.coeff 1).natDegree≤4)
  (cap:totalDegree G≤ J):(resultant F G 1 s).natDegree≤ J+4*s:=by
 apply B6402MissedFibres.resultant_ordinate_degree F G s J f0 f1
 intro j _ ne
 exact totalCap_coeff (totalDegree_le.mp cap) j ne
end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
end
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6402MixedDegree B6402PrimarySystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport P64Found P64LineOrder
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407HybridP64 (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem exceptional_fibre {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (bad:B6407LabelFibre.exceptional f i) :
  ∃ L:Fibre K,L≠0∧Bounds L 0 (5-(2*f.k i-1)) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=B6407LabelFibre.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
 have hs (b:ℕ):(L.coeff b).natDegree≤ H :=
  B6407LabelFibre.tail_seed_cap f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0) :
    a=0∧b≤5-(2*f.k i-1)∧j≤ H:=by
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
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
namespace ProximityPrize.SubmissionBinaryLower.B6407LowTangent
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6402HardFactor B6402MixedDegree
open B6401ListAndMCA (evalZBiPoly)
open B6407OffPlaneTangent B6407Prefix B6407NativeLabelAssembly
open P64LineOrder
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
open B6407Table4Common B6402PrimarySystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport P64Found
open B6407HybridP64 (linePow)
def CubicJetsStable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (z:K):Prop :=
 ∀ i:I,(seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0).eval z=0 →
  seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0=0
private theorem drop40 {J:Type} [Fintype J] (p:J→ K[X]) (H:ℕ)
  (cap:∀ j,(p j).natDegree≤ H) :
  ∃ E:Finset K,E.card≤ Fintype.card J*H∧∀ z∉E,∀ j,(p j).eval z=0 → p j=0:=by
 classical
 let E:=(Finset.univ:Finset J).biUnion fun ij => (p ij).roots.toFinset
 refine ⟨E,?_,?_⟩
 ·calc
   E.card≤∑ ij:J,(p ij).roots.toFinset.card:=Finset.card_biUnion_le
   _≤∑ _ij:J,H:=Finset.sum_le_sum
    (fun j _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (cap j)))
   _=_:=by simp
 ·intro z hz j root
  by_contra n
  apply hz
  apply Finset.mem_biUnion.mpr
  exact ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots n).mpr root)⟩
theorem stable_cubic_jets {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤106*q) :
  ∃ E:Finset K,E.card≤1400000000*q∧∀ z∉E,CubicJetsStable f z:=by
 let p (i:I):=seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0
 have degree (i:I):(p i).natDegree≤106*q :=
  seedJet_degree f.F _ _ q _ _ _ _ height ((B6407HybridP64.linePow_natDegree_le u₀ u₁ q) _)
 obtain ⟨E,loss,prop⟩:=drop40 p (106*q) degree
 refine ⟨E,loss.trans ?_,prop⟩
 rw[BinaryLargeGap.index_card,B6401Params.N]
 omega
noncomputable def nativeDegreeOne (D:KerD45Data):ℕ :=
 (Finset.univ.filter fun i:I => D.k i=2 ∧
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 ∧
  (D.gj 1).derivative.eval (BinaryIRSProfile.domain i)=0).card
end ProximityPrize.SubmissionBinaryLower.B6407LowTangent
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 850000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
private theorem nz38 (v:K[X]) (vn:v≠0):planeMap v≠0 :=
 fun z => vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem cross_degree_split6438 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (Pn:A.P≠0) :
  let a:ℤ:=(D.gj 2).natDegree
  let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
  let d₁:=spatialDegree A.layer.next
  let dy:ℤ:=A.layer.den.natDegree
  let dz:ℤ:=max B.num.natDegree B.den.natDegree
  let d₂:=spatialDegree B.next
  let dp:=spatialDegree A.P
  let fo:=spatialDegree (rationalOdd A.layer.next)
  4*(dz+dy)≤a+h-2*d₁+2*(fo-d₂)∨2*d₂+4*(dz+dy)≤2*dp:=by
 have Mn:Ndom≠0:=by
  intro z
  have d:=locator_degree
  rw[z,natDegree_zero] at d
  omega
 have Yne:planeMap A.Y≠0 :=
  nz38 _ (alphaY_separable (c:=C A.eta) A.layer.coprime).ne_zero
 have fac:nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have degree:=congrArg spatialDegree fac
 unfold nativeBetaCoefficient at degree
 rw[spatialDegree_div (nz38 _ (mul_ne_zero D.g2_ne_zero bn)) (nz38 _ Mn),
   spatialDegree_mul (pow_ne_zero 2 A.layer.next_ne) Yne,spatialDegree_pow A.layer.next_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.g2_ne_zero bn,locator_degree] at degree
 have ybound38:4*max A.layer.num.natDegree A.layer.den.natDegree≤ A.Y.natDegree :=
  alphaY_degree_lower (C A.eta) A.layer.num A.layer.den (natDegree_C _) A.layer.den_ne
 have od:=congrArg spatialDegree B.odd_eq
 rw[spatialDegree_mul B.next_ne (pow_ne_zero _ (nz38 _ B.den_ne)),
   spatialDegree_pow (nz38 _ B.den_ne),spatialDegree_algebraMap] at od
 dsimp only
 by_cases small:max B.num.natDegree B.den.natDegree+A.layer.den.natDegree ≤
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
 have pc:=congrArg spatialDegree cross
 rw[spatialDegree_mul B.next_ne (pow_ne_zero _ cn),spatialDegree_pow cn,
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
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem high_degree (A:NativeAlphaData s p q R T):524288≤A.nu.natDegree:=by
 let L:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have right:((C A.gamma)^4*L).natDegree≤2:=by
  have t:L.natDegree≤2:=by
   have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
   have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
   simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
   exact a.trans (max_le (by decide) b)
  have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=L)
  rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
  exact d.trans t
 have form:Ndom=A.nu^4+(C A.gamma)^4*L:=A.loc
 have d:=natDegree_add_le (A.nu^4) ((C A.gamma)^4*L)
 rw[←form,locator_degree,natDegree_pow] at d
 omega
theorem companion_T_degree39 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Rn:R≠0) (Tn:T≠0) (phi:A.secondPhi B≠0)
  (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (large:bound4 D s-2097152<4*spatialDegree R) :
  spatialDegree T+524288 ≤ spatialDegree R∧4*spatialDegree R≤bound4 D s:=by
 have pair:=A.quartic_infinity Tn normal
 have ts:spatialDegree T+524288 ≤ spatialDegree R:=by
  have h:=high_degree A
  have nu:A.nu≠0:=fun z => by rw[z,natDegree_zero] at h; omega
  have nn:planeMap A.nu≠0 :=
   fun z => nu ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
  by_contra bad
  have hi:spatialDegree R<spatialDegree (planeMap A.nu*T):=by
   rw[spatialDegree_mul nn Tn,spatialDegree_algebraMap]
   omega
  obtain ⟨un,eq⟩:=spatialDegree_add_of_lt Rn (mul_ne_zero nn Tn) hi
  have low:=pair.2.resolve_left un
  omega
 have exactHigh:A.nu.natDegree=524288:=by
  have hb:=high_degree A
  let L:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have right:((C A.gamma)^4*L).natDegree≤2:=by
   have t:L.natDegree≤2:=by
    have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
    have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
    simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
    exact a.trans (max_le (by decide) b)
   have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=L)
   rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
   exact d.trans t
  have form:Ndom=A.nu^4+(C A.gamma)^4*L:=A.loc
  have hi:((C A.gamma)^4*L).natDegree<(A.nu^4).natDegree:=by rw[natDegree_pow]; omega
  have d:=natDegree_add_eq_left_of_natDegree_lt hi
  rw[←form,locator_degree,natDegree_pow] at d
  omega
 have nn:planeMap A.nu≠0:=by
  intro z
  have nu:A.nu=0:=(IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)
  rw[nu,natDegree_zero] at exactHigh
  omega
 have lo:spatialDegree R ≤ spatialDegree T+524288:=by
  by_contra! h
  have hi:spatialDegree (planeMap A.nu*T)<spatialDegree R:=by
   rw[spatialDegree_mul nn Tn,spatialDegree_algebraMap,exactHigh]
   omega
  obtain ⟨un,eq⟩:=spatialDegree_add_of_lt (mul_ne_zero nn Tn) Rn hi
  rw[add_comm] at un eq
  have low:=pair.2.resolve_left un
  omega
 have tb:=pair.1
 omega
theorem split_infinity_6434 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Rn:R≠0) (Tn:T≠0) (phi:A.secondPhi B≠0)
  (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (large:bound4 D s-2097152<4*spatialDegree R) :
  2097152-bound4 D s-4*(B.den.natDegree:ℤ) ≤ -4*spatialDegree (A.secondPhi B) ∨
  524288-spatialDegree R-(max B.num.natDegree B.den.natDegree:ℤ) ≤ -spatialDegree (A.secondPhi B):=by
 let u:=R+planeMap A.nu*T
 let d:=planeMap B.den
 let n:=planeMap B.num
 let g:=planeMap (C A.gamma)
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 have pair:=A.quartic_infinity Tn normal
 have ts:spatialDegree T+524288 ≤ spatialDegree R:=by
  have h:=high_degree A
  have nu:A.nu≠0:=fun z => by rw[z,natDegree_zero] at h; omega
  have nn:planeMap A.nu≠0 :=
   fun z => nu ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
  by_contra bad
  have hi:spatialDegree R<spatialDegree (planeMap A.nu*T):=by
   rw[spatialDegree_mul nn Tn,spatialDegree_algebraMap]
   omega
  obtain ⟨un,eq⟩:=spatialDegree_add_of_lt Rn (mul_ne_zero nn Tn) hi
  have low:=pair.2.resolve_left un
  omega
 have eq:A.secondPhi B=d*u+g*n*T:=by
  unfold secondPhi secondG alphaG
  rw[map_add,map_mul,map_mul]
  unfold d u g n
  ring
 have first (hn:d*u≠0):4*spatialDegree (d*u)≤ bound4 D s-2097152+4*(B.den.natDegree:ℤ):=by
  have un:=right_ne_zero_of_mul hn
  rw[spatialDegree_mul (left_ne_zero_of_mul hn) un]
  change 4*(spatialDegree (planeMap B.den)+spatialDegree u)≤_
  rw[spatialDegree_algebraMap]
  have b:=pair.2.resolve_left un
  change 4*spatialDegree u≤ bound4 D s-2097152 at b
  omega
 have second (hn:g*n*T≠0):spatialDegree (g*n*T)≤ spatialDegree R+dz-524288:=by
  have gn':=left_ne_zero_of_mul hn
  rw[spatialDegree_mul gn' Tn,spatialDegree_mul (left_ne_zero_of_mul gn') (right_ne_zero_of_mul gn')]
  change spatialDegree (planeMap (C A.gamma))+spatialDegree (planeMap B.num)+spatialDegree T≤_
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  have m:(B.num.natDegree:ℤ)≤ dz:=le_max_left _ _
  omega
 rw[eq] at phi ⊢
 by_cases l:d*u=0
 ·rw[l,zero_add] at phi ⊢
  have hb:=second phi
  change _∨524288-spatialDegree R-dz≤_
  omega
 by_cases r:g*n*T=0
 ·rw[r,add_zero] at phi ⊢
  have hb:=first phi
  omega
 rcases le_max_iff.mp (spatialDegree_add_le phi) with z|z
 ·have hb:=first l
  omega
 ·have hb:=second r
  change _∨524288-spatialDegree R-dz≤_
  omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
end
end UnitGroupOfNativeCompanionInfinity6434

section UnitGroupOfNativeCompanionNormalized6432
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
def resultantOrder (m k s:ℕ):ℕ:=if k=0 then 2*m-s else 2*m+s*(2*k-1)
theorem capture_from_ordered_solution {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1≤ s)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (k m b:I→ℕ) (br regularPrimary:R→ℕ) (be er:E→ℕ)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (testOrder: ∀ r,2*regularPrimary r+3*s≤ resultantOrder (m (reg r)) (k (reg r)) s)
  (regForm: ∀ r,ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (B6402RegularWitness.quartic F (x (reg r))))
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*regularPrimary r+3*s≤2*l+j→j≤ J+4*s →
   ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→ Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card≤ Fintype.card R*H ∧
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤ T+s*H) ∧
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
   ∀ z∉excluded,∀ P:K[X],P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) →
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=source_bounds hw0 u
 have Ftop:F.coeff 1≠0:=by rw[←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*regularPrimary r+3*s):=by
  intro a j small
  exact ordR (reg r) a j (small.trans_le (testOrder r))
 obtain ⟨excluded,count,safe⟩:=B6402RegularExceptions.excluded F q H height
  (fun r:R=> x (reg r)) Finset.univ
  (fun r _=> B6402RegularExceptions.nonzero_quartic F _ _ (regF r) (regForm r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (regularPrimary r) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree≤ T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=B6402RegularSystem.resultant_weight F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 refine ⟨excluded,by simpa only [Finset.card_univ] using count,zcap,ordR,?_⟩
 intro z hz P pd onF load
 let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have pow (i:I):(X-C (x i))^(n i)∣evalContact (evalZContact G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  ·simp only[n,ite_eq_left h]
   exact B6402WitnessRootLoad.fitted (x i) (y i) z P fc (decode (width q T) u)
    (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (primary i) (heq ▸ onF) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  ·simp[d]
  rcases mark i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  ·have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact B6402RegularWitness.regular_miss F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  ·have dep:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact B6402MissWitness.exceptional_miss (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (exForm r) (exTests r) (heq ▸ onF) (hr.symm ▸ h)
 have dG:=natDegree_evalContact_le w W hw.le (evalZContact G z) P pd
  (B6402WitnessRootLoad.specialize_degree w W G Gw z)
 have vanish:=B6407MixedRegular.zero_of_root_orders x _ n pow (dG.trans_lt load)
 exact triEval_resultant_eq_zero F G 1 s slope.le Gs (by omega) z P onF vanish
theorem capture_from_solution {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1≤ s)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s≤2*l+j→j≤ J+4*s →
   ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→ Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card≤ Fintype.card R*H ∧
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤ T+s*H) ∧
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
   ∀ z∉excluded,∀ P:K[X],P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) →
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 have hw0:0< w:=by omega
 have testOrder (r:R):2*m (reg r)+3*s≤ resultantOrder (m (reg r)) (k (reg r)) s:=by
  rw[kreg r]
  simp only[resultantOrder,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
 have regForm (r:R):ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (B6402RegularWitness.quartic F (x (reg r))):=by
  have h:=ord (reg r)
  rw[kreg r] at h
  simpa only [B6402RegularWitness.top F _ _ quartic.le] using
   B6402OrderTwoFibres.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv quartic.le
 exact capture_from_ordered_solution hw hs x y reg ex k m b br (fun r=> m (reg r)) be er mark
  fc F heq height irr slope inv quartic ord testOrder regForm regF
  u v proper qcap primary regTests L exForm exTests
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6407Table4Common B6402HardFactor
open BCHKSSubstitutionVanish B6401PointSurplus B6407TangentInterpolation
open B6407HybridP64 (A BadOn6407 arklibBoundPowQ)
open B6401FactorBound (PjZ CjZ BjZ degZ_PjZ_le degZ_CjZ_le degZ_BjZ_le
 degZ_prod_poly_le degZ_mul_poly_le card_evalZ_poly_eq_zero_le
 makeEscapeUZ makeEscapeUZ_ne_zero makeEscapeUZ_natDegree_le makeEscapeUZ_degZ_le triEval_makeEscapeUZ)
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private lemma syzygy_prop_of_minor_ne_zero {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  {P1 C1 B1 P2 C2 B2 p1 c1 b1 p2 c2 b2:R}
  (h11:p1*P1+c1*C1+b1*B1=0) (h12:p1*P2+c1*C2+b1*B2=0)
  (h21:p2*P1+c2*C1+b2*B1=0) (h22:p2*P2+c2*C2+b2*B2=0)
  (hΔ:C1*B2+C2*B1≠0):
  p1*c2=p2*c1∧p1*b2=p2*b1:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 have hc1:c1*(C1*B2+C2*B1)=p1*(P1*B2+P2*B1):=by
  linear_combination B2*h11+B1*h12-(p1*(P1*B2+P2*B1)+b1*B1*B2)*h2
 have hc2:c2*(C1*B2+C2*B1)=p2*(P1*B2+P2*B1):=by
  linear_combination B2*h21+B1*h22-(p2*(P1*B2+P2*B1)+b2*B1*B2)*h2
 have hb1:b1*(C1*B2+C2*B1)=p1*(P1*C2+P2*C1):=by
  linear_combination C2*h11+C1*h12-(p1*(P1*C2+P2*C1)+c1*C1*C2)*h2
 have hb2:b2*(C1*B2+C2*B1)=p2*(P1*C2+P2*C1):=by
  linear_combination C2*h21+C1*h22-(p2*(P1*C2+P2*C1)+c2*C1*C2)*h2
 constructor
 ·apply mul_right_cancel₀ hΔ
  calc
   p1*c2*(C1*B2+C2*B1)=p1*(c2*(C1*B2+C2*B1)):=by ring
   _=p1*(p2*(P1*B2+P2*B1)):=by rw[hc2]
   _=p2*(p1*(P1*B2+P2*B1)):=by ring
   _=p2*(c1*(C1*B2+C2*B1)):=by rw[← hc1]
   _=p2*c1*(C1*B2+C2*B1):=by ring
 ·apply mul_right_cancel₀ hΔ
  calc
   p1*b2*(C1*B2+C2*B1)=p1*(b2*(C1*B2+C2*B1)):=by ring
   _=p1*(p2*(P1*C2+P2*C1)):=by rw[hb2]
   _=p2*(p1*(P1*C2+P2*C1)):=by ring
   _=p2*(b1*(C1*B2+C2*B1)):=by rw[← hb1]
   _=p2*b1*(C1*B2+C2*B1):=by ring
private lemma char2_det3_cofactor_syzygy {R:Type*} [CommRing R] [CharP R 2]
  (P0 P1 P2 C0 C1 C2 B0 B1 B2:R)
  (hdet:P0*C1*B2+C0*B1*P2+B0*P1*C2+P2*C1*B0+C2*B1*P0+B2*P1*C0=0):
  let P:Fin 3→R:= ![P0,P1,P2]
  let C:Fin 3→R:= ![C0,C1,C2]
  let B:Fin 3→R:= ![B0,B1,B2]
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
     try (exfalso;first | exact h12 rfl | exact hj1 rfl | exact hj2 rfl)
    all_goals (dsimp[P,C,B];linear_combination hdet)
private lemma char2_det3_eq_sum {R:Type*} [CommRing R] [CharP R 2] (M:Matrix (Fin 3) (Fin 3) R):
  M.det =
   M 0 0*M 1 1*M 2 2+M 0 1*M 1 2*M 2 0+M 0 2*M 1 0*M 2 1 +
   M 2 0*M 1 1*M 0 2+M 2 1*M 1 2*M 0 0+M 2 2*M 1 0*M 0 1:=by
 rw[Matrix.det_fin_three]
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 linear_combination -(M 0 0*M 1 2*M 2 1+M 0 1*M 1 0*M 2 2+M 0 2*M 1 1*M 2 0)*h2
private theorem native_minor_exists (D:KerD45Data)
  (load:2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i):
  ∃ j:Fin 3,D.Cj j*D.Bj 2+D.Cj 2*D.Bj j≠0:=by
 by_contra! h
 have h2ne:D.Bj 2≠0∨D.Cj 2≠0:=by
  by_contra! hall
  apply D.g2_ne_zero
  unfold KerD45Data.gj
  rw[hall.1,hall.2,Polynomial.zero_comp,mul_zero,add_zero]
 let g:=EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
 have hg_ne:g≠0:=by
  intro hz
  have e:=EuclideanDomain.gcd_eq_zero_iff.mp hz
  exact h2ne.elim (fun x=> x e.1) (fun x=> x e.2)
 obtain ⟨c,hc⟩:=EuclideanDomain.gcd_dvd_left (D.Bj 2) (D.Cj 2)
 obtain ⟨b,hb⟩:=EuclideanDomain.gcd_dvd_right (D.Bj 2) (D.Cj 2)
 have ne:c≠0∨b≠0:=by
  rcases h2ne with hB|hC
  ·left;intro z;exact hB (by rw[hc,z,mul_zero])
  ·right;intro z;exact hC (by rw[hb,z,mul_zero])
 have cop: ∀ d:K[X],d∣c→d∣b→IsUnit d:=by
  intro d dc db
  have d1:g*d∣D.Bj 2:=by rw[hc];exact mul_dvd_mul_left g dc
  have d2:g*d∣D.Cj 2:=by rw[hb];exact mul_dvd_mul_left g db
  obtain ⟨v,hv⟩:=EuclideanDomain.dvd_gcd d1 d2
  exact isUnit_iff_exists_inv.mpr ⟨v,mul_left_cancel₀ hg_ne (by
   calc
    g*(d*v)=g*d*v:=by ring
    _=g:=hv.symm
    _=g*1:=(mul_one g).symm)⟩
 have syz: ∀ j:Fin 3,c*D.Cj j+b*D.Bj j=0:=by
  intro j
  apply mul_left_cancel₀ hg_ne
  rw[mul_zero]
  calc
   _=(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
   _=D.Cj j*D.Bj 2+D.Cj 2*D.Bj j:=by rw[←hc,←hb];ring
   _=0:=h j
 exact B6407QuarticPencil.zero_first_impossible D load ne cop syz
private theorem coordinate_cap {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (seed:wYZ q f.F≤1902):
  ∀ e:KerDIdx wY f.WF 1,(f.fc e).natDegree≤1902:=by
 intro e
 by_cases nz:f.fc e=0
 ·simp[nz]
 have h:=coord_wYZ_le_of_wYZ_ne (by decide:0< wY) f.fc
  (show wYZ q (∑ e,cC (f.fc e)*kerDBasisPoly e.1)≤1902 by rw[←f.eq];exact seed) e nz
 omega
theorem remove_escapes {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (d: ∀ z∈S,NativeAt f z (P z) (Az z))
  (detLoad:3*f.WF-8*wY+1<2*(∑ i:I,KerD45Data.detOrd (f.k i)))
  (representative: ∃ (z:K) (hz:z∈S),2*(d z hz).D.W_F-6*wY+2<∑ i∈(d z hz).D.Az,2*(d z hz).D.k i)
  (pd: ∀ z∈S,(P z).natDegree≤ wY)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  ∃ E:Finset K,E.card≤20000000000*q ∧
   ∀ z (hz:z∈S),z∉E → ¬EscapeUZero (d z hz).D:=by
 classical
 let MZ:Matrix (Fin 3) (Fin 3) (K[X][X]):=Matrix.of fun j c=>
  match c with
  | ⟨0,_⟩=> PjZ f.fc j
  | ⟨1,_⟩=> CjZ f.fc j
  | ⟨2,_⟩=> BjZ f.fc j
 have cc:=coordinate_cap f seed
 have pmap (z:K) (hz:z∈S) (j:Fin 3):=
  map_PjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have cmap (z:K) (hz:z∈S) (j:Fin 3):=
  map_CjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have bmap (z:K) (hz:z∈S) (j:Fin 3):=
  map_BjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have mmap (z:K) (hz:z∈S):MZ.det.map (evalRingHom z)=(d z hz).D.detM:=by
  rw[←Polynomial.coe_mapRingHom,RingHom.map_det (mapRingHom (evalRingHom z)) MZ]
  unfold KerD45Data.detM KerD45Data.coeffMat
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases j
  ·exact pmap z hz i
  ·exact cmap z hz i
  ·exact bmap z hz i
 have allDet (z:K) (hz:z∈S):(d z hz).D.detM=0:=by
  apply B6407QuarticPencil.det_excess
  rwa [(d z hz).weight,(d z hz).orders]
 by_cases det:MZ.det≠0
 ·have cap (a:ℕ):(MZ.det.coeff a).natDegree≤3*1902:=by
   rw[Matrix.det_apply,finsetSum_coeff]
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
   dsimp only[Function.comp_apply]
   have sm (v:ℤˣ) (p:K[X][X]):((v•p).coeff a).natDegree≤(p.coeff a).natDegree:=by
    rw[Units.smul_def]
    rcases Int.units_eq_one_or v with rfl|rfl<;>simp
   refine (sm _ _).trans ?_
   refine (degZ_prod_poly_le Finset.univ (fun i=> MZ (σ i) i) 1902 (fun i _ b=> ?_) a).trans (by simp)
   dsimp only[MZ,Matrix.of_apply]
   fin_cases i
   ·exact degZ_PjZ_le f.fc cc _ b
   ·exact degZ_CjZ_le f.fc cc _ b
   ·exact degZ_BjZ_le f.fc cc _ b
  have cnt:=card_evalZ_poly_eq_zero_le MZ.det det cap S
  have same:(S.filter fun z=> MZ.det.map (evalRingHom z)=0)=S:=by
   ext z
   simp only[Finset.mem_filter,and_iff_left_iff_imp]
   intro hz
   exact (mmap z hz).trans (allDet z hz)
  rw[same] at cnt
  exact ⟨S,by omega,fun z hz hn=> (hn hz).elim⟩
 have detZ:MZ.det=0:=by simpa using det
 obtain ⟨z₀,hz₀,rep⟩:=representative
 obtain ⟨r₁,minor⟩:=native_minor_exists (d z₀ hz₀).D rep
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
 have pb (i:ℕ):(pZ.coeff i).natDegree≤2*1902:=by
  unfold pZ
  rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (degZ_mul_poly_le (degZ_CjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
   (degZ_mul_poly_le (degZ_CjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
 have cb (i:ℕ):(cZ.coeff i).natDegree≤2*1902:=by
  unfold cZ
  rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
   (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
 have bb (i:ℕ):(bZ.coeff i).natDegree≤2*1902:=by
  unfold bZ
  rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_CjZ_le f.fc cc 2) i)
   (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_CjZ_le f.fc cc r₁) i))
 have syz (j:Fin 3):pZ*PjZ f.fc j+cZ*CjZ f.fc j+bZ*BjZ f.fc j=0:=by
  have sum:=char2_det3_eq_sum MZ
  rw[detZ] at sum
  have h:=char2_det3_cofactor_syzygy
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
 let Q:=makeEscapeUZ pZ cZ bZ
 let E₀:=S.filter fun z=> pZ.map (evalRingHom z)=0
 let E₁:=S.filter fun z=> triEval Q z (P z)=0
 have ep:E₀.card≤2*1902:=card_evalZ_poly_eq_zero_le pZ pn pb S
 have qp:1≤ q:=by omega
 have esc:=B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qp Q 1 (2*1902)
  (makeEscapeUZ_ne_zero pn) (makeEscapeUZ_natDegree_le pZ cZ bZ) (makeEscapeUZ_degZ_le pb cb bb)
  E₁ P Az (fun z hz=> pd z (Finset.mem_filter.mp hz).1)
  (fun z hz=> (Finset.mem_filter.mp hz).2)
  (fun z hz=> (d z (Finset.mem_filter.mp hz).1).fitSet ▸ (d z (Finset.mem_filter.mp hz).1).D.hAz_card)
  (fun z hz=> agree z (Finset.mem_filter.mp hz).1)
  (fun z hz=> bad z (Finset.mem_filter.mp hz).1)
 have fee:max ((2*1902:ℕ):ℚ) (arklibBoundPowQ q 1 (2*1902))≤((q*19999990000:ℕ):ℚ):=by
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
 change triEval (makeEscapeUZ pZ cZ bZ) z (P z)=0
 rw[triEval_makeEscapeUZ]
 have ms (j:Fin 3):pZ.map (evalRingHom z)*(d z hz).D.Pj j+
   cZ.map (evalRingHom z)*(d z hz).D.Cj j+bZ.map (evalRingHom z)*(d z hz).D.Bj j=0:=by
  have h:=congrArg (Polynomial.map (evalRingHom z)) (syz j)
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_zero,pmap z hz,cmap z hz,bmap z hz] using h
 have ⟨cp,bp⟩:=syzygy_prop_of_minor_ne_zero (ms r₁) (ms 2) (s r₁) (s 2)
  (by rwa [map_p z hz] at pzn)
 have n:p.comp (X^2)≠0:=fun e=> pne ((comp_X_sq_eq_zero_iff _).mp e)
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
theorem fit_load_of_low_gap (D:KerD45Data) (upper:D.W_F<5872020)
  (gap:B6401FactorBound.G_val D.W_F D.k D.Az<77501):
  2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i:=by
 have g:=B6401FactorBound.sum_2k_sub_1_le_G_val D.W_F D.k D.Az
 have h:=D.hWF_lo
 have many:=D.hAz_card
 change 1477300≤ D.Az.card at many
 rw[Finset.sum_sub_distrib,Finset.sum_const] at g
 simp only[nsmul_eq_mul,Nat.cast_id,mul_one] at g
 have cast:((∑ i∈D.Az,2*D.k i:ℕ):ℤ)=∑ i∈D.Az,2*(D.k i:ℤ):=by
  push_cast
  rfl
 rw[←cast] at g
 norm_num[wY] at h g ⊢
 omega
theorem remove_escapes_of_low_gap {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902) (upper:f.WF<5872020)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (d: ∀ z∈S,NativeAt f z (P z) (Az z))
  (detLoad:3*f.WF-8*wY+1<2*(∑ i:I,KerD45Data.detOrd (f.k i)))
  (gap: ∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<77501)
  (pd: ∀ z∈S,(P z).natDegree≤ wY)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  ∃ E:Finset K,E.card≤20000000000*q ∧
   ∀ z (hz:z∈S),z∉E → ¬EscapeUZero (d z hz).D:=by
 by_cases live:S.Nonempty
 ·obtain ⟨z,hz⟩:=live
  refine remove_escapes hq f seed S P Az d detLoad ?_ pd agree bad
  refine ⟨z,hz,?_⟩
  apply fit_load_of_low_gap
  ·rw[(d z hz).weight]
   exact upper
  ·rw[(d z hz).weight,(d z hz).orders,(d z hz).fitSet]
   exact gap z hz
 ·exact ⟨∅,by simp,fun z hz _=> (live ⟨z,hz⟩).elim⟩
end
section
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
abbrev escapeReserve (q:ℕ):=20000000000*q
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407HybridP64 (A linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def regular {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2∧¬ exceptional f i
noncomputable def three {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=3
end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407H16Total
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407HybridP64 (A linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open B6407MixedTotal (regular three)
end ProximityPrize.SubmissionBinaryLower.B6407H16Total
end
namespace ProximityPrize.SubmissionBinaryLower.B6407H16Total
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6407NativeLabelAssembly B6407Table4Common
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def exceptionalCount {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 count f.k 2-(regular f).card
noncomputable def nativeExceptional (D:KerD45Data):ℕ:=
 (Finset.univ.filter fun i:I=> D.k i=2 ∧
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card
theorem exceptional_eq_native {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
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
end ProximityPrize.SubmissionBinaryLower.B6407H16Total
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
open Polynomial
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
omit [CharP F 2] [PerfectRing F 2] in
theorem cap_add {u v:E} {m:ℤ}
  (a:u≠0→deg u≤m) (b:v≠0→deg v≤m) (n:u+v≠0):
  deg (u+v)≤m:=by
 by_cases un:u=0
 ·rw[un,zero_add] at n ⊢
  exact b n
 by_cases vn:v=0
 ·rw[vn,add_zero] at n ⊢
  exact a n
 exact (spatialDegree_add_le n).trans (max_le (a un) (b vn))
omit [PerfectRing F 2] in
private theorem source_lower (g M m l:E) (k:ℕ)
  (split:M=l+(m^k)^4):
  (g+m^k)^4=(g^4+M)+l:=by
 rw[show (g+m^k)^4=g^4+(m^k)^4 from add_pow_char_pow _ _ 2 2,split]
 rw[add_assoc,add_comm l,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem g_degree {g M m l:E} {s:ℤ} (s0:0≤s)
  (small:deg l<8) (split:M=l+m^8) (source:deg (g^4+M)≤s)
  (n: ∂ g≠0):4*deg (∂ g)≤s:=by
 let v:=g+m^2
 have v4:v^4=(g^4+M)+l:=source_lower g M m l 2 (by rw[split,←pow_mul])
 have d: ∂ v = ∂ g:=by unfold v;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have vn:v≠0:=by
  intro h
  apply n
  rw[←d,h]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 have le:=spatialDegree_add_le (v4 ▸ pow_ne_zero 4 vn)
 rw[←v4,spatialDegree_pow vn] at le
 have c:=rational_derivative_spatial_degree_le v (d ▸ n)
 rw[d] at c
 omega
theorem product_degree (R T ν:E) (n:ℤ) (tn:T≠0)
  (dν: ∂ ν≠0→deg (∂ ν)≤0)
  (td:4*deg T≤n)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
  (nz: ∂ (R*T)≠0):
  2*deg (∂ (R*T))≤n:=by
 have form: ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2:=by
  have h:R*T=(R+ν*T)*T+ν*T^2:=by
   linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
  rw[h,rationalDerivative_add,rationalDerivative_mul ν,rationalDerivative_square,mul_zero,add_zero]
 rw[form] at nz ⊢
 suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2)≤n/2 by omega
 refine cap_add ?_ ?_ nz
 ·intro dn
  have vn:R+ν*T≠0:=by
   intro e
   apply dn
   exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by rw[e,zero_mul];simp⟩
  have hd:=rational_derivative_spatial_degree_le _ dn
  rw[spatialDegree_mul vn tn] at hd
  have cap:=rd.resolve_left vn
  omega
 ·intro z
  have dn:=left_ne_zero_of_mul z
  rw[spatialDegree_mul dn (pow_ne_zero 2 tn),spatialDegree_pow tn]
  have low:=dν dn
  omega
theorem product_degree39 (R T ν:E) (n:ℤ) (tn:T≠0)
  (dν: ∂ ν≠0→deg (∂ ν)≤0)
  (td:4*deg T≤n)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
  (nz: ∂ (R*T)≠0):
  2*deg (∂ (R*T))≤n/2+2*deg T:=by
 have form: ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2:=by
  have h:R*T=(R+ν*T)*T+ν*T^2:=by
   linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
  rw[h,rationalDerivative_add,rationalDerivative_mul ν,rationalDerivative_square,mul_zero,add_zero]
 rw[form] at nz ⊢
 suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2)≤(n/2+2*deg T)/2 by omega
 refine cap_add ?_ ?_ nz
 ·intro dn
  have vn:R+ν*T≠0:=by
   intro e
   apply dn
   exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by rw[e,zero_mul];simp⟩
  have hd:=rational_derivative_spatial_degree_le _ dn
  rw[spatialDegree_mul vn tn] at hd
  have cap:=rd.resolve_left vn
  omega
 ·intro z
  have dn:=left_ne_zero_of_mul z
  rw[spatialDegree_mul dn (pow_ne_zero 2 tn),spatialDegree_pow tn]
  have low:=dν dn
  omega
theorem square_degree39 (R T ν U:E) (n:ℤ) (tn:T≠0)
  (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
  (low: ∃ h:E,deg (ν+h^4)<4)
  (eq:R/T=U^2) (dn: ∂ U≠0):
  8*deg (T*∂ U)≤n+4*deg T:=by
 obtain ⟨h,hh⟩:=low
 let V:=U+h^2
 have d: ∂ V = ∂ U:=by unfold V;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have vn:V≠0:=by
  intro z
  apply dn
  rw[←d,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 have low:2*deg V≤max 3 ((n-4*deg T)/4):=by
  have vv:V^2=(R+ν*T)/T+(ν+h^4):=by
   unfold V
   rw[add_pow_char _ _ 2,←pow_mul,add_div,eq,mul_div_cancel_right₀ _ tn]
   rw[add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have v2:=pow_ne_zero 2 vn
  have b:deg (V^2)≤max 3 ((n-4*deg T)/4):=by
   rw[vv] at v2 ⊢
   refine cap_add ?_ (fun _=> by omega) v2
   intro x
   have xn:R+ν*T≠0:=fun z=> x (by rw[z,zero_div])
   rw[spatialDegree_div xn tn]
   have lo:=rd.resolve_left xn
   omega
  rw[spatialDegree_pow vn] at b
  exact b
 have d0:=rational_derivative_spatial_degree_le V (d ▸ dn)
 rw[d] at d0
 rw[spatialDegree_mul tn dn]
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
 | .product=> R+T-(R+T)%2≤v
 | .quotient=> (R+T)%2=0∧G-G%2≤v
 | .even=> W%2=0∧(R+T)%2=0∧G%2=0∧J%2=0∧∃ U:ℤ,2*U=R-T∧T+U-U%2≤ v
 | .fourth=> W%2=0∧(R+T)%2=0∧(R-T)%4=0∧R+T-(R-T)%8≤v∧G%4=0∧(W-2*R)%4=0∧(G+J-2*R)%4=0
 | .eighth52=> W%2=0∧(R+T)%2=0∧(R-T)%4=0∧(R-T)%8=0∧G%4=0∧(W-2*R)%4=0∧(G+J-2*R)%4=0
 | .root41=> W%2=0∧(R-T)%4=0∧G%2=0∧G-G%4≤v
 | .tilt41=> W%2=0∧(R-T)%4=0∧G%4=0 ∧
   ∃ ξ ψ:ℤ,2*ξ=W-2*R∧2*ψ=G+J-2*R ∧
    T-ψ%2≤ v∧T+ξ-ξ%2-ψ≤ v
 | .logarithm=> G%2=0∧W-W%2-J-G≤v ∧ -(J%2)≤v
theorem flat_order {v:E} (vn:v≠0) (d: ∂ v=0) (x:F):
  ord x v % 2=0:=by
 by_contra b
 exact (rational_derivative_odd_order x vn (by omega)).1 d
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6407ExteriorHasse
open scoped BigOperators Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
theorem beta_quotient_flat_iff_polynomial {d e:F[X]} (en:e≠0) [PerfectRing F 2]:
  rationalDerivative (ι d/ι e)=0↔(d*e).derivative=0:=by
 have m (p:F[X]) (pn:p≠0):ι p≠0:=fun z=> pn
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 rw[rationalDerivative_fraction _ _ (m _ en)]
 constructor
 ·intro h
  by_contra! z
  exact div_ne_zero (m _ z) (pow_ne_zero 2 (m _ en)) h
 ·intro z
  rw[z,map_zero,zero_div]
theorem derivative_mul_zero_iff_coprime {d e:F[X]} (cop:IsCoprime d e):
  (d*e).derivative=0↔d.derivative=0∧e.derivative=0:=by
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
theorem beta_level_zero_excess_root_budget [IsAlgClosed F] (d e:F[X])
  (dn:d≠0) (en:e≠0) (diff:(d*e).derivative≠0):
  d.natDegree≤d.roots.toFinset.card+(d*e).derivative.natDegree:=by
 let roots:=d.roots.toFinset
 have localOrder (x:F) (_:x∈roots):d.rootMultiplicity x≤(d*e).derivative.rootMultiplicity x+1:=by
  have lo:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (d*e) x diff
  rw[rootMultiplicity_mul (mul_ne_zero dn en)] at lo
  omega
 have s:=Finset.sum_le_sum (s:=roots) localOrder
 rw[Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,
  sum_multiplicities_eq_degree d roots Finset.Subset.rfl] at s
 have b:=sum_multiplicities_le_degree (d*e).derivative roots
 change d.natDegree≤ roots.card+_
 omega
theorem beta_level_derivative_cap (j:ℕ) (M low high d e Mn:F[X])
  (small:0< low.natDegree∧low.natDegree<2^j) (en:e≠0)
  (linear:high.derivative.natDegree≤0) (split:M=low+high^(2^j))
  (source:Mn=M*e^(2^j)+d^(2^j)):
  (d*e).derivative.natDegree≤ e.natDegree+Mn.natDegree/(2^j):=by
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
 have pd:2^j*P.natDegree≤ Mn.natDegree∧2^j*e.natDegree≤ Mn.natDegree:=by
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
 have pCap:P.natDegree≤ Mn.natDegree/(2^j):=(Nat.le_div_iff_mul_le pos).mpr (by simpa only [mul_comm] using pd.1)
 have eCap:e.natDegree≤ Mn.natDegree/(2^j):=(Nat.le_div_iff_mul_le pos).mpr (by simpa only [mul_comm] using pd.2)
 have eq:(d*e).derivative=high.derivative*e^2+(P*e).derivative:=by
  have exp:P*e=d*e+high*e^2:=by unfold P;ring
  rw[exp,derivative_add,derivative_mul (f:=high),derivative_square,mul_zero,add_zero]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*high.derivative*e^2
 have h:(high.derivative*e^2).natDegree≤2*e.natDegree:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have t:(P*e).derivative.natDegree≤ P.natDegree+e.natDegree:=
  (natDegree_derivative_le (P*e)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have sum:=natDegree_add_le (high.derivative*e^2) (P*e).derivative
 rw[←eq] at sum
 omega
section Native
open B6407Table4Common B6407ExteriorNative B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
theorem linearized_power_split [PerfectRing F 2] (j:ℕ) (jp:0< j) (M:F[X])
  (linearized: ∀ n:ℕ,M.coeff n≠0 → ∃ j:ℕ,n=2^j) (lc:M.coeff 1≠0):
  ∃ low high:F[X],0< low.natDegree∧low.natDegree<2^j∧high.derivative.natDegree≤0 ∧
   M=low+high^(2^j):=by
 have jp':0<(2:ℕ)^j:=by positivity
 have jt:1<(2:ℕ)^j:=Nat.one_lt_pow (Nat.ne_of_gt jp) (by decide)
 let small:=M.support.filter (fun n=> n<2^j)
 let large:=M.support.filter (fun n=> 2^j≤ n)
 let co (n:ℕ):=((frobeniusEquiv F 2).symm^[j]) (M.coeff n)
 let low:= ∑ n∈small,monomial n (M.coeff n)
 let high:= ∑ n∈large,monomial (n/(2^j)) (co n)
 have power (n:ℕ) (hn:n∈large): ∃ k:ℕ,n=2^j*2^k:=by
  change n∈M.support.filter (fun n=> 2^j≤ n) at hn
  obtain ⟨hn,ge⟩:=Finset.mem_filter.mp hn
  obtain ⟨k,nform⟩:=linearized n (mem_support_iff.mp hn)
  have kge:j≤ k:=by
   by_contra! small
   rw[nform] at ge
   exact (not_le_of_gt (pow_lt_pow_right₀ (by decide:1<(2:ℕ)) small)) ge
  exact ⟨k-j,by rw[nform,← pow_add,show j+(k-j)=k by omega]⟩
 have lowCap:low.natDegree≤2^j-1:=by
  unfold low
  apply natDegree_sum_le_of_forall_le
  intro n hn
  change n∈M.support.filter (fun n=> n<2^j) at hn
  have lt:=(Finset.mem_filter.mp hn).2
  exact (natDegree_monomial_le _).trans (by omega)
 have hasLow:1∈small:=by
  change 1∈M.support.filter (fun n=> n<2^j)
  exact Finset.mem_filter.mpr ⟨mem_support_iff.mpr lc,jt⟩
 have oneCoeff:low.coeff 1=M.coeff 1:=by
  unfold low
  rw[finsetSum_coeff,Finset.sum_eq_single 1]
  ·rw[coeff_monomial,Finsupp.single_eq_same]
  ·intro n _ hn
   rw[coeff_monomial,Finsupp.single_eq_of_ne hn.symm]
  ·exact fun h=> (h hasLow).elim
 have lowPos:0< low.natDegree:=by
  by_contra! ld
  have e:=natDegree_le_iff_coeff_eq_zero.mp ld 1 (by decide)
  exact lc (oneCoeff.symm.trans e)
 have highDer:high.derivative.natDegree≤0:=by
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
 have hPow:high^(2^j)=∑ n∈large,monomial n (M.coeff n):=by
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
  change n∈M.support.filter (fun n=> 2^j≤ n) at b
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
 refine ⟨low,high,lowPos,by omega,highDer,?_⟩
 rw[hPow]
 unfold low
 rw[← Finset.sum_union apart,coverage]
 exact M.sum_monomial_eq.symm
theorem native_locator_eighth_split: ∃ low high:K[X],
  0< low.natDegree∧low.natDegree<8∧high.derivative.natDegree≤0∧Ndom=low+high^8:=by
 obtain ⟨linearized,lc⟩:=subDomPoly_linearized_and_coeff1 21 le_rfl
 rw[subDomPoly_21] at linearized lc
 exact linearized_power_split 3 (by decide) Ndom linearized lc
theorem native_locator_power_split (j:ℕ) (jp:0< j): ∃ low high:K[X],
  0< low.natDegree∧low.natDegree<2^j∧high.derivative.natDegree≤0∧Ndom=low+high^(2^j):=by
 obtain ⟨linearized,lc⟩:=subDomPoly_linearized_and_coeff1 21 le_rfl
 rw[subDomPoly_21] at linearized lc
 exact linearized_power_split j jp Ndom linearized lc
end Native
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
theorem ext_deriv {v:E} {m:ℤ} (h: ∂ v≠0→deg (∂ v)≤m)
  (n: ∂ (ext v)≠0):deg (∂ (ext v))≤m:=by
 rw[rationalDerivative_extend] at n ⊢
 have dn:=(_root_.map_ne_zero ext).mp n
 rw[spatialDegree_extend jK _ dn]
 exact h dn
private theorem muldeg (u v:K[X]):(u*v).natDegree≤u.natDegree+v.natDegree:=natDegree_mul_le
private theorem adddeg (u v:K[X]):(u+v).natDegree≤max u.natDegree v.natDegree:=natDegree_add_le _ _
theorem nu_low {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (n: ∂ (planeMap A.nu)≠0):deg (∂ (planeMap A.nu))≤0:=by
 obtain ⟨l,m,_,low,_,split⟩:=native_locator_eighth_split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree≤2:=by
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
 have hi:deg ((planeMap A.nu)^4+planeMap Ndom)≤2:=by
  rw[form,spatialDegree_algebraMap]
  exact_mod_cast sd
 have c:=g_degree (by decide:(0:ℤ)≤2) lo spl hi n
 omega
theorem nu_split39 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^4)<4:=by
 obtain ⟨l,m,_,bound,_,split⟩:=native_locator_power_split 4 (by decide)
 change l.natDegree<16 at bound
 change Ndom=l+m^16 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree≤2:=by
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
  simp[spatialDegree]
 rw[spatialDegree_extend jK _ (nz _ z),spatialDegree_algebraMap]
 exact_mod_cast sm
theorem nu_split52 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^8)<8:=by
 obtain ⟨l,m,_,bound,_,split⟩:=native_locator_power_split 5 (by decide)
 change l.natDegree<32 at bound
 change Ndom=l+m^32 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree≤2:=by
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
  simp[spatialDegree]
 rw[spatialDegree_extend jK _ (nz _ z),spatialDegree_algebraMap]
 exact_mod_cast sm
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
end UnitGroupOfNativeCompanionNormalized6432
