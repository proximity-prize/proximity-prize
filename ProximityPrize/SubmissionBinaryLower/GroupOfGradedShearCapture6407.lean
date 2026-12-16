import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407

-- Source unit GradedShearSource6407.lean
section UnitOfGradedShearSource6407
set_option Elab.async false

-- merged module GradedShearDiagonal6407
section Merged_GradedShearDiagonal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402Cofactor
open B6407HomogeneousShear hiding grade
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev DiagonalSlots (w W s q T d : ℕ) :=
  {i : Slots w W s q T // grade i.1.val=d}

variable {K : Type*} [Field K]

noncomputable def extend (w W s q T d : ℕ) :
    (DiagonalSlots w W s q T d→ K)→ₗ[K](Slots w W s q T→ K) where
  toFun u i := if h : grade i.1.val=d then u ⟨i,h⟩ else 0
  map_add' u v := by
    funext i
    let pos := grade i.1.val=d
    change (if h : pos then (u+v) ⟨i,h⟩ else 0) =
      (if h : pos then u ⟨i,h⟩ else 0)+(if h : pos then v ⟨i,h⟩ else 0)
    by_cases h : pos <;> simp [h]
  map_smul' a u := by
    funext i
    let pos := grade i.1.val=d
    change (if h : pos then (a • u) ⟨i,h⟩ else 0) =
      a • (if h : pos then u ⟨i,h⟩ else 0)
    by_cases h : pos <;> simp [h]

noncomputable def restrict (w W s q T d : ℕ) :
    (Slots w W s q T→ K)→ₗ[K](DiagonalSlots w W s q T d→ K) where
  toFun u i := u i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_extend (w W s q T d : ℕ) (u : DiagonalSlots w W s q T d→ K) :
    restrict w W s q T d (extend w W s q T d u)=u := by
  funext ⟨i,hi⟩
  change (if h : grade i.1.val=d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩
  rw [dif_pos hi]

private theorem decode_zero {w W s q T d : ℕ} (u : DiagonalSlots w W s q T d→ K)
    (e : KerDIdx w W s) (h : ¬grade e.val=d) :
    decode (width q T) (extend w W s q T d u) e=0 := by
  unfold decode
  have ex : (fun t : Fin (width q T e) => extend w W s q T d u ⟨e,t⟩)=0 := by
    funext i
    change (if hi : grade e.val=d then u ⟨⟨e,i⟩,hi⟩ else 0)=0
    rw [dif_neg h]
  rw [ex,map_zero]
  rfl

private theorem basis_diagonal {R : Type*} [CommRing R] (e : ℕ×ℕ×ℕ×ℕ) (hr : e.2.1<2) :
    Homogeneous (grade e) (kerDBasisPoly (A:=R) e) := by
  rcases e with ⟨k,r,b,a⟩
  change r<2 at hr
  intro l j hj
  apply Polynomial.ext
  intro i
  rw [coeff_kerDBasisPoly k r b a hr,coeff_zero]
  change l+j≠2*b+r+k at hj
  by_cases r0 : r=0
  · rw [if_pos r0]
    have e : ¬ (l=k ∧ j=2*b ∧ i=2*a) := by
      rintro ⟨lh,jh,_⟩
      omega
    rw [if_neg e]
  · rw [if_neg r0]
    have r1 : r=1 := by omega
    have e : ¬ ((l=k ∧ j=2*b+1 ∧ i=2*a) ∨
        (l=k+1 ∧ j=2*b ∧ i=2*a+1)) := by
      rintro (⟨lh,jh,_⟩|⟨lh,jh,_⟩) <;> omega
    rw [if_neg e]

theorem diagonal_source {w W s q T d : ℕ} (hw : 0< w) (u : DiagonalSlots w W s q T d→ K) :
    Homogeneous d (source q T (extend w W s q T d u)) := by
  intro k j large
  unfold source
  simp only [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro e _
  by_cases h : grade e.val=d
  · simp only [cC,coeff_C_mul]
    have r := ((mem_kerDIdxFinset_iff _ _ _ hw _ _ _ _).mp e.property).1
    rw [basis_diagonal e.val r k j (fun g => large (g.trans h)),mul_zero]
  · rw [decode_zero u e h]
    simp [cC]

theorem span_diagonal [CharP K 2] {w W s q T d : ℕ} (hw : 0< w)
    (P : ContactPoly (Polynomial K)) (inv : contactDeriv P=0) (sp : P.natDegree≤ s)
    (wg : wdeg w P≤ W) (seed : mixed q P≤ T) (yc : Homogeneous d P) :
    ∃ u : DiagonalSlots w W s q T d→ K,source q T (extend w W s q T d u)=P := by
  obtain ⟨v,hv⟩ := source_spans hw P inv sp wg seed
  let u := restrict w W s q T d v
  have e : extend w W s q T d u=v := by
    funext i
    change (if hi : grade i.1.val=d then v i else 0)=v i
    split_ifs with hi
    · rfl
    · have rd := read_source hw v
      rw [hv] at rd
      rw [←congrFun rd i]
      unfold B6402QuotientSpace.read coord
      have top : i.1.val.1+(2*i.1.val.2.2.1+i.1.val.2.1)≠d := by
        unfold grade at hi
        omega
      have e := yc i.1.val.1 _ top
      rw [e]
      simp
  exact ⟨u,by rw [e]; exact hv⟩

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearDiagonal6407

-- merged module GradedShearSource6407
section Merged_GradedShearSource6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option Elab.async false
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K : Type*} [Field K] [CharP K 2]

abbrev Grades (w W s q T J t h : ℕ) :=
  {d : Fin (W+1) // tax w t J d.val≤ W ∧ cut J d.val≤ s ∧ cut J d.val*(q+h)≤ T}

abbrev GradedSlots (w W s q T J t h : ℕ) :=
  (d : Grades w W s q T J t h) ×
    DiagonalSlots w (W-tax w t J d.val.val) (s-cut J d.val.val) q
      (T-cut J d.val.val*(q+h)) (d.val.val-cut J d.val.val)

noncomputable def seedSourceLM (w W s q T : ℕ) :
    (B6402QuotientSpace.Slots w W s q T→ K) →ₗ[K] CP K where
  toFun := source q T
  map_add' := source_add
  map_smul' b u := by rw [source_smul, Algebra.smul_def]; rfl

noncomputable def gradedSlice (a : R K) (w W s q T J : ℕ)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→ K)
    (d : Grades w W s q T J a.natDegree (seedDegree a)) : CP K :=
  source q (T-cut J d.val.val*(q+seedDegree a))
    (extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
      (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i => u ⟨d,i⟩))

noncomputable def gradedSource (a : R K) (w W s q T J : ℕ) :
    (GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) →ₗ[K] CP K where
  toFun u := ∑ d : Grades w W s q T J a.natDegree (seedDegree a),
    nativeLinear a a.derivative^(cut J d.val.val)*gradedSlice a w W s q T J u d
  map_add' u v := by
    change (∑ d, nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J (u+v) d) =
      (∑ d, nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J u d)+
      (∑ d, nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J v d)
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    unfold gradedSlice
    rw [show (fun i => (u+v) ⟨d,i⟩) = (fun i => u ⟨d,i⟩)+(fun i => v ⟨d,i⟩) from rfl,
      map_add,source_add,mul_add]
  map_smul' b u := by
    change (∑ d, nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J (b • u) d)=
      b • (∑ d, nativeLinear a a.derivative^cut J d.val.val*gradedSlice a w W s q T J u d)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro d _
    unfold gradedSlice
    rw [show (fun i => (b • u) ⟨d,i⟩) = b • (fun i => u ⟨d,i⟩) from rfl,
      map_smul]
    rw [show source q _ (b • _) = b • source q _ _ from (seedSourceLM _ _ _ _ _).map_smul b _]
    exact mul_smul_comm _ _ _

theorem grade_term (a : R K) (w W s q T J : ℕ) (hw : 0< w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→ K)
    (d : Grades w W s q T J a.natDegree (seedDegree a)) :
    Homogeneous d.val.val
      (nativeLinear a a.derivative^(cut J d.val.val)*gradedSlice a w W s q T J u d) := by
  have hd := diagonal_source hw (fun i => u ⟨d,i⟩)
  have h := homogeneous_mul (homogeneous_pow (nativeLinear_homogeneous a a.derivative)
    (cut J d.val.val)) hd
  simp only [Nat.mul_one] at h
  rw [show cut J d.val.val + (d.val.val - cut J d.val.val) = d.val.val from by unfold cut; omega] at h
  exact h

theorem grade_term_piece (a : R K) (w W s q T J : ℕ) (hw : 0< w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→ K)
    (d : Grades w W s q T J a.natDegree (seedDegree a)) :
    piece d.val.val (gradedSource a w W s q T J u) =
      nativeLinear a a.derivative^(cut J d.val.val)*gradedSlice a w W s q T J u d := by
  change piece d.val.val (∑ d' : Grades w W s q T J a.natDegree (seedDegree a),
    nativeLinear a a.derivative^cut J d'.val.val*gradedSlice a w W s q T J u d') = _
  rw [piece_map_sum,Finset.sum_eq_single d]
  · exact piece_of_homogeneous (grade_term a w W s q T J hw u d)
  · intro e _ ne
    rw [piece_homogeneous_eq (grade_term a w W s q T J hw u e),if_neg]
    exact fun h => ne (Subtype.ext (Fin.ext h.symm))
  · simp

theorem gradedSource_injective {a : R K} (an : a≠0) (w W s q T J : ℕ) (hw : 0< w) :
    Function.Injective (gradedSource a w W s q T J) := by
  have lin := linear_slope (b:=a.derivative) an
  have ne : nativeLinear a a.derivative≠0 := by
    intro z
    rw [z,natDegree_zero] at lin
    contradiction
  intro u v eq
  funext ⟨d,i⟩
  have e := congrArg (piece d.val.val) eq
  rw [grade_term_piece a w W s q T J hw u d,grade_term_piece a w W s q T J hw v d] at e
  have sl := mul_left_cancel₀ (pow_ne_zero _ ne) e
  unfold gradedSlice at sl
  have readE := congrArg (B6402QuotientSpace.read w
    (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
    (T-cut J d.val.val*(q+seedDegree a))) sl
  rw [read_source hw,read_source hw] at readE
  have re := congrArg (restrict (K:=K) w (W-tax w a.natDegree J d.val.val)
    (s-cut J d.val.val) q (T-cut J d.val.val*(q+seedDegree a))
    (d.val.val-cut J d.val.val)) readE
  rw [restrict_extend,restrict_extend] at re
  exact congrFun re i

theorem gradedSource_complete {a : R K} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    (w W s q T J : ℕ) (hw : 1< w) (P : CP K) (inv : contactDeriv P=0)
    (wt : wdeg w P≤ W) (sl : P.natDegree≤ s) (md : mixed q P≤ T)
    (cap : (changedOrdinate (shearRatio a) P).natDegree≤ J) :
    ∃ u, gradedSource a w W s q T J u=P := by
  obtain ⟨Q,props,total⟩ := graded_decomposition an ab w W s q T J hw inv wt sl md cap
  have each (d : Grades w W s q T J a.natDegree (seedDegree a)) :
      ∃ u : DiagonalSlots w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
          (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val)→ K,
        source q (T-cut J d.val.val*(q+seedDegree a)) (extend _ _ _ _ _ _ u)=Q d.val.val := by
    obtain ⟨h,z,s,w,t,_,_⟩ := props d.val.val (Nat.lt_succ_iff.mp d.val.isLt)
    exact span_diagonal (by omega) _ z s w t h
  choose u eu using each
  refine ⟨fun d => u d.1 d.2,?_⟩
  let g (d : Fin (W+1)) := nativeLinear a a.derivative^(cut J d.val)*Q d.val
  have e : gradedSource a w W s q T J (fun d => u d.1 d.2)=
      ∑ d : Grades w W s q T J a.natDegree (seedDegree a),g d.val := by
    change (∑ d, nativeLinear a a.derivative^cut J d.val.val*
        gradedSlice a w W s q T J (fun d => u d.1 d.2) d)=_
    apply Finset.sum_congr rfl
    intro d _
    unfold gradedSlice g
    rw [eu d]
  rw [e]
  have sumE := Fintype.sum_of_injective
    (Subtype.val : Grades w W s q T J a.natDegree (seedDegree a)→ Fin (W+1))
    Subtype.val_injective (fun d => g d.val) g (fun d dh => by
      have hz : Q d.val=0 := by
        by_contra hn
        have legal := (props d.val (Nat.lt_succ_iff.mp d.isLt)).2.2.2.2.2.1 hn
        exact dh ⟨⟨d,legal⟩,rfl⟩
      simp [g,hz]) (fun _ => rfl)
  rw [sumE]
  change (∑ d : Fin (W+1),nativeLinear a a.derivative^(cut J d.val)*Q d.val)=P
  rw [Fin.sum_univ_eq_sum_range (fun d => nativeLinear a a.derivative^(cut J d)*Q d)]
  exact total

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearSource6407
end UnitOfGradedShearSource6407

-- Source unit GradedShearRank6407.lean
section UnitOfGradedShearRank6407
set_option Elab.async false

-- merged module GradedShearSourceBounds6407
section Merged_GradedShearSourceBounds6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option Elab.async false
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K : Type*} [Field K] [CharP K 2]

private theorem line_ne {a : R K} (an : a≠0) : nativeLinear a a.derivative≠0 := by
  intro z
  have h := linear_slope (b:=a.derivative) an
  rw [z,natDegree_zero] at h
  contradiction

theorem weight_power {a : R K} (an : a≠0) (w : ℕ) (hw : 1≤ w) (n : ℕ) :
    wdeg w (nativeLinear a a.derivative^n)=n*(w-1+a.natDegree) := by
  have Ln := line_ne an
  induction n with
  | zero =>
    simp only [pow_zero,zero_mul]
    apply Nat.eq_zero_of_le_zero
    apply (wdeg_le_iff _ _ _).mpr
    intro k j i h
    have kz : k=0 := by by_contra nk; simp [coeff_one,nk] at h
    subst k
    have jz : j=0 := by by_contra nj; simp [coeff_one,nj] at h
    subst j
    have iz : i=0 := by by_contra ni; simp [coeff_one,ni] at h
    simp [iz]
  | succ n ih =>
    rw [pow_succ,wdeg_mul w (pow_ne_zero _ Ln) Ln,ih,linear_weight w hw an,Nat.succ_mul]

theorem mixed_power {a : R K} (an : a≠0) (q n : ℕ) :
    mixed q (nativeLinear a a.derivative^n)=n*(q+seedDegree a) := by
  have Ln := line_ne an
  induction n with
  | zero =>
    simp only [pow_zero,zero_mul]
    apply Nat.eq_zero_of_le_zero
    apply (mixed_le_iff _ _ _).mpr
    intro k j i hz
    have kz : k=0 := by by_contra nk; simp [coeff_one,nk] at hz
    subst k
    have jz : j=0 := by by_contra nj; simp [coeff_one,nj] at hz
    subst j
    have iz : i=0 := by by_contra ni; simp [coeff_one,ni] at hz
    subst i
    simp
  | succ n ih => rw [pow_succ,mixed_mul q (pow_ne_zero _ Ln) Ln,ih,linear_mixed q an,Nat.succ_mul]

theorem gradedSource_bounds {a : R K} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    (w W s q T J : ℕ) (hw : 1< w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) :
    let P := gradedSource a w W s q T J u
    contactDeriv P=0 ∧ P.natDegree≤ s ∧ wdeg w P≤ W ∧ mixed q P≤ T ∧
      (changedOrdinate (shearRatio a) P).natDegree≤ J := by
  let D := Grades w W s q T J a.natDegree (seedDegree a)
  let LinePow (d : D) : CP K := nativeLinear a a.derivative^cut J d.val.val
  let Q (d : D) : CP K := gradedSlice a w W s q T J u d
  let term (d : D) := LinePow d*Q d
  have each (d : D) : contactDeriv (term d)=0 ∧ (term d).natDegree≤ s ∧
       wdeg w (term d)≤ W ∧ mixed q (term d)≤ T := by
    obtain ⟨qi,qs,qw,qt⟩ := source_bounds (show 0< w by omega)
      (extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
        (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i => u ⟨d,i⟩))
    change contactDeriv (Q d)=0 at qi
    change (Q d).natDegree≤_ at qs
    change wdeg w (Q d)≤_ at qw
    change mixed q (Q d)≤_ at qt
    have di : contactDeriv (LinePow d)=0 := contactDeriv_pow _ _ (linear_contact a)
    have rn : LinePow d≠0 := pow_ne_zero _ (line_ne an)
    have sl : (LinePow d).natDegree=cut J d.val.val := by
      unfold LinePow
      rw [natDegree_pow,linear_slope (b:=a.derivative) an,mul_one]
    have rw' : wdeg w (LinePow d)=tax w a.natDegree J d.val.val :=
      weight_power an w hw.le _
    have rt : mixed q (LinePow d)=cut J d.val.val*(q+seedDegree a) :=
      mixed_power an q _
    obtain ⟨gap,ss,tt⟩ := d.property
    refine ⟨by simp [term,contactDeriv_mul,di,qi],natDegree_mul_le.trans (by omega),?_,?_⟩
    · by_cases zero : Q d=0
      · simp [term,zero,wdeg]
      · unfold term
        rw [wdeg_mul _ rn zero,rw']
        omega
    · by_cases zero : Q d=0
      · apply (mixed_le_iff _ _ _).mpr
        simp [term,zero]
      · unfold term
        rw [mixed_mul _ rn zero,rt]
        omega
  have jet (d : D) : ∀ k,
      ((shift (shearRatio a) (baseChange (F:=FractionRing (R K)) (term d))).coeff k).natDegree≤ J := by
    have hom := grade_term a w W s q T J (by omega) u d
    change Homogeneous d.val.val (term d) at hom
    apply (homogeneous_univariate_cap
      (homogeneous_shift (homogeneous_baseChange (F:=FractionRing (R K)) hom) (shearRatio a))).mpr
    rw [dehom_shift,dehom_baseChange]
    apply (primitive_line_power (F:=FractionRing (R K)) an ab _ _).mp
    change line a a.derivative^cut J d.val.val ∣ dehom (LinePow d*Q d)
    unfold LinePow
    rw [map_mul,map_pow,dehom_nativeLinear]
    exact dvd_mul_right _ _
  change contactDeriv (∑ d : D,term d)=0 ∧ (∑ d : D,term d).natDegree≤ s ∧
      wdeg w (∑ d : D,term d)≤ W ∧ mixed q (∑ d : D,term d)≤ T ∧
      (changedOrdinate (shearRatio a) (∑ d : D,term d)).natDegree≤ J
  refine ⟨?_,natDegree_sum_le_of_forall_le _ _ (fun d _ => (each d).2.1),?_,?_,?_⟩
  · have e (A : Finset D) : contactDeriv (∑ d∈A,term d)=0 := by
      induction A using Finset.induction_on with
      | empty => simp [contactDeriv]
      | insert d A h ih => rw [Finset.sum_insert h,contactDeriv_add,(each d).1,ih,zero_add]
    exact e _
  · apply (wdeg_le_iff _ _ _).mpr
    intro k j i hz
    simp only [finsetSum_coeff] at hz
    obtain ⟨d,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact (wdeg_le_iff _ _ _).mp (each d).2.2.1 k j i hs
  · apply (mixed_le_iff _ _ _).mpr
    intro k j i hz
    simp only [finsetSum_coeff] at hz
    obtain ⟨d,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have h := (mixed_le_iff _ _ _).mp (each d).2.2.2 k j i hs
    simp only [finsetSum_coeff]
    have degBound : (∑ e : D, (((term e).coeff k).coeff j).coeff i).natDegree≤ T-q*(j+k) := by
      apply natDegree_sum_le_of_forall_le
      intro e _
      by_cases es : (((term e).coeff k).coeff j).coeff i=0
      · rw [es,natDegree_zero]
        exact Nat.zero_le _
      · have := (mixed_le_iff _ _ _).mp (each e).2.2.2 k j i es
        omega
    omega
  · apply (changedOrdinate_cap _ _ _).mpr
    intro k
    rw [map_sum,map_sum,finsetSum_coeff]
    exact natDegree_sum_le_of_forall_le _ _ fun d _ => jet d k

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearSourceBounds6407

-- merged module GradedShearRank6407
section Merged_GradedShearRank6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402Cofactor B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option Elab.async false
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def gradedBad (a : R K) (w W s q T J : ℕ) (F : CP K) :
    Submodule K (GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) :=
  (LinearMap.range (LinearMap.mulLeft K F)).comap (gradedSource a w W s q T J)

theorem changedOrdinate_mul (a : R K) (F G : CP K) :
    changedOrdinate (shearRatio a) (F*G)=
      changedOrdinate (shearRatio a) F * changedOrdinate (shearRatio a) G := by
  unfold changedOrdinate
  simp only [map_mul]

theorem changedOrdinate_ne_zero (a : R K) {F : CP K} (fn : F≠0) :
    changedOrdinate (shearRatio a) F≠0 := by
  intro eq
  apply fn
  have swapped : Polynomial.Bivariate.swap
      (shift (shearRatio a) (baseChange (F:=FractionRing (R K)) F))=0 := eq
  have shifted : shift (shearRatio a) (baseChange (F:=FractionRing (R K)) F)=0 :=
    Polynomial.Bivariate.swap.injective (swapped.trans (map_zero _).symm)
  have based : baseChange (F:=FractionRing (R K)) F=0 :=
    (taylorEquiv (C (shearRatio a)*Polynomial.X)).injective
      (shifted.trans (map_zero _).symm)
  ext k j
  have e := congrArg (fun P => P.coeff k) based
  rw [baseCoeff,coeff_zero] at e
  have ee : F.coeff k = 0 := (Polynomial.map_injective
    (algebraMap (R K) (FractionRing (R K)))
    (IsFractionRing.injective (R K) (FractionRing (R K)))) (by simpa using e)
  simp [ee]

attribute [local irreducible] gradedSource changedOrdinate

theorem gradedBad_inj {a : R K} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    (w W s q T J : ℕ) (hw : 1< w) (F : CP K)
    (fn : F≠0) (lin : F.natDegree=1) (inv : contactDeriv F=0)
    (cap : (changedOrdinate (shearRatio a) F).natDegree=4) :
    ∃ f : gradedBad a w W s q T J F→ₗ[K]
        (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (seedDegree a)→ K),
      Function.Injective f := by
  let bad := gradedBad a w W s q T J F
  let src := gradedSource a w W s q T J
  let mulF := LinearMap.mulLeft K F
  have mi : Function.Injective mulF := fun _ _ e => mul_left_cancel₀ fn e
  let inside : bad→ₗ[K]LinearMap.range mulF :=
    LinearMap.codRestrict (LinearMap.range mulF) (src.comp bad.subtype) fun u => u.property
  let H : bad→ₗ[K]CP K := (LinearEquiv.ofInjective mulF mi).symm.toLinearMap.comp inside
  have e (u : bad) : src u.val=F*H u := by
    have h := (LinearEquiv.ofInjective mulF mi).apply_symm_apply (inside u)
    exact (congrArg Subtype.val h).symm
  let co := gradedSource a w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4)
  have ci : Function.Injective co := gradedSource_injective an w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) (by omega)
  have mem (u : bad) : H u∈LinearMap.range co := by
    by_cases hz : H u=0
    · rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨gi,gs,gw,gm,gy⟩ := gradedSource_bounds an ab w W s q T J hw u.val
    change contactDeriv (src u.val)=0 at gi
    change (src u.val).natDegree≤ s at gs
    change wdeg w (src u.val)≤ W at gw
    change mixed q (src u.val)≤ T at gm
    change (changedOrdinate (shearRatio a) (src u.val)).natDegree≤ J at gy
    rw [e u,contactDeriv_mul,inv,zero_mul,zero_add] at gi
    rw [e u,natDegree_mul fn hz,lin] at gs
    rw [e u,wdeg_mul _ fn hz] at gw
    rw [e u,mixed_mul _ fn hz] at gm
    rw [e u,changedOrdinate_mul,
      natDegree_mul (changedOrdinate_ne_zero a fn) (changedOrdinate_ne_zero a hz),cap] at gy
    obtain ⟨v,hv⟩ := gradedSource_complete an ab w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) hw (H u)
      ((mul_eq_zero.mp gi).resolve_left fn) (by omega) (by omega) (by omega) (by omega)
    exact ⟨v,hv⟩
  let into := LinearMap.codRestrict (LinearMap.range co) H mem
  let out := (LinearEquiv.ofInjective co ci).symm.toLinearMap
  refine ⟨out.comp into,?_⟩
  intro u v h
  change out (into u)=out (into v) at h
  have hin : into u=into v := (LinearEquiv.ofInjective co ci).symm.injective h
  have underlying : H u=H v := congrArg Subtype.val hin
  have seq : src u.val=src v.val := by rw [e u,e v,underlying]
  have si : Function.Injective src := gradedSource_injective an w W s q T J (by omega)
  exact Subtype.ext (si seq)

theorem graded_proper {a : R K} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    (w W s q T J : ℕ) (hw : 1< w) (F : CP K)
    (hirr : Irreducible F) (hLift : Irreducible (liftCRat F))
    (lin : F.natDegree=1) (inv : contactDeriv F=0)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→ K)
    (outside : u∉gradedBad a w W s q T J F) :
    resultant F (gradedSource a w W s q T J u) 1 s≠0 := by
  let G := gradedSource a w W s q T J u
  have uni := gradedSource_injective an w W s q T J (by omega)
  have Gne : G≠0 := by
    intro e
    have u0 : u=0 := uni (e.trans (map_zero _).symm)
    exact outside (u0 ▸ Submodule.zero_mem _)
  obtain ⟨gi,gs,gw,gm,_⟩ := gradedSource_bounds an ab w W s q T J hw u
  apply resultant_ne_zero_of_not_dvd F G 1 s hLift lin (by decide) gs Gne
  rintro ⟨c,h⟩
  obtain ⟨P,e,_,_,_,_⟩ := bounded_cofactor hirr (by omega) Gne inv gi q T w W s gs gw gm ⟨c,h⟩
  exact outside ⟨P,e.symm⟩

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearRank6407
end UnitOfGradedShearRank6407

-- Source unit RectangularRegular6407.lean
section UnitOfRectangularRegular6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularRegular

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open B6407RectangularOrdinate P64LineOrder
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X

theorem ordinate_cap (F G : ContactPoly (Polynomial K)) (s J : ℕ)
    (hF : ydeg F≤4) (hG : ydeg G≤ J) : (resultant F G 1 s).natDegree≤ J+4*s := by
  rw [resultant_deg1_char2]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have small : j≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h0 := (ydeg_le_iff F 4).mp hF 0
  have h1 := (ydeg_le_iff F 4).mp hF 1
  have g := (ydeg_le_iff G J).mp hG j
  have x := natDegree_pow_le_of_le j h0
  have y := natDegree_pow_le_of_le (s-j) h1
  have gx := natDegree_mul_le (p:=G.coeff j) (q:=F.coeff 0^j)
  exact natDegree_mul_le.trans (by omega)

def Surplus (F : ContactPoly (Polynomial K)) (w W s q T H m b J : ℕ) : Prop :=
  Fintype.card I*(Fintype.card (Seeds m s q T)+Fintype.card (Tests m s b J (T+s*H)))+
      Fintype.card (CappedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-ydeg F)) <
      Fintype.card (CappedSlots w W s q T J)+Fintype.card I*Fintype.card (Seeds (m-2) (s-1) q (T-H))


theorem interpolate {w W WF s q T H m b J : ℕ}
    (hw : 0< w) (hs : 1≤ s) (hH : H≤ T)
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (surplus : Surplus (I:=I) F w W s q T H m b J) :
    ∃ (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ ydeg (source q T u)≤ J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m) ∧
      (∀ i,∀ l< b,∀ j,2*m+3*s≤2*l+j → j≤ J+4*s →
        ((phi F (x i) (y i) u).coeff j).coeff (2*l)=0) := by
  classical
  let U := CappedSlots w W s q T J→ K
  let V := Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H
  let L : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let primaryRows := (primary (fun _ : I => m) (fun _ => 2) x y fc).comp L
  let extraRows : (U×V)→ₗ[K](I→ Tests m s b J (T+s*H)→ K) :=
    LinearMap.pi (fun i => (equations F (x i) (y i) m b J (T+s*H)).comp
      ((extend w W s q T J).comp (LinearMap.fst K U V)))
  let rows := primaryRows.prod extraRows
  let out := LinearMap.fst K U V
  have hfc := heq ▸ height
  have unique : ∀ a,rows a=0 → out a=0 → a=0 := by
    rintro ⟨u,v⟩ hz hu
    have p : primary (fun _ : I => m) (fun _ => 2) x y fc (extend w W s q T J u,v)=0 := congrArg Prod.fst hz
    change u=0 at hu
    have zu : extend w W s q T J u=0 := by rw [hu,map_zero]
    have zv : v=0 := zero_aux (fun _ : I => m) (fun _ => 2) x y fc hw hs hH hy hfc ord exactOrd
      (extend w W s q T J u,v) p zu
    simp [hu,zv]
  have sz :
      Module.finrank K (Rows K (fun _ : I => m) s q T × (I→ Tests m s b J (T+s*H)→ K))+
        Module.finrank K (CappedSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (J-ydeg F)→ K) <
      Module.finrank K (U×V) := by
    simp only [Rows,U,V,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,slope]
    unfold Surplus at surplus
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.cast_id] using surplus
  obtain ⟨⟨u,v⟩,hz,hout⟩ := exists_outside_multiples rows out (cappedMultiples F w W s q T J) unique sz
  let a := extend w W s q T J u
  have hp : primary (fun _ : I => m) (fun _ => 2) x y fc (a,v)=0 := congrArg Prod.fst hz
  have proper := proper_capped F w W s q T J hw hirr (by omega) inv hirrK u hout
  refine ⟨a,v, slope ▸ proper,capped_source hw u,?_,?_⟩
  · exact kernel_contact (fun _ : I => m) (fun _ => 2) x y fc hw hs hH hy hfc (a,v) hp
  · have he : extraRows (u,v)=0 := congrArg Prod.snd hz
    intro i l hl j lo hi
    have hu : equations F (x i) (y i) m b J (T+s*H) a=0 := congrFun he i
    exact tests_zero F (x i) (y i) m b J H hw (hy i) height a hu l j hl lo hi

theorem equation [DecidableEq I] {w W WF s q T H m b J : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hb : b≤ m)
    (x : I↪K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (yF : ydeg F≤4) (quart : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (regular : ∀ i,evalXAt (F.coeff 1) (x i)≠0)
    (surplus : Surplus (I:=I) F w W s q T H m b J) :
    ∃ (G : ContactPoly (Polynomial K)) (E : Finset K),
      resultant F G 1 s≠0 ∧ mixed q G≤ T ∧ (resultant F G 1 s).natDegree≤ J+4*s ∧
      E.card≤ Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤ w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval (resultant F G 1 s) z P=0 := by
  classical
  have hw0 : 0< w := by omega
  obtain ⟨u,v,proper,yG,primary,tests⟩ :=
    interpolate hw0 hs hH x y hy fc F heq height hirr slope inv hirrK ord exactOrd surplus
  let G := source q T u
  obtain ⟨Gd,Gr,Gw,Gz⟩ := source_bounds hw0 u
  have qcap := ordinate_cap F G s J yF yG
  have top_ne : F.coeff 1≠0 := by rw [←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hirr.ne_zero
  have orders (i : I) : OrdGE (resultant F G 1 s) (x i) (y i) (2*m+3*s) := by
    rw [heq]
    have o := B6401ResLineOrd.ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (heq ▸ top_ne) (ord i) (primary i)
    simpa only [G,source,show (2:ℕ)≠0 by decide,ite_false,show 2*2-1=3 by decide,Nat.mul_comm 3 s] using o
  have form (i : I) : ordinateHom (x i) (y i) (F.coeff 1)=monomial 4 (B6402RegularWitness.quartic F (x i)) := by
    have h := B6402OrderTwoFibres.form hw0 (x i) (y i) fc F heq (ord i) slope inv quart.le
    simpa only [B6402RegularWitness.top F (x i) (y i) quart.le] using h
  obtain ⟨E,hE,safe⟩ := B6402RegularExceptions.excluded F q H height x Finset.univ
    (fun i _ => B6402RegularExceptions.nonzero_quartic F (x i) (y i) (regular i) (form i))
  have loc (i : I) : C ((X : (Polynomial K)[X])-C (C (x i)))^(2*b)∣resultant F G 1 s := by
    apply B6402RegularLocator.regular_locator F G (x i) (y i) m b s J
      slope.le Gr inv Gd _ qcap (orders i) (tests i)
    intro h
    obtain ⟨a,e⟩ := h
    exact regular i (by simp [evalXAt,e])
  refine ⟨G,E,proper,Gz,qcap,by simpa only [Finset.card_univ] using hE,?_⟩
  intro z hz P fits pd agree root load
  have primary' (i : I) := primary i
  have mm : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
      localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i)))
      (if i∈(Finset.univ : Finset I) then m else m-b) := by
    intro i
    simpa only [Finset.mem_univ,ite_true] using primary' i
  apply (B6402WitnessRootLoad.witness_vanish (d:=1) (by omega : 1≤ w) x y z P pd fc (decode (width q T) u)
    (fun i => multiplier (decode (localWidth q (T-H)) (v i))) F G heq rfl slope le_rfl Gr Gw Finset.univ fits m b hb
    mm root (fun i hi => (agree i).mp hi) _ (by simpa only [Finset.card_univ] using load)).2
  intro i _ hm
  have miss : P.eval (x i)≠(y i).eval z := fun hit => hm ((agree i).mpr hit)
  exact B6402RegularWitness.regular_miss F G (x i) (y i) z P s b slope.le Gr root (form i)
    (safe z hz i (Finset.mem_univ _)) miss (loc i)

theorem ordinary_equation [DecidableEq I] {w W WF s q T H m b J : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hb : b≤ m)
    (x : I↪K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (yF : ydeg F≤4) (quart : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (regular : ∀ i,evalXAt (F.coeff 1) (x i)≠0)
    (surplus : Surplus (I:=I) F w W s q T H m b J) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),
      Q≠0 ∧ Q.natDegree≤ J+4*s ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧ E.card≤ Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤ w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  obtain ⟨G,E,proper,gheight,cap,ce,roots⟩ := equation hw hs hH hb x y hy fc F heq
    height hirr slope inv hirrK yF quart ord exactOrd regular surplus
  let Q : BiPoly (Polynomial K) := resultant F G 1 s
  have wgt : P64Found.WtLE (F:=K) 0 q 1 (T+s*H) Q :=
    B6402RegularSystem.resultant_weight F G q H T s height gheight
  have seed (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤ T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h := wgt a j n ne
    simp only [zero_mul,zero_add,one_mul] at h
    omega
  exact ⟨Q,E,proper,cap,seed,ce,roots⟩

end ProximityPrize.SubmissionBinaryLower.B6407RectangularRegular
end UnitOfRectangularRegular6407

-- Source unit ScaledShearCapture6407.lean
section UnitOfScaledShearCapture6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularRegular

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open B6407RectangularOrdinate P64LineOrder
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X

theorem equation_from_solution [DecidableEq I] {w W WF s q T H m b J : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hb : b≤ m)
    (x : I↪K) (y : I→ K[X])
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (quart : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (regular : ∀ i,evalXAt (F.coeff 1) (x i)≠0)
    (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H)
    (proper : resultant F (source q T u) 1 s≠0)
    (qcap : (resultant F (source q T u) 1 s).natDegree≤ J+4*s)
    (primary : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
      localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m)
    (tests : ∀ i,∀ l< b,∀ j,2*m+3*s≤2*l+j → j≤ J+4*s →
      ((phi F (x i) (y i) u).coeff j).coeff (2*l)=0) :
    ∃ (G : ContactPoly (Polynomial K)) (E : Finset K),
      resultant F G 1 s≠0 ∧ mixed q G≤ T ∧ (resultant F G 1 s).natDegree≤ J+4*s ∧
      E.card≤ Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤ w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval (resultant F G 1 s) z P=0 := by
  classical
  have hw0 : 0< w := by omega
  let G := source q T u
  obtain ⟨Gd,Gr,Gw,Gz⟩ := source_bounds hw0 u
  have top_ne : F.coeff 1≠0 := by rw [←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hirr.ne_zero
  have orders (i : I) : OrdGE (resultant F G 1 s) (x i) (y i) (2*m+3*s) := by
    rw [heq]
    have o := B6401ResLineOrd.ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (heq ▸ top_ne) (ord i) (primary i)
    simpa only [G,source,show (2:ℕ)≠0 by decide,ite_false,show 2*2-1=3 by decide,Nat.mul_comm 3 s] using o
  have form (i : I) : ordinateHom (x i) (y i) (F.coeff 1)=monomial 4 (B6402RegularWitness.quartic F (x i)) := by
    have h := B6402OrderTwoFibres.form hw0 (x i) (y i) fc F heq (ord i) slope inv quart.le
    simpa only [B6402RegularWitness.top F (x i) (y i) quart.le] using h
  obtain ⟨E,hE,safe⟩ := B6402RegularExceptions.excluded F q H height x Finset.univ
    (fun i _ => B6402RegularExceptions.nonzero_quartic F (x i) (y i) (regular i) (form i))
  have loc (i : I) : C ((X : (Polynomial K)[X])-C (C (x i)))^(2*b)∣resultant F G 1 s := by
    apply B6402RegularLocator.regular_locator F G (x i) (y i) m b s J
      slope.le Gr inv Gd _ qcap (orders i) (tests i)
    intro h
    obtain ⟨a,e⟩ := h
    exact regular i (by simp [evalXAt,e])
  refine ⟨G,E,proper,Gz,qcap,by simpa only [Finset.card_univ] using hE,?_⟩
  intro z hz P fits pd agree root load
  have primary' (i : I) := primary i
  have mm : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
      localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i)))
      (if i∈(Finset.univ : Finset I) then m else m-b) := by
    intro i
    simpa only [Finset.mem_univ,ite_true] using primary' i
  apply (B6402WitnessRootLoad.witness_vanish (d:=1) (by omega : 1≤ w) x y z P pd fc (decode (width q T) u)
    (fun i => multiplier (decode (localWidth q (T-H)) (v i))) F G heq rfl slope le_rfl Gr Gw Finset.univ fits m b hb
    mm root (fun i hi => (agree i).mp hi) _ (by simpa only [Finset.card_univ] using load)).2
  intro i _ hm
  have miss : P.eval (x i)≠(y i).eval z := fun hit => hm ((agree i).mpr hit)
  exact B6402RegularWitness.regular_miss F G (x i) (y i) z P s b slope.le Gr root (form i)
    (safe z hz i (Finset.mem_univ _)) miss (loc i)

end ProximityPrize.SubmissionBinaryLower.B6407RectangularRegular
end UnitOfScaledShearCapture6407

-- Source unit TotalDegreeInterpolation6407.lean
section UnitOfTotalDegreeInterpolation6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open P64LineOrder
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X

def TotalSurplus (F : ContactPoly (Polynomial K)) (w W s q T H m b J : ℕ) : Prop :=
  Fintype.card I*(Fintype.card (Seeds m s q T)+Fintype.card (Tests m s b J (T+s*H)))+
      Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-totalDegree F)) <
      Fintype.card (TotalSlots w W s q T J)+Fintype.card I*Fintype.card (Seeds (m-2) (s-1) q (T-H))

theorem interpolate_total {w W WF s q T H m b J : ℕ}
    (hw : 0< w) (hs : 1≤ s) (hH : H≤ T)
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (surplus : TotalSurplus (I:=I) F w W s q T H m b J) :
    ∃ (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ totalDegree (source q T u)≤ J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m) ∧
      (∀ i,∀ l< b,∀ j,2*m+3*s≤2*l+j → j≤ J+4*s →
        ((phi F (x i) (y i) u).coeff j).coeff (2*l)=0) := by
  classical
  let U := TotalSlots w W s q T J→ K
  let V := Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H
  let L : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let primaryRows := (primary (fun _ : I => m) (fun _ => 2) x y fc).comp L
  let extraRows : (U×V)→ₗ[K](I→ Tests m s b J (T+s*H)→ K) :=
    LinearMap.pi (fun i => (equations F (x i) (y i) m b J (T+s*H)).comp
      ((extend w W s q T J).comp (LinearMap.fst K U V)))
  let rows := primaryRows.prod extraRows
  let out := LinearMap.fst K U V
  have hfc := heq ▸ height
  have unique : ∀ a,rows a=0 → out a=0 → a=0 := by
    rintro ⟨u,v⟩ hz hu
    have p : primary (fun _ : I => m) (fun _ => 2) x y fc (extend w W s q T J u,v)=0 := congrArg Prod.fst hz
    change u=0 at hu
    have zu : extend w W s q T J u=0 := by rw [hu,map_zero]
    have zv : v=0 := zero_aux (fun _ : I => m) (fun _ => 2) x y fc hw hs hH hy hfc ord exactOrd
      (extend w W s q T J u,v) p zu
    simp [hu,zv]
  have sz :
      Module.finrank K (Rows K (fun _ : I => m) s q T × (I→ Tests m s b J (T+s*H)→ K))+
        Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (J-totalDegree F)→ K) <
      Module.finrank K (U×V) := by
    simp only [Rows,U,V,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,slope]
    unfold TotalSurplus at surplus
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.cast_id] using surplus
  obtain ⟨⟨u,v⟩,hz,hout⟩ := exists_outside_multiples rows out (totalMultiples F w W s q T J) unique sz
  let a := extend w W s q T J u
  have hp : primary (fun _ : I => m) (fun _ => 2) x y fc (a,v)=0 := congrArg Prod.fst hz
  have proper := proper_total F w W s q T J hw hirr (by omega) inv hirrK u hout
  refine ⟨a,v, slope ▸ proper,total_source hw u,?_,?_⟩
  · exact kernel_contact (fun _ : I => m) (fun _ => 2) x y fc hw hs hH hy hfc (a,v) hp
  · have he : extraRows (u,v)=0 := congrArg Prod.snd hz
    intro i l hl j lo hi
    have hu : equations F (x i) (y i) m b J (T+s*H) a=0 := congrFun he i
    exact tests_zero F (x i) (y i) m b J H hw (hy i) height a hu l j hl lo hi


/-- Proper resultant and the original-label capture furnished by the
total-degree source, with symbolic dimensions kept throughout interpolation. -/
theorem ordinary_total_equation [DecidableEq I] {w W WF s q T H m b J : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hb : b≤ m)
    (x : I↪K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (f0 : (F.coeff 0).natDegree≤5) (quart : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (regular : ∀ i,evalXAt (F.coeff 1) (x i)≠0)
    (surplus : TotalSurplus (I:=I) F w W s q T H m b J) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),
      Q≠0 ∧ Q.natDegree≤ J+4*s ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧ E.card≤ Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤ w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  obtain ⟨u,v,proper,total,primary,tests⟩ := interpolate_total (by omega : 0< w) hs hH x y hy fc F heq height
    hirr slope inv hirrK ord exactOrd surplus
  let G := source q T u
  have oCap : (resultant F G 1 s).natDegree≤ J+4*s := by
    apply B6402MissedFibres.resultant_ordinate_degree F G s J f0 quart.le
    intro j _ ne
    exact totalCap_coeff (totalDegree_le.mp total) j ne
  obtain ⟨G',E,proper',gheight,cap,ce,roots⟩ := B6407RectangularRegular.equation_from_solution
    hw hs hb x y fc F heq height hirr slope inv quart ord regular u v proper oCap primary tests
  let Q : BiPoly (Polynomial K) := resultant F G' 1 s
  have wgt : P64Found.WtLE (F:=K) 0 q 1 (T+s*H) Q :=
    B6402RegularSystem.resultant_weight F G' q H T s height gheight
  have seed (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤ T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h := wgt a j n ne
    simp only [zero_mul,zero_add,one_mul] at h
    omega
  exact ⟨Q,E,proper',cap,seed,ce,roots⟩

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
end UnitOfTotalDegreeInterpolation6407

-- Source unit GradedShearCapture6407.lean
section UnitOfGradedShearCapture6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]

theorem equation_from_sheared_solution [DecidableEq I] {w W WF s q T H m b J : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hb : b≤ m)
    (x : I↪K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (f0 : (F.coeff 0).natDegree≤5) (quart : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (regular : ∀ i,evalXAt (F.coeff 1) (x i)≠0)
    (a : Polynomial (Polynomial K))
    (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H)
    (proper : resultant F (source q T u) 1 s≠0)
    (factor : (changedOrdinate (shearRatio a) F).natDegree≤4)
    (sourceCap : (changedOrdinate (shearRatio a) (source q T u)).natDegree≤ J)
    (primary : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m)
    (tests : ∀ i,∀ l< b,∀ j,2*m+3*s≤2*l+j → j≤ J+4*s →
        ((phi F (x i) (y i) u).coeff j).coeff (2*l)=0) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),
      Q≠0 ∧ Q.natDegree≤ J+4*s ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧ E.card≤ Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤ w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  have gs := (source_bounds (by omega : 0< w) u).2.1
  have oCap := native_resultant_cap (shearRatio a) F (source q T u) s J slope gs factor sourceCap
  obtain ⟨G',E,proper',gheight,cap,ce,roots⟩ := B6407RectangularRegular.equation_from_solution
    hw hs hb x y fc F heq height hirr slope inv quart ord regular u v proper oCap primary tests
  let Q : BiPoly (Polynomial K) := resultant F G' 1 s
  have wgt : P64Found.WtLE (F:=K) 0 q 1 (T+s*H) Q :=
    B6402RegularSystem.resultant_weight F G' q H T s height gheight
  have seed (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤ T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h := wgt a j n ne
    simp only [zero_mul,zero_add,one_mul] at h
    omega
  exact ⟨Q,E,proper',cap,seed,ce,roots⟩

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end UnitOfGradedShearCapture6407
