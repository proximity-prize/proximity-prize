import ProximityPrize.SubmissionBinaryLower.GradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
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
    (DiagonalSlots w W s q T d→K)→ₗ[K](Slots w W s q T→K) where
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
    (Slots w W s q T→K)→ₗ[K](DiagonalSlots w W s q T d→K) where
  toFun u i := u i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_extend (w W s q T d : ℕ) (u : DiagonalSlots w W s q T d→K) :
    restrict w W s q T d (extend w W s q T d u)=u := by
  funext ⟨i,hi⟩
  change (if h : grade i.1.val=d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩
  rw [dif_pos hi]

private theorem decode_zero {w W s q T d : ℕ} (u : DiagonalSlots w W s q T d→K)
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

theorem diagonal_source {w W s q T d : ℕ} (hw : 0<w) (u : DiagonalSlots w W s q T d→K) :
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

theorem span_diagonal [CharP K 2] {w W s q T d : ℕ} (hw : 0<w)
    (P : ContactPoly (Polynomial K)) (inv : contactDeriv P=0) (sp : P.natDegree≤s)
    (wg : wdeg w P≤W) (seed : mixed q P≤T) (yc : Homogeneous d P) :
    ∃ u : DiagonalSlots w W s q T d→K,source q T (extend w W s q T d u)=P := by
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
  {d : Fin (W+1) // tax w t J d.val≤W ∧ cut J d.val≤s ∧ cut J d.val*(q+h)≤T}

abbrev GradedSlots (w W s q T J t h : ℕ) :=
  (d : Grades w W s q T J t h) ×
    DiagonalSlots w (W-tax w t J d.val.val) (s-cut J d.val.val) q
      (T-cut J d.val.val*(q+h)) (d.val.val-cut J d.val.val)

noncomputable def seedSourceLM (w W s q T : ℕ) :
    (B6402QuotientSpace.Slots w W s q T→K) →ₗ[K] CP K where
  toFun := source q T
  map_add' := source_add
  map_smul' b u := by rw [source_smul, Algebra.smul_def]; rfl

noncomputable def gradedSlice (a : R K) (w W s q T J : ℕ)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→K)
    (d : Grades w W s q T J a.natDegree (seedDegree a)) : CP K :=
  source q (T-cut J d.val.val*(q+seedDegree a))
    (extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
      (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i => u ⟨d,i⟩))

noncomputable def gradedSource (a : R K) (w W s q T J : ℕ) :
    (GradedSlots w W s q T J a.natDegree (seedDegree a)→K) →ₗ[K] CP K where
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

theorem grade_term (a : R K) (w W s q T J : ℕ) (hw : 0<w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→K)
    (d : Grades w W s q T J a.natDegree (seedDegree a)) :
    Homogeneous d.val.val
      (nativeLinear a a.derivative^(cut J d.val.val)*gradedSlice a w W s q T J u d) := by
  have hd := diagonal_source hw (fun i => u ⟨d,i⟩)
  have h := homogeneous_mul (homogeneous_pow (nativeLinear_homogeneous a a.derivative)
    (cut J d.val.val)) hd
  simp only [Nat.mul_one] at h
  rw [show cut J d.val.val + (d.val.val - cut J d.val.val) = d.val.val from by unfold cut; omega] at h
  exact h

theorem grade_term_piece (a : R K) (w W s q T J : ℕ) (hw : 0<w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→K)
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

theorem gradedSource_injective {a : R K} (an : a≠0) (w W s q T J : ℕ) (hw : 0<w) :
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
    (w W s q T J : ℕ) (hw : 1<w) (P : CP K) (inv : contactDeriv P=0)
    (wt : wdeg w P≤W) (sl : P.natDegree≤s) (md : mixed q P≤T)
    (cap : (changedOrdinate (shearRatio a) P).natDegree≤J) :
    ∃ u, gradedSource a w W s q T J u=P := by
  obtain ⟨Q,props,total⟩ := graded_decomposition an ab w W s q T J hw inv wt sl md cap
  have each (d : Grades w W s q T J a.natDegree (seedDegree a)) :
      ∃ u : DiagonalSlots w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
          (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val)→K,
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
    (Subtype.val : Grades w W s q T J a.natDegree (seedDegree a)→Fin (W+1))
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
