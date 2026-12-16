import ProximityPrize.SubmissionBinaryLower.GradedShearSource6407
import ProximityPrize.SubmissionBinaryLower.Moments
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

theorem weight_power {a : R K} (an : a≠0) (w : ℕ) (hw : 1≤w) (n : ℕ) :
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
    (w W s q T J : ℕ) (hw : 1<w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→K) :
    let P := gradedSource a w W s q T J u
    contactDeriv P=0 ∧ P.natDegree≤s ∧ wdeg w P≤W ∧ mixed q P≤T ∧
      (changedOrdinate (shearRatio a) P).natDegree≤J := by
  let D := Grades w W s q T J a.natDegree (seedDegree a)
  let LinePow (d : D) : CP K := nativeLinear a a.derivative^cut J d.val.val
  let Q (d : D) : CP K := gradedSlice a w W s q T J u d
  let term (d : D) := LinePow d*Q d
  have each (d : D) : contactDeriv (term d)=0 ∧ (term d).natDegree≤s ∧
       wdeg w (term d)≤W ∧ mixed q (term d)≤T := by
    obtain ⟨qi,qs,qw,qt⟩ := source_bounds (show 0<w by omega)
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
      ((shift (shearRatio a) (baseChange (F:=FractionRing (R K)) (term d))).coeff k).natDegree≤J := by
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
  change contactDeriv (∑ d : D,term d)=0 ∧ (∑ d : D,term d).natDegree≤s ∧
      wdeg w (∑ d : D,term d)≤W ∧ mixed q (∑ d : D,term d)≤T ∧
      (changedOrdinate (shearRatio a) (∑ d : D,term d)).natDegree≤J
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
    have degBound : (∑ e : D, (((term e).coeff k).coeff j).coeff i).natDegree≤T-q*(j+k) := by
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
    Submodule K (GradedSlots w W s q T J a.natDegree (seedDegree a)→K) :=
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
    (w W s q T J : ℕ) (hw : 1<w) (F : CP K)
    (fn : F≠0) (lin : F.natDegree=1) (inv : contactDeriv F=0)
    (cap : (changedOrdinate (shearRatio a) F).natDegree=4) :
    ∃ f : gradedBad a w W s q T J F→ₗ[K]
        (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (seedDegree a)→K),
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
    change (src u.val).natDegree≤s at gs
    change wdeg w (src u.val)≤W at gw
    change mixed q (src u.val)≤T at gm
    change (changedOrdinate (shearRatio a) (src u.val)).natDegree≤J at gy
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
    (w W s q T J : ℕ) (hw : 1<w) (F : CP K)
    (hirr : Irreducible F) (hLift : Irreducible (liftCRat F))
    (lin : F.natDegree=1) (inv : contactDeriv F=0)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a)→K)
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
