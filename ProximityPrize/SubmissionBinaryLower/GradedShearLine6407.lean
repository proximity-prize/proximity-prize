import ProximityPrize.SubmissionBinaryLower.HomogeneousContact6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearDivisibility6407
import ProximityPrize.SubmissionBinaryLower.RectangularOrdinate6407
import ProximityPrize.SubmissionBinaryLower.MixedDegree
set_option Elab.async false

-- merged module HomogeneousShearSpan6407
section Merged_HomogeneousShearSpan6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6407RectangularOrdinate B6407ScaledShearPullback
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)

section Ring
variable {R : Type*} [CommRing R]

theorem homogeneous_sum {ι : Type*} (s : Finset ι) (p : ι→PP R) (d : ℕ)
    (h : ∀ i∈s,Homogeneous d (p i)) : Homogeneous d (∑ i∈s,p i) := by
  intro k j ne
  simp only [finsetSum_coeff]
  exact Finset.sum_eq_zero fun i hi => h i hi k j ne

theorem homogeneous_monomial (a : R) (k j : ℕ) :
    Homogeneous (k+j) (monomial k (monomial j a)) := by
  intro l i ne
  by_cases h : k=l
  · subst l
    have e : j≠i := by omega
    simp [coeff_monomial,Finsupp.single_apply,e]
  · simp [coeff_monomial,Finsupp.single_apply,h]

theorem homogeneous_pow {p : PP R} {d : ℕ} (h : Homogeneous d p) (n : ℕ) :
    Homogeneous (n*d) (p^n) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    simpa only [monomial_zero_left,C_1,Nat.zero_add] using homogeneous_monomial (1:R) 0 0
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact homogeneous_mul ih h

noncomputable def shift (r : R) : (PP R)→+*(PP R) :=
  (taylorAlgHom (C r*X)).toRingHom

theorem homogeneous_shift {p : PP R} {d : ℕ} (hp : Homogeneous d p) (r : R) :
    Homogeneous d (shift r p) := by
  have pform : homogenize d (dehom p)=p :=
    dehom_inj_on (homogeneous_homogenize _ _) hp (dehom_homogenize _ _ (dehom_degree hp))
  have lx : Homogeneous 1 ((X : PP R)+C (C r*X)) := by
    intro k j ne
    have h₁ := homogeneous_monomial (1:R) 1 0 k j
    have h₂ := homogeneous_monomial r 0 1 k j ne
    have e₁ : monomial 1 (monomial 0 (1:R))=(X : PP R) := by simp [monomial_one_one_eq_X]
    have e₂ : monomial 0 (monomial 1 r : R[X])=C (C r*X) := by
      simp [←C_mul_X_pow_eq_monomial]
    rw [e₁] at h₁
    rw [e₂] at h₂
    rw [coeff_add,coeff_add,h₁ (by omega),h₂,add_zero]
  rw [←pform]
  unfold homogenize
  rw [map_sum]
  apply homogeneous_sum
  intro k hk
  have kh : k≤d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have ee : shift r (monomial k (monomial (d-k) ((dehom p).coeff k)))=
      C (monomial (d-k) ((dehom p).coeff k))*((X : PP R)+C (C r*X))^k := by
    simp [shift,←C_mul_X_pow_eq_monomial]
  rw [ee]
  have h₀ : Homogeneous (d-k) (C (monomial (d-k) ((dehom p).coeff k)) : PP R) := by
    simpa only [zero_add,monomial_zero_left] using homogeneous_monomial ((dehom p).coeff k) 0 (d-k)
  have h₁ : Homogeneous k (((X : PP R)+C (C r*X))^k) := by
    simpa only [Nat.mul_one] using homogeneous_pow lx k
  simpa only [Nat.sub_add_cancel kh] using homogeneous_mul h₀ h₁

theorem dehom_shift (r : R) (p : PP R) : dehom (shift r p)=taylor r (dehom p) := by
  change ((p.comp (X+C (C r*X))).map (evalRingHom 1))=
    (p.map (evalRingHom 1)).comp (X+C r)
  rw [map_comp]
  simp

end Ring

section Field
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def localize : (ContactPoly K)→+*(PP (RatFunc K)) :=
  mapRingHom (mapRingHom (algebraMap K[X] (RatFunc K)))

theorem homogeneous_localize {p : ContactPoly K} {d : ℕ} (h : Homogeneous d p) :
    Homogeneous d (localize p) := by
  intro k j ne
  simp only [localize,coe_mapRingHom,coeff_map,h k j ne,map_zero]

theorem dehom_localize (p : ContactPoly K) :
    dehom (localize p)=(dehom p).map (algebraMap K[X] (RatFunc K)) := by
  ext k
  simp [dehom,localize,coeff_map,eval_map,eval_map_apply]

theorem homogeneous_univariate_cap {R : Type*} [CommRing R] {p : PP R} {d J : ℕ}
    (h : Homogeneous d p) :
    (∀ k,(p.coeff k).natDegree≤J) ↔ (X : R[X])^(d-J)∣dehom p := by
  rw [X_pow_dvd_iff]
  constructor
  · intro bound k hk
    rw [eval_coeff_of_homogeneous h,if_pos (by omega)]
    apply coeff_eq_zero_of_natDegree_lt
    have le := bound k
    omega
  · intro bound k
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases e : k+j=d
    · have z := bound k (by omega)
      rw [eval_coeff_of_homogeneous h,if_pos (by omega),show d-k=j by omega] at z
      exact z
    · exact h k j e

end Field

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearSpan6407

-- merged module HomogeneousShearCofactor6407
section Merged_HomogeneousShearCofactor6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp B6407RectangularOrdinate B6407ScaledShearPullback
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def nativeLine (a b : K[X]) : ContactPoly K :=
  C (C a)*X+C (C b*X)

theorem nativeLine_homogeneous (a b : K[X]) : Homogeneous 1 (nativeLine a b) := by
  have e : nativeLine a b=monomial 1 (monomial 0 a)+monomial 0 (monomial 1 b) := by
    simp [nativeLine,←C_mul_X_pow_eq_monomial,monomial_zero_left]
  rw [e]
  intro k j h
  rw [coeff_add,coeff_add,homogeneous_monomial a 1 0 k j (by omega),
    homogeneous_monomial b 0 1 k j (by omega),add_zero]

theorem dehom_nativeLine (a b : K[X]) : dehom (nativeLine a b)=shearLine a b := by
  simp [nativeLine,dehom,shearLine]

theorem shearLine_slope {a b : K[X]} (an : a≠0) : (shearLine a b).natDegree=1 := by
  apply Nat.le_antisymm
  · exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp [shearLine]))
  · apply le_natDegree_of_ne_zero
    simpa [shearLine,coeff_mul_X]

/-- Every homogeneous polynomial meeting the sheared ordinate cap has a bounded
degree native cofactor after removing precisely the required power of the line. -/
theorem homogeneous_sheared_factor {a b : K[X]} (an : a≠0) (ab : IsCoprime a b)
    {P : ContactPoly K} (d J : ℕ) (H : Homogeneous d P)
    (cap : ∀ k,((shift (algebraMap K[X] (RatFunc K) b / algebraMap K[X] (RatFunc K) a)
      (localize P)).coeff k).natDegree≤J) :
    ∃ Q : ContactPoly K, Homogeneous (d-(d-J)) Q ∧
      P=nativeLine a b^(d-J)*Q := by
  let ell := d-J
  let r := algebraMap K[X] (RatFunc K) b / algebraMap K[X] (RatFunc K) a
  have dv := (homogeneous_univariate_cap (homogeneous_shift (homogeneous_localize H) r)).mp cap
  rw [dehom_shift,dehom_localize] at dv
  obtain ⟨q,e⟩ := (shearLine_pow_dvd_iff an ab (dehom P) ell).mpr dv
  have qd : q.natDegree≤d-ell := by
    by_cases qn : q=0
    · rw [qn,natDegree_zero]
      exact Nat.zero_le _
    have ne : shearLine a b≠0 := by
      intro z
      have h := shearLine_slope (b:=b) an
      rw [z,natDegree_zero] at h
      contradiction
    have bnd := dehom_degree H
    rw [e,natDegree_mul (pow_ne_zero _ ne) qn,natDegree_pow,shearLine_slope an,mul_one] at bnd
    omega
  let Q := homogenize (d-ell) q
  have hQ : Homogeneous (d-ell) Q := homogeneous_homogenize _ _
  refine ⟨Q,hQ,?_⟩
  apply dehom_inj_on H
  · have hN := homogeneous_mul (homogeneous_pow (nativeLine_homogeneous a b) ell) hQ
    simpa only [Nat.mul_one,Nat.add_sub_of_le (show ell≤d from Nat.sub_le d J)] using hN
  · rw [map_mul,map_pow,dehom_nativeLine]
    change dehom P=shearLine a b^ell*dehom (homogenize (d-ell) q)
    rw [dehom_homogenize _ _ qd,e]

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearCofactor6407

-- merged module GradedShearPrimitive6407
section Merged_GradedShearPrimitive6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)

variable {R F : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
  [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]

noncomputable def line (a b : R) : R[X] := C a*X+C b

private noncomputable abbrev loc : R→+*F := algebraMap R F

noncomputable def baseChange : (PP R)→+*(PP F) :=
  mapRingHom (mapRingHom (algebraMap R F))

theorem homogeneous_baseChange {p : PP R} {d : ℕ} (h : Homogeneous d p) :
    Homogeneous d (baseChange (F:=F) p) := by
  intro k j ne
  simp only [baseChange,coe_mapRingHom,coeff_map,h k j ne,map_zero]

theorem dehom_baseChange (p : PP R) :
    dehom (baseChange (F:=F) p)=(dehom p).map (algebraMap R F) := by
  ext k
  simp [dehom,baseChange,coeff_map,eval_map,eval_map_apply]

/-- Translation of the homogeneous dehomogenization isolates the primitive linear
factor. The power divisibility descends integrally through Gauss's lemma. -/
theorem primitive_line_power {a b : R} (an : a≠0) (hab : (line a b).IsPrimitive)
    (P : R[X]) (ell : ℕ) :
    line a b ^ ell ∣ P ↔
      (X : F[X])^ell ∣ taylor (loc b / loc a) (P.map loc) := by
  letI : NormalizedGCDMonoid R := Classical.choice inferInstance
  have ae : (loc a : F)≠0 := fun h => an ((IsFractionRing.injective R F)
    (h.trans (map_zero _).symm))
  have prim : (line a b ^ ell).IsPrimitive := by
    induction ell with
    | zero => simpa only [pow_zero] using (isPrimitive_one : (1 : R[X]).IsPrimitive)
    | succ n ih => rw [pow_succ]; exact ih.mul hab
  rw [prim.dvd_iff_fraction_map_dvd_fraction_map F,Polynomial.map_pow]
  let e : F[X] ≃ₐ[F] F[X] := taylorEquiv (loc b / loc a)
  have moved : e ((line a b).map loc)=C (loc a)*X := by
    change taylor (loc b / loc a) ((line a b).map loc)=_
    simp only [line,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      LinearMap.map_add,taylor_mul,taylor_C,taylor_X]
    rw [mul_add,←C_mul,mul_div_cancel₀ (loc b) ae,add_assoc,←map_add,CharTwo.add_self_eq_zero,
      map_zero,add_zero]
  change _ ↔ X^ell ∣ e (P.map loc)
  have ee := map_dvd_iff (a:=((line a b).map loc)^ell) (b:=P.map loc) e
  rw [←ee, map_pow]
  change e ((line a b).map loc)^ell ∣ _ ↔ _
  rw [moved,mul_pow]
  rw [mul_comm]
  exact ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr ae)).pow ell).mul_right_dvd

noncomputable def nativeLinear (a b : R) : PP R :=
  C (C a)*X+C (C b*X)

theorem nativeLinear_homogeneous (a b : R) : Homogeneous 1 (nativeLinear a b) := by
  have e : nativeLinear a b=monomial 1 (monomial 0 a)+monomial 0 (monomial 1 b) := by
    simp [nativeLinear,←C_mul_X_pow_eq_monomial,monomial_zero_left]
  rw [e]
  intro k j h
  rw [coeff_add,coeff_add,homogeneous_monomial a 1 0 k j (by omega),
    homogeneous_monomial b 0 1 k j (by omega),add_zero]

theorem dehom_nativeLinear (a b : R) : dehom (nativeLinear a b)=line a b := by
  simp [nativeLinear,dehom,line]

theorem line_slope {a b : R} (an : a≠0) : (line a b).natDegree=1 := by
  apply Nat.le_antisymm
  · exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp [line]))
  · apply le_natDegree_of_ne_zero
    simpa [line,coeff_mul_X]

/-- Every homogeneous polynomial meeting the sheared ordinate cap has a bounded
degree native cofactor after removing precisely the required power of the line. -/
theorem primitive_homogeneous_factor {a b : R} (an : a≠0) (ab : (line a b).IsPrimitive)
    {P : PP R} (d J : ℕ) (H : Homogeneous d P)
    (cap : ∀ k,((shift (algebraMap R F b / algebraMap R F a)
      (baseChange (F:=F) P)).coeff k).natDegree≤J) :
    ∃ Q : PP R, Homogeneous (d-(d-J)) Q ∧
      P=nativeLinear a b^(d-J)*Q := by
  let ell := d-J
  let r := algebraMap R F b / algebraMap R F a
  have dv := (homogeneous_univariate_cap (homogeneous_shift (homogeneous_baseChange (F:=F) H) r)).mp cap
  rw [dehom_shift,dehom_baseChange] at dv
  obtain ⟨q,e⟩ := (primitive_line_power (F:=F) an ab (dehom P) ell).mpr dv
  have qd : q.natDegree≤d-ell := by
    by_cases qn : q=0
    · rw [qn,natDegree_zero]
      exact Nat.zero_le _
    have ne : line a b≠0 := by
      intro z
      have h := line_slope (b:=b) an
      rw [z,natDegree_zero] at h
      contradiction
    have bnd := dehom_degree H
    rw [e,natDegree_mul (pow_ne_zero _ ne) qn,natDegree_pow,line_slope an,mul_one] at bnd
    omega
  let Q := homogenize (d-ell) q
  have hQ : Homogeneous (d-ell) Q := homogeneous_homogenize _ _
  refine ⟨Q,hQ,?_⟩
  apply dehom_inj_on H
  · have hN := homogeneous_mul (homogeneous_pow (nativeLinear_homogeneous a b) ell) hQ
    simpa only [Nat.mul_one,Nat.add_sub_of_le (show ell≤d from Nat.sub_le d J)] using hN
  · rw [map_mul,map_pow,dehom_nativeLinear]
    change dehom P=line a b^ell*dehom (homogenize (d-ell) q)
    rw [dehom_homogenize _ _ qd,e]

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearPrimitive6407

-- merged module GradedShearDenominator6407
section Merged_GradedShearDenominator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {A : Type*} [CommRing A] [IsDomain A] [CharP A 2]

theorem second_derivative_zero (p : A[X]) : p.derivative.derivative=0 := by
  ext n
  rw [coeff_derivative,coeff_derivative,coeff_zero]
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · have h : ((n+1+1:ℕ):A)=0 := (CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
    simp only [Nat.cast_add,Nat.cast_one] at h
    simp [h]
  · have h : ((n+1:ℕ):A)=0 := (CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
    simp only [Nat.cast_add,Nat.cast_one] at h
    simp [h]

/-- Remove the spatial gcd of a coefficient and its derivative. The
argument uses gcd arithmetic and remains valid over the seed ring. -/
theorem exists_primitive_denominator [IsGCDMonoid A[X]] (a : A[X]) (an : a≠0) :
    ∃ g d : A[X], g≠0 ∧ d≠0 ∧ g.derivative=0 ∧ a=g*d ∧
      a.derivative=g*d.derivative ∧ (line d d.derivative).IsPrimitive := by
  letI : NormalizedGCDMonoid A[X] := Classical.choice inferInstance
  let g := gcd a a.derivative
  obtain ⟨d,e,ad,ae,ude⟩ := extract_gcd a a.derivative
  change a=g*d at ad
  change a.derivative=g*e at ae
  have gn : g≠0 := fun z => an (by rw [ad,z,zero_mul])
  have dn : d≠0 := fun z => an (by rw [ad,z,mul_zero])
  have gd : g∣g.derivative*d := by
    have h := congrArg derivative ad
    rw [derivative_mul,ae] at h
    have hh : g.derivative*d=g*e-g*d.derivative := eq_sub_of_add_eq h.symm
    rw [hh]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have ge : g∣g.derivative*e := by
    have h := congrArg derivative ae
    rw [second_derivative_zero,derivative_mul] at h
    have hh : g.derivative*e=0-g*e.derivative := eq_sub_of_add_eq h.symm
    rw [hh]
    exact dvd_sub (dvd_zero _) (dvd_mul_right _ _)
  have rel : g∣g.derivative := by
    have h := (dvd_gcd gd ge).trans (gcd_mul_left' g.derivative d e).dvd
    exact (ude.dvd_mul_right).mp h
  have zg : g.derivative=0 := by
    by_cases h : g.natDegree=0
    · exact derivative_of_natDegree_zero h
    by_contra nz
    exact (Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd rel nz)
  have de : d.derivative=e := by
    have h := congrArg derivative ad
    rw [derivative_mul,zg,zero_mul,zero_add,ae] at h
    exact mul_left_cancel₀ gn h.symm
  refine ⟨g,d,gn,dn,zg,ad,by rwa [de],?_⟩
  rw [de,isPrimitive_iff_isUnit_of_C_dvd]
  intro q hq
  obtain ⟨f,hf⟩ := hq
  have all (n : ℕ) : q∣(line d e).coeff n := ⟨f.coeff n,by rw [hf,coeff_C_mul]⟩
  have he : q∣e := by simpa [line,coeff_mul_X] using all 0
  have hd : q∣d := by simpa [line,coeff_mul_X] using all 1
  exact isUnit_of_dvd_unit (dvd_gcd hd he) ude

example (K : Type*) [Field K] [CharP K 2] (a : K[X][X]) (an : a≠0) :
    ∃ g d : K[X][X], g≠0 ∧ d≠0 ∧ g.derivative=0 ∧ a=g*d ∧
      a.derivative=g*d.derivative ∧ (line d d.derivative).IsPrimitive :=
  exists_primitive_denominator a an

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearDenominator6407

-- merged module GradedShearLine6407
section Merged_GradedShearLine6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6402MixedDegree
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

local notation "CP" => ContactPoly (Polynomial K)
local notation "R" => Polynomial (Polynomial K)

noncomputable def seedDegree (a : R) : ℕ := mixed 0 (C (C a) : CP)

theorem seedDegree_le (a : R) (h : ℕ) :
    seedDegree a≤h ↔ ∀ i,(a.coeff i).natDegree≤h := by
  rw [seedDegree,mixed_le_iff]
  constructor
  · intro h i
    by_cases z : a.coeff i=0
    · simp [z]
    · simpa using h 0 0 i (by simpa using z)
  · intro h k j i non
    by_cases k0 : k=0
    · subst k
      by_cases j0 : j=0
      · subst j
        simpa using h i
      · simp [coeff_C,j0] at non
    · simp [coeff_C,k0] at non

theorem seedDegree_mul {a b : R} (an : a≠0) (bn : b≠0) :
    seedDegree (a*b)=seedDegree a+seedDegree b := by
  unfold seedDegree
  rw [map_mul,map_mul,mixed_mul _ (C_ne_zero.mpr (C_ne_zero.mpr an)) (C_ne_zero.mpr (C_ne_zero.mpr bn))]

theorem seedDegree_derivative (a : R) : seedDegree a.derivative≤seedDegree a := by
  apply (seedDegree_le _ _).mpr
  intro i
  rw [coeff_derivative]
  have n : ((i:K[X])+1).natDegree=0 := by rw [←Nat.cast_succ,←C_eq_natCast,natDegree_C]
  exact natDegree_mul_le.trans (by rw [n,add_zero]; exact (seedDegree_le _ _).mp le_rfl (i+1))

theorem linear_coeffs (a b : R) (k j : ℕ) :
    ((nativeLinear a b).coeff k).coeff j =
      if k=1 ∧ j=0 then a else if k=0 ∧ j=1 then b else 0 := by
  unfold nativeLinear
  simp only [coeff_add,coeff_C_mul_X,coeff_C]
  split_ifs <;> simp_all [coeff_C,coeff_C_mul_X,coeff_X] <;> (intro eq; omega)

theorem linear_slope {a b : R} (an : a≠0) : (nativeLinear a b).natDegree=1 := by
  apply Nat.le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    ext j
    rw [linear_coeffs,coeff_zero]
    split_ifs with h h'
    · omega
    · omega
    · rfl
  · apply le_natDegree_of_ne_zero
    intro z
    have t := linear_coeffs a b 1 0
    rw [z,coeff_zero] at t
    exact an (by simpa using t.symm)

theorem linear_weight (w : ℕ) (hw : 1≤w) {a : R} (an : a≠0) :
    wdeg w (nativeLinear a a.derivative)=w-1+a.natDegree := by
  apply Nat.le_antisymm
  · apply (wdeg_le_iff _ _ _).mpr
    intro k j i nz
    rw [linear_coeffs] at nz
    split_ifs at nz with h h'
    · rcases h with ⟨rfl,rfl⟩
      have u := le_natDegree_of_ne_zero nz
      omega
    · rcases h' with ⟨rfl,rfl⟩
      have u := (le_natDegree_of_ne_zero nz).trans (natDegree_derivative_le a)
      have h0 : a.natDegree≠0 := fun hz => nz (by rw [derivative_of_natDegree_zero hz,coeff_zero])
      omega
    · simp at nz
  · have c : (((nativeLinear a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0 := by
      rw [linear_coeffs]
      simpa [coeff_natDegree] using leadingCoeff_ne_zero.mpr an
    have h := (wdeg_le_iff w _ _).mp le_rfl 1 0 a.natDegree c
    omega

theorem linear_mixed (q : ℕ) {a : R} (an : a≠0) :
    mixed q (nativeLinear a a.derivative)=q+seedDegree a := by
  apply Nat.le_antisymm
  · apply (mixed_le_iff _ _ _).mpr
    intro k j i nz
    rw [linear_coeffs] at nz ⊢
    split_ifs at nz ⊢ with h h'
    · rcases h with ⟨rfl,rfl⟩
      have v := (seedDegree_le a _).mp le_rfl i
      omega
    · rcases h' with ⟨rfl,rfl⟩
      have v := (seedDegree_le _ _).mp (seedDegree_derivative a) i
      omega
    · simp at nz
  · have h : seedDegree a≤mixed q (nativeLinear a a.derivative)-q := by
      apply (seedDegree_le _ _).mpr
      intro i
      by_cases z : a.coeff i=0
      · simp [z]
      · have v := (mixed_le_iff q _ _).mp le_rfl 1 0 i
          (show (((nativeLinear a a.derivative).coeff 1).coeff 0).coeff i≠0 by simpa [linear_coeffs] using z)
        simpa [linear_coeffs] using (Nat.le_sub_of_add_le (by simpa [linear_coeffs] using v))
    have z : a.coeff a.natDegree≠0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr an
    have qle := (mixed_le_iff q _ _).mp le_rfl 1 0 a.natDegree
      (show (((nativeLinear a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0 by simpa [linear_coeffs] using z)
    simp only [Nat.zero_add,Nat.mul_one] at qle
    omega

private theorem contact_constant (p : R) :
    contactDeriv (C (C p) : CP)=C (C p.derivative) := by
  apply Polynomial.ext
  intro k
  apply Polynomial.ext
  intro j
  rcases k with _|(_|k) <;> rcases j with _|j <;>
    simp [coeff_contactDeriv, coeff_dXBi, coeff_C, Finsupp.single_apply]

theorem linear_contact (a : R) : contactDeriv (nativeLinear a a.derivative)=0 := by
  have eq : nativeLinear a a.derivative=C (C a)*cR+C (C a.derivative)*cY := by
    simp [nativeLinear,cR,cY,C_mul]
  rw [eq,contactDeriv_add,contactDeriv_mul,contactDeriv_mul,contact_constant,contact_constant,
    second_derivative_zero,contactDeriv_cR,contactDeriv_cY]
  simpa only [map_zero,mul_zero,zero_mul,add_zero,zero_add] using
    (CharTwo.add_self_eq_zero (C (C a.derivative)*cR : CP))

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearLine6407
