import ProximityPrize.SubmissionBinaryLower.HomogeneousContact6407
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.GaussLemma
set_option Elab.async false

-- merged module ReducedDenominator6407
section Merged_ReducedDenominator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K : Type*} [Field K] [CharP K 2]

theorem derivative_twice_zero (a : K[X]) : a.derivative.derivative=0 := by
  ext n
  rw [coeff_derivative,coeff_derivative,coeff_zero]
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · have h : ((n+1+1:ℕ):K)=0 := (CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
    simp only [Nat.cast_add,Nat.cast_one] at h
    simp [h]
  · have h : ((n+1:ℕ):K)=0 := (CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
    simp only [Nat.cast_add,Nat.cast_one] at h
    simp [h]

noncomputable def denominator (a : K[X]) : K[X] :=
  a / EuclideanDomain.gcd a a.derivative

theorem denominator_nonzero_and_relation (a : K[X]) (an : a≠0) :
    denominator a≠0 ∧ denominator a*a.derivative=(denominator a).derivative*a := by
  let g := EuclideanDomain.gcd a a.derivative
  have ga : g∣a := EuclideanDomain.gcd_dvd_left _ _
  have gd : g∣a.derivative := EuclideanDomain.gcd_dvd_right _ _
  have gn : g≠0 := fun z => an (by simpa [z] using ga)
  have fact : g*denominator a=a := EuclideanDomain.mul_div_cancel' gn ga
  have eg := congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab a a.derivative)
  simp only [derivative_add,derivative_mul,derivative_twice_zero,zero_mul,zero_add] at eg
  have dg : g∣g.derivative := by
    rw [eg]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left ga _))
      (dvd_mul_of_dvd_left gd _)
  have zg : g.derivative=0 := by
    by_cases h : g.natDegree=0
    · exact derivative_of_natDegree_zero h
    by_contra nz
    exact ((Nat.not_le_of_lt (natDegree_derivative_lt h))
      (natDegree_le_of_dvd dg nz))
  have rel := congrArg derivative fact
  rw [derivative_mul,zg,zero_mul,zero_add] at rel
  constructor
  · intro z
    apply an
    rw [←fact,z,mul_zero]
  · calc
      denominator a*a.derivative = denominator a*(g*(denominator a).derivative) :=
        congrArg (denominator a * ·) rel.symm
      _ = (denominator a).derivative*(g*denominator a) := by ring
      _ = (denominator a).derivative*a := congrArg ((denominator a).derivative * ·) fact

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ReducedDenominator6407

-- merged module HomogeneousShearDivisibility6407
section Merged_HomogeneousShearDivisibility6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6407ScaledShearPullback
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def shearLine (a b : K[X]) : K[X][X] := C a*X+C b

theorem shearLine_primitive {a b : K[X]} (hab : IsCoprime a b) :
    (shearLine a b).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro q hq
  obtain ⟨r,e⟩ := hq
  have div (n : ℕ) : q∣(shearLine a b).coeff n := ⟨r.coeff n,by rw [e,coeff_C_mul]⟩
  have hb : q∣b := by simpa [shearLine,coeff_mul_X] using div 0
  have ha : q∣a := by simpa [shearLine,coeff_mul_X] using div 1
  obtain ⟨x,y,e⟩ := hab
  exact isUnit_of_dvd_one (e ▸ dvd_add (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_right hb y))

theorem reduced_coprime (a : K[X]) (an : a≠0) :
    IsCoprime (denominator a) (denominator a).derivative := by
  let g := EuclideanDomain.gcd a a.derivative
  have ga : g∣a := EuclideanDomain.gcd_dvd_left _ _
  have gn : g≠0 := fun z => an (by simpa [z] using ga)
  have fact : g*denominator a=a := EuclideanDomain.mul_div_cancel' gn ga
  obtain ⟨dn,rel⟩ := denominator_nonzero_and_relation a an
  have gd : g*(denominator a).derivative=a.derivative := by
    apply mul_left_cancel₀ dn
    calc
      _ = (denominator a).derivative*(g*denominator a) := by ring
      _ = (denominator a).derivative*a := by rw [fact]
      _ = _ := rel.symm
  refine ⟨EuclideanDomain.gcdA a a.derivative,EuclideanDomain.gcdB a a.derivative,?_⟩
  apply mul_left_cancel₀ gn
  calc
    _ = a*EuclideanDomain.gcdA a a.derivative +
      a.derivative*EuclideanDomain.gcdB a a.derivative := by
        rw [mul_add]
        nth_rewrite 1 [mul_comm (EuclideanDomain.gcdA a a.derivative)]
        nth_rewrite 1 [mul_comm (EuclideanDomain.gcdB a a.derivative)]
        rw [←mul_assoc,←mul_assoc,fact,gd]
    _ = g := (EuclideanDomain.gcd_eq_gcd_ab _ _).symm
    _ = _ := (mul_one _).symm

private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

/-- Translation of the homogeneous dehomogenization isolates the primitive linear
factor. The power divisibility descends integrally through Gauss's lemma. -/
theorem shearLine_pow_dvd_iff {a b : K[X]} (an : a≠0) (hab : IsCoprime a b)
    (P : K[X][X]) (ell : ℕ) :
    shearLine a b ^ ell ∣ P ↔
      (X : (RatFunc K)[X])^ell ∣ taylor (loc b / loc a) (P.map loc) := by
  have ae : loc a≠0 := fun h => an ((IsFractionRing.injective K[X] (RatFunc K))
    (h.trans (map_zero _).symm))
  have prim : (shearLine a b ^ ell).IsPrimitive := by
    induction ell with
    | zero => simpa only [pow_zero] using (isPrimitive_one : (1 : K[X][X]).IsPrimitive)
    | succ n ih => rw [pow_succ]; exact ih.mul (shearLine_primitive hab)
  rw [prim.dvd_iff_fraction_map_dvd_fraction_map (RatFunc K),Polynomial.map_pow]
  let e : (RatFunc K)[X] ≃ₐ[RatFunc K] (RatFunc K)[X] := taylorEquiv (loc b / loc a)
  have moved : e ((shearLine a b).map loc)=C (loc a)*X := by
    change taylor (loc b / loc a) ((shearLine a b).map loc)=_
    simp only [shearLine,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      LinearMap.map_add,taylor_mul,taylor_C,taylor_X]
    rw [mul_add,←C_mul,mul_div_cancel₀ (loc b) ae,add_assoc,←map_add,CharTwo.add_self_eq_zero,
      map_zero,add_zero]
  change _ ↔ X^ell ∣ e (P.map loc)
  have ee := map_dvd_iff (a:=((shearLine a b).map loc)^ell) (b:=P.map loc) e
  rw [←ee, map_pow]
  change e ((shearLine a b).map loc)^ell ∣ _ ↔ _
  rw [moved,mul_pow]
  rw [mul_comm]
  exact ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr ae)).pow ell).mul_right_dvd

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearDivisibility6407
