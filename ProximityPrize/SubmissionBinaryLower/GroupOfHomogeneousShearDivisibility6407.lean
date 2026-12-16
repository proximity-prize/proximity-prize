import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.GaussLemma

-- Source unit HomogeneousContact6407.lean
section UnitOfHomogeneousContact6407
set_option Elab.async false

-- merged module ShearOrdinate6407
section Merged_ShearOrdinate6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ShearOrdinate

open Polynomial B6401ContactKerD

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation (priority := high) "X" => Polynomial.X

/-- Padded resultant invariance under translating the slope when the first
input already has its exact slope degree. -/
theorem slope_resultant_translation {R : Type*} [CommRing R] (f g : R[X]) (a : R) (d s : ℕ)
    (df : f.natDegree=d) (dg : g.natDegree≤ s) :
    (taylor a f).resultant (taylor a g) d s=f.resultant g d s := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le dg
  have tf : (taylor a f).natDegree=d := (natDegree_taylor _ _).trans df
  have tg : (taylor a g).natDegree=g.natDegree := natDegree_taylor _ _
  conv_lhs => arg 4; rw [e,←tg]
  conv_rhs => arg 4; rw [e]
  rw [resultant_add_right_deg _ _ _ _ k le_rfl,resultant_add_right_deg _ _ _ _ k le_rfl]
  have lc : (taylor a f).coeff d=f.coeff d := by
    calc
      _ = (taylor a f).leadingCoeff := by rw [←tf,coeff_natDegree]
      _ = f.leadingCoeff := leadingCoeff_taylor _ _
      _ = _ := by rw [←coeff_natDegree,df]
  have e := resultant_taylor f g a
  rw [natDegree_taylor,natDegree_taylor,df] at e
  rw [lc,tg,e]

variable {K : Type*} [Field K] [CharP K 2]





end ProximityPrize.SubmissionBinaryLower.B6407ShearOrdinate

end Merged_ShearOrdinate6407

-- merged module ScaledShearPullback6407
section Merged_ScaledShearPullback6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K]







end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearPullback6407

-- merged module ScaledShearWeight6407
section Merged_ScaledShearWeight6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K]



theorem mul_weight (w : ℕ) (F G : ContactPoly K) :
    wdeg w (F*G)≤ wdeg w F+wdeg w G := by
  by_cases f : F=0
  · simp [f,wdeg]
  by_cases g : G=0
  · simp [g,wdeg]
  exact (wdeg_mul w f g).le

theorem pow_weight (w : ℕ) (F : ContactPoly K) (n : ℕ) :
    wdeg w (F^n)≤ n*wdeg w F := by
  induction n with
  | zero => simp [wdeg,coeff_one]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (mul_weight _ _ _).trans (Nat.add_le_add_right ih _)








end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearWeight6407

-- merged module ScaledShearContact6407
section Merged_ScaledShearContact6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]



end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearContact6407

-- merged module HomogeneousContact6407
section Merged_HomogeneousContact6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)

section Ring
variable {R : Type*} [CommRing R]

def Homogeneous (d : ℕ) (P : PP R) : Prop :=
  ∀ k j, k+j≠d → (P.coeff k).coeff j=0

noncomputable def dehom : (PP R)→+*R[X] := mapRingHom (evalRingHom 1)

noncomputable def homogenize (d : ℕ) (p : R[X]) : PP R :=
  ∑ k∈Finset.range (d+1), monomial k (monomial (d-k) (p.coeff k))

theorem homogenize_coeff (d k j : ℕ) (p : R[X]) :
    ((homogenize d p).coeff k).coeff j=if k+j=d then p.coeff k else 0 := by
  classical
  unfold homogenize
  simp only [finsetSum_coeff,coeff_monomial]
  by_cases hk : k∈Finset.range (d+1)
  · rw [Finset.sum_eq_single k]
    · have h : k≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases e : k+j=d
      · have : d-k=j := by omega
        simp [e,this]
      · have : d-k≠j := by omega
        simp [e,this]
    · intro i _ ne
      simp [ne]
    · exact fun e => False.elim (e hk)
  · have h : ¬k+j=d := by
      simp only [Finset.mem_range,not_lt] at hk
      omega
    rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have ne : i≠k := fun e => hk (e ▸ hi)
    simp [ne]

theorem homogeneous_homogenize (d : ℕ) (p : R[X]) : Homogeneous d (homogenize d p) := by
  intro k j ne
  rw [homogenize_coeff,if_neg ne]

theorem eval_coeff_of_homogeneous {d : ℕ} {P : PP R}
    (hP : Homogeneous d P) (k : ℕ) :
    (dehom P).coeff k=if k≤ d then (P.coeff k).coeff (d-k) else 0 := by
  change (P.map (evalRingHom 1)).coeff k=_
  rw [coeff_map]
  change (P.coeff k).eval 1=_
  by_cases h : k≤ d
  · rw [if_pos h]
    have e : P.coeff k=monomial (d-k) ((P.coeff k).coeff (d-k)) := by
      ext j
      by_cases e : j=d-k
      · subst j
        simp
      · have ne : d-k≠j := Ne.symm e
        rw [coeff_monomial,Finsupp.single_apply,if_neg ne]
        exact hP k j (by omega)
    conv_lhs => rw [e]
    simp
  · rw [if_neg h]
    have e : P.coeff k=0 := by
      ext j
      exact hP k j (by omega)
    rw [e,eval_zero]

theorem dehom_degree {P : PP R} {d : ℕ} (hP : Homogeneous d P) : (dehom P).natDegree≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [eval_coeff_of_homogeneous hP,if_neg (by omega)]

theorem dehom_homogenize (d : ℕ) (p : R[X]) (hp : p.natDegree≤ d) :
    dehom (homogenize d p)=p := by
  ext k
  rw [eval_coeff_of_homogeneous (homogeneous_homogenize d p)]
  split_ifs with h
  · rw [homogenize_coeff,if_pos (by omega)]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem dehom_inj_on {P Q : PP R} {d : ℕ}
    (hP : Homogeneous d P) (hQ : Homogeneous d Q) (e : dehom P=dehom Q) : P=Q := by
  ext k j
  by_cases h : k+j=d
  · have eq := congrArg (fun p : R[X] => p.coeff k) e
    rw [eval_coeff_of_homogeneous hP,eval_coeff_of_homogeneous hQ,
      if_pos (by omega),if_pos (by omega),show d-k=j by omega] at eq
    exact eq
  · rw [hP k j h,hQ k j h]

theorem homogeneous_mul {P Q : PP R} {d e : ℕ}
    (hp : Homogeneous d P) (hq : Homogeneous e Q) : Homogeneous (d+e) (P*Q) := by
  intro k j bad
  rw [coeff_mul,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro uv hu
  have outer := Finset.mem_antidiagonal.mp hu
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro xy hx
  have inner := Finset.mem_antidiagonal.mp hx
  by_cases a : uv.1+xy.1=d
  · rw [hq uv.2 xy.2 (by omega),mul_zero]
  · rw [hp uv.1 xy.1 a,zero_mul]

end Ring

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousContact6407
end UnitOfHomogeneousContact6407

-- Source unit HomogeneousShearDivisibility6407.lean
section UnitOfHomogeneousShearDivisibility6407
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


end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearDivisibility6407
end UnitOfHomogeneousShearDivisibility6407
