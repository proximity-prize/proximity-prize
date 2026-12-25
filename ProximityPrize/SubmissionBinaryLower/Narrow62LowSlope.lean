import ProximityPrize.SubmissionBinaryLower.Narrow62Slope
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field
variable {F : Type} [Field F] [CharP F 2]

private theorem highMismatch :
    (cod62 - cog62*coj62)*atIndex coT62 6 ≠ coj62*atIndex (sq coV62) 6 := by
  rw [CharTwo.sub_eq_add]
  decide +kernel

theorem lowSlope62 (η : BF64 →+* F) (P Q:F[X]) (dP:P.natDegree=0) (dQ:Q.natDegree=0)
    (U:F[X]) (eq:linear η coW62 + C (η coh62)*linear η coV62 +
      P*linear η coT62 + Q + U^2=0) :
    C (η cog62)+P ≠ 0 ∧ 0<(linear η coV62 + U).natDegree := by
  have ds : (U^2).derivative=0 := by
    rw [pow_two, derivative_mul, mul_comm U, CharTwo.add_self_eq_zero]
  have de := congrArg derivative eq
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero dQ,
    derivative_C,add_zero,map_zero] at de
  have same : C (η cod62)=(C (η cog62)+P)*C (η coj62) := by
    by_contra mis
    exact slope62 η P dP (sub_ne_zero.mpr mis) de
  constructor
  · intro zero
    rw [zero,zero_mul] at same
    exact C_ne_zero.mpr ((map_ne_zero η).mpr (by decide +kernel : cod62 ≠ 0)) same
  rw [eq_C_of_natDegree_eq_zero dP,← map_add,← map_mul] at same
  have fixed := C_injective same
  by_contra low
  have hi : ((linear η coV62 + U)^2).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; omega)
  have us : U^2 = linear η coW62 + C (η coh62)*linear η coV62 +
      P*linear η coT62 + Q := by
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add,add_comm,eq]
  have vs : (linear η coV62)^2=linear η (sq coV62) :=
    (B6444Field.lsq (C.comp η) coV62 Polynomial.X).symm
  have w0 : (linear η coW62).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt ((linear_degree_le η coW62 4 (by decide)).trans_lt (by decide))
  have v0 : (linear η coV62).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt ((linear_degree_le η coV62 5 (by decide)).trans_lt (by decide))
  have q0 : Q.coeff (2^6)=0 := coeff_eq_zero_of_natDegree_lt (by rw [dQ]; decide)
  rw [add_pow_char _ _ 2,vs,us,eq_C_of_natDegree_eq_zero dP] at hi
  simp only [coeff_add,coeff_C_mul,w0,v0,q0,mul_zero,zero_add,add_zero,coeff_linear] at hi
  have rel : η (atIndex (sq coV62) 6)=P.coeff 0 * η (atIndex coT62 6) := by
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add]
    exact hi
  apply highMismatch
  apply η.injective
  rw [map_mul,map_sub,map_mul,map_mul,rel,fixed]
  ring

end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
