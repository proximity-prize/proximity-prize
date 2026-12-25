import ProximityPrize.SubmissionBinaryLower.Narrow62Coord
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field
variable {F : Type} [Field F] [CharP F 2]

private theorem wlin :
    atIndex coW62 0 + coh62 * atIndex coV62 0 =
    (cod62 + cog62 * coj62) * atIndex low6 0 := by decide +kernel
private theorem tlin : atIndex coT62 0 = coj62 * atIndex low6 0 := by decide +kernel

theorem slope62 (η : BF64 →+* F) (g:F[X]) (dg:g.natDegree=0)
    (nz:C (η cod62)-(C (η cog62)+g)*C (η coj62)≠0) :
    (linear η coW62+C (η coh62)*linear η coV62+g*linear η coT62).derivative≠0 := by
  intro bad
  have e := congrArg (fun p:F[X] => p.coeff 0) bad
  rw [eq_C_of_natDegree_eq_zero dg] at nz e
  rw [CharTwo.sub_eq_add,← map_add,← map_mul,← map_add] at nz
  have non : η cod62 + (η cog62 + g.coeff 0) * η coj62 ≠ 0 :=
    fun h => nz (by rw [h,map_zero])
  have first (xs : List BF64) : (linear η xs).coeff 1 = η (atIndex xs 0) :=
    coeff_linear η xs 0
  rw [coeff_derivative, coeff_zero] at e
  simp only [Nat.cast_zero,zero_add,one_mul,mul_one,coeff_add,coeff_C_mul,first] at e
  have ww := congrArg η wlin
  simp only [map_add,map_mul] at ww
  rw [ww,tlin,map_mul] at e
  exact mul_ne_zero non ((map_ne_zero η).mpr (by decide +kernel : atIndex low6 0 ≠ 0))
    (by linear_combination e)

theorem slope262 (η : BF64 →+* F) (s:F) (sq: s^2 * η coj62=η cod62) :
    s+η coa62+η cob62*η coj62≠0 := by
  intro e
  rw [add_assoc] at e
  have ss := eq_neg_of_add_eq_zero_left e
  rw [ss,neg_sq,← map_mul,← map_add,← map_pow,← map_mul] at sq
  have absurd : (coa62 + cob62*coj62)^2 * coj62 ≠ cod62 := by
    rw [pow_two]
    decide +kernel
  exact absurd (η.injective sq)
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
