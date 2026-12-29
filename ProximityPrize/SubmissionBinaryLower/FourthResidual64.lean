import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY uby
open ucF (ueT)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

/-- A weakened direct cross inequality, available after the first cross
    payment has been excluded. Retain the actual reduced denominator
    until the vanishing derivative determines what divides the residual. -/
def upf (D:ubN):Prop:=
 1000*(D.W_F-5242874)+1200*(D.n0+D.n1) ≤
   297205000+1090*D.n3+68*(denominator (D.gj 2)).natDegree

/-- Cancelling the common factor with the derivative leaves a polynomial
    coprime to its own derivative. A square product then forces that
    reduced polynomial into its other factor. -/
theorem uBGF {K:Type*} [Field K] [CharP K 2]
    (a e h:K[X]) (u:K) (an:a≠0) (un:u≠0) (sq:C u*a*e=h^2):
    denominator a ∣ e:=by
 have der:(a*e).derivative=0:=by
  rw[mul_assoc] at sq
  have ds:=congrArg derivative sq
  rw[derivative_mul,derivative_C,zero_mul,zero_add,
    udk.uc9] at ds
  exact (mul_eq_zero.mp ds).resolve_left (C_ne_zero.mpr un)
 rw[derivative_mul] at der
 obtain ⟨_,rel⟩:=uta a an
 apply (ueT a an).dvd_of_dvd_mul_left
 refine ⟨-e.derivative,?_⟩
 apply mul_left_cancel₀ an
 linear_combination denominator a * der - e * rel
end ProximityPrize.SubmissionBinaryLower.ubQ
