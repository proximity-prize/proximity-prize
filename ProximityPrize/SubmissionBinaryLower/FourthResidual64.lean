import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
set_option Elab.async false

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6407Table4Common B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

/-- A weakened direct cross inequality, available after the first cross
    payment has been excluded. Retain the actual reduced denominator
    until the vanishing derivative determines what divides the residual. -/
def ShortCross64 (D:KerD45Data):Prop:=
 1000*(D.W_F-5242874)+1200*(D.n0+D.n1) ≤
   295421000+1090*D.n3+68*(denominator (D.gj 2)).natDegree

/-- Cancelling the common factor with the derivative leaves a polynomial
    coprime to its own derivative. A square product then forces that
    reduced polynomial into its other factor. -/
theorem shortCross64_dvd {K:Type*} [Field K] [CharP K 2]
    (a e h:K[X]) (u:K) (an:a≠0) (un:u≠0) (sq:C u*a*e=h^2):
    denominator a ∣ e:=by
 have der:(a*e).derivative=0:=by
  rw[mul_assoc] at sq
  have ds:=congrArg derivative sq
  rw[derivative_mul,derivative_C,zero_mul,zero_add,
    B6407ExteriorHasse.derivative_square] at ds
  exact (mul_eq_zero.mp ds).resolve_left (C_ne_zero.mpr un)
 rw[derivative_mul] at der
 obtain ⟨_,rel⟩:=denominator_nonzero_and_relation a an
 apply (reduced_coprime a an).dvd_of_dvd_mul_left
 refine ⟨-e.derivative,?_⟩
 apply mul_left_cancel₀ an
 linear_combination denominator a * der - e * rel
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
