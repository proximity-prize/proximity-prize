import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY sY
open BE (ueT)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
def upf(D:kA):Prop:=
 1000*(D.W_F-5242874)+1177*(D.n0+D.n1) <=
  294074000+1094*D.n3+83*(denominator (D.gj 2)).natDegree
lemma hSn{K:Type*} [Field K] [CharP K 2]
   (a e h:K[X])(u:K)(c:a≠0)(g:u≠0)(f:C u*a*e=h^2):
   denominator a∣e:=by
 have b:(a*e).derivative=0:=by
  rw[mul_assoc] at f
  have d:=congrArg derivative f
  rw[derivative_mul,derivative_C,zero_mul,zero_add,
   VE.RA] at d
  exact(mul_eq_zero.mp d).resolve_left (C_ne_zero.mpr g)
 rw[derivative_mul] at b
 obtain⟨_,rel⟩:=uta a c
 apply(ueT a c).dvd_of_dvd_mul_left
 refine⟨-e.derivative,?_⟩
 apply mul_left_cancel₀ c
 linear_combination denominator a*b-e*rel
