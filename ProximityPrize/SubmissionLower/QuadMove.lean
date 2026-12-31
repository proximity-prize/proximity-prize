import ProximityPrize.SubmissionLower.QuadFiberCount

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
def move(ι:k →+* K)(ξ y γ:K)(t:E):Form k →+* Polynomial E:=
 eval₂Hom (Polynomial.C.comp ((algebraMap K E).comp ι))
  ![Polynomial.C (algebraMap K E ξ),Polynomial.C (algebraMap K E y),
   Polynomial.X+Polynomial.C (algebraMap K E γ),Polynomial.C t]

end Aster71.Plane.QuadTaylor.FormalFlow
end
