import ProximityPrize.SubmissionLower.QuadTriple
import ProximityPrize.SubmissionLower.QuadStrong
import ProximityPrize.SubmissionLower.QuadConjugatePacket
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Variables
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 5500
noncomputable section
namespace Aster71.Plane.QuadTaylor
open Finset
open scoped Classical
variable{k Φ K:Type} [Field K][Field k][Field Φ]{ι:Type*}
set_option maxHeartbeats 1000000
def ratio(κ:k →+* Φ)(U V:Polynomial Φ)(z:k):Φ:=
 V.eval (κ z)/U.eval (κ z)



end Aster71.Plane.QuadTaylor
end
set_option maxHeartbeats 900000

noncomputable section
namespace Aster71.Plane.QuadTaylor
open Finset MvPolynomial
open scoped Classical
variable{k Φ:Type} [Field k][Field Φ]{ι:Type*}
private def onLabel(ρ:k →+* Φ):Polynomial k →+* Pair Φ:=
 Polynomial.eval₂RingHom (MvPolynomial.C.comp ρ) (MvPolynomial.X 0)





end Aster71.Plane.QuadTaylor
end
