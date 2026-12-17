import ProximityPrize.SubmissionLower.Fro95Chart
/-! Transversality now holds on the last two coordinate directions. -/
set_option autoImplicit false
namespace Fro97
open Koala6977.HigherDetect
open MvPolynomial
variable {K : Type*} [Field K]
theorem dir2_99 (f : MvPolynomial (Fin 4) K) :
    dir ![0,0,1,0] f = pderiv 2 f := by
  simp [dir,Fin.sum_univ_four]
theorem dir3_99 (f : MvPolynomial (Fin 4) K) :
    dir ![0,0,0,1] f = pderiv 3 f := by
  simp [dir,Fin.sum_univ_four]
end Fro97
