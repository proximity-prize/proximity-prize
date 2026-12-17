import ProximityPrize.SubmissionLower.TwistMul91
import ProximityPrize.SubmissionLower.Jet91Build
import ProximityPrize.SubmissionLower.Proof04Plus91

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Solve14
noncomputable section
open Finset MvPolynomial
open K1_13 (Geom Row Shape extend atJet)
open K1_13_6 (GenericField separant)
open K1_13_6_2 K1_13_6_2_2
open K1_13_6_2_2_1 (topWeight fifthWeight)
open K1_13_6_2_4 (Exponent)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv coeffDerivRow)
open Proof04 (up rowMap slope deg idx chart91)
open Jet91 (Build Spec sep second)
open Part23 (five four Caps Jets)
variable [regime87 : ContactRegime87] {p:Shape} {g:Row 4} {P:Row 5} {b j t h k:ℤ}

def second91 (F:Row 4) := rowMap (pderiv 3 (separant F))
theorem up_second91 (F:Row 4) : up (second91 F) = rowMap (second F) := by
  rw [second91,←Proof04.rowMap_lift]
  exact congrArg rowMap (MvPolynomial.pderiv_rename (Fin.castSucc_injective 4)
    (3:Fin 4) (separant F)).symm

def twist91 (F:Row 4) : Jets GenericField 4 := by
  classical
  exact if second91 F = 0 then 1 else second91 F

theorem twist91_ne (F:Row 4) : twist91 F ≠ 0 := by
  classical
  unfold twist91
  split <;> simp_all

theorem choice91 (F:Row 4) :
    up (twist91 F) = rowMap (second F) ∨ rowMap (second F) = 0 := by
  classical
  rw [←up_second91]
  unfold twist91
  split <;> simp_all


end
end Koala6979.Solve14

