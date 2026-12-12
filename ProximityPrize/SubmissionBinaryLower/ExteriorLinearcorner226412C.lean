import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
theorem corner22_6412cast (tag : Bool) (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) : (0:ℤ) < (-22305901030949697753804) + (-9672531663736450) * (a.tau) + (196372900734457550) * (a.n0) + (98179126288045200) * (a.n1) + (-96654366288029858) * (a.n3) + (3795684449401100) * (a.e2) + (87401280946313779) * ((a.wf-5242874)) + (3709479342667776) * (r) := by
  exact_mod_cast (ExteriorShapes6412.corner22 x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1 ((a.wf-5242874:ℤ):ℚ) s2e r rows)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
