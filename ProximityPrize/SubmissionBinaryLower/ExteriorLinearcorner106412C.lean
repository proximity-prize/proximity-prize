import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
theorem corner10_6412cast (tag : Bool) (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) : (0:ℤ) < (-11130248574366991906495) + (-4836625479940975) * (a.tau) + (98184803281712486) * (a.n0) + (49087913247280836) * (a.n1) + (-48290877596279906) * (a.n3) + (1327501193529390) * (a.e2) + (43701002346564073) * ((a.wf-5242874)) + (1532408404013056) * (r) := by
  exact_mod_cast (ExteriorShapes6412.corner10 x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1 ((a.wf-5242874:ℤ):ℚ) s2e r rows)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
