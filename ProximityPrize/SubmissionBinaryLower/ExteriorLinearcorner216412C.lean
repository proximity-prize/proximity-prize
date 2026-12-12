import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
theorem corner21_6412cast (tag : Bool) (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) : (0:ℤ) < (-22263543908113701331114) + (-9673969694337450) * (a.tau) + (196371201673948830) * (a.n0) + (98177427227536480) * (a.n1) + (-96574976407705118) * (a.n3) + (2654785201450680) * (a.e2) + (87401999688570529) * ((a.wf-5242874)) + (3061025824320512) * (r) := by
  exact_mod_cast (ExteriorShapes6412.corner21 x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1 ((a.wf-5242874:ℤ):ℚ) s2e r rows)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
