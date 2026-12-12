import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
theorem corner21_6412cast (tag : Bool) (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) : (0:ℤ) < (-27738703550975598205830) + (-13616456624487586) * (a.tau) + (235732703512925426) * (a.n0) + (117852044317128182) * (a.n1) + (-117943738120893556) * (a.n3) + (6819836663750182) * (a.e2) + (108767230859734074) * ((a.wf-5242874)) + (6800435037247584) * (r) := by
  exact_mod_cast (ExteriorShapes6412.corner21 x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1 ((a.wf-5242874:ℤ):ℚ) s2e r rows)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
