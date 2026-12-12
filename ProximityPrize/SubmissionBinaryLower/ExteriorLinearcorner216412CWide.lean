import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412Wide
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
theorem corner21_6412castWide (tag : Bool) (a : ProfileWide) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412Wide.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) : (0:ℤ) < (-11596708753961151820868) + (-5329111519429152) * (a.tau) + (100038434788294674) * (a.n0) + (50012491695486212) * (a.n1) + (-49539488098197982) * (a.n3) + (3566531116289058) * (a.e2) + (45330620055519548) * ((a.wf-5242874)) + (2660209048592368) * (r) := by
  exact_mod_cast (ExteriorShapes6412Wide.corner21 x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1 ((a.wf-5242874:ℤ):ℚ) s2e r rows)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
