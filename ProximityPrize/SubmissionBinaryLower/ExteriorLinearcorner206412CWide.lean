import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412Wide
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
theorem corner20_6412castWide (tag : Bool) (a : ProfileWide) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412Wide.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) : (0:ℤ) < (-11595466394411886690068) + (-5328823285898112) * (a.tau) + (100037840009453234) * (a.n0) + (50011894128552192) * (a.n1) + (-49541964745107362) * (a.n3) + (3569206307374758) * (a.e2) + (45330622581938548) * ((a.wf-5242874)) + (2663237097601808) * (r) := by
  exact_mod_cast (ExteriorShapes6412Wide.corner20 x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1 ((a.wf-5242874:ℤ):ℚ) s2e r rows)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
