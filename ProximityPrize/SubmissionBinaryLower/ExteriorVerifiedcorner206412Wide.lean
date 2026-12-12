import ProximityPrize.SubmissionBinaryLower.ExteriorLinearcorner206412CWide
import ProximityPrize.SubmissionBinaryLower.ExteriorLinearcorner206412EWide
import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412Wide
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
theorem corner20_6412Wide (tag : Bool) (a : ProfileWide) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412Wide.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) :
    0<exteriorRaw6412Wide tag 2 (cornerHeightWide 2 0) (cornerSpectralWide 2 0) a r := by
  exact lt_of_lt_of_eq (corner20_6412castWide tag a r x s2e rows) (corner20_6412eqWide tag a r)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
