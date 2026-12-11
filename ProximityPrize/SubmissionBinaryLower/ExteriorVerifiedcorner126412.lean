import ProximityPrize.SubmissionBinaryLower.ExteriorLinearcorner126412C
import ProximityPrize.SubmissionBinaryLower.ExteriorLinearcorner126412E
import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
theorem corner12_6412 (tag : Bool) (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) :
    0<exteriorRaw6412 tag 1 (cornerHeight 1 2) (cornerSpectral 1 2) a r := by
  exact lt_of_lt_of_eq (corner12_6412cast tag a r x s2e rows) (corner12_6412eq tag a r)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
