import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
theorem corner12_6412cast (tag : Bool) (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) : (0:ℤ) < (-11152950524465223903730) + (-4836265835768850) * (a.tau) + (98186450446410326) * (a.n0) + (49089563183609426) * (a.n1) + (-48327183182992356) * (a.n3) + (1897842226230700) * (a.e2) + (43700640508400253) * ((a.wf-5242874)) + (1854739672832000) * (r) := by
  exact_mod_cast (ExteriorShapes6412.corner12 x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1 ((a.wf-5242874:ℤ):ℚ) s2e r rows)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
