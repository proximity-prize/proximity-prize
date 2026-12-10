import ProximityPrize.SubmissionBinaryLower.LinearComplete6409
import ProximityPrize.SubmissionBinaryLower.QuadraticCase6409
import ProximityPrize.SubmissionBinaryLower.CubicCaseS36409
import ProximityPrize.SubmissionBinaryLower.FactorAssemblyS36409
import ProximityPrize.SubmissionBinaryLower.ScalarListComplete6409
import ProximityPrize.SubmissionBinaryLower.ProtocolBridge6409
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6409ProtocolComplete

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem protocol_6409 : ProtocolClaim 6409 78715411 268435456 := by
  have hquad : B6409FactorCases.QuadraticCount 1_500_000_000_000_000_000 := by
    intro u₀ u₁ F hirr hD hdeg hf1 hW hZ S P Az hP hmatch hvan
    exact B6409QuadraticCase.quadratic u₀ u₁ F hirr hD hdeg hf1 hW hZ S P Az hP hmatch hvan
  have hcubic : B6409FactorCases.CubicCount 5_000_000_000_000_000 := B6409CubicCase.cubic
  obtain ⟨mcaCap, hbudget, hLine⟩ := B6409FactorAssembly.assemble_s3
    B6409LinearComplete.linear_bound_6409 hquad hcubic
    (by decide) (by decide)
    (by decide +kernel : B6409FactorAssembly.lineCap
      5_500_000_000_000_000_000 11_000_000_000_000_000_000
      1_500_000_000_000_000_000 5_000_000_000_000_000 + 25_000_000_000_000 ≤ 2 ^ 64)
  exact B6409Protocol.protocolClaim6409_of_lineAndList
    (mcaCap := mcaCap) (listCap := 25_000_000_000_000)
    (by omega) hbudget hLine B6409ScalarListComplete.scalar_list_6409

end ProximityPrize.SubmissionBinaryLower.B6409ProtocolComplete
