import ProximityPrize.SubmissionBinaryLower.PurePricing6430
import ProximityPrize.SubmissionBinaryLower.LinearComplete6410
import ProximityPrize.SubmissionBinaryLower.QuadraticCase6410
import ProximityPrize.SubmissionBinaryLower.CubicCaseS36410
import ProximityPrize.SubmissionBinaryLower.FactorAssemblyS36410
import ProximityPrize.SubmissionBinaryLower.ScalarListComplete6410
import ProximityPrize.SubmissionBinaryLower.ProtocolBridge6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem protocol_6410 : ProtocolClaim 6437 79002858 268435456 := by
  have core : B6407NativeLabelAssembly.JetStabilizedPricing := B6407NativeLabelAssembly.native_pricing6430
  have hquad : B6410FactorCases.QuadraticCount 5_000_000_000_000_000_000 := by
    intro u₀ u₁ F hirr hD hdeg hf1 hW hZ S P Az hP hmatch hvan
    exact B6410QuadraticCase.quadratic u₀ u₁ F hirr hD hdeg hf1 hW hZ S P Az hP hmatch hvan
  have hcubic : B6410FactorCases.CubicCount 5_000_000_000_000_000 := B6410CubicCase.cubic
  obtain ⟨mcaCap, hbudget, hLine⟩ := B6410FactorAssembly.assemble_s3
    (B6410LinearComplete.linear_bound_6410 core) hquad hcubic
    (by decide) (by decide)
    (by decide +kernel : B6410FactorAssembly.lineCap
      5_500_000_000_000_000_000 11_000_000_000_000_000_000
      5_000_000_000_000_000_000 5_000_000_000_000_000 + 25_000_000_000_000 ≤ 2 ^ 64)
  exact B6410Protocol.protocolClaim6410_of_lineAndList
    (mcaCap := mcaCap) (listCap := 25_000_000_000_000)
    (by omega) hbudget hLine (B6410ScalarListComplete.scalar_list_6410 core)

end ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete
