import ProximityPrize.SubmissionBinaryLower.ScoreAssembly63
import ProximityPrize.SubmissionBinaryLower.QuadraticCase6410
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete
set_option maxHeartbeats 1200000
theorem quadratic_count63:B6410FactorCases.QuadraticCount 9_000_000_000_000_000_000:=by
  intro u₀ u₁ F hirr hD hdeg hf1 hW hZ S P Az hP hmatch hvan
  exact B6410QuadraticCase.quadratic u₀ u₁ F hirr hD hdeg hf1 (hW.trans (by decide)) hZ S P Az hP hmatch hvan
end ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete
