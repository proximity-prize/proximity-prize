import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.LowPrice7040
import ProximityPrize.SubmissionLower.Prices7034
import ProximityPrize.SubmissionLower.Far7000Geometry

set_option autoImplicit false

namespace ProximityPrize.Benchmark

open Koala7000.Closing (WindowBound windowBudget protocol_of_positive_cover)

theorem protocol_7040_of_fractional_middle
    (middle : WindowBound 349 3349 (windowBudget 349)) :
    ProtocolClaim 7040 84 265 := by
  apply protocol_of_positive_cover
  intro u D M Γ F hlo hhi
  by_cases hLow : M.overhead ≤ 348
  · exact ⟨1, hlo, (Koala7000.Finish14.low_window_7040 u D M Γ F hlo hLow).trans (by decide)⟩
  by_cases hMiddle : M.overhead ≤ 3349
  · have h349 : 349 ≤ M.overhead := by omega
    exact ⟨349, h349, middle u D M Γ F h349 hMiddle⟩
  by_cases hTransition : M.overhead ≤ 3955
  · have h3350 : 3350 ≤ M.overhead := by omega
    exact ⟨3350, h3350, (Koala7034.last_bound M F h3350 hTransition).trans (by decide)⟩
  have h3956 : 3956 ≤ M.overhead := by omega
  exact ⟨3956, h3956, (Koala7000.Closing.far_window_7040 u D M Γ F h3956 hhi).trans (by decide)⟩

#print axioms protocol_7040_of_fractional_middle

end ProximityPrize.Benchmark
