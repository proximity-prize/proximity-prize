import ProximityPrize.SubmissionLower.ConditionalProtocol7045
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.Prices7034

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

open Koala7000.Closing (WindowBound windowBudget)

theorem protocol_7045_of_middle
    (middle : WindowBound 122 3439 272878210606244935) :
    ProtocolClaim 7045 1007 3175 := by
  apply protocol_7045_of_bands (lowEnd := 121) (planarStart := 3440) ?_ middle ?_ ?_
  · intro u D M Γ F hlo hhi
    exact (Koala7000.Finish14.low_window_7045 u D M Γ F hlo hhi).trans (by decide)
  · intro _ _ M _ F hlo hhi
    exact (Koala7034.last_bound M F hlo hhi).trans (by decide)
  · intro u D M Γ F hlo hhi
    exact (Koala7000.Closing.far_window_7045 u D M Γ F hlo hhi).trans (by decide)

#print axioms protocol_7045_of_middle

end ProximityPrize.Benchmark
