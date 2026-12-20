import ProximityPrize.SubmissionLower.ConditionalProtocol7040
import ProximityPrize.SubmissionLower.IsolatedJet22J7014
import ProximityPrize.SubmissionLower.LowFractionalMiddle7040

set_option Elab.async false
set_option autoImplicit false

namespace ProximityPrize.Benchmark

open Koala7000.Closing (WindowBound windowBudget)

theorem protocol_7040_of_remaining_middle
    (middle : WindowBound 2031 3349 (windowBudget 349)) :
    ProtocolClaim 7040 84 265 := by
  apply protocol_7040_of_fractional_middle
  intro u D M Γ F hlo hhi
  by_cases hLow : M.overhead ≤ 2030
  · have low := Koala7039.low_fractional_middle
        Koala7014.IsolatedJet22J.isolated_jet_22J_7014 u D M Γ F hlo hLow
    exact low.trans (by decide)
  have h2031 : 2031 ≤ M.overhead := by omega
  exact middle u D M Γ F h2031 hhi

#print axioms protocol_7040_of_remaining_middle

end ProximityPrize.Benchmark
