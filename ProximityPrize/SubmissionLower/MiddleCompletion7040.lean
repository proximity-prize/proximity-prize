import ProximityPrize.SubmissionLower.RemainingMiddle7040
import ProximityPrize.SubmissionLower.ScopedTailLow7040
import ProximityPrize.SubmissionLower.ScopedMid7040W10
import ProximityPrize.SubmissionLower.W11Width1287040

set_option Elab.async false

namespace ProximityPrize.Benchmark

open Koala7000.Closing (WindowBound windowBudget)
open Koala7014.IsolatedJet22J (isolated_jet_22J_7014)
open Koala7014.ReverseCheck (middleCap)

theorem protocol_7040_of_high_tail
    (high : WindowBound 2901 3349 middleCap) : ProtocolClaim 7040 84 265 := by
  apply protocol_7040_of_remaining_middle
  intro u del M Γ F hlo hhi
  have bound : Γ.card ≤ middleCap := by
    by_cases h2600 : M.overhead ≤ 2600
    · exact Koala7039.fractional_low_tail isolated_jet_22J_7014 u del M Γ F hlo h2600
    by_cases h2750 : M.overhead ≤ 2750
    · exact Koala7039.w10_fractional_middle isolated_jet_22J_7014 u del M Γ F (by omega) h2750
    by_cases h2900 : M.overhead ≤ 2900
    · exact Koala7039.w11_fractional_middle isolated_jet_22J_7014 u del M Γ F (by omega) h2900
    exact high u del M Γ F (by omega) hhi
  exact bound.trans (by decide)

#print axioms protocol_7040_of_high_tail

end ProximityPrize.Benchmark
