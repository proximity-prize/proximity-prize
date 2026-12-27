import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.DoubleSeed12
import ProximityPrize.SubmissionLower.Firm12List0
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid12x14 : Funded 14 12 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm12x14,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_12_14⟩, Passfirm12x14.valid, ?_⟩
  decide +kernel

theorem paid12x15 : Funded 15 12 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm12x15,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_12_15⟩, Passfirm12x15.valid, ?_⟩
  decide +kernel

theorem fund12 (b : ℕ) (hl : 14≤b) (hh : b≤15)  : Funded b 12 := by
  interval_cases b
  · exact paid12x14
  · exact paid12x15

end Aster71.Tests
end
