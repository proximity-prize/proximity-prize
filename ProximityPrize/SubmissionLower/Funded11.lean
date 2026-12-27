import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.DoubleSeed11
import ProximityPrize.SubmissionLower.Firm11List0
import ProximityPrize.SubmissionLower.Firm11List1
import ProximityPrize.SubmissionLower.Firm11List2
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid11x7 : Funded 7 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x7,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_7⟩, Passfirm11x7.valid, ?_⟩
  decide +kernel

theorem paid11x8 : Funded 8 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x8,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_8⟩, Passfirm11x8.valid, ?_⟩
  decide +kernel

theorem paid11x9 : Funded 9 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x9,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_9⟩, Passfirm11x9.valid, ?_⟩
  decide +kernel

theorem paid11x10 : Funded 10 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x10,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_10⟩, Passfirm11x10.valid, ?_⟩
  decide +kernel

theorem paid11x11 : Funded 11 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x11,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_11⟩, Passfirm11x11.valid, ?_⟩
  decide +kernel

theorem paid11x12 : Funded 12 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x12,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_12⟩, Passfirm11x12.valid, ?_⟩
  decide +kernel

theorem paid11x13 : Funded 13 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x13,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_13⟩, Passfirm11x13.valid, ?_⟩
  decide +kernel

theorem paid11x14 : Funded 14 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x14,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_14⟩, Passfirm11x14.valid, ?_⟩
  decide +kernel

theorem paid11x18 : Funded 18 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x18,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_18⟩, Passfirm11x18.valid, ?_⟩
  decide +kernel

theorem paid11x19 : Funded 19 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x19,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_19⟩, Passfirm11x19.valid, ?_⟩
  decide +kernel

theorem paid11x20 : Funded 20 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x20,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_20⟩, Passfirm11x20.valid, ?_⟩
  decide +kernel

theorem paid11x21 : Funded 21 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x21,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_21⟩, Passfirm11x21.valid, ?_⟩
  decide +kernel

theorem fund11 (b : ℕ) (hl : 7≤b) (hh : b≤21) (ha : b≤14 ∨ 18≤b) : Funded b 11 := by
  interval_cases b
  · exact paid11x7
  · exact paid11x8
  · exact paid11x9
  · exact paid11x10
  · exact paid11x11
  · exact paid11x12
  · exact paid11x13
  · exact paid11x14
  · omega
  · omega
  · omega
  · exact paid11x18
  · exact paid11x19
  · exact paid11x20
  · exact paid11x21

end Aster71.Tests
end
