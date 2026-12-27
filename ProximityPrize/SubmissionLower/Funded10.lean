import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.DoubleSeed10
import ProximityPrize.SubmissionLower.Firm10List0
import ProximityPrize.SubmissionLower.Firm10List1
import ProximityPrize.SubmissionLower.Firm10List2
import ProximityPrize.SubmissionLower.Firm10List3
import ProximityPrize.SubmissionLower.Firm10List4
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid10x4 : Funded 4 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x4,151,63,[],
    finalPath [53477376],⟨by decide, by decide, Biv.reduced_10_4⟩, Passfirm10x4.valid, ?_⟩
  decide +kernel

theorem paid10x5 : Funded 5 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x5,151,63,[],
    finalPath [3145728],⟨by decide, by decide, Biv.reduced_10_5⟩, Passfirm10x5.valid, ?_⟩
  decide +kernel

theorem paid10x6 : Funded 6 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x6,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_6⟩, Passfirm10x6.valid, ?_⟩
  decide +kernel

theorem paid10x7 : Funded 7 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x7,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_7⟩, Passfirm10x7.valid, ?_⟩
  decide +kernel

theorem paid10x8 : Funded 8 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x8,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_8⟩, Passfirm10x8.valid, ?_⟩
  decide +kernel

theorem paid10x9 : Funded 9 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x9,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_9⟩, Passfirm10x9.valid, ?_⟩
  decide +kernel

theorem paid10x10 : Funded 10 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x10,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_10⟩, Passfirm10x10.valid, ?_⟩
  decide +kernel

theorem paid10x11 : Funded 11 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x11,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_11⟩, Passfirm10x11.valid, ?_⟩
  decide +kernel

theorem paid10x12 : Funded 12 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x12,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_12⟩, Passfirm10x12.valid, ?_⟩
  decide +kernel

theorem paid10x13 : Funded 13 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x13,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_13⟩, Passfirm10x13.valid, ?_⟩
  decide +kernel

theorem paid10x14 : Funded 14 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x14,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_14⟩, Passfirm10x14.valid, ?_⟩
  decide +kernel

theorem paid10x15 : Funded 15 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x15,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_15⟩, Passfirm10x15.valid, ?_⟩
  decide +kernel

theorem paid10x16 : Funded 16 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x16,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_16⟩, Passfirm10x16.valid, ?_⟩
  decide +kernel

theorem paid10x17 : Funded 17 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x17,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_17⟩, Passfirm10x17.valid, ?_⟩
  decide +kernel

theorem paid10x18 : Funded 18 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x18,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_18⟩, Passfirm10x18.valid, ?_⟩
  decide +kernel

theorem paid10x19 : Funded 19 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x19,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_19⟩, Passfirm10x19.valid, ?_⟩
  decide +kernel

theorem paid10x20 : Funded 20 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x20,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_20⟩, Passfirm10x20.valid, ?_⟩
  decide +kernel

theorem paid10x21 : Funded 21 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x21,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_21⟩, Passfirm10x21.valid, ?_⟩
  decide +kernel

theorem paid10x22 : Funded 22 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x22,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_22⟩, Passfirm10x22.valid, ?_⟩
  decide +kernel

theorem paid10x23 : Funded 23 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x23,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_23⟩, Passfirm10x23.valid, ?_⟩
  decide +kernel

theorem paid10x24 : Funded 24 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x24,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_24⟩, Passfirm10x24.valid, ?_⟩
  decide +kernel

theorem paid10x25 : Funded 25 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x25,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_25⟩, Passfirm10x25.valid, ?_⟩
  decide +kernel

theorem paid10x26 : Funded 26 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x26,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_26⟩, Passfirm10x26.valid, ?_⟩
  decide +kernel

theorem fund10 (b : ℕ) (hl : 4≤b) (hh : b≤26)  : Funded b 10 := by
  interval_cases b
  · exact paid10x4
  · exact paid10x5
  · exact paid10x6
  · exact paid10x7
  · exact paid10x8
  · exact paid10x9
  · exact paid10x10
  · exact paid10x11
  · exact paid10x12
  · exact paid10x13
  · exact paid10x14
  · exact paid10x15
  · exact paid10x16
  · exact paid10x17
  · exact paid10x18
  · exact paid10x19
  · exact paid10x20
  · exact paid10x21
  · exact paid10x22
  · exact paid10x23
  · exact paid10x24
  · exact paid10x25
  · exact paid10x26

end Aster71.Tests
end
