import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.DoubleSeed8
import ProximityPrize.SubmissionLower.Firm8List0
import ProximityPrize.SubmissionLower.Firm8List1
import ProximityPrize.SubmissionLower.Firm8List2
import ProximityPrize.SubmissionLower.Firm8List3
import ProximityPrize.SubmissionLower.Firm8List4
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid8x3 : Funded 3 8 := by
  refine ⟨115600000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x3,158,66,[],
    finalPath [322380218563899967930368, 4803839602524160, 1118480],⟨by decide, by decide, Biv.reduced_8_3⟩, Passfirm8x3.valid, ?_⟩
  decide +kernel

theorem paid8x4 : Funded 4 8 := by
  refine ⟨115600000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x4,158,66,[],
    finalPath [20148763660242674253824, 300239975153664, 69904],⟨by decide, by decide, Biv.reduced_8_4⟩, Passfirm8x4.valid, ?_⟩
  decide +kernel

theorem paid8x5 : Funded 5 8 := by
  refine ⟨115600000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x5,158,66,[],
    finalPath [1259297728764093399040, 18764998443008, 4368],⟨by decide, by decide, Biv.reduced_8_5⟩, Passfirm8x5.valid, ?_⟩
  decide +kernel

theorem paid8x6 : Funded 6 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x6,158,66,[],
    finalPath [78706108046682095616, 1172812398592, 272],⟨by decide, by decide, Biv.reduced_8_6⟩, Passfirm8x6.valid, ?_⟩
  decide +kernel

theorem paid8x7 : Funded 7 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x7,158,66,[],
    finalPath [4919131751843889152, 73300770816, 16],⟨by decide, by decide, Biv.reduced_8_7⟩, Passfirm8x7.valid, ?_⟩
  decide +kernel

theorem paid8x8 : Funded 8 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x8,158,66,[],
    finalPath [307445733416501248, 4581294080, 16],⟨by decide, by decide, Biv.reduced_8_8⟩, Passfirm8x8.valid, ?_⟩
  decide +kernel

theorem paid8x9 : Funded 9 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x9,158,66,[],
    finalPath [19215357264789504, 286326784],⟨by decide, by decide, Biv.reduced_8_9⟩, Passfirm8x9.valid, ?_⟩
  decide +kernel

theorem paid8x10 : Funded 10 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x10,158,66,[],
    finalPath [1200958755307520, 17891328],⟨by decide, by decide, Biv.reduced_8_10⟩, Passfirm8x10.valid, ?_⟩
  decide +kernel

theorem paid8x11 : Funded 11 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x11,158,66,[],
    finalPath [75058848464896, 1114112],⟨by decide, by decide, Biv.reduced_8_11⟩, Passfirm8x11.valid, ?_⟩
  decide +kernel

theorem paid8x12 : Funded 12 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x12,158,66,[],
    finalPath [75058848464896, 65536],⟨by decide, by decide, Biv.reduced_8_12⟩, Passfirm8x12.valid, ?_⟩
  decide +kernel

theorem paid8x13 : Funded 13 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x13,158,66,[],
    finalPath [4690104287232, 196608],⟨by decide, by decide, Biv.reduced_8_13⟩, Passfirm8x13.valid, ?_⟩
  decide +kernel

theorem paid8x14 : Funded 14 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x14,158,66,[],
    finalPath [511101108224],⟨by decide, by decide, Biv.reduced_8_14⟩, Passfirm8x14.valid, ?_⟩
  decide +kernel

theorem paid8x15 : Funded 15 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x15,158,66,[],
    finalPath [30064771072],⟨by decide, by decide, Biv.reduced_8_15⟩, Passfirm8x15.valid, ?_⟩
  decide +kernel

theorem paid8x16 : Funded 16 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x16,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_16⟩, Passfirm8x16.valid, ?_⟩
  decide +kernel

theorem paid8x17 : Funded 17 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x17,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_17⟩, Passfirm8x17.valid, ?_⟩
  decide +kernel

theorem paid8x18 : Funded 18 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x18,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_18⟩, Passfirm8x18.valid, ?_⟩
  decide +kernel

theorem paid8x19 : Funded 19 8 := by
  refine ⟨123100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x19,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_19⟩, Passfirm8x19.valid, ?_⟩
  decide +kernel

theorem paid8x20 : Funded 20 8 := by
  refine ⟨123100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x20,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_20⟩, Passfirm8x20.valid, ?_⟩
  decide +kernel

theorem paid8x21 : Funded 21 8 := by
  refine ⟨123100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x21,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_21⟩, Passfirm8x21.valid, ?_⟩
  decide +kernel

theorem paid8x22 : Funded 22 8 := by
  refine ⟨122400000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x22,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_22⟩, Passfirm8x22.valid, ?_⟩
  decide +kernel

theorem paid8x23 : Funded 23 8 := by
  refine ⟨122400000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x23,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_23⟩, Passfirm8x23.valid, ?_⟩
  decide +kernel

theorem paid8x24 : Funded 24 8 := by
  refine ⟨122400000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x24,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_24⟩, Passfirm8x24.valid, ?_⟩
  decide +kernel

theorem paid8x25 : Funded 25 8 := by
  refine ⟨122400000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x25,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_25⟩, Passfirm8x25.valid, ?_⟩
  decide +kernel

theorem paid8x26 : Funded 26 8 := by
  refine ⟨122400000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x26,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_26⟩, Passfirm8x26.valid, ?_⟩
  decide +kernel

theorem fund8 (b : ℕ) (hl : 3≤b) (hh : b≤26)  : Funded b 8 := by
  interval_cases b
  · exact paid8x3
  · exact paid8x4
  · exact paid8x5
  · exact paid8x6
  · exact paid8x7
  · exact paid8x8
  · exact paid8x9
  · exact paid8x10
  · exact paid8x11
  · exact paid8x12
  · exact paid8x13
  · exact paid8x14
  · exact paid8x15
  · exact paid8x16
  · exact paid8x17
  · exact paid8x18
  · exact paid8x19
  · exact paid8x20
  · exact paid8x21
  · exact paid8x22
  · exact paid8x23
  · exact paid8x24
  · exact paid8x25
  · exact paid8x26

end Aster71.Tests
end
