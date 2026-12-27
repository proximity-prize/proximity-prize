import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.DoubleSeed7
import ProximityPrize.SubmissionLower.Firm7List0
import ProximityPrize.SubmissionLower.Firm7List1
import ProximityPrize.SubmissionLower.Firm7List2
import ProximityPrize.SubmissionLower.Firm7List3
import ProximityPrize.SubmissionLower.Firm7List4
import ProximityPrize.SubmissionLower.HingeGross
import ProximityPrize.SubmissionLower.DebitHigh
import ProximityPrize.SubmissionLower.DebitEnd
import ProximityPrize.SubmissionLower.DebitTen
import ProximityPrize.SubmissionLower.DebitEleven
import ProximityPrize.SubmissionLower.DebitExtra
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid7x3 : Funded 3 7 := by
  refine ⟨109300000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x3,165,69,[⟨12,5,10230000000000000,Or.inr Biv.owed7_3_5_12⟩,
    ⟨13,5,10230000000000000,Or.inr Biv.owed7_3_5_13⟩,
    ⟨6,6,12276000000000000,Or.inr Biv.owed7_3_6_6⟩],
    finalPath [0, 0, 3371549327360, 69632],⟨by decide, by decide, Biv.reduced_7_3⟩, Passfirm7x3.valid, ?_⟩
  decide +kernel

theorem paid7x4 : Funded 4 7 := by
  refine ⟨146600000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x4,165,69,[⟨9,5,7525000000000000,Or.inr Biv.owed7_4_5_9⟩,
    ⟨10,5,7525000000000000,Or.inr Biv.owed7_4_5_10⟩,
    ⟨11,5,7525000000000000,Or.inr Biv.owed7_4_5_11⟩,
    ⟨12,5,7525000000000000,Or.inr Biv.owed7_4_5_12⟩,
    ⟨4,6,9030000000000000,Or.inr Biv.owed7_4_6_4⟩,
    ⟨5,6,9030000000000000,Or.inr Biv.owed7_4_6_5⟩],
    finalPath [0, 20148762459283918946304, 286261248, 272],⟨by decide, by decide, Biv.reduced_7_4⟩, Passfirm7x4.valid, ?_⟩
  decide +kernel

theorem paid7x5 : Funded 5 7 := by
  refine ⟨149700000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x5,165,69,[⟨9,5,7300000000000000,Or.inr Biv.owed7_5_5_9⟩,
    ⟨10,5,7300000000000000,Or.inr Biv.owed7_5_5_10⟩,
    ⟨11,5,7300000000000000,Or.inr Biv.owed7_5_5_11⟩,
    ⟨4,6,8760000000000000,Or.inr Biv.owed7_5_6_4⟩],
    finalPath [0, 1259297653705244934144, 823132160, 272],⟨by decide, by decide, Biv.reduced_7_5⟩, Passfirm7x5.valid, ?_⟩
  decide +kernel

theorem paid7x6 : Funded 6 7 := by
  refine ⟨149700000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x6,165,69,[⟨9,5,7300000000000000,Or.inr Biv.owed7_6_5_9⟩,
    ⟨10,5,7300000000000000,Or.inr Biv.owed7_6_5_10⟩],
    finalPath [0, 78706032987833630720, 823132160, 272],⟨by decide, by decide, Biv.reduced_7_6⟩, Passfirm7x6.valid, ?_⟩
  decide +kernel

theorem paid7x7 : Funded 7 7 := by
  refine ⟨149700000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x7,165,69,[⟨9,5,7300000000000000,Or.inr Biv.owed7_7_5_9⟩],
    finalPath [0, 4919056692995424256, 823132160, 16],⟨by decide, by decide, Biv.reduced_7_7⟩, Passfirm7x7.valid, ?_⟩
  decide +kernel

theorem paid7x8 : Funded 8 7 := by
  refine ⟨151200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x8,165,69,[],
    finalPath [0, 307370674568036352, 823132160],⟨by decide, by decide, Biv.reduced_7_8⟩, Passfirm7x8.valid, ?_⟩
  decide +kernel

theorem paid7x9 : Funded 9 7 := by
  refine ⟨151200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x9,165,69,[],
    finalPath [0, 19140298416324608, 823132160],⟨by decide, by decide, Biv.reduced_7_9⟩, Passfirm7x9.valid, ?_⟩
  decide +kernel

theorem paid7x10 : Funded 10 7 := by
  refine ⟨129000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x10,165,69,[],
    finalPath [1888946593147750711296, 1200959900614656, 17895696],⟨by decide, by decide, Biv.reduced_7_10⟩, Passfirm7x10.valid, ?_⟩
  decide +kernel

theorem paid7x11 : Funded 11 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x11,165,69,[],
    finalPath [118059162071734419456, 75059993788416, 1118480],⟨by decide, by decide, Biv.reduced_7_11⟩, Passfirm7x11.valid, ?_⟩
  decide +kernel

theorem paid7x12 : Funded 12 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x12,165,69,[],
    finalPath [7378697629477109760, 4691249610752, 69904],⟨by decide, by decide, Biv.reduced_7_12⟩, Passfirm7x12.valid, ?_⟩
  decide +kernel

theorem paid7x13 : Funded 13 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x13,165,69,[],
    finalPath [461168601836027904, 293203099648, 4368],⟨by decide, by decide, Biv.reduced_7_13⟩, Passfirm7x13.valid, ?_⟩
  decide +kernel

theorem paid7x14 : Funded 14 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x14,165,69,[],
    finalPath [33626877209870336, 18325192704, 272],⟨by decide, by decide, Biv.reduced_7_14⟩, Passfirm7x14.valid, ?_⟩
  decide +kernel

theorem paid7x15 : Funded 15 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x15,165,69,[],
    finalPath [2101679818276864, 1145323520, 16],⟨by decide, by decide, Biv.reduced_7_15⟩, Passfirm7x15.valid, ?_⟩
  decide +kernel

theorem paid7x16 : Funded 16 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x16,165,69,[],
    finalPath [131354981302272, 1145323520, 48],⟨by decide, by decide, Biv.reduced_7_16⟩, Passfirm7x16.valid, ?_⟩
  decide +kernel

theorem paid7x17 : Funded 17 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x17,165,69,[],
    finalPath [8209678991360, 71581696],⟨by decide, by decide, Biv.reduced_7_17⟩, Passfirm7x17.valid, ?_⟩
  decide +kernel

theorem paid7x18 : Funded 18 7 := by
  refine ⟨116200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x18,165,69,[],
    finalPath [511101108224, 7798784],⟨by decide, by decide, Biv.reduced_7_18⟩, Passfirm7x18.valid, ?_⟩
  decide +kernel

theorem paid7x19 : Funded 19 7 := by
  refine ⟨116200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x19,165,69,[],
    finalPath [511101108224, 458752],⟨by decide, by decide, Biv.reduced_7_19⟩, Passfirm7x19.valid, ?_⟩
  decide +kernel

theorem paid7x20 : Funded 20 7 := by
  refine ⟨116200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x20,165,69,[],
    finalPath [51539607552],⟨by decide, by decide, Biv.reduced_7_20⟩, Passfirm7x20.valid, ?_⟩
  decide +kernel

theorem paid7x21 : Funded 21 7 := by
  refine ⟨116200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x21,165,69,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_7_21⟩, Passfirm7x21.valid, ?_⟩
  decide +kernel

theorem paid7x22 : Funded 22 7 := by
  refine ⟨116200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x22,165,69,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_7_22⟩, Passfirm7x22.valid, ?_⟩
  decide +kernel

theorem paid7x23 : Funded 23 7 := by
  refine ⟨176000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x23,165,69,[],
    finalPath [12582912],⟨by decide, by decide, Biv.reduced_7_23⟩, Passfirm7x23.valid, ?_⟩
  decide +kernel

theorem paid7x24 : Funded 24 7 := by
  refine ⟨176000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x24,165,69,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_7_24⟩, Passfirm7x24.valid, ?_⟩
  decide +kernel

theorem fund7 (b : ℕ) (hl : 3≤b) (hh : b≤24)  : Funded b 7 := by
  interval_cases b
  · exact paid7x3
  · exact paid7x4
  · exact paid7x5
  · exact paid7x6
  · exact paid7x7
  · exact paid7x8
  · exact paid7x9
  · exact paid7x10
  · exact paid7x11
  · exact paid7x12
  · exact paid7x13
  · exact paid7x14
  · exact paid7x15
  · exact paid7x16
  · exact paid7x17
  · exact paid7x18
  · exact paid7x19
  · exact paid7x20
  · exact paid7x21
  · exact paid7x22
  · exact paid7x23
  · exact paid7x24

end Aster71.Tests
end
