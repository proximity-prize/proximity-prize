-- BillProof02
import ProximityPrize.SubmissionLower.Test963Bentmix6_8
import ProximityPrize.SubmissionLower.Test963PayBlock11
import ProximityPrize.SubmissionLower.Test963Slateord9_7
import ProximityPrize.SubmissionLower.Test963PayBlock13
import ProximityPrize.SubmissionLower.Test963Slateord9_6
import ProximityPrize.SubmissionLower.Test963PayBlock14
import ProximityPrize.SubmissionLower.Test963PayBlock12
import ProximityPrize.SubmissionLower.Test963PayBlock15
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem bill_first7x3 : Bill 3 7 109300000000000000 15680000000000000 := by
  refine ⟨pay36,0,0,[⟨10,5,7745000000000000,Or.inr Biv.pair_first7x3_5_10⟩],
    via [20632333988096712695087104, 35999744, 36001104, 80],Or.inl ⟨rfl,rfl⟩,Passpay36.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x4 : Bill 4 7 146600000000000000 15680000000000000 := by
  refine ⟨pay42,186,80,[⟨7,5,5630000000000000,Or.inr Biv.pair_first7x4_5_7⟩,
    ⟨8,5,5630000000000000,Or.inr Biv.pair_first7x4_5_8⟩,
    ⟨9,5,5630000000000000,Or.inr Biv.pair_first7x4_5_9⟩],
    via [1289520874256044543442944, 2248704, 2250064],Or.inr ⟨by decide,by decide,15680000000000000,by decide,Biv.twin_7_4⟩,Passpay42.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x5 : Bill 5 7 149700000000000000 15680000000000000 := by
  refine ⟨pay43,186,80,[⟨7,5,5450000000000000,Or.inr Biv.pair_first7x5_5_7⟩,
    ⟨8,5,5450000000000000,Or.inr Biv.pair_first7x5_5_8⟩],
    via [80595054641002783440896, 139264, 140624],Or.inr ⟨by decide,by decide,15680000000000000,by decide,Biv.twin_7_5⟩,Passpay43.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x6 : Bill 6 7 149700000000000000 15680000000000000 := by
  refine ⟨pay44,186,80,[⟨7,5,5450000000000000,Or.inr Biv.pair_first7x6_5_7⟩],
    via [5037190915062673440768, 8192, 8784],Or.inr ⟨by decide,by decide,15680000000000000,by decide,Biv.twin_7_6⟩,Passpay44.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x7 : Bill 7 7 149700000000000000 15680000000000000 := by
  refine ⟨pay45,186,80,[],
    via [5037190915061061779456, 0, 544],Or.inr ⟨by decide,by decide,15680000000000000,by decide,Biv.twin_7_7⟩,Passpay45.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x8 : Bill 8 7 151200000000000000 15680000000000000 := by
  refine ⟨pay45,186,80,[],
    via [5037190915060961116160, 0, 32],Or.inr ⟨by decide,by decide,15680000000000000,by decide,Biv.twin_7_8⟩,Passpay45.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x9 : Bill 9 7 151200000000000000 15680000000000000 := by
  refine ⟨pay45,186,80,[],
    via [5037190915060954824704],Or.inr ⟨by decide,by decide,15680000000000000,by decide,Biv.twin_7_9⟩,Passpay45.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x10 : Bill 10 7 129000000000000000 15680000000000000 := by
  refine ⟨pay37,0,0,[],
    via [76861433639337984],Or.inl ⟨rfl,rfl⟩,Passpay37.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x11 : Bill 11 7 155000000000000000 15680000000000000 := by
  refine ⟨pay45,186,80,[],
    via [15111572745182864474112, 0, 3145728],Or.inr ⟨by decide,by decide,15680000000000000,by decide,Biv.twin_7_11⟩,Passpay45.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x12 : Bill 12 7 155000000000000000 15680000000000000 := by
  refine ⟨pay46,186,80,[],
    via [14411518807375872],Or.inr ⟨by decide,by decide,15680000000000000,by decide,Biv.twin_7_12⟩,Passpay46.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x13 : Bill 13 7 155000000000000000 15680000000000000 := by
  refine ⟨pay38,0,0,[],
    via [900719925264384],Or.inl ⟨rfl,rfl⟩,Passpay38.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x14 : Bill 14 7 155000000000000000 15680000000000000 := by
  refine ⟨pay39,0,0,[],
    via [900719925264384],Or.inl ⟨rfl,rfl⟩,Passpay39.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x15 : Bill 15 7 155000000000000000 15680000000000000 := by
  refine ⟨pay39,0,0,[],
    via [900719925264384, 35790848],Or.inl ⟨rfl,rfl⟩,Passpay39.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x16 : Bill 16 7 155000000000000000 15680000000000000 := by
  refine ⟨pay39,0,0,[],
    via [900719925264384, 35790848],Or.inl ⟨rfl,rfl⟩,Passpay39.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x17 : Bill 17 7 155000000000000000 15680000000000000 := by
  refine ⟨pay39,0,0,[],
    via [900719925264384, 35790848],Or.inl ⟨rfl,rfl⟩,Passpay39.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x18 : Bill 18 7 116200000000000000 15680000000000000 := by
  refine ⟨pay39,0,0,[],
    via [900719925264384, 53686272],Or.inl ⟨rfl,rfl⟩,Passpay39.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x19 : Bill 19 7 116200000000000000 15680000000000000 := by
  refine ⟨pay39,0,0,[],
    via [900719925264384, 53686272],Or.inl ⟨rfl,rfl⟩,Passpay39.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x20 : Bill 20 7 116200000000000000 15680000000000000 := by
  refine ⟨pay39,0,0,[],
    via [900719925264384, 53686272],Or.inl ⟨rfl,rfl⟩,Passpay39.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x21 : Bill 21 7 116200000000000000 15680000000000000 := by
  refine ⟨pay40,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay40.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x22 : Bill 22 7 116200000000000000 15680000000000000 := by
  refine ⟨pay40,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay40.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x23 : Bill 23 7 176000000000000000 15680000000000000 := by
  refine ⟨pay41,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay41.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first7x24 : Bill 24 7 176000000000000000 15680000000000000 := by
  refine ⟨pay41,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay41.valid,via_ok _,?_⟩
  decide +kernel
end Aster71.Tests
end
