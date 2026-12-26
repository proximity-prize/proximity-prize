-- BillProof04
import ProximityPrize.SubmissionLower.Bentmix6_8
import ProximityPrize.SubmissionLower.PayBlock18
import ProximityPrize.SubmissionLower.Slateord9_6
import ProximityPrize.SubmissionLower.PayBlock17
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem bill_first9x3 : Bill 3 9 166000000000000000 20160000000000000 := by
  refine ⟨pay56,186,80,[],
    via [35651584],Or.inr ⟨by decide,by decide,20160000000000000,by decide,Biv.twin_9_3⟩,Passpay56.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x4 : Bill 4 9 166000000000000000 20160000000000000 := by
  refine ⟨pay56,186,80,[],
    via [2097152],Or.inr ⟨by decide,by decide,20160000000000000,by decide,Biv.twin_9_4⟩,Passpay56.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x5 : Bill 5 9 166000000000000000 20160000000000000 := by
  refine ⟨pay56,186,80,[],
    via [37529996754944],Or.inr ⟨by decide,by decide,20160000000000000,by decide,Biv.twin_9_5⟩,Passpay56.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x6 : Bill 6 9 147000000000000000 20160000000000000 := by
  refine ⟨pay53,0,0,[],
    via [9162457088],Or.inl ⟨rfl,rfl⟩,Passpay53.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x7 : Bill 7 9 147000000000000000 20160000000000000 := by
  refine ⟨pay53,0,0,[],
    via [9162457088],Or.inl ⟨rfl,rfl⟩,Passpay53.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x8 : Bill 8 9 147000000000000000 20160000000000000 := by
  refine ⟨pay53,0,0,[],
    via [9162457088],Or.inl ⟨rfl,rfl⟩,Passpay53.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x9 : Bill 9 9 147000000000000000 20160000000000000 := by
  refine ⟨pay53,0,0,[],
    via [9162457088],Or.inl ⟨rfl,rfl⟩,Passpay53.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x10 : Bill 10 9 147000000000000000 20160000000000000 := by
  refine ⟨pay54,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay54.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x11 : Bill 11 9 138000000000000000 20160000000000000 := by
  refine ⟨pay54,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay54.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x12 : Bill 12 9 123200000000000000 20160000000000000 := by
  refine ⟨pay54,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay54.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x13 : Bill 13 9 123200000000000000 20160000000000000 := by
  refine ⟨pay54,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay54.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x14 : Bill 14 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x15 : Bill 15 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x16 : Bill 16 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x17 : Bill 17 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x18 : Bill 18 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x19 : Bill 19 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x20 : Bill 20 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x21 : Bill 21 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x22 : Bill 22 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x23 : Bill 23 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x24 : Bill 24 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x25 : Bill 25 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x26 : Bill 26 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x27 : Bill 27 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first9x28 : Bill 28 9 123200000000000000 20160000000000000 := by
  refine ⟨pay55,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay55.valid,via_ok _,?_⟩
  decide +kernel
end Aster71.Tests
end
