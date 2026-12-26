-- BillProof05
import ProximityPrize.SubmissionLower.Bentmix6_8
import ProximityPrize.SubmissionLower.PayBlock19
import ProximityPrize.SubmissionLower.Slateord9_5
import ProximityPrize.SubmissionLower.PayBlock18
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

theorem bill_first10x4 : Bill 4 10 175000000000000000 22400000000000000 := by
  refine ⟨pay59,186,80,[],
    via [],Or.inr ⟨by decide,by decide,22400000000000000,by decide,Biv.twin_10_4⟩,Passpay59.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x5 : Bill 5 10 175000000000000000 22400000000000000 := by
  refine ⟨pay59,186,80,[],
    via [],Or.inr ⟨by decide,by decide,22400000000000000,by decide,Biv.twin_10_5⟩,Passpay59.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x6 : Bill 6 10 175000000000000000 22400000000000000 := by
  refine ⟨pay59,186,80,[],
    via [],Or.inr ⟨by decide,by decide,22400000000000000,by decide,Biv.twin_10_6⟩,Passpay59.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x7 : Bill 7 10 175000000000000000 22400000000000000 := by
  refine ⟨pay57,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay57.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x8 : Bill 8 10 175000000000000000 22400000000000000 := by
  refine ⟨pay57,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay57.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x9 : Bill 9 10 175000000000000000 22400000000000000 := by
  refine ⟨pay57,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay57.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x10 : Bill 10 10 175000000000000000 22400000000000000 := by
  refine ⟨pay57,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay57.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x11 : Bill 11 10 175000000000000000 22400000000000000 := by
  refine ⟨pay57,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay57.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x12 : Bill 12 10 175000000000000000 22400000000000000 := by
  refine ⟨pay57,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay57.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x13 : Bill 13 10 175000000000000000 22400000000000000 := by
  refine ⟨pay57,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay57.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x14 : Bill 14 10 175000000000000000 22400000000000000 := by
  refine ⟨pay57,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay57.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x15 : Bill 15 10 175000000000000000 22400000000000000 := by
  refine ⟨pay57,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay57.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x16 : Bill 16 10 175000000000000000 22400000000000000 := by
  refine ⟨pay58,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay58.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x17 : Bill 17 10 175000000000000000 22400000000000000 := by
  refine ⟨pay58,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay58.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x18 : Bill 18 10 175000000000000000 22400000000000000 := by
  refine ⟨pay58,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay58.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x19 : Bill 19 10 175000000000000000 22400000000000000 := by
  refine ⟨pay58,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay58.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x20 : Bill 20 10 175000000000000000 22400000000000000 := by
  refine ⟨pay58,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay58.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x21 : Bill 21 10 175000000000000000 22400000000000000 := by
  refine ⟨pay58,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay58.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x22 : Bill 22 10 175000000000000000 22400000000000000 := by
  refine ⟨pay58,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay58.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x23 : Bill 23 10 175000000000000000 22400000000000000 := by
  refine ⟨pay58,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay58.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x24 : Bill 24 10 175000000000000000 22400000000000000 := by
  refine ⟨pay58,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay58.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x25 : Bill 25 10 175000000000000000 22400000000000000 := by
  refine ⟨pay58,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay58.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first10x26 : Bill 26 10 175000000000000000 22400000000000000 := by
  refine ⟨pay58,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay58.valid,via_ok _,?_⟩
  decide +kernel
end Aster71.Tests
end
