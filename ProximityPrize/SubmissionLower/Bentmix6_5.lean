-- BillProof06
import ProximityPrize.SubmissionLower.Bentmix6_8
import ProximityPrize.SubmissionLower.PayBlock19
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

theorem bill_first11x7 : Bill 7 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x8 : Bill 8 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x9 : Bill 9 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x10 : Bill 10 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x11 : Bill 11 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x12 : Bill 12 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x13 : Bill 13 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x14 : Bill 14 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x15 : Bill 15 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x16 : Bill 16 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x17 : Bill 17 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x18 : Bill 18 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x19 : Bill 19 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x20 : Bill 20 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first11x21 : Bill 21 11 175000000000000000 24640000000000000 := by
  refine ⟨pay60,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay60.valid,via_ok _,?_⟩
  decide +kernel
end Aster71.Tests
end
