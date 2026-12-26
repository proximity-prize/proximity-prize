-- BillProof03
import ProximityPrize.SubmissionLower.Bentmix6_8
import ProximityPrize.SubmissionLower.PayBlock15
import ProximityPrize.SubmissionLower.PayBlock16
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

theorem bill_first8x3 : Bill 3 8 115600000000000000 17920000000000000 := by
  refine ⟨pay47,0,0,[],
    via [33554432, 35999744, 80],Or.inl ⟨rfl,rfl⟩,Passpay47.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x4 : Bill 4 8 115600000000000000 17920000000000000 := by
  refine ⟨pay48,0,0,[],
    via [0, 2269184],Or.inl ⟨rfl,rfl⟩,Passpay48.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x5 : Bill 5 8 115600000000000000 17920000000000000 := by
  refine ⟨pay49,0,0,[],
    via [0, 139264],Or.inl ⟨rfl,rfl⟩,Passpay49.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x6 : Bill 6 8 117100000000000000 17920000000000000 := by
  refine ⟨pay49,0,0,[],
    via [0, 8192],Or.inl ⟨rfl,rfl⟩,Passpay49.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x7 : Bill 7 8 117100000000000000 17920000000000000 := by
  refine ⟨pay49,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay49.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x8 : Bill 8 8 117100000000000000 17920000000000000 := by
  refine ⟨pay49,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay49.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x9 : Bill 9 8 117100000000000000 17920000000000000 := by
  refine ⟨pay49,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay49.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x10 : Bill 10 8 117100000000000000 17920000000000000 := by
  refine ⟨pay49,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay49.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x11 : Bill 11 8 117100000000000000 17920000000000000 := by
  refine ⟨pay49,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay49.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x12 : Bill 12 8 117100000000000000 17920000000000000 := by
  refine ⟨pay49,0,0,[],
    via [2459565876492369920, 9162596352],Or.inl ⟨rfl,rfl⟩,Passpay49.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x13 : Bill 13 8 120100000000000000 17920000000000000 := by
  refine ⟨pay50,0,0,[],
    via [570425344],Or.inl ⟨rfl,rfl⟩,Passpay50.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x14 : Bill 14 8 120100000000000000 17920000000000000 := by
  refine ⟨pay50,0,0,[],
    via [855638016],Or.inl ⟨rfl,rfl⟩,Passpay50.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x15 : Bill 15 8 120100000000000000 17920000000000000 := by
  refine ⟨pay50,0,0,[],
    via [855638016],Or.inl ⟨rfl,rfl⟩,Passpay50.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x16 : Bill 16 8 120100000000000000 17920000000000000 := by
  refine ⟨pay51,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay51.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x17 : Bill 17 8 120100000000000000 17920000000000000 := by
  refine ⟨pay51,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay51.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x18 : Bill 18 8 120100000000000000 17920000000000000 := by
  refine ⟨pay51,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay51.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x19 : Bill 19 8 123100000000000000 17920000000000000 := by
  refine ⟨pay51,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay51.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x20 : Bill 20 8 123100000000000000 17920000000000000 := by
  refine ⟨pay51,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay51.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x21 : Bill 21 8 123100000000000000 17920000000000000 := by
  refine ⟨pay52,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay52.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x22 : Bill 22 8 122400000000000000 17920000000000000 := by
  refine ⟨pay52,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay52.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x23 : Bill 23 8 122400000000000000 17920000000000000 := by
  refine ⟨pay52,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay52.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x24 : Bill 24 8 122400000000000000 17920000000000000 := by
  refine ⟨pay52,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay52.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x25 : Bill 25 8 122400000000000000 17920000000000000 := by
  refine ⟨pay52,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay52.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first8x26 : Bill 26 8 122400000000000000 17920000000000000 := by
  refine ⟨pay52,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay52.valid,via_ok _,?_⟩
  decide +kernel
end Aster71.Tests
end
