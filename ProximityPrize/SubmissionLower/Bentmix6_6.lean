-- BillProof07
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

theorem bill_first12x14 : Bill 14 12 135000000000000000 26880000000000000 := by
  refine ⟨pay61,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay61.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first12x15 : Bill 15 12 135000000000000000 26880000000000000 := by
  refine ⟨pay61,0,0,[],
    via [],Or.inl ⟨rfl,rfl⟩,Passpay61.valid,via_ok _,?_⟩
  decide +kernel
end Aster71.Tests
end
