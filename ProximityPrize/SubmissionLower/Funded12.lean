import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.Firm12List2
import ProximityPrize.SubmissionLower.DoubleSeed12
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem billfirm12x12f28320 : CompactBill 12 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x12f28320,139,58,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x12f28320⟩,Passfirm12x12f28320.valid,?_⟩
  decide +kernel
theorem paid12x12 : Funded 12 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x12f28320,by decide +kernel⟩

theorem billfirm12x13f28320 : CompactBill 13 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x13f28320,139,58,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x13f28320⟩,Passfirm12x13f28320.valid,?_⟩
  decide +kernel
theorem paid12x13 : Funded 13 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x13f28320,by decide +kernel⟩

theorem billfirm12x14f28320 : CompactBill 14 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x14f28320,132,56,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x14f28320⟩,Passfirm12x14f28320.valid,?_⟩
  decide +kernel
theorem paid12x14 : Funded 14 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x14f28320,by decide +kernel⟩

theorem billfirm12x15f28320 : CompactBill 15 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x15f28320,53,22,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x15f28320⟩,Passfirm12x15f28320.valid,?_⟩
  decide +kernel
theorem paid12x15 : Funded 15 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x15f28320,by decide +kernel⟩

theorem billfirm12x16f28320 : CompactBill 16 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x16f28320,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x16f28320⟩,Passfirm12x16f28320.valid,?_⟩
  decide +kernel
theorem paid12x16 : Funded 16 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x16f28320,by decide +kernel⟩

theorem billfirm12x17f28320 : CompactBill 17 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x17f28320,140,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x17f28320⟩,Passfirm12x17f28320.valid,?_⟩
  decide +kernel
theorem paid12x17 : Funded 17 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x17f28320,by decide +kernel⟩

theorem billfirm12x18f28320 : CompactBill 18 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x18f28320,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x18f28320⟩,Passfirm12x18f28320.valid,?_⟩
  decide +kernel
theorem paid12x18 : Funded 18 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x18f28320,by decide +kernel⟩

theorem billfirm12x19f28320 : CompactBill 19 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x19f28320,140,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x19f28320⟩,Passfirm12x19f28320.valid,?_⟩
  decide +kernel
theorem paid12x19 : Funded 19 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x19f28320,by decide +kernel⟩

theorem billfirm12x20f28320 : CompactBill 20 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x20f28320,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x20f28320⟩,Passfirm12x20f28320.valid,?_⟩
  decide +kernel
theorem paid12x20 : Funded 20 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x20f28320,by decide +kernel⟩

theorem billfirm12x21f28320 : CompactBill 21 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x21f28320,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x21f28320⟩,Passfirm12x21f28320.valid,?_⟩
  decide +kernel
theorem paid12x21 : Funded 21 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x21f28320,by decide +kernel⟩

theorem billfirm12x22f28320 : CompactBill 22 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x22f28320,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x22f28320⟩,Passfirm12x22f28320.valid,?_⟩
  decide +kernel
theorem paid12x22 : Funded 22 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x22f28320,by decide +kernel⟩

theorem billfirm12x23f28320 : CompactBill 23 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x23f28320,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x23f28320⟩,Passfirm12x23f28320.valid,?_⟩
  decide +kernel
theorem paid12x23 : Funded 23 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x23f28320,by decide +kernel⟩

theorem billfirm12x24f28320 : CompactBill 24 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x24f28320,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x24f28320⟩,Passfirm12x24f28320.valid,?_⟩
  decide +kernel
theorem paid12x24 : Funded 24 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x24f28320,by decide +kernel⟩

theorem billfirm12x25f28320 : CompactBill 25 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x25f28320,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x25f28320⟩,Passfirm12x25f28320.valid,?_⟩
  decide +kernel
theorem paid12x25 : Funded 25 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x25f28320,by decide +kernel⟩

theorem billfirm12x26f28320 : CompactBill 26 12 175000000000000000 28320000000000000 := by
  refine ⟨firm12x26f28320,140,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint12x26f28320⟩,Passfirm12x26f28320.valid,?_⟩
  decide +kernel
theorem paid12x26 : Funded 26 12 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm12x26f28320,by decide +kernel⟩

theorem fund12 (b : ℕ) (hl : 12≤b) (hh : b≤26) : Funded b 12 := by
  interval_cases b
  · exact paid12x12
  · exact paid12x13
  · exact paid12x14
  · exact paid12x15
  · exact paid12x16
  · exact paid12x17
  · exact paid12x18
  · exact paid12x19
  · exact paid12x20
  · exact paid12x21
  · exact paid12x22
  · exact paid12x23
  · exact paid12x24
  · exact paid12x25
  · exact paid12x26

end Aster71.Tests
end
