import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.Firm11List3
import ProximityPrize.SubmissionLower.DoubleSeed11
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem billfirm11x4f25960 : CompactBill 4 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x4f25960,138,58,[],
    finalPath [20632333988070906249871360],Or.inl ⟨by decide,by decide,Biv.joint11x4f25960⟩,Passfirm11x4f25960.valid,?_⟩
  decide +kernel
theorem paid11x4 : Funded 4 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x4f25960,by decide +kernel⟩

theorem billfirm11x5f25960 : CompactBill 5 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x5f25960,140,59,[],
    finalPath [80595054622210279866368],Or.inl ⟨by decide,by decide,Biv.joint11x5f25960⟩,Passfirm11x5f25960.valid,?_⟩
  decide +kernel
theorem paid11x5 : Funded 5 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x5f25960,by decide +kernel⟩

theorem billfirm11x6f25960 : CompactBill 6 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x6f25960,140,59,[],
    finalPath [314824413426311233536],Or.inl ⟨by decide,by decide,Biv.joint11x6f25960⟩,Passfirm11x6f25960.valid,?_⟩
  decide +kernel
theorem paid11x6 : Funded 6 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x6f25960,by decide +kernel⟩

theorem billfirm11x7f25960 : CompactBill 7 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x7f25960,133,56,[],
    finalPath [1229764173248856064],Or.inl ⟨by decide,by decide,Biv.joint11x7f25960⟩,Passfirm11x7f25960.valid,?_⟩
  decide +kernel
theorem paid11x7 : Funded 7 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x7f25960,by decide +kernel⟩

theorem billfirm11x8f25960 : CompactBill 8 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x8f25960,132,56,[],
    finalPath [4785074604081152],Or.inl ⟨by decide,by decide,Biv.joint11x8f25960⟩,Passfirm11x8f25960.valid,?_⟩
  decide +kernel
theorem paid11x8 : Funded 8 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x8f25960,by decide +kernel⟩

theorem billfirm11x9f25960 : CompactBill 9 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x9f25960,148,62,[],
    finalPath [18691697672192],Or.inl ⟨by decide,by decide,Biv.joint11x9f25960⟩,Passfirm11x9f25960.valid,?_⟩
  decide +kernel
theorem paid11x9 : Funded 9 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x9f25960,by decide +kernel⟩

theorem billfirm11x10f25960 : CompactBill 10 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x10f25960,133,56,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x10f25960⟩,Passfirm11x10f25960.valid,?_⟩
  decide +kernel
theorem paid11x10 : Funded 10 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x10f25960,by decide +kernel⟩

theorem billfirm11x11f25960 : CompactBill 11 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x11f25960,133,56,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x11f25960⟩,Passfirm11x11f25960.valid,?_⟩
  decide +kernel
theorem paid11x11 : Funded 11 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x11f25960,by decide +kernel⟩

theorem billfirm11x12f25960 : CompactBill 12 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x12f25960,145,61,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x12f25960⟩,Passfirm11x12f25960.valid,?_⟩
  decide +kernel
theorem paid11x12 : Funded 12 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x12f25960,by decide +kernel⟩

theorem billfirm11x13f25960 : CompactBill 13 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x13f25960,148,62,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x13f25960⟩,Passfirm11x13f25960.valid,?_⟩
  decide +kernel
theorem paid11x13 : Funded 13 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x13f25960,by decide +kernel⟩

theorem billfirm11x14f25960 : CompactBill 14 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x14f25960,148,62,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x14f25960⟩,Passfirm11x14f25960.valid,?_⟩
  decide +kernel
theorem paid11x14 : Funded 14 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x14f25960,by decide +kernel⟩

theorem billfirm11x15f25960 : CompactBill 15 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x15f25960,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x15f25960⟩,Passfirm11x15f25960.valid,?_⟩
  decide +kernel
theorem paid11x15 : Funded 15 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x15f25960,by decide +kernel⟩

theorem billfirm11x16f25960 : CompactBill 16 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x16f25960,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x16f25960⟩,Passfirm11x16f25960.valid,?_⟩
  decide +kernel
theorem paid11x16 : Funded 16 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x16f25960,by decide +kernel⟩

theorem billfirm11x17f25960 : CompactBill 17 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x17f25960,140,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x17f25960⟩,Passfirm11x17f25960.valid,?_⟩
  decide +kernel
theorem paid11x17 : Funded 17 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x17f25960,by decide +kernel⟩

theorem billfirm11x18f25960 : CompactBill 18 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x18f25960,148,62,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x18f25960⟩,Passfirm11x18f25960.valid,?_⟩
  decide +kernel
theorem paid11x18 : Funded 18 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x18f25960,by decide +kernel⟩

theorem billfirm11x19f25960 : CompactBill 19 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x19f25960,112,47,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x19f25960⟩,Passfirm11x19f25960.valid,?_⟩
  decide +kernel
theorem paid11x19 : Funded 19 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x19f25960,by decide +kernel⟩

theorem billfirm11x20f25960 : CompactBill 20 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x20f25960,145,61,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x20f25960⟩,Passfirm11x20f25960.valid,?_⟩
  decide +kernel
theorem paid11x20 : Funded 20 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x20f25960,by decide +kernel⟩

theorem billfirm11x21f25960 : CompactBill 21 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x21f25960,123,52,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x21f25960⟩,Passfirm11x21f25960.valid,?_⟩
  decide +kernel
theorem paid11x21 : Funded 21 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x21f25960,by decide +kernel⟩

theorem billfirm11x22f25960 : CompactBill 22 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x22f25960,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x22f25960⟩,Passfirm11x22f25960.valid,?_⟩
  decide +kernel
theorem paid11x22 : Funded 22 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x22f25960,by decide +kernel⟩

theorem billfirm11x23f25960 : CompactBill 23 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x23f25960,140,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x23f25960⟩,Passfirm11x23f25960.valid,?_⟩
  decide +kernel
theorem paid11x23 : Funded 23 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x23f25960,by decide +kernel⟩

theorem billfirm11x24f25960 : CompactBill 24 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x24f25960,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x24f25960⟩,Passfirm11x24f25960.valid,?_⟩
  decide +kernel
theorem paid11x24 : Funded 24 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x24f25960,by decide +kernel⟩

theorem billfirm11x25f25960 : CompactBill 25 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x25f25960,140,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x25f25960⟩,Passfirm11x25f25960.valid,?_⟩
  decide +kernel
theorem paid11x25 : Funded 25 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x25f25960,by decide +kernel⟩

theorem billfirm11x26f25960 : CompactBill 26 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x26f25960,140,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x26f25960⟩,Passfirm11x26f25960.valid,?_⟩
  decide +kernel
theorem paid11x26 : Funded 26 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x26f25960,by decide +kernel⟩

theorem billfirm11x27f25960 : CompactBill 27 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x27f25960,139,58,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x27f25960⟩,Passfirm11x27f25960.valid,?_⟩
  decide +kernel
theorem paid11x27 : Funded 27 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x27f25960,by decide +kernel⟩

theorem billfirm11x28f25960 : CompactBill 28 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x28f25960,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x28f25960⟩,Passfirm11x28f25960.valid,?_⟩
  decide +kernel
theorem paid11x28 : Funded 28 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x28f25960,by decide +kernel⟩

theorem billfirm11x29f25960 : CompactBill 29 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x29f25960,133,56,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x29f25960⟩,Passfirm11x29f25960.valid,?_⟩
  decide +kernel
theorem paid11x29 : Funded 29 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x29f25960,by decide +kernel⟩

theorem billfirm11x30f25960 : CompactBill 30 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x30f25960,139,58,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x30f25960⟩,Passfirm11x30f25960.valid,?_⟩
  decide +kernel
theorem paid11x30 : Funded 30 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x30f25960,by decide +kernel⟩

theorem billfirm11x31f25960 : CompactBill 31 11 175000000000000000 25960000000000000 := by
  refine ⟨firm11x31f25960,129,54,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint11x31f25960⟩,Passfirm11x31f25960.valid,?_⟩
  decide +kernel
theorem paid11x31 : Funded 31 11 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm11x31f25960,by decide +kernel⟩

theorem fund11 (b : ℕ) (hl : 4≤b) (hh : b≤31) : Funded b 11 := by
  interval_cases b
  · exact paid11x4
  · exact paid11x5
  · exact paid11x6
  · exact paid11x7
  · exact paid11x8
  · exact paid11x9
  · exact paid11x10
  · exact paid11x11
  · exact paid11x12
  · exact paid11x13
  · exact paid11x14
  · exact paid11x15
  · exact paid11x16
  · exact paid11x17
  · exact paid11x18
  · exact paid11x19
  · exact paid11x20
  · exact paid11x21
  · exact paid11x22
  · exact paid11x23
  · exact paid11x24
  · exact paid11x25
  · exact paid11x26
  · exact paid11x27
  · exact paid11x28
  · exact paid11x29
  · exact paid11x30
  · exact paid11x31

end Aster71.Tests
end
