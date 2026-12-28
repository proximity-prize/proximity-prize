import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.Firm10List4
import ProximityPrize.SubmissionLower.DoubleSeed10
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem billfirm10x4f23600 : CompactBill 4 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x4f23600,135,56,[],
    finalPath [8006643927551493257961748846042152960, 111114505526714564608],Or.inl ⟨by decide,by decide,Biv.joint10x4f23600⟩,Passfirm10x4f23600.valid,?_⟩
  decide +kernel
theorem paid10x4 : Funded 4 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x4f23600,by decide +kernel⟩

theorem billfirm10x5f23600 : CompactBill 5 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x5f23600,151,63,[],
    finalPath [31275952841998020538913081429852160, 434041037212614656],Or.inl ⟨by decide,by decide,Biv.joint10x5f23600⟩,Passfirm10x5f23600.valid,?_⟩
  decide +kernel
theorem paid10x5 : Funded 5 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x5f23600,by decide +kernel⟩

theorem billfirm10x6f23600 : CompactBill 6 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x6f23600,135,56,[],
    finalPath [122171690789054767723506384764928, 1695472800497664],Or.inl ⟨by decide,by decide,Biv.joint10x6f23600⟩,Passfirm10x6f23600.valid,?_⟩
  decide +kernel
theorem paid10x6 : Funded 6 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x6f23600,by decide +kernel⟩

theorem billfirm10x7f23600 : CompactBill 7 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x7f23600,151,63,[],
    finalPath [325791175437479452953777738350592, 18764997328896],Or.inl ⟨by decide,by decide,Biv.joint10x7f23600⟩,Passfirm10x7f23600.valid,?_⟩
  decide +kernel
theorem paid10x7 : Funded 7 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x7f23600,by decide +kernel⟩

theorem billfirm10x8f23600 : CompactBill 8 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x8f23600,151,63,[],
    finalPath [1272621779052654113027679846400, 73299656704],Or.inl ⟨by decide,by decide,Biv.joint10x8f23600⟩,Passfirm10x8f23600.valid,?_⟩
  decide +kernel
theorem paid10x8 : Funded 8 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x8f23600,by decide +kernel⟩

theorem billfirm10x9f23600 : CompactBill 9 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x9f23600,151,63,[],
    finalPath [4971178824424430055999930368, 73299656704],Or.inl ⟨by decide,by decide,Biv.joint10x9f23600⟩,Passfirm10x9f23600.valid,?_⟩
  decide +kernel
theorem paid10x9 : Funded 9 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x9f23600,by decide +kernel⟩

theorem billfirm10x10f23600 : CompactBill 10 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x10f23600,151,63,[],
    finalPath [20632333988089597947543552, 285212672],Or.inl ⟨by decide,by decide,Biv.joint10x10f23600⟩,Passfirm10x10f23600.valid,?_⟩
  decide +kernel
theorem paid10x10 : Funded 10 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x10f23600,by decide +kernel⟩

theorem billfirm10x11f23600 : CompactBill 11 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x11f23600,151,63,[],
    finalPath [80595054640901977538560],Or.inl ⟨by decide,by decide,Biv.joint10x11f23600⟩,Passfirm10x11f23600.valid,?_⟩
  decide +kernel
theorem paid10x11 : Funded 11 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x11f23600,by decide +kernel⟩

theorem billfirm10x12f23600 : CompactBill 12 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x12f23600,151,63,[],
    finalPath [314824432118008905728],Or.inl ⟨by decide,by decide,Biv.joint10x12f23600⟩,Passfirm10x12f23600.valid,?_⟩
  decide +kernel
theorem paid10x12 : Funded 12 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x12f23600,by decide +kernel⟩

theorem billfirm10x13f23600 : CompactBill 13 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x13f23600,151,63,[],
    finalPath [1229782864946528256],Or.inl ⟨by decide,by decide,Biv.joint10x13f23600⟩,Passfirm10x13f23600.valid,?_⟩
  decide +kernel
theorem paid10x13 : Funded 13 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x13f23600,by decide +kernel⟩

theorem billfirm10x14f23600 : CompactBill 14 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x14f23600,149,62,[],
    finalPath [1229782864946528256],Or.inl ⟨by decide,by decide,Biv.joint10x14f23600⟩,Passfirm10x14f23600.valid,?_⟩
  decide +kernel
theorem paid10x14 : Funded 14 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x14f23600,by decide +kernel⟩

theorem billfirm10x15f23600 : CompactBill 15 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x15f23600,151,63,[],
    finalPath [4803766301753344],Or.inl ⟨by decide,by decide,Biv.joint10x15f23600⟩,Passfirm10x15f23600.valid,?_⟩
  decide +kernel
theorem paid10x15 : Funded 15 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x15f23600,by decide +kernel⟩

theorem billfirm10x16f23600 : CompactBill 16 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x16f23600,151,63,[],
    finalPath [18691697672192],Or.inl ⟨by decide,by decide,Biv.joint10x16f23600⟩,Passfirm10x16f23600.valid,?_⟩
  decide +kernel
theorem paid10x16 : Funded 16 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x16f23600,by decide +kernel⟩

theorem billfirm10x17f23600 : CompactBill 17 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x17f23600,134,56,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x17f23600⟩,Passfirm10x17f23600.valid,?_⟩
  decide +kernel
theorem paid10x17 : Funded 17 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x17f23600,by decide +kernel⟩

theorem billfirm10x18f23600 : CompactBill 18 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x18f23600,151,63,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x18f23600⟩,Passfirm10x18f23600.valid,?_⟩
  decide +kernel
theorem paid10x18 : Funded 18 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x18f23600,by decide +kernel⟩

theorem billfirm10x19f23600 : CompactBill 19 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x19f23600,150,63,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x19f23600⟩,Passfirm10x19f23600.valid,?_⟩
  decide +kernel
theorem paid10x19 : Funded 19 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x19f23600,by decide +kernel⟩

theorem billfirm10x20f23600 : CompactBill 20 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x20f23600,147,61,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x20f23600⟩,Passfirm10x20f23600.valid,?_⟩
  decide +kernel
theorem paid10x20 : Funded 20 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x20f23600,by decide +kernel⟩

theorem billfirm10x21f23600 : CompactBill 21 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x21f23600,151,63,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x21f23600⟩,Passfirm10x21f23600.valid,?_⟩
  decide +kernel
theorem paid10x21 : Funded 21 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x21f23600,by decide +kernel⟩

theorem billfirm10x22f23600 : CompactBill 22 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x22f23600,148,62,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x22f23600⟩,Passfirm10x22f23600.valid,?_⟩
  decide +kernel
theorem paid10x22 : Funded 22 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x22f23600,by decide +kernel⟩

theorem billfirm10x23f23600 : CompactBill 23 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x23f23600,150,63,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x23f23600⟩,Passfirm10x23f23600.valid,?_⟩
  decide +kernel
theorem paid10x23 : Funded 23 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x23f23600,by decide +kernel⟩

theorem billfirm10x24f23600 : CompactBill 24 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x24f23600,135,56,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x24f23600⟩,Passfirm10x24f23600.valid,?_⟩
  decide +kernel
theorem paid10x24 : Funded 24 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x24f23600,by decide +kernel⟩

theorem billfirm10x25f23600 : CompactBill 25 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x25f23600,135,56,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x25f23600⟩,Passfirm10x25f23600.valid,?_⟩
  decide +kernel
theorem paid10x25 : Funded 25 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x25f23600,by decide +kernel⟩

theorem billfirm10x26f23600 : CompactBill 26 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x26f23600,151,63,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x26f23600⟩,Passfirm10x26f23600.valid,?_⟩
  decide +kernel
theorem paid10x26 : Funded 26 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x26f23600,by decide +kernel⟩

theorem billfirm10x27f23600 : CompactBill 27 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x27f23600,140,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x27f23600⟩,Passfirm10x27f23600.valid,?_⟩
  decide +kernel
theorem paid10x27 : Funded 27 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x27f23600,by decide +kernel⟩

theorem billfirm10x28f23600 : CompactBill 28 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x28f23600,139,58,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x28f23600⟩,Passfirm10x28f23600.valid,?_⟩
  decide +kernel
theorem paid10x28 : Funded 28 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x28f23600,by decide +kernel⟩

theorem billfirm10x29f23600 : CompactBill 29 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x29f23600,139,58,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x29f23600⟩,Passfirm10x29f23600.valid,?_⟩
  decide +kernel
theorem paid10x29 : Funded 29 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x29f23600,by decide +kernel⟩

theorem billfirm10x30f23600 : CompactBill 30 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x30f23600,118,49,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x30f23600⟩,Passfirm10x30f23600.valid,?_⟩
  decide +kernel
theorem paid10x30 : Funded 30 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x30f23600,by decide +kernel⟩

theorem billfirm10x31f23600 : CompactBill 31 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x31f23600,103,43,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x31f23600⟩,Passfirm10x31f23600.valid,?_⟩
  decide +kernel
theorem paid10x31 : Funded 31 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x31f23600,by decide +kernel⟩

theorem billfirm10x32f23600 : CompactBill 32 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x32f23600,124,52,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x32f23600⟩,Passfirm10x32f23600.valid,?_⟩
  decide +kernel
theorem paid10x32 : Funded 32 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x32f23600,by decide +kernel⟩

theorem billfirm10x33f23600 : CompactBill 33 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x33f23600,78,33,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x33f23600⟩,Passfirm10x33f23600.valid,?_⟩
  decide +kernel
theorem paid10x33 : Funded 33 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x33f23600,by decide +kernel⟩

theorem billfirm10x34f23600 : CompactBill 34 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x34f23600,63,26,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x34f23600⟩,Passfirm10x34f23600.valid,?_⟩
  decide +kernel
theorem paid10x34 : Funded 34 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x34f23600,by decide +kernel⟩

theorem billfirm10x35f23600 : CompactBill 35 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x35f23600,30,13,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x35f23600⟩,Passfirm10x35f23600.valid,?_⟩
  decide +kernel
theorem paid10x35 : Funded 35 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x35f23600,by decide +kernel⟩

theorem fund10 (b : ℕ) (hl : 4≤b) (hh : b≤35) : Funded b 10 := by
  interval_cases b
  · exact paid10x4
  · exact paid10x5
  · exact paid10x6
  · exact paid10x7
  · exact paid10x8
  · exact paid10x9
  · exact paid10x10
  · exact paid10x11
  · exact paid10x12
  · exact paid10x13
  · exact paid10x14
  · exact paid10x15
  · exact paid10x16
  · exact paid10x17
  · exact paid10x18
  · exact paid10x19
  · exact paid10x20
  · exact paid10x21
  · exact paid10x22
  · exact paid10x23
  · exact paid10x24
  · exact paid10x25
  · exact paid10x26
  · exact paid10x27
  · exact paid10x28
  · exact paid10x29
  · exact paid10x30
  · exact paid10x31
  · exact paid10x32
  · exact paid10x33
  · exact paid10x34
  · exact paid10x35

end Aster71.Tests
end
