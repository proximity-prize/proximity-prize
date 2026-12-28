import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.Firm9List3
import ProximityPrize.SubmissionLower.DoubleSeed9
import ProximityPrize.SubmissionLower.FirmTop
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem billfirm9x3f21240 : CompactBill 3 9 166000000000000000 21240000000000000 := by
  refine ⟨firm9x3f21240,137,57,[⟨7,5,7385000000000000,Or.inr Biv.owed9_3_21240_5_7⟩,
    ⟨8,5,7385000000000000,Or.inr Biv.owed9_3_21240_5_8⟩,
    ⟨9,5,7385000000000000,Or.inr Biv.owed9_3_21240_5_9⟩],
    finalPath [1502446608692047905563979421852914387478762611539968, 6672203272959577714968129557485322240, 5519117190400],Or.inl ⟨by decide,by decide,Biv.joint9x3f21240⟩,Passfirm9x3f21240.valid,?_⟩
  decide +kernel
theorem paid9x3 : Funded 3 9 :=
  ⟨166000000000000000,Climb.step (Climb.base) billfirm9x3f21240,by decide +kernel⟩

theorem billfirm9x4f21240 : CompactBill 4 9 166000000000000000 21240000000000000 := by
  refine ⟨firm9x4f21240,153,64,[⟨7,5,6575000000000000,Or.inr Biv.owed9_4_21240_5_7⟩,
    ⟨8,5,6575000000000000,Or.inr Biv.owed9_4_21240_5_8⟩],
    finalPath [5868932065203312131109294616612946820591358312448, 26063294034998350449094256083599360, 6618628818176],Or.inl ⟨by decide,by decide,Biv.joint9x4f21240⟩,Passfirm9x4f21240.valid,?_⟩
  decide +kernel
theorem paid9x4 : Funded 4 9 :=
  ⟨166000000000000000,Climb.step (Climb.base) billfirm9x4f21240,by decide +kernel⟩

theorem billfirm9x5f21240 : CompactBill 5 9 166000000000000000 21240000000000000 := by
  refine ⟨firm9x5f21240,153,64,[⟨7,5,6575000000000000,Or.inr Biv.owed9_5_21240_5_7⟩],
    finalPath [22925515879700438012145682096144318020376854528, 101809742324212306441774437498880, 6618628818176],Or.inl ⟨by decide,by decide,Biv.joint9x5f21240⟩,Passfirm9x5f21240.valid,?_⟩
  decide +kernel
theorem paid9x5 : Funded 5 9 :=
  ⟨166000000000000000,Climb.step (Climb.base) billfirm9x5f21240,by decide +kernel⟩

theorem billfirm9x6f21240 : CompactBill 6 9 147000000000000000 21240000000000000 := by
  refine ⟨firm9x6f21240,153,64,[],
    finalPath [89552796405079836295642747212895105117585408, 318776842116216511258729381888, 6622941352192],Or.inl ⟨by decide,by decide,Biv.joint9x6f21240⟩,Passfirm9x6f21240.valid,?_⟩
  decide +kernel
theorem paid9x6 : Funded 6 9 :=
  ⟨147000000000000000,Climb.step (Climb.base) billfirm9x6f21240,by decide +kernel⟩

theorem billfirm9x7f21240 : CompactBill 7 9 147000000000000000 21240000000000000 := by
  refine ⟨firm9x7f21240,153,64,[],
    finalPath [349815610957343110529854479611521644101632, 1245222039516470747104018432, 25870864640],Or.inl ⟨by decide,by decide,Biv.joint9x7f21240⟩,Passfirm9x7f21240.valid,?_⟩
  decide +kernel
theorem paid9x7 : Funded 7 9 :=
  ⟨147000000000000000,Climb.step (Climb.base) billfirm9x7f21240,by decide +kernel⟩

theorem billfirm9x8f21240 : CompactBill 8 9 147000000000000000 21240000000000000 := by
  refine ⟨firm9x8f21240,153,64,[],
    finalPath [1366467230302121525507242372132646158336, 4864148591861213855481856, 101058048],Or.inl ⟨by decide,by decide,Biv.joint9x8f21240⟩,Passfirm9x8f21240.valid,?_⟩
  decide +kernel
theorem paid9x8 : Funded 8 9 :=
  ⟨147000000000000000,Climb.step (Climb.base) billfirm9x8f21240,by decide +kernel⟩

theorem billfirm9x9f21240 : CompactBill 9 9 147000000000000000 21240000000000000 := by
  refine ⟨firm9x9f21240,153,64,[],
    finalPath [1366467230302121516062509406393355730944, 19000580436957866229760, 394752],Or.inl ⟨by decide,by decide,Biv.joint9x9f21240⟩,Passfirm9x9f21240.valid,?_⟩
  decide +kernel
theorem paid9x9 : Funded 9 9 :=
  ⟨147000000000000000,Climb.step (Climb.base) billfirm9x9f21240,by decide +kernel⟩

theorem billfirm9x10f21240 : CompactBill 10 9 147000000000000000 21240000000000000 := by
  refine ⟨firm9x10f21240,153,64,[],
    finalPath [5337762618367662172117488518863781888, 74221017331866271744, 1536],Or.inl ⟨by decide,by decide,Biv.joint9x10f21240⟩,Passfirm9x10f21240.valid,?_⟩
  decide +kernel
theorem paid9x10 : Funded 10 9 :=
  ⟨147000000000000000,Climb.step (Climb.base) billfirm9x10f21240,by decide +kernel⟩

theorem billfirm9x11f21240 : CompactBill 11 9 138000000000000000 21240000000000000 := by
  refine ⟨firm9x11f21240,152,64,[],
    finalPath [20850635227998680358145089666547712, 74076902143689752576],Or.inl ⟨by decide,by decide,Biv.joint9x11f21240⟩,Passfirm9x11f21240.valid,?_⟩
  decide +kernel
theorem paid9x11 : Funded 11 9 :=
  ⟨138000000000000000,Climb.step (Climb.base) billfirm9x11f21240,by decide +kernel⟩

theorem billfirm9x12f21240 : CompactBill 12 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x12f21240,152,64,[],
    finalPath [81447793859369555792728197955584, 289362898898124800],Or.inl ⟨by decide,by decide,Biv.joint9x12f21240⟩,Passfirm9x12f21240.valid,?_⟩
  decide +kernel
theorem paid9x12 : Funded 12 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x12f21240,by decide +kernel⟩

theorem billfirm9x13f21240 : CompactBill 13 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x13f21240,153,64,[],
    finalPath [477233167144311145408789217280, 1695472699834368],Or.inl ⟨by decide,by decide,Biv.joint9x13f21240⟩,Passfirm9x13f21240.valid,?_⟩
  decide +kernel
theorem paid9x13 : Funded 13 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x13f21240,by decide +kernel⟩

theorem billfirm9x14f21240 : CompactBill 14 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x14f21240,153,64,[],
    finalPath [4971178823266986260068040704, 17660905521152],Or.inl ⟨by decide,by decide,Biv.joint9x14f21240⟩,Passfirm9x14f21240.valid,?_⟩
  decide +kernel
theorem paid9x14 : Funded 14 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x14f21240,by decide +kernel⟩

theorem billfirm9x15f21240 : CompactBill 15 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x15f21240,153,64,[],
    finalPath [5592576176175359542576545792, 18764712116224],Or.inl ⟨by decide,by decide,Biv.joint9x15f21240⟩,Passfirm9x15f21240.valid,?_⟩
  decide +kernel
theorem paid9x15 : Funded 15 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x15f21240,by decide +kernel⟩

theorem billfirm9x16f21240 : CompactBill 16 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x16f21240,153,64,[],
    finalPath [21845999391148305530486784, 73014444032],Or.inl ⟨by decide,by decide,Biv.joint9x16f21240⟩,Passfirm9x16f21240.valid,?_⟩
  decide +kernel
theorem paid9x16 : Funded 16 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x16f21240,by decide +kernel⟩

theorem billfirm9x17f21240 : CompactBill 17 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x17f21240,153,64,[],
    finalPath [85334638084980385775616],Or.inl ⟨by decide,by decide,Biv.joint9x17f21240⟩,Passfirm9x17f21240.valid,?_⟩
  decide +kernel
theorem paid9x17 : Funded 17 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x17f21240,by decide +kernel⟩

theorem billfirm9x18f21240 : CompactBill 18 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x18f21240,152,64,[],
    finalPath [332041393326771929088],Or.inl ⟨by decide,by decide,Biv.joint9x18f21240⟩,Passfirm9x18f21240.valid,?_⟩
  decide +kernel
theorem paid9x18 : Funded 18 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x18f21240,by decide +kernel⟩

theorem billfirm9x19f21240 : CompactBill 19 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x19f21240,153,64,[],
    finalPath [332041393326771929088],Or.inl ⟨by decide,by decide,Biv.joint9x19f21240⟩,Passfirm9x19f21240.valid,?_⟩
  decide +kernel
theorem paid9x19 : Funded 19 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x19f21240,by decide +kernel⟩

theorem billfirm9x20f21240 : CompactBill 20 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x20f21240,153,64,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint9x20f21240⟩,Passfirm9x20f21240.valid,?_⟩
  decide +kernel
theorem paid9x20 : Funded 20 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x20f21240,by decide +kernel⟩

theorem billfirm9x21f21240 : CompactBill 21 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x21f21240,153,64,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint9x21f21240⟩,Passfirm9x21f21240.valid,?_⟩
  decide +kernel
theorem paid9x21 : Funded 21 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x21f21240,by decide +kernel⟩

theorem billfirm9x22f21240 : CompactBill 22 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x22f21240,152,64,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint9x22f21240⟩,Passfirm9x22f21240.valid,?_⟩
  decide +kernel
theorem paid9x22 : Funded 22 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x22f21240,by decide +kernel⟩

theorem billfirm9x23f21240 : CompactBill 23 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x23f21240,137,57,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint9x23f21240⟩,Passfirm9x23f21240.valid,?_⟩
  decide +kernel
theorem paid9x23 : Funded 23 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x23f21240,by decide +kernel⟩

theorem billfirm9x24f21240 : CompactBill 24 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x24f21240,142,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint9x24f21240⟩,Passfirm9x24f21240.valid,?_⟩
  decide +kernel
theorem paid9x24 : Funded 24 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x24f21240,by decide +kernel⟩

theorem billfirm9x25f21240 : CompactBill 25 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x25f21240,137,57,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint9x25f21240⟩,Passfirm9x25f21240.valid,?_⟩
  decide +kernel
theorem paid9x25 : Funded 25 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x25f21240,by decide +kernel⟩

theorem billfirm9x26f21240 : CompactBill 26 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x26f21240,137,57,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint9x26f21240⟩,Passfirm9x26f21240.valid,?_⟩
  decide +kernel
theorem paid9x26 : Funded 26 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x26f21240,by decide +kernel⟩

theorem billfirm9x27f21240 : CompactBill 27 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x27f21240,147,61,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint9x27f21240⟩,Passfirm9x27f21240.valid,?_⟩
  decide +kernel
theorem paid9x27 : Funded 27 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x27f21240,by decide +kernel⟩

theorem billfirm9x28f21240 : CompactBill 28 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x28f21240,137,57,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint9x28f21240⟩,Passfirm9x28f21240.valid,?_⟩
  decide +kernel
theorem paid9x28 : Funded 28 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x28f21240,by decide +kernel⟩

theorem billfirm9x29f21240 : CompactBill 29 9 123200000000000000 21240000000000000 := by
  refine ⟨firm9x29f21240,103,43,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint9x29f21240⟩,Passfirm9x29f21240.valid,?_⟩
  decide +kernel
theorem paid9x29 : Funded 29 9 :=
  ⟨123200000000000000,Climb.step (Climb.base) billfirm9x29f21240,by decide +kernel⟩

theorem fund9 (b : ℕ) (hl : 3≤b) (hh : b≤29) : Funded b 9 := by
  interval_cases b
  · exact paid9x3
  · exact paid9x4
  · exact paid9x5
  · exact paid9x6
  · exact paid9x7
  · exact paid9x8
  · exact paid9x9
  · exact paid9x10
  · exact paid9x11
  · exact paid9x12
  · exact paid9x13
  · exact paid9x14
  · exact paid9x15
  · exact paid9x16
  · exact paid9x17
  · exact paid9x18
  · exact paid9x19
  · exact paid9x20
  · exact paid9x21
  · exact paid9x22
  · exact paid9x23
  · exact paid9x24
  · exact paid9x25
  · exact paid9x26
  · exact paid9x27
  · exact paid9x28
  · exact paid9x29

end Aster71.Tests
end
