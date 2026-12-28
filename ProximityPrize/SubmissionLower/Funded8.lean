import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.Firm8List3
import ProximityPrize.SubmissionLower.DoubleSeed8
import ProximityPrize.SubmissionLower.FirmTop
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem billfirm8x3f18880 : CompactBill 3 8 115600000000000000 18880000000000000 := by
  refine ⟨firm8x3f18880,158,66,[⟨11,5,10195000000000000,Or.inr Biv.owed8_3_18880_5_11⟩,
    ⟨12,5,10195000000000000,Or.inr Biv.owed8_3_18880_5_12⟩,
    ⟨13,5,10195000000000000,Or.inr Biv.owed8_3_18880_5_13⟩,
    ⟨14,5,10195000000000000,Or.inr Biv.owed8_3_18880_5_14⟩,
    ⟨15,5,10195000000000000,Or.inr Biv.owed8_3_18880_5_15⟩,
    ⟨3,6,12234000000000000,Or.inr Biv.owed8_3_18880_6_3⟩,
    ⟨4,6,12234000000000000,Or.inr Biv.owed8_3_18880_6_4⟩,
    ⟨5,6,12234000000000000,Or.inr Biv.owed8_3_18880_6_5⟩,
    ⟨6,6,12234000000000000,Or.inr Biv.owed8_3_18880_6_6⟩,
    ⟨7,6,12234000000000000,Or.inr Biv.owed8_3_18880_6_7⟩,
    ⟨8,6,12234000000000000,Or.inr Biv.owed8_3_18880_6_8⟩],
    finalPath [4839719286238841300455791713403972073497597934809548620562432, 4401699048902484083060509623309635287548992421888, 141763589907322094552320, 1280],Or.inl ⟨by decide,by decide,Biv.joint8x3f18880⟩,Passfirm8x3f18880.valid,?_⟩
  decide +kernel
theorem paid8x3 : Funded 3 8 :=
  ⟨115600000000000000,Climb.step (Climb.base) billfirm8x3f18880,by decide +kernel⟩

theorem billfirm8x4f18880 : CompactBill 4 8 115600000000000000 18880000000000000 := by
  refine ⟨firm8x4f18880,158,66,[⟨11,5,10195000000000000,Or.inr Biv.owed8_4_18880_5_11⟩,
    ⟨12,5,10195000000000000,Or.inr Biv.owed8_4_18880_5_12⟩,
    ⟨13,5,10195000000000000,Or.inr Biv.owed8_4_18880_5_13⟩,
    ⟨14,5,10195000000000000,Or.inr Biv.owed8_4_18880_5_14⟩,
    ⟨3,6,12234000000000000,Or.inr Biv.owed8_4_18880_6_3⟩,
    ⟨4,6,12234000000000000,Or.inr Biv.owed8_4_18880_6_4⟩,
    ⟨5,6,12234000000000000,Or.inr Biv.owed8_4_18880_6_5⟩,
    ⟨6,6,12234000000000000,Or.inr Biv.owed8_4_18880_6_6⟩,
    ⟨7,6,12234000000000000,Or.inr Biv.owed8_4_18880_6_7⟩],
    finalPath [18905153461870473829905436380484265912099487529691533803520, 17194136909775328449455115716053262841904365568, 141763589907322094552320, 1280],Or.inl ⟨by decide,by decide,Biv.joint8x4f18880⟩,Passfirm8x4f18880.valid,?_⟩
  decide +kernel
theorem paid8x4 : Funded 4 8 :=
  ⟨115600000000000000,Climb.step (Climb.base) billfirm8x4f18880,by decide +kernel⟩

theorem billfirm8x5f18880 : CompactBill 5 8 115600000000000000 18880000000000000 := by
  refine ⟨firm8x5f18880,158,66,[⟨11,5,10195000000000000,Or.inr Biv.owed8_5_18880_5_11⟩,
    ⟨12,5,10195000000000000,Or.inr Biv.owed8_5_18880_5_12⟩,
    ⟨13,5,10195000000000000,Or.inr Biv.owed8_5_18880_5_13⟩,
    ⟨3,6,12234000000000000,Or.inr Biv.owed8_5_18880_6_3⟩,
    ⟨4,6,12234000000000000,Or.inr Biv.owed8_5_18880_6_4⟩,
    ⟨5,6,12234000000000000,Or.inr Biv.owed8_5_18880_6_5⟩,
    ⟨6,6,12234000000000000,Or.inr Biv.owed8_5_18880_6_6⟩],
    finalPath [18905153461870473829905436380484265912025700553396695597056, 67164597303809876755684045765833057892302848, 141763589907322094552320, 1280],Or.inl ⟨by decide,by decide,Biv.joint8x5f18880⟩,Passfirm8x5f18880.valid,?_⟩
  decide +kernel
theorem paid8x5 : Funded 5 8 :=
  ⟨115600000000000000,Climb.step (Climb.base) billfirm8x5f18880,by decide +kernel⟩

theorem billfirm8x6f18880 : CompactBill 6 8 117100000000000000 18880000000000000 := by
  refine ⟨firm8x6f18880,158,66,[⟨11,5,10080000000000000,Or.inr Biv.owed8_6_18880_5_11⟩,
    ⟨12,5,10080000000000000,Or.inr Biv.owed8_6_18880_5_12⟩,
    ⟨3,6,12096000000000000,Or.inr Biv.owed8_6_18880_6_3⟩,
    ⟨4,6,12096000000000000,Or.inr Biv.owed8_6_18880_6_4⟩,
    ⟨5,6,12096000000000000,Or.inr Biv.owed8_6_18880_6_5⟩],
    finalPath [73848255710431538398068110861266663718634220004592058368, 262361708218007331076890803772785298505728, 75650315031958985704704, 1280],Or.inl ⟨by decide,by decide,Biv.joint8x6f18880⟩,Passfirm8x6f18880.valid,?_⟩
  decide +kernel
theorem paid8x6 : Funded 6 8 :=
  ⟨117100000000000000,Climb.step (Climb.base) billfirm8x6f18880,by decide +kernel⟩

theorem billfirm8x7f18880 : CompactBill 7 8 117100000000000000 18880000000000000 := by
  refine ⟨firm8x7f18880,158,66,[⟨11,5,10080000000000000,Or.inr Biv.owed8_7_18880_5_11⟩,
    ⟨3,6,12096000000000000,Or.inr Biv.owed8_7_18880_6_3⟩,
    ⟨4,6,12096000000000000,Or.inr Biv.owed8_7_18880_6_4⟩],
    finalPath [288469748868873196867453558051822904934742139779153920, 1024850422726591137019104702237358686208, 37871382606051870573824, 1280],Or.inl ⟨by decide,by decide,Biv.joint8x7f18880⟩,Passfirm8x7f18880.valid,?_⟩
  decide +kernel
theorem paid8x7 : Funded 7 8 :=
  ⟨117100000000000000,Climb.step (Climb.base) billfirm8x7f18880,by decide +kernel⟩

theorem billfirm8x8f18880 : CompactBill 8 8 117100000000000000 18880000000000000 := by
  refine ⟨firm8x8f18880,158,66,[⟨3,6,12096000000000000,Or.inr Biv.owed8_8_18880_6_3⟩],
    finalPath [1126834956519035925263490461139933006228554369728512, 1024850422726591137019104700038335430656, 37871382603852847318272, 1280],Or.inl ⟨by decide,by decide,Biv.joint8x8f18880⟩,Passfirm8x8f18880.valid,?_⟩
  decide +kernel
theorem paid8x8 : Funded 8 8 :=
  ⟨117100000000000000,Climb.step (Climb.base) billfirm8x8f18880,by decide +kernel⟩

theorem billfirm8x9f18880 : CompactBill 9 8 117100000000000000 18880000000000000 := by
  refine ⟨firm8x9f18880,158,66,[],
    finalPath [4401699048902484083060509613827647132798176722944, 4003321963775746628980877734440861696, 92450740887095674112, 1280],Or.inl ⟨by decide,by decide,Biv.joint8x9f18880⟩,Passfirm8x9f18880.valid,?_⟩
  decide +kernel
theorem paid8x9 : Funded 9 8 :=
  ⟨117100000000000000,Climb.step (Climb.base) billfirm8x9f18880,by decide +kernel⟩

theorem billfirm8x10f18880 : CompactBill 10 8 117100000000000000 18880000000000000 := by
  refine ⟨firm8x10f18880,158,66,[],
    finalPath [17194136909775328449455115678798073830379094016, 15637976420999010269456553599827968, 217020518514361600],Or.inl ⟨by decide,by decide,Biv.joint8x10f18880⟩,Passfirm8x10f18880.valid,?_⟩
  decide +kernel
theorem paid8x10 : Funded 10 8 :=
  ⟨117100000000000000,Climb.step (Climb.base) billfirm8x10f18880,by decide +kernel⟩

theorem billfirm8x11f18880 : CompactBill 11 8 117100000000000000 18880000000000000 := by
  refine ⟨firm8x11f18880,158,66,[],
    finalPath [67164597303809876755684045404132193786134528, 61085845394527383865064612167680, 217020518514230528],Or.inl ⟨by decide,by decide,Biv.joint8x11f18880⟩,Passfirm8x11f18880.valid,?_⟩
  decide +kernel
theorem paid8x11 : Funded 11 8 :=
  ⟨117100000000000000,Climb.step (Climb.base) billfirm8x11f18880,by decide +kernel⟩

theorem billfirm8x12f18880 : CompactBill 12 8 117100000000000000 18880000000000000 := by
  refine ⟨firm8x12f18880,158,66,[],
    finalPath [349815610957343108102520781582812357591040, 318155444763163458734284341248, 1131419024033024],Or.inl ⟨by decide,by decide,Biv.joint8x12f18880⟩,Passfirm8x12f18880.valid,?_⟩
  decide +kernel
theorem paid8x12 : Funded 12 8 :=
  ⟨117100000000000000,Climb.step (Climb.base) billfirm8x12f18880,by decide +kernel⟩

theorem billfirm8x13f18880 : CompactBill 13 8 120100000000000000 18880000000000000 := by
  refine ⟨firm8x13f18880,158,66,[],
    finalPath [1366467230302121516025183572681709060096, 1242794706106107264891879424, 4423917372928],Or.inl ⟨by decide,by decide,Biv.joint8x13f18880⟩,Passfirm8x13f18880.valid,?_⟩
  decide +kernel
theorem paid8x13 : Funded 13 8 :=
  ⟨120100000000000000,Climb.step (Climb.base) billfirm8x13f18880,by decide +kernel⟩

theorem billfirm8x14f18880 : CompactBill 14 8 120100000000000000 18880000000000000 := by
  refine ⟨firm8x14f18880,158,66,[],
    finalPath [5337762618367662171685142954636214272, 4854666820726981402820608, 17280927232],Or.inl ⟨by decide,by decide,Biv.joint8x14f18880⟩,Passfirm8x14f18880.valid,?_⟩
  decide +kernel
theorem paid8x14 : Funded 14 8 :=
  ⟨120100000000000000,Climb.step (Climb.base) billfirm8x14f18880,by decide +kernel⟩

theorem billfirm8x15f18880 : CompactBill 15 8 120100000000000000 18880000000000000 := by
  refine ⟨firm8x15f18880,158,66,[],
    finalPath [20850635227998680069914713514835968, 4854666820726981402820608, 17247372800],Or.inl ⟨by decide,by decide,Biv.joint8x15f18880⟩,Passfirm8x15f18880.valid,?_⟩
  decide +kernel
theorem paid8x15 : Funded 15 8 :=
  ⟨120100000000000000,Climb.step (Climb.base) billfirm8x15f18880,by decide +kernel⟩

theorem billfirm8x16f18880 : CompactBill 16 8 147800000000000000 18880000000000000 := by
  refine ⟨firm8x16f18880,158,66,[],
    finalPath [52126591176983466163434576622387200, 28445313402697156657152, 101058048],Or.inl ⟨by decide,by decide,Biv.joint8x16f18880⟩,Passfirm8x16f18880.valid,?_⟩
  decide +kernel
theorem paid8x16 : Funded 16 8 :=
  ⟨147800000000000000,Climb.step (Climb.base) billfirm8x16f18880,by decide +kernel⟩

theorem billfirm8x17f18880 : CompactBill 17 8 160800000000000000 18880000000000000 := by
  refine ⟨firm8x17f18880,158,66,[],
    finalPath [203619496785091664678926082375680, 296305347944760999936, 1052672],Or.inl ⟨by decide,by decide,Biv.joint8x17f18880⟩,Passfirm8x17f18880.valid,?_⟩
  decide +kernel
theorem paid8x17 : Funded 17 8 :=
  ⟨160800000000000000,Climb.step (Climb.base) billfirm8x17f18880,by decide +kernel⟩

theorem billfirm8x18f18880 : CompactBill 18 8 147800000000000000 18880000000000000 := by
  refine ⟨firm8x18f18880,158,66,[],
    finalPath [795388659316764293161822453760, 1302123111084195840, 1118464],Or.inl ⟨by decide,by decide,Biv.joint8x18f18880⟩,Passfirm8x18f18880.valid,?_⟩
  decide +kernel
theorem paid8x18 : Funded 18 8 :=
  ⟨147800000000000000,Climb.step (Climb.base) billfirm8x18f18880,by decide +kernel⟩

theorem billfirm8x19f18880 : CompactBill 19 8 123100000000000000 18880000000000000 := by
  refine ⟨firm8x19f18880,158,66,[],
    finalPath [3106986949009307149638041600, 1302123110782205952, 4352],Or.inl ⟨by decide,by decide,Biv.joint8x19f18880⟩,Passfirm8x19f18880.valid,?_⟩
  decide +kernel
theorem paid8x19 : Funded 19 8 :=
  ⟨123100000000000000,Climb.step (Climb.base) billfirm8x19f18880,by decide +kernel⟩

theorem billfirm8x20f18880 : CompactBill 20 8 123100000000000000 18880000000000000 := by
  refine ⟨firm8x20f18880,158,66,[],
    finalPath [24273332656831450589429760, 5086418099503104],Or.inl ⟨by decide,by decide,Biv.joint8x20f18880⟩,Passfirm8x20f18880.valid,?_⟩
  decide +kernel
theorem paid8x20 : Funded 20 8 :=
  ⟨123100000000000000,Climb.step (Climb.base) billfirm8x20f18880,by decide +kernel⟩

theorem billfirm8x21f18880 : CompactBill 21 8 123100000000000000 18880000000000000 := by
  refine ⟨firm8x21f18880,142,59,[],
    finalPath [25486611908047475218317312, 19868518711296],Or.inl ⟨by decide,by decide,Biv.joint8x21f18880⟩,Passfirm8x21f18880.valid,?_⟩
  decide +kernel
theorem paid8x21 : Funded 21 8 :=
  ⟨123100000000000000,Climb.step (Climb.base) billfirm8x21f18880,by decide +kernel⟩

theorem billfirm8x22f18880 : CompactBill 22 8 122400000000000000 18880000000000000 := by
  refine ⟨firm8x22f18880,142,59,[],
    finalPath [99169696140262549487616, 77309411328],Or.inl ⟨by decide,by decide,Biv.joint8x22f18880⟩,Passfirm8x22f18880.valid,?_⟩
  decide +kernel
theorem paid8x22 : Funded 22 8 :=
  ⟨122400000000000000,Climb.step (Climb.base) billfirm8x22f18880,by decide +kernel⟩

theorem billfirm8x23f18880 : CompactBill 23 8 122400000000000000 18880000000000000 := by
  refine ⟨firm8x23f18880,142,59,[],
    finalPath [0, 77309411328],Or.inl ⟨by decide,by decide,Biv.joint8x23f18880⟩,Passfirm8x23f18880.valid,?_⟩
  decide +kernel
theorem paid8x23 : Funded 23 8 :=
  ⟨122400000000000000,Climb.step (Climb.base) billfirm8x23f18880,by decide +kernel⟩

theorem billfirm8x24f18880 : CompactBill 24 8 122400000000000000 18880000000000000 := by
  refine ⟨firm8x24f18880,141,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint8x24f18880⟩,Passfirm8x24f18880.valid,?_⟩
  decide +kernel
theorem paid8x24 : Funded 24 8 :=
  ⟨122400000000000000,Climb.step (Climb.base) billfirm8x24f18880,by decide +kernel⟩

theorem billfirm8x25f18880 : CompactBill 25 8 122400000000000000 18880000000000000 := by
  refine ⟨firm8x25f18880,142,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint8x25f18880⟩,Passfirm8x25f18880.valid,?_⟩
  decide +kernel
theorem paid8x25 : Funded 25 8 :=
  ⟨122400000000000000,Climb.step (Climb.base) billfirm8x25f18880,by decide +kernel⟩

theorem billfirm8x26f18880 : CompactBill 26 8 122400000000000000 18880000000000000 := by
  refine ⟨firm8x26f18880,138,57,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint8x26f18880⟩,Passfirm8x26f18880.valid,?_⟩
  decide +kernel
theorem paid8x26 : Funded 26 8 :=
  ⟨122400000000000000,Climb.step (Climb.base) billfirm8x26f18880,by decide +kernel⟩

theorem billfirm8x27f18880 : CompactBill 27 8 122400000000000000 18880000000000000 := by
  refine ⟨firm8x27f18880,99,41,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint8x27f18880⟩,Passfirm8x27f18880.valid,?_⟩
  decide +kernel
theorem paid8x27 : Funded 27 8 :=
  ⟨122400000000000000,Climb.step (Climb.base) billfirm8x27f18880,by decide +kernel⟩

theorem fund8 (b : ℕ) (hl : 3≤b) (hh : b≤27) : Funded b 8 := by
  interval_cases b
  · exact paid8x3
  · exact paid8x4
  · exact paid8x5
  · exact paid8x6
  · exact paid8x7
  · exact paid8x8
  · exact paid8x9
  · exact paid8x10
  · exact paid8x11
  · exact paid8x12
  · exact paid8x13
  · exact paid8x14
  · exact paid8x15
  · exact paid8x16
  · exact paid8x17
  · exact paid8x18
  · exact paid8x19
  · exact paid8x20
  · exact paid8x21
  · exact paid8x22
  · exact paid8x23
  · exact paid8x24
  · exact paid8x25
  · exact paid8x26
  · exact paid8x27

end Aster71.Tests
end
