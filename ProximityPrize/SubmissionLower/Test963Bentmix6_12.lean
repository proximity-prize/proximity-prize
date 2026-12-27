-- BillProof01
import ProximityPrize.SubmissionLower.Test963Bentmix6_8
import ProximityPrize.SubmissionLower.Test963PayBlock05
import ProximityPrize.SubmissionLower.Test963DoubleRank
import ProximityPrize.SubmissionLower.Test963DoubleRowTwo
import ProximityPrize.SubmissionLower.Test963DoubleSums
import ProximityPrize.SubmissionLower.Test963FacetChain
import ProximityPrize.SubmissionLower.Test963FacetDeck
import ProximityPrize.SubmissionLower.Test963DoublePile
import ProximityPrize.SubmissionLower.Test963Slateord9_8
import ProximityPrize.SubmissionLower.Test963PayBlock06
import ProximityPrize.SubmissionLower.Test963PayBlock07
import ProximityPrize.SubmissionLower.Test963Slateord9_7
import ProximityPrize.SubmissionLower.Test963Slateord9_6
import ProximityPrize.SubmissionLower.Test963FacetPrice
import ProximityPrize.SubmissionLower.Test963PayBlock10
import ProximityPrize.SubmissionLower.Test963PayBlock08
import ProximityPrize.SubmissionLower.Test963PayBlock11
import ProximityPrize.SubmissionLower.Test963PayBlock09
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem bill_first6x2 : Bill 2 6 64000000000000000 13440000000000000 := by
  refine ⟨pay16,0,0,[⟨13,5,10205000000000000,Or.inl Swell.pair_first6x2_5_13⟩,
    ⟨14,5,10205000000000000,Or.inl Swell.pair_first6x2_5_14⟩,
    ⟨15,5,10205000000000000,Or.inl Swell.pair_first6x2_5_15⟩,
    ⟨16,5,10205000000000000,Or.inl Swell.pair_first6x2_5_16⟩,
    ⟨17,5,10205000000000000,Or.inl Swell.pair_first6x2_5_17⟩],
    via [86538322240248436955161754075136, 330117343809547403283529728, 576017824, 576017824],Or.inl ⟨rfl,rfl⟩,Passpay16.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x3 : Bill 3 6 76000000000000000 13440000000000000 := by
  refine ⟨pay17,0,0,[⟨12,5,9530000000000000,Or.inl Swell.pair_first6x3_5_12⟩,
    ⟨13,5,9530000000000000,Or.inl Swell.pair_first6x3_5_13⟩,
    ⟨14,5,9530000000000000,Or.inl Swell.pair_first6x3_5_14⟩,
    ⟨15,5,9530000000000000,Or.inl Swell.pair_first6x3_5_15⟩,
    ⟨16,5,9530000000000000,Or.inl Swell.pair_first6x3_5_16⟩],
    via [5408645140015527309695462146048, 20632333988096712705179648, 36001104, 36001104],Or.inl ⟨rfl,rfl⟩,Passpay17.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x4 : Bill 4 6 103600000000000000 13440000000000000 := by
  refine ⟨pay18,0,0,[⟨10,5,7980000000000000,Or.inl Swell.pair_first6x4_5_10⟩,
    ⟨11,5,7980000000000000,Or.inl Swell.pair_first6x4_5_11⟩,
    ⟨12,5,7980000000000000,Or.inl Swell.pair_first6x4_5_12⟩,
    ⟨13,5,7980000000000000,Or.inl Swell.pair_first6x4_5_13⟩,
    ⟨14,5,7980000000000000,Or.inl Swell.pair_first6x4_5_14⟩,
    ⟨15,5,7980000000000000,Or.inl Swell.pair_first6x4_5_15⟩,
    ⟨4,6,9576000000000000,Or.inr Biv.pair_first6x4_6_4⟩],
    via [338040321250970456855966384128, 1289520874256044544073728, 2250064, 2229584],Or.inl ⟨rfl,rfl⟩,Passpay18.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x5 : Bill 5 6 111000000000000000 13440000000000000 := by
  refine ⟨pay19,0,0,[⟨10,5,7565000000000000,Or.inl Swell.pair_first6x5_5_10⟩,
    ⟨11,5,7565000000000000,Or.inl Swell.pair_first6x5_5_11⟩,
    ⟨12,5,7565000000000000,Or.inl Swell.pair_first6x5_5_12⟩,
    ⟨13,5,7565000000000000,Or.inl Swell.pair_first6x5_5_13⟩,
    ⟨14,5,7565000000000000,Or.inl Swell.pair_first6x5_5_14⟩,
    ⟨4,6,9078000000000000,Or.inr Biv.pair_first6x5_6_4⟩,
    ⟨5,6,9078000000000000,Or.inr Biv.pair_first6x5_6_5⟩],
    via [21127520078185653553497899008, 80595054641002784002048, 140624, 1360],Or.inl ⟨rfl,rfl⟩,Passpay19.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x6 : Bill 6 6 123800000000000000 13440000000000000 := by
  refine ⟨pay22,186,80,[⟨9,5,7115000000000000,Or.inl Swell.pair_first6x6_5_9⟩,
    ⟨10,5,7115000000000000,Or.inl Swell.pair_first6x6_5_10⟩,
    ⟨11,5,7115000000000000,Or.inl Swell.pair_first6x6_5_11⟩,
    ⟨12,5,7115000000000000,Or.inl Swell.pair_first6x6_5_12⟩,
    ⟨13,5,7115000000000000,Or.inl Swell.pair_first6x6_5_13⟩,
    ⟨4,6,8538000000000000,Or.inr Biv.pair_first6x6_6_4⟩,
    ⟨5,6,8538000000000000,Or.inr Biv.pair_first6x6_6_5⟩,
    ⟨6,6,8538000000000000,Or.inr Biv.pair_first6x6_6_6⟩],
    via [1320470004886603346967789568, 5037190915062673997824, 8784, 592],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_6⟩,Passpay22.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x7 : Bill 7 6 137800000000000000 13440000000000000 := by
  refine ⟨pay23,186,80,[⟨8,5,6330000000000000,Or.inl Swell.pair_first6x7_5_8⟩,
    ⟨9,5,6330000000000000,Or.inl Swell.pair_first6x7_5_9⟩,
    ⟨10,5,6330000000000000,Or.inl Swell.pair_first6x7_5_10⟩,
    ⟨11,5,6330000000000000,Or.inl Swell.pair_first6x7_5_11⟩,
    ⟨12,5,6330000000000000,Or.inl Swell.pair_first6x7_5_12⟩,
    ⟨3,6,7596000000000000,Or.inr Biv.pair_first6x7_6_3⟩,
    ⟨4,6,7596000000000000,Or.inr Biv.pair_first6x7_6_4⟩,
    ⟨5,6,7596000000000000,Or.inr Biv.pair_first6x7_6_5⟩,
    ⟨6,6,7596000000000000,Or.inr Biv.pair_first6x7_6_6⟩],
    via [82529375305412709185486848, 314824432191417122816, 544, 32],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_7⟩,Passpay23.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x8 : Bill 8 6 141000000000000000 13440000000000000 := by
  refine ⟨pay24,186,80,[⟨8,5,5880000000000000,Or.inl Swell.pair_first6x8_5_8⟩,
    ⟨9,5,5880000000000000,Or.inl Swell.pair_first6x8_5_9⟩,
    ⟨10,5,5880000000000000,Or.inl Swell.pair_first6x8_5_10⟩,
    ⟨11,5,5880000000000000,Or.inl Swell.pair_first6x8_5_11⟩,
    ⟨12,5,5880000000000000,Or.inl Swell.pair_first6x8_5_12⟩,
    ⟨2,6,7056000000000000,Or.inr Biv.pair_first6x8_6_2⟩,
    ⟨3,6,7056000000000000,Or.inr Biv.pair_first6x8_6_3⟩,
    ⟨4,6,7056000000000000,Or.inr Biv.pair_first6x8_6_4⟩,
    ⟨5,6,7056000000000000,Or.inr Biv.pair_first6x8_6_5⟩],
    via [5158085956588294316752896, 19676527011963568128, 16777248],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_8⟩,Passpay24.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x8more : Bill 8 6 158800000000000000 141000000000000000 := by
  refine ⟨pay33,186,80,[⟨7,5,5150000000000000,Or.inl Swell.pair_first6x8more_5_7⟩,
    ⟨8,5,5150000000000000,Or.inl Swell.pair_first6x8more_5_8⟩,
    ⟨9,5,5150000000000000,Or.inl Swell.pair_first6x8more_5_9⟩,
    ⟨10,5,5150000000000000,Or.inl Swell.pair_first6x8more_5_10⟩,
    ⟨11,5,5150000000000000,Or.inl Swell.pair_first6x8more_5_11⟩,
    ⟨2,6,6180000000000000,Or.inr Biv.pair_first6x8more_6_2⟩,
    ⟨3,6,6180000000000000,Or.inr Biv.pair_first6x8more_6_3⟩,
    ⟨4,6,6180000000000000,Or.inr Biv.pair_first6x8more_6_4⟩],
    via [5158085956588294324092928, 1229782938254016512, 32],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_8⟩,Passpay33.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x9 : Bill 9 6 151000000000000000 13440000000000000 := by
  refine ⟨pay25,186,80,[⟨7,5,5320000000000000,Or.inl Swell.pair_first6x9_5_7⟩,
    ⟨8,5,5320000000000000,Or.inl Swell.pair_first6x9_5_8⟩,
    ⟨9,5,5320000000000000,Or.inl Swell.pair_first6x9_5_9⟩,
    ⟨10,5,5320000000000000,Or.inl Swell.pair_first6x9_5_10⟩,
    ⟨11,5,5320000000000000,Or.inl Swell.pair_first6x9_5_11⟩,
    ⟨2,6,6384000000000000,Or.inr Biv.pair_first6x9_6_2⟩,
    ⟨3,6,6384000000000000,Or.inr Biv.pair_first6x9_6_3⟩,
    ⟨4,6,6384000000000000,Or.inr Biv.pair_first6x9_6_4⟩],
    via [322380372286768394797056, 1229782938247720960],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_9⟩,Passpay25.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x9more : Bill 9 6 162200000000000000 151000000000000000 := by
  refine ⟨pay34,186,80,[⟨6,5,4960000000000000,Or.inl Swell.pair_first6x9more_5_6⟩,
    ⟨7,5,4960000000000000,Or.inl Swell.pair_first6x9more_5_7⟩,
    ⟨8,5,4960000000000000,Or.inl Swell.pair_first6x9more_5_8⟩,
    ⟨9,5,4960000000000000,Or.inl Swell.pair_first6x9more_5_9⟩,
    ⟨10,5,4960000000000000,Or.inl Swell.pair_first6x9more_5_10⟩,
    ⟨2,6,5952000000000000,Or.inr Biv.pair_first6x9more_6_2⟩,
    ⟨3,6,5952000000000000,Or.inr Biv.pair_first6x9more_6_3⟩],
    via [322380372286768394797056, 76861433640873984],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_9⟩,Passpay34.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x10 : Bill 10 6 154000000000000000 13440000000000000 := by
  refine ⟨pay26,186,80,[⟨7,5,5150000000000000,Or.inl Swell.pair_first6x10_5_7⟩,
    ⟨8,5,5150000000000000,Or.inl Swell.pair_first6x10_5_8⟩,
    ⟨9,5,5150000000000000,Or.inl Swell.pair_first6x10_5_9⟩,
    ⟨10,5,5150000000000000,Or.inl Swell.pair_first6x10_5_10⟩,
    ⟨2,6,6180000000000000,Or.inr Biv.pair_first6x10_6_2⟩,
    ⟨3,6,6180000000000000,Or.inr Biv.pair_first6x10_6_3⟩],
    via [20148773267923024216064, 76861433640480768],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_10⟩,Passpay26.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x10more : Bill 10 6 165600000000000000 154000000000000000 := by
  refine ⟨pay35,186,80,[⟨6,5,4765000000000000,Or.inl Swell.pair_first6x10more_5_6⟩,
    ⟨7,5,4765000000000000,Or.inl Swell.pair_first6x10more_5_7⟩,
    ⟨8,5,4765000000000000,Or.inl Swell.pair_first6x10more_5_8⟩,
    ⟨9,5,4765000000000000,Or.inl Swell.pair_first6x10more_5_9⟩,
    ⟨2,6,5718000000000000,Or.inr Biv.pair_first6x10more_6_2⟩],
    via [20148773267923024216064, 4803839602552832],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_10⟩,Passpay35.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x11 : Bill 11 6 161000000000000000 13440000000000000 := by
  refine ⟨pay27,186,80,[⟨6,5,4755000000000000,Or.inl Swell.pair_first6x11_5_6⟩,
    ⟨7,5,4755000000000000,Or.inl Swell.pair_first6x11_5_7⟩,
    ⟨8,5,4755000000000000,Or.inl Swell.pair_first6x11_5_8⟩,
    ⟨9,5,4755000000000000,Or.inl Swell.pair_first6x11_5_9⟩,
    ⟨2,6,5706000000000000,Or.inr Biv.pair_first6x11_6_2⟩],
    via [1259298329245188620288, 4803839602528256],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_11⟩,Passpay27.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x12 : Bill 12 6 164000000000000000 13440000000000000 := by
  refine ⟨pay28,186,80,[⟨6,5,4585000000000000,Or.inl Swell.pair_first6x12_5_6⟩,
    ⟨7,5,4585000000000000,Or.inl Swell.pair_first6x12_5_7⟩,
    ⟨8,5,4585000000000000,Or.inl Swell.pair_first6x12_5_8⟩],
    via [78706145577823895552, 300239975157760],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_12⟩,Passpay28.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x13 : Bill 13 6 170800000000000000 13440000000000000 := by
  refine ⟨pay29,186,80,[⟨6,5,4475000000000000,Or.inl Swell.pair_first6x13_5_6⟩,
    ⟨7,5,4475000000000000,Or.inl Swell.pair_first6x13_5_7⟩],
    via [4919134098613600256, 18764998447104],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_13⟩,Passpay29.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x14 : Bill 14 6 171800000000000000 13440000000000000 := by
  refine ⟨pay30,186,80,[⟨6,5,4420000000000000,Or.inl Swell.pair_first6x14_5_6⟩],
    via [307445881163350016, 1172812402688],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_14⟩,Passpay30.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x15 : Bill 15 6 168000000000000000 13440000000000000 := by
  refine ⟨pay31,186,80,[],
    via [19215367572684800, 219902324736, 196608],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_15⟩,Passpay31.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x16 : Bill 16 6 170000000000000000 13440000000000000 := by
  refine ⟨pay32,186,80,[],
    via [19215358982750208, 219902324736],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_16⟩,Passpay32.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x17 : Bill 17 6 170000000000000000 13440000000000000 := by
  refine ⟨pay32,186,80,[],
    via [19215358481661952, 219902324736],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_17⟩,Passpay32.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x18 : Bill 18 6 140000000000000000 13440000000000000 := by
  refine ⟨pay20,0,0,[],
    via [75059998752768, 858992640],Or.inl ⟨rfl,rfl⟩,Passpay20.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x19 : Bill 19 6 116000000000000000 13440000000000000 := by
  refine ⟨pay20,0,0,[],
    via [75059993509888, 858992640],Or.inl ⟨rfl,rfl⟩,Passpay20.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x20 : Bill 20 6 116000000000000000 13440000000000000 := by
  refine ⟨pay20,0,0,[],
    via [75059993509888, 858992640, 544],Or.inl ⟨rfl,rfl⟩,Passpay20.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first6x21 : Bill 21 6 116000000000000000 13440000000000000 := by
  refine ⟨pay21,0,0,[],
    via [50381979648, 208896],Or.inl ⟨rfl,rfl⟩,Passpay21.valid,via_ok _,?_⟩
  decide +kernel
end Aster71.Tests
end
