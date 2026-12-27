-- BillProof00
import ProximityPrize.SubmissionLower.Test963Bentmix6_8
import ProximityPrize.SubmissionLower.Test963PayBlock00
import ProximityPrize.SubmissionLower.Test963HingeGross
import ProximityPrize.SubmissionLower.Test963PayBlock01
import ProximityPrize.SubmissionLower.Test963PayBlock03
import ProximityPrize.SubmissionLower.Test963CommonScan
import ProximityPrize.SubmissionLower.Test963PayBlock04
import ProximityPrize.SubmissionLower.Test963CommonStep
import ProximityPrize.SubmissionLower.Test963DoubleCash
import ProximityPrize.SubmissionLower.Test963Slateord9_6
import ProximityPrize.SubmissionLower.Test963DoubleDepth
import ProximityPrize.SubmissionLower.Test963DoubleExact
import ProximityPrize.SubmissionLower.Test963DoubleInterpolation
import ProximityPrize.SubmissionLower.Test963PayBlock02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem bill_first5x2 : Bill 2 5 50000000000000000 11200000000000000 := by
  refine ⟨pay00,0,0,[⟨28,3,6522000000000000,Or.inr Biv.pair_first5x2_3_28⟩,
    ⟨29,3,6522000000000000,Or.inr Biv.pair_first5x2_3_29⟩,
    ⟨30,3,6522000000000000,Or.inr Biv.pair_first5x2_3_30⟩],
    via [129807421463370692251932724035584, 86538322240248436955164065923072, 990190841319134932673145504, 576017824, 576017664],Or.inl ⟨rfl,rfl⟩,Passpay00.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x3 : Bill 3 5 50000000000000000 11200000000000000 := by
  refine ⟨pay01,0,0,[⟨28,3,6522000000000000,Or.inr Biv.pair_first5x3_3_28⟩,
    ⟨29,3,6522000000000000,Or.inr Biv.pair_first5x3_3_29⟩],
    via [129807421463370690809373468393472, 5408645140015527309697754071040, 61735811854994104645233312, 36001104, 36001024],Or.inl ⟨rfl,rfl⟩,Passpay01.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x4 : Bill 4 5 50000000000000000 11200000000000000 := by
  refine ⟨pay02,0,0,[⟨28,3,6522000000000000,Or.inr Biv.pair_first5x4_3_28⟩],
    via [129807421463370690719213514915840, 338040321250970456856109580288, 3707372513485302893488800, 2250064, 2249984],Or.inl ⟨rfl,rfl⟩,Passpay02.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x5 : Bill 5 5 50000000000000000 11200000000000000 := by
  refine ⟨pay03,0,0,[],
    via [129807421463370690713634352398336, 21127520078185653553506811904, 241745810868929426922144, 140624, 140544],Or.inl ⟨rfl,rfl⟩,Passpay03.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x6 : Bill 6 5 50000000000000000 11200000000000000 := by
  refine ⟨pay03,0,0,[],
    via [129807421463370690713282165080064, 21127510633452687745480130560, 241745810868903640336800, 8784, 8704],Or.inl ⟨rfl,rfl⟩,Passpay03.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x7 : Bill 7 5 75200000000000000 11200000000000000 := by
  refine ⟨pay03,0,0,[],
    via [129807421463370690713260690243584, 21127510043156877382478462976, 241745810868902028675216, 544, 512],Or.inl ⟨rfl,rfl⟩,Passpay03.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x8 : Bill 8 5 88600000000000000 11200000000000000 := by
  refine ⟨pay04,0,0,[],
    via [31691265005705735037310205952, 5158085956588294324551680, 56570015159382673536, 32],Or.inl ⟨rfl,rfl⟩,Passpay04.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x9 : Bill 9 5 89800000000000000 11200000000000000 := by
  refine ⟨pay04,0,0,[],
    via [31691265005705735037310205952, 5158083650745285094080512, 56570015159376377984],Or.inl ⟨rfl,rfl⟩,Passpay04.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x10 : Bill 10 5 80000000000000000 11200000000000000 := by
  refine ⟨pay04,0,0,[],
    via [31691265005705735037310205952, 5158083506630097017176064, 56570015159375984512],Or.inl ⟨rfl,rfl⟩,Passpay04.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x10more : Bill 10 5 102880000000000000 80000000000000000 := by
  refine ⟨pay10,0,0,[⟨10,5,7930000000000000,Or.inl Swell.pair_first5x10more_5_10⟩],
    via [123794003928538027382538240, 20148773267923024703488, 4803770883078016],Or.inl ⟨rfl,rfl⟩,Passpay10.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x11 : Bill 11 5 80000000000000000 11200000000000000 := by
  refine ⟨pay04,0,0,[],
    via [31691265005705735037310205952, 5158083497622897762369536, 56570015159375959920],Or.inl ⟨rfl,rfl⟩,Passpay04.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x11more : Bill 11 5 116430000000000000 80000000000000000 := by
  refine ⟨pay14,195,84,[⟨9,5,7180000000000000,Or.inl Swell.pair_first5x11more_5_9⟩,
    ⟨10,5,7180000000000000,Or.inl Swell.pair_first5x11more_5_10⟩,
    ⟨11,5,7180000000000000,Or.inl Swell.pair_first5x11more_5_11⟩],
    via [7737125245533626711408640, 78706708527777738752, 299067449087856],Or.inr ⟨by decide,by decide,80000000000000000,by decide,Biv.twin_5_11⟩,Passpay14.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x12 : Bill 12 5 80000000000000000 11200000000000000 := by
  refine ⟨pay04,0,0,[],
    via [31691265005705735037310205952, 5158083497059947808948224, 56570015159375958384],Or.inl ⟨rfl,rfl⟩,Passpay04.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x12more : Bill 12 5 129970000000000000 80000000000000000 := by
  refine ⟨pay15,195,84,[⟨8,5,6425000000000000,Or.inl Swell.pair_first5x12more_5_8⟩,
    ⟨9,5,6425000000000000,Or.inl Swell.pair_first5x12more_5_9⟩,
    ⟨10,5,6425000000000000,Or.inl Swell.pair_first5x12more_5_10⟩,
    ⟨11,5,6425000000000000,Or.inl Swell.pair_first5x12more_5_11⟩,
    ⟨12,5,6425000000000000,Or.inl Swell.pair_first5x12more_5_12⟩],
    via [483570327845851663171584, 4919169282986106880, 17895792],Or.inr ⟨by decide,by decide,80000000000000000,by decide,Biv.twin_5_12⟩,Passpay15.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x13 : Bill 13 5 80000000000000000 11200000000000000 := by
  refine ⟨pay05,0,0,[⟨12,5,9205000000000000,Or.inl Swell.pair_first5x13_5_12⟩],
    via [30223145490364011380736, 4919134098613993472, 1172812402960],Or.inl ⟨rfl,rfl⟩,Passpay05.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x13more : Bill 13 5 143520000000000000 80000000000000000 := by
  refine ⟨pay12,186,80,[⟨7,5,5675000000000000,Or.inl Swell.pair_first5x13more_5_7⟩,
    ⟨8,5,5675000000000000,Or.inl Swell.pair_first5x13more_5_8⟩,
    ⟨9,5,5675000000000000,Or.inl Swell.pair_first5x13more_5_9⟩,
    ⟨10,5,5675000000000000,Or.inl Swell.pair_first5x13more_5_10⟩,
    ⟨11,5,5675000000000000,Or.inl Swell.pair_first5x13more_5_11⟩],
    via [30223145490365722656768, 307448080186630144, 1118480],Or.inr ⟨by decide,by decide,80000000000000000,by decide,Biv.twin_5_13⟩,Passpay12.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x14 : Bill 14 5 108800000000000000 11200000000000000 := by
  refine ⟨pay06,0,0,[⟨10,5,7605000000000000,Or.inl Swell.pair_first5x14_5_10⟩,
    ⟨11,5,7605000000000000,Or.inl Swell.pair_first5x14_5_11⟩],
    via [1888946593147851374592, 307445881163374592, 4581298448],Or.inl ⟨rfl,rfl⟩,Passpay06.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x14more : Bill 14 5 157070000000000000 108800000000000000 := by
  refine ⟨pay13,186,80,[⟨6,5,4920000000000000,Or.inl Swell.pair_first5x14more_5_6⟩,
    ⟨7,5,4920000000000000,Or.inl Swell.pair_first5x14more_5_7⟩,
    ⟨8,5,4920000000000000,Or.inl Swell.pair_first5x14more_5_8⟩,
    ⟨9,5,4920000000000000,Or.inl Swell.pair_first5x14more_5_9⟩,
    ⟨10,5,4920000000000000,Or.inl Swell.pair_first5x14more_5_10⟩],
    via [1888946593147857666048, 19215578294542336, 69904],Or.inr ⟨by decide,by decide,108800000000000000,by decide,Biv.twin_5_14⟩,Passpay13.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x15 : Bill 15 5 112000000000000000 11200000000000000 := by
  refine ⟨pay07,0,0,[⟨10,5,7425000000000000,Or.inl Swell.pair_first5x15_5_10⟩],
    via [118059162071734419456, 19215367572709376, 4581298448],Or.inl ⟨rfl,rfl⟩,Passpay07.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x16 : Bill 16 5 115100000000000000 11200000000000000 := by
  refine ⟨pay08,0,0,[],
    via [7378697629477109760, 1200960473292800, 17466200336],Or.inl ⟨rfl,rfl⟩,Passpay08.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x17 : Bill 17 5 117700000000000000 11200000000000000 := by
  refine ⟨pay09,0,0,[],
    via [461168601836027904, 75060029579264, 286331152],Or.inl ⟨rfl,rfl⟩,Passpay09.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x18 : Bill 18 5 118800000000000000 11200000000000000 := by
  refine ⟨pay09,0,0,[],
    via [461168601836027904, 75059996024832, 286331152],Or.inl ⟨rfl,rfl⟩,Passpay09.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_first5x19 : Bill 19 5 145000000000000000 11200000000000000 := by
  refine ⟨pay11,186,80,[],
    via [1801439850528768, 293203238912, 1118480],Or.inr ⟨by decide,by decide,11200000000000000,by decide,Biv.twin_5_19⟩,Passpay11.valid,via_ok _,?_⟩
  decide +kernel
end Aster71.Tests
end
