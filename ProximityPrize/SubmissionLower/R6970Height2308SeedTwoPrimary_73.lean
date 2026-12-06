import ProximityPrize.SubmissionLower.Z6969Pack0642_73
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalGeometry_73
import ProximityPrize.SubmissionLower.R6970Height2313MainFast_73

section ZMerged_Bundle6970_ca24722f727e540c
section Pack_R6970Height2308SeedTwoPrimaryFree00

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedTwoPrimary.BankRank00

private theorem pack_R6970Height2308SeedTwoPrimaryFree00_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ := by
  let shape : K1_14.Shape := ⟨m,b,j,u⟩
  have actual := P1_7_1_2.six_nodeRows shape jm mb
  change 6*P1_7_1.nodeRows shape = 262144*P1_7_1_2.sixPerNode (m-2*j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows shape = N; omega, pole, small⟩

private theorem pole_144_32 :
    P1_7_1.groupedPoleMoment 144 32 ≤ 12729182 :=
  (_root_.Research6969.TransitionBanks.rank1 0).moment.1

private theorem pole_158_35 :
    P1_7_1.groupedPoleMoment 158 35 ≤ 18313194 :=
  (_root_.Research6969.TransitionBanks.rank8 0).moment.1

private theorem pole_172_38 :
    P1_7_1.groupedPoleMoment 172 38 ≤ 25559185 :=
  (_root_.Research6969.TransitionBanks.rank14 0).moment.1

theorem bank_104_144_32 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨104,144,32,u⟩,35837181952,12729182⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree00_bank_checked 104 144 32 u 35837181952 12729182
    (by decide) (by decide) (by decide) (by decide) pole_144_32

theorem bank_114_158_35 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨114,158,35,u⟩,46942126080,18313194⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree00_bank_checked 114 158 35 u 46942126080 18313194
    (by decide) (by decide) (by decide) (by decide) pole_158_35

theorem bank_124_172_38 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨124,172,38,u⟩,60131901440,25559185⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree00_bank_checked 124 172 38 u 60131901440 25559185
    (by decide) (by decide) (by decide) (by decide) pole_172_38

end Research6970.Height2308.SeedTwoPrimary.BankRank00
namespace Research6970.Height2308.SeedTwoPrimary
open Research6969

abbrev bank0 : P1_7.Bank := ⟨⟨104,144,32,1555⟩,35837181952,12729182⟩
theorem free0 : TransitionSources.Free 2372 0 bank0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 0 bank0) 2372 = 8214199858112 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 0 bank0) 2373 = 8585310463872 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank00.bank_104_144_32 1555, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank1 : P1_7.Bank := ⟨⟨114,158,35,1693⟩,46942126080,18313194⟩
theorem free1 : TransitionSources.Free 2372 1 bank1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 1 bank1) 2372 = 11867704458456 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 1 bank1) 2373 = 12429984124404 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank00.bank_114_158_35 1693, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank2 : P1_7.Bank := ⟨⟨124,172,38,1832⟩,60131901440,25559185⟩
theorem free2 : TransitionSources.Free 2372 2 bank2 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 2 bank2) 2372 = 16559309280813 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 2 bank2) 2373 = 17385173063622 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank00.bank_124_172_38 1832, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedTwoPrimary
end Pack_R6970Height2308SeedTwoPrimaryFree00

section Pack_R6970Height2308SeedTwoPrimaryFree01

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedTwoPrimary.BankRank01

private theorem pack_R6970Height2308SeedTwoPrimaryFree01_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedTwoPrimary.BankRank00.pack_R6970Height2308SeedTwoPrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_190_42 :
    P1_7_1.groupedPoleMoment 190 42 ≤ 37902732 :=
  _root_.PoleAffine6970.certified 190 42 37902732 (by decide) (by decide +kernel)

private theorem pole_215_47 :
    P1_7_1.groupedPoleMoment 215 47 ≤ 61311840 :=
  (_root_.Research6969.TransitionBanks.rank32 0).moment.1

private theorem pole_266_59 :
    P1_7_1.groupedPoleMoment 266 59 ≤ 144192301 :=
  _root_.PoleAffine6970.certified 266 59 144192301 (by decide) (by decide +kernel)

theorem bank_137_190_42 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨137,190,42,u⟩,80832888832,37902732⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree01_bank_checked 137 190 42 u 80832888832 37902732
    (by decide) (by decide) (by decide) (by decide) pole_190_42

theorem bank_155_215_47 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨155,215,47,u⟩,115657932800,61311840⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree01_bank_checked 155 215 47 u 115657932800 61311840
    (by decide) (by decide) (by decide) (by decide) pole_215_47

theorem bank_192_266_59 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨192,266,59,u⟩,220738355200,144192301⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree01_bank_checked 192 266 59 u 220738355200 144192301
    (by decide) (by decide) (by decide) (by decide) pole_266_59

end Research6970.Height2308.SeedTwoPrimary.BankRank01
namespace Research6970.Height2308.SeedTwoPrimary
open Research6969

abbrev bank3 : P1_7.Bank := ⟨⟨137,190,42,1901⟩,80832888832,37902732⟩
theorem free3 : TransitionSources.Free 2372 3 bank3 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 3 bank3) 2372 = 22109406126684 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 3 bank3) 2373 = 23275546837758 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank01.bank_137_190_42 1901, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank4 : P1_7.Bank := ⟨⟨155,215,47,2251⟩,115657932800,61311840⟩
theorem free4 : TransitionSources.Free 2372 5 bank4 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bank4) 2372 = 40321248217056 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bank4) 2373 = 42594317064288 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank01.bank_155_215_47 2251, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank5 : P1_7.Bank := ⟨⟨192,266,59,2846⟩,220738355200,144192301⟩
theorem free5 : TransitionSources.Free 2372 9 bank5 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 9 bank5) 2372 = 103228800570792 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 9 bank5) 2373 = 109867121881218 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank01.bank_192_266_59 2846, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedTwoPrimary
end Pack_R6970Height2308SeedTwoPrimaryFree01

section Pack_R6970Height2308SeedTwoPrimaryFree02

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedTwoPrimary.BankRank02

private theorem pack_R6970Height2308SeedTwoPrimaryFree02_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedTwoPrimary.BankRank00.pack_R6970Height2308SeedTwoPrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_285_64 :
    P1_7_1.groupedPoleMoment 285 64 ≤ 191426557 :=
  _root_.PoleAffine6970.certified 285 64 191426557 (by decide) (by decide +kernel)

private theorem pole_297_66 :
    P1_7_1.groupedPoleMoment 297 66 ≤ 223698864 :=
  _root_.PoleAffine6970.certified 297 66 223698864 (by decide) (by decide +kernel)

private theorem pole_351_78 :
    P1_7_1.groupedPoleMoment 351 78 ≤ 434522864 :=
  _root_.PoleAffine6970.certified 351 78 434522864 (by decide) (by decide +kernel)

theorem bank_206_285_64 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨206,285,64,u⟩,274418892800,191426557⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree02_bank_checked 206 285 64 u 274418892800 191426557
    (by decide) (by decide) (by decide) (by decide) pole_285_64

theorem bank_214_297_66 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨214,297,66,u⟩,305712857088,223698864⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree02_bank_checked 214 297 66 u 305712857088 223698864
    (by decide) (by decide) (by decide) (by decide) pole_297_66

theorem bank_253_351_78 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨253,351,78,u⟩,503341383680,434522864⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree02_bank_checked 253 351 78 u 503341383680 434522864
    (by decide) (by decide) (by decide) (by decide) pole_351_78

end Research6970.Height2308.SeedTwoPrimary.BankRank02
namespace Research6970.Height2308.SeedTwoPrimary
open Research6969

abbrev bank6 : P1_7.Bank := ⟨⟨206,285,64,3831⟩,274418892800,191426557⟩
theorem free6 : TransitionSources.Free 2372 12 bank6 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 12 bank6) 2372 = 220588262977364 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 12 bank6) 2373 = 235345266020856 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank02.bank_206_285_64 3831, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank7 : P1_7.Bank := ⟨⟨214,297,66,2459⟩,305712857088,223698864⟩
theorem free7 : TransitionSources.Free 2372 9 bank7 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 9 bank7) 2372 = 99364608278790 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 9 bank7) 2373 = 106126587103590 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank02.bank_214_297_66 2459, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank8 : P1_7.Bank := ⟨⟨253,351,78,2768⟩,503341383680,434522864⟩
theorem free8 : TransitionSources.Free 2372 12 bank8 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 12 bank8) 2372 = 183020167325541 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 12 bank8) 2373 = 196750878005214 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank02.bank_253_351_78 2768, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedTwoPrimary
end Pack_R6970Height2308SeedTwoPrimaryFree02

section Pack_R6970Height2308SeedTwoPrimaryFree03

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedTwoPrimary.BankRank03

private theorem pack_R6970Height2308SeedTwoPrimaryFree03_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedTwoPrimary.BankRank00.pack_R6970Height2308SeedTwoPrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_377_83 :
    P1_7_1.groupedPoleMoment 377 83 ≤ 573233613 :=
  _root_.PoleAffine6970.certified 377 83 573233613 (by decide) (by decide +kernel)

private theorem pole_383_86 :
    P1_7_1.groupedPoleMoment 383 86 ≤ 619714957 :=
  _root_.PoleAffine6970.certified 383 86 619714957 (by decide) (by decide +kernel)

private theorem pole_430_97 :
    P1_7_1.groupedPoleMoment 430 97 ≤ 985806433 :=
  _root_.PoleAffine6970.certified 430 97 985806433 (by decide) (by decide +kernel)

theorem bank_272_377_83 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨272,377,83,u⟩,619869372416,573233613⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree03_bank_checked 272 377 83 u 619869372416 573233613
    (by decide) (by decide) (by decide) (by decide) pole_377_83

theorem bank_310_430_97 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨310,430,97,u⟩,933129093120,985806433⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree03_bank_checked 310 430 97 u 933129093120 985806433
    (by decide) (by decide) (by decide) (by decide) pole_430_97

theorem bank_276_383_86 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨276,383,86,u⟩,657687052288,619714957⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree03_bank_checked 276 383 86 u 657687052288 619714957
    (by decide) (by decide) (by decide) (by decide) pole_383_86

end Research6970.Height2308.SeedTwoPrimary.BankRank03
namespace Research6970.Height2308.SeedTwoPrimary
open Research6969

abbrev bank9 : P1_7.Bank := ⟨⟨272,377,83,5630⟩,619869372416,573233613⟩
theorem free9 : TransitionSources.Free 2372 20 bank9 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bank9) 2372 = 883563063655656 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bank9) 2373 = 952575475831938 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank03.bank_272_377_83 5630, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank10 : P1_7.Bank := ⟨⟨310,430,97,3142⟩,933129093120,985806433⟩
theorem free10 : TransitionSources.Free 2372 16 bank10 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 16 bank10) 2372 = 385517810635216 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 16 bank10) 2373 = 417511180882362 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank03.bank_310_430_97 3142, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank11 : P1_7.Bank := ⟨⟨276,383,86,8410⟩,657687052288,619714957⟩
theorem free11 : TransitionSources.Free 2372 23 bank11 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 23 bank11) 2372 = 2090364737668012 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 23 bank11) 2373 = 2254239134093388 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank03.bank_276_383_86 8410, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedTwoPrimary
end Pack_R6970Height2308SeedTwoPrimaryFree03

section Pack_R6970Height2308SeedTwoPrimaryFree04

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedTwoPrimary.BankRank04

private theorem pack_R6970Height2308SeedTwoPrimaryFree04_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedTwoPrimary.BankRank00.pack_R6970Height2308SeedTwoPrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_538_121 :
    P1_7_1.groupedPoleMoment 538 121 ≤ 2400933278 :=
  _root_.PoleAffine6970.certified 538 121 2400933278 (by decide) (by decide +kernel)

private theorem pole_553_124 :
    P1_7_1.groupedPoleMoment 553 124 ≤ 2672787483 :=
  _root_.PoleAffine6970.certified 553 124 2672787483 (by decide) (by decide +kernel)

private theorem pole_724_162 :
    P1_7_1.groupedPoleMoment 724 162 ≤ 7812267014 :=
  _root_.PoleAffine6970.certified 724 162 7812267014 (by decide) (by decide +kernel)

theorem bank_388_538_121 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨388,538,121,u⟩,1819511357440,2400933278⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree04_bank_checked 388 538 121 u 1819511357440 2400933278
    (by decide) (by decide) (by decide) (by decide) pole_538_121

theorem bank_522_724_162 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨522,724,162,u⟩,4400964698112,7812267014⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree04_bank_checked 522 724 162 u 4400964698112 7812267014
    (by decide) (by decide) (by decide) (by decide) pole_724_162

theorem bank_399_553_124 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨399,553,124,u⟩,1972895744000,2672787483⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree04_bank_checked 399 553 124 u 1972895744000 2672787483
    (by decide) (by decide) (by decide) (by decide) pole_553_124

end Research6970.Height2308.SeedTwoPrimary.BankRank04
namespace Research6970.Height2308.SeedTwoPrimary
open Research6969

abbrev bank12 : P1_7.Bank := ⟨⟨388,538,121,3628⟩,1819511357440,2400933278⟩
theorem free12 : TransitionSources.Free 2372 21 bank12 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bank12) 2372 = 863621921716652 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bank12) 2373 = 944612315253708 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank04.bank_388_538_121 3628, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank13 : P1_7.Bank := ⟨⟨522,724,162,5849⟩,4400964698112,7812267014⟩
theorem free13 : TransitionSources.Free 2372 37 bank13 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 37 bank13) 2372 = 4558333768305525 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 37 bank13) 2373 = 5053995410396400 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank04.bank_522_724_162 5849, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank14 : P1_7.Bank := ⟨⟨399,553,124,9484⟩,1972895744000,2672787483⟩
theorem free14 : TransitionSources.Free 2372 36 bank14 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 36 bank14) 2372 = 6219282265445655 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 36 bank14) 2373 = 6816481750183770 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank04.bank_399_553_124 9484, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedTwoPrimary
end Pack_R6970Height2308SeedTwoPrimaryFree04

section Pack_R6970Height2308SeedTwoPrimaryFree05

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedTwoPrimary.BankRank05

private theorem pack_R6970Height2308SeedTwoPrimaryFree05_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedTwoPrimary.BankRank00.pack_R6970Height2308SeedTwoPrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_775_172 :
    P1_7_1.groupedPoleMoment 775 172 ≤ 10184948042 :=
  _root_.PoleAffine6970.certified 775 172 10184948042 (by decide) (by decide +kernel)

private theorem pole_1148_256 :
    P1_7_1.groupedPoleMoment 1148 256 ≤ 49047024630 :=
  _root_.PoleAffine6970.certified 1148 256 49047024630 (by decide) (by decide +kernel)

private theorem pole_1251_281 :
    P1_7_1.groupedPoleMoment 1251 281 ≤ 69511525887 :=
  _root_.PoleAffine6970.certified 1251 281 69511525887 (by decide) (by decide +kernel)

theorem bank_559_775_172 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨559,775,172,u⟩,5366645522432,10184948042⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree05_bank_checked 559 775 172 u 5366645522432 10184948042
    (by decide) (by decide) (by decide) (by decide) pole_775_172

theorem bank_902_1251_281 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨902,1251,281,u⟩,22686661345280,69511525887⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree05_bank_checked 902 1251 281 u 22686661345280 69511525887
    (by decide) (by decide) (by decide) (by decide) pole_1251_281

theorem bank_828_1148_256 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨828,1148,256,u⟩,17456501882880,49047024630⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree05_bank_checked 828 1148 256 u 17456501882880 49047024630
    (by decide) (by decide) (by decide) (by decide) pole_1148_256

end Research6970.Height2308.SeedTwoPrimary.BankRank05
namespace Research6970.Height2308.SeedTwoPrimary
open Research6969

abbrev bank15 : P1_7.Bank := ⟨⟨559,775,172,49578⟩,5366645522432,10184948042⟩
theorem free15 : TransitionSources.Free 2372 64 bank15 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 64 bank15) 2372 = 380400261772062308 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 64 bank15) 2373 = 423505968639250212 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank05.bank_559_775_172 49578, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank16 : P1_7.Bank := ⟨⟨902,1251,281,11420⟩,22686661345280,69511525887⟩
theorem free16 : TransitionSources.Free 2372 77 bank16 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 77 bank16) 2372 = 68626492397559207 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 77 bank16) 2373 = 78053530274077203 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank05.bank_902_1251_281 11420, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank17 : P1_7.Bank := ⟨⟨828,1148,256,167139⟩,17456501882880,49047024630⟩
theorem free17 : TransitionSources.Free 2372 103 bank17 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 103 bank17) 2372 = 11645014592525410740 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 103 bank17) 2373 = 13202086769629463140 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank05.bank_828_1148_256 167139, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedTwoPrimary
end Pack_R6970Height2308SeedTwoPrimaryFree05

section Pack_R6970Height2308SeedTwoPrimaryFree06

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedTwoPrimary.BankRank06

private theorem pack_R6970Height2308SeedTwoPrimaryFree06_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedTwoPrimary.BankRank00.pack_R6970Height2308SeedTwoPrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_380_79 :
    P1_7_1.groupedPoleMoment 380 79 ≤ 566001366 :=
  _root_.PoleAffine6970.certified 380 79 566001366 (by decide) (by decide +kernel)

private theorem pole_380_80 :
    P1_7_1.groupedPoleMoment 380 80 ≤ 571535615 :=
  _root_.PoleAffine6970.certified 380 80 571535615 (by decide) (by decide +kernel)

private theorem pole_388_83 :
    P1_7_1.groupedPoleMoment 388 83 ≤ 628633573 :=
  _root_.PoleAffine6970.certified 388 83 628633573 (by decide) (by decide +kernel)

theorem bank_273_380_79 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨273,380,79,u⟩,602113310720,566001366⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree06_bank_checked 273 380 79 u 602113310720 566001366
    (by decide) (by decide) (by decide) (by decide) pole_380_79

theorem bank_279_388_83 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨279,388,83,u⟩,656015360000,628633573⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree06_bank_checked 279 388 83 u 656015360000 628633573
    (by decide) (by decide) (by decide) (by decide) pole_388_83

theorem bank_273_380_80 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨273,380,80,u⟩,607870255104,571535615⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree06_bank_checked 273 380 80 u 607870255104 571535615
    (by decide) (by decide) (by decide) (by decide) pole_380_80

end Research6970.Height2308.SeedTwoPrimary.BankRank06
namespace Research6970.Height2308.SeedTwoPrimary
open Research6969

abbrev bank18 : P1_7.Bank := ⟨⟨273,380,79,46272⟩,602113310720,566001366⟩
theorem free18 : TransitionSources.Free 2372 25 bank18 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 25 bank18) 2372 = 62665967582422168 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 25 bank18) 2373 = 67263324960283372 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank06.bank_273_380_79 46272, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank19 : P1_7.Bank := ⟨⟨279,388,83,62695⟩,656015360000,628633573⟩
theorem free19 : TransitionSources.Free 2372 27 bank19 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 27 bank19) 2372 = 117894872380448248 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 27 bank19) 2373 = 126989867084648232 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank06.bank_279_388_83 62695, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank20 : P1_7.Bank := ⟨⟨273,380,80,29985⟩,607870255104,571535615⟩
theorem free20 : TransitionSources.Free 2372 25 bank20 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 25 bank20) 2372 = 26017498227343909 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 25 bank20) 2373 = 27960190619488149 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank06.bank_273_380_80 29985, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedTwoPrimary
end Pack_R6970Height2308SeedTwoPrimaryFree06

section Pack_R6970Height2308SeedTwoPrimaryFree07

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedTwoPrimary.BankRank07

private theorem pack_R6970Height2308SeedTwoPrimaryFree07_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedTwoPrimary.BankRank00.pack_R6970Height2308SeedTwoPrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_1781_395 :
    P1_7_1.groupedPoleMoment 1781 395 ≤ 282195384964 :=
  _root_.PoleAffine6970.certified 1781 395 282195384964 (by decide) (by decide +kernel)

theorem bank_1283_1781_395 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨1283,1781,395,u⟩,64607380045824,282195384964⟩ :=
  pack_R6970Height2308SeedTwoPrimaryFree07_bank_checked 1283 1781 395 u 64607380045824 282195384964
    (by decide) (by decide) (by decide) (by decide) pole_1781_395

end Research6970.Height2308.SeedTwoPrimary.BankRank07
namespace Research6970.Height2308.SeedTwoPrimary
open Research6969

abbrev bank21 : P1_7.Bank := ⟨⟨1283,1781,395,16994⟩,64607380045824,282195384964⟩
theorem free21 : TransitionSources.Free 2372 116 bank21 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 116 bank21) 2372 = 382771299435490680 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 116 bank21) 2373 = 441427985291517840 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedTwoPrimary.BankRank07.bank_1283_1781_395 16994, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedTwoPrimary
end Pack_R6970Height2308SeedTwoPrimaryFree07

end ZMerged_Bundle6970_ca24722f727e540c

section ZMerged_R6970Height2308SeedTwoPrimary
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedTwoPrimary
open Research6970.Height2313.Lower6960.Prefix6969Main
open _root_.Lower6960
open _root_.Research6969
open _root_.Research6969.PhysicalWindow

def head : Request :=
  ⟨_root_.Research6969.TransitionBanks.bank154 9716,12,3,2,436845,3⟩

private theorem headAt2308 : (Triangular head) 2372 2372 :=
  triangular_of_fast _ _ _ (by decide +kernel)
private theorem headAt2309 : (Triangular head) 2373 2373 :=
  triangular_of_fast _ _ _ (by decide +kernel)
private theorem headAt2310 : (Triangular head) 2374 2374 :=
  triangular_of_fast _ _ _ (by decide +kernel)
private theorem headAt2311 : (Triangular head) 2375 2375 :=
  triangular_of_fast _ _ _ (by decide +kernel)
private theorem headAt2312 : (Triangular head) 2376 2376 :=
  triangular_of_fast _ _ _ (by decide +kernel)
private theorem headAt2313 : (Triangular head) 2377 2377 :=
  triangular_of_fast _ _ _ (by decide +kernel)

private theorem headCover : (Cover (Triangular head) 2377 2372 [2372, 2373, 2374, 2375, 2376, 2377]) :=
  ⟨by decide, by decide, headAt2308, by decide, by decide, headAt2309, by decide, by decide, headAt2310, by decide, by decide, headAt2311, by decide, by decide, headAt2312, by decide, by decide, headAt2313, rfl⟩

def plan : Plan where
  last := 21
  reserve i := ![0, 1, 2, 3, 5, 9, 12, 9, 12, 20, 16, 23, 21, 37, 36, 64, 77, 103, 25, 27, 25, 116] i
  bank i := ![bank0, bank1, bank2, bank3, bank4, bank5, bank6, bank7, bank8, bank9, bank10, bank11, bank12, bank13, bank14, bank15, bank16, bank17, bank18, bank19, bank20, bank21] i
  head := head
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 14, 13]
  historyValues := [![14018, 177162, 826288, 4667203],
    ![23965/2, 313935/2, 710531, 4112297],
    ![17372/3, 680648/9, 630208, 3356224],
    ![3599, 365621/8, 3313612/9, 18470116/9],
    ![16211/9, 46629/2, 478339/2, 5067001/4],
    ![40369/50, 264266/25, 4781568/49, 3950248/7],
    ![86978/169, 1273094/169, 436734/5, 3950248/7],
    ![86978/169, 1273094/169, 436734/5, 3413092/7],
    ![86978/169, 1228408/169, 1943136/25, 26893888/81],
    ![86978/169, 1228408/169, 1943136/25, 26893888/81],
    ![86978/169, 1228408/169, 1943136/25, 26893888/81],
    ![233764/529, 1228408/169, 1943136/25, 26893888/81],
    ![233764/529, 1228408/169, 5352016/75, 2203103/8],
    ![233764/529, 15556157/2738, 8662359/169, 34210801/144],
    ![42665/108, 15556157/2738, 8662359/169, 34210801/144],
    ![588235/1922, 15556157/2738, 8662359/169, 34210801/144],
    ![588235/1922, 7007394/1369, 125825736/2809, 8151025/36],
    ![2809786/9801, 7007394/1369, 125825736/2809, 8151025/36],
    ![2809786/9801, 7007394/1369, 125825736/2809, 8151025/36],
    ![2809786/9801, 7007394/1369, 125825736/2809, 8151025/36],
    ![2809786/9801, 7007394/1369, 125825736/2809, 8151025/36],
    ![2809786/9801, 6726800/1369, 68453019/1600, 72199009/324]]

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 7, 6, 0, 1, 12, 11, 1, 0, 0, 0, 3, 0, 0, 0, 0, 4, 25, 23, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 37, 35] (by decide +kernel)


theorem sources (U : ℕ) (hU : 9716 ≤ U) :
    plan.Sources 2372 (Band.near).last (_root_.Research6969.TransitionBanks.bank154 U) 128595 2 2 308250 := by
  refine {
    free := ?_
    rank := _root_.Research6969.TransitionBanks.rank154 9716
    width := ?_
    reserve_fit := by decide
    narrow := by decide
    seed_small := by decide
    same_m := rfl
    same_ord := rfl
    same_slope := rfl
    seed_le := hU
    reserve_le := by decide
    level := by decide
    slope := by decide
    weight := by decide
    seed := by decide
    extra_fit := by decide
    degree := by decide
    physical := ⟨_, headCover⟩ }
  · intro i; fin_cases i
    · exact free0
    · exact free1
    · exact free2
    · exact free3
    · exact free4
    · exact free5
    · exact free6
    · exact free7
    · exact free8
    · exact free9
    · exact free10
    · exact free11
    · exact free12
    · exact free13
    · exact free14
    · exact free15
    · exact free16
    · exact free17
    · exact free18
    · exact free19
    · exact free20
    · exact free21
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3266691256554373/6194648735285248, 4594348983061954369380465/6357874940319421222617088, [383319372, 331706675, 208925266, 125071314, 72194820, 30797143, 26305018, 26305018, 45179075, 45179075, 45179075, 43765109, 62401398, 49282215, 80255229, 90645249, 136724321, 34658132, 50062690, 29988916, 121335945, 206818672], [896061, 1037528, 1786133, 3122138, 5552377, 13274148, 15573730, 15573730, 8986866, 8986866, 8986866, 9281271, 6451478, 8222726, 4968895, 4383349, 2842120, 11774107, 8087811, 13636838, 3226570, 1803455], ![109783487471040, 1635889404848, 186136804800, 4933489590], 204216557584680721⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i
    refine ⟨(bounds i).1, (bounds i).2, ?_⟩
    fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 35 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 41 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 41 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 25 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 22 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 31 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 22 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 36 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Research6970.Height2308.SeedTwoPrimary

end ZMerged_R6970Height2308SeedTwoPrimary
