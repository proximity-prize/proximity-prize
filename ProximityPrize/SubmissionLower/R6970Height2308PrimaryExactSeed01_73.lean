import ProximityPrize.SubmissionLower.Z6969Pack0642_73
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalGeometry_73
import ProximityPrize.SubmissionLower.R6970Height2313MainFast_73
import ProximityPrize.SubmissionLower.R6970ExactPrimaryBill_73

section ZMerged_Bundle6970_7770307a6db1e05b
section Pack_R6970Height2308SeedOnePrimaryFree00

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedOnePrimary

private theorem pack_R6970Height2308SeedOnePrimaryFree00_bank_checked (m b j u N P : ℕ)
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
  _root_.PoleAffine6970.certified 144 32 12729182 (by decide) (by decide +kernel)

private theorem pole_158_35 :
    P1_7_1.groupedPoleMoment 158 35 ≤ 18313194 :=
  _root_.PoleAffine6970.certified 158 35 18313194 (by decide) (by decide +kernel)

private theorem pole_172_38 :
    P1_7_1.groupedPoleMoment 172 38 ≤ 25559185 :=
  _root_.PoleAffine6970.certified 172 38 25559185 (by decide) (by decide +kernel)

theorem bank_104_144_32 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨104,144,32,u⟩,35837181952,12729182⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree00_bank_checked 104 144 32 u 35837181952 12729182
    (by decide) (by decide) (by decide) (by decide) pole_144_32

theorem bank_114_158_35 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨114,158,35,u⟩,46942126080,18313194⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree00_bank_checked 114 158 35 u 46942126080 18313194
    (by decide) (by decide) (by decide) (by decide) pole_158_35

theorem bank_124_172_38 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨124,172,38,u⟩,60131901440,25559185⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree00_bank_checked 124 172 38 u 60131901440 25559185
    (by decide) (by decide) (by decide) (by decide) pole_172_38

end Research6970.Height2308.SeedOnePrimary
namespace Research6970.Height2308.SeedOnePrimary
open Research6969

abbrev bank0 : P1_7.Bank := ⟨⟨104,144,32,1555⟩,35837181952,12729182⟩
theorem free0 : TransitionSources.Free 2372 0 bank0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 0 bank0) 2372 = 8214199858112 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 0 bank0) 2373 = 8585310463872 := by decide +kernel
  refine ⟨bank_104_144_32 1555, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank1 : P1_7.Bank := ⟨⟨114,158,35,1693⟩,46942126080,18313194⟩
theorem free1 : TransitionSources.Free 2372 1 bank1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 1 bank1) 2372 = 11867704458456 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 1 bank1) 2373 = 12429984124404 := by decide +kernel
  refine ⟨bank_114_158_35 1693, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank2 : P1_7.Bank := ⟨⟨124,172,38,1832⟩,60131901440,25559185⟩
theorem free2 : TransitionSources.Free 2372 2 bank2 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 2 bank2) 2372 = 16559309280813 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 2 bank2) 2373 = 17385173063622 := by decide +kernel
  refine ⟨bank_124_172_38 1832, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedOnePrimary
end Pack_R6970Height2308SeedOnePrimaryFree00

section Pack_R6970Height2308SeedOnePrimaryFree01

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedOnePrimary

private theorem pack_R6970Height2308SeedOnePrimaryFree01_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedOnePrimary.pack_R6970Height2308SeedOnePrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_186_41 :
    P1_7_1.groupedPoleMoment 186 41 ≤ 34768135 :=
  _root_.PoleAffine6970.certified 186 41 34768135 (by decide) (by decide +kernel)

private theorem pole_198_44 :
    P1_7_1.groupedPoleMoment 198 44 ≤ 44802338 :=
  _root_.PoleAffine6970.certified 198 44 44802338 (by decide) (by decide +kernel)

private theorem pole_215_47 :
    P1_7_1.groupedPoleMoment 215 47 ≤ 61311840 :=
  _root_.PoleAffine6970.certified 215 47 61311840 (by decide) (by decide +kernel)

theorem bank_134_186_41 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨134,186,41,u⟩,75585814528,34768135⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree01_bank_checked 134 186 41 u 75585814528 34768135
    (by decide) (by decide) (by decide) (by decide) pole_186_41

theorem bank_143_198_44 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨143,198,44,u⟩,92044001280,44802338⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree01_bank_checked 143 198 44 u 92044001280 44802338
    (by decide) (by decide) (by decide) (by decide) pole_198_44

theorem bank_155_215_47 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨155,215,47,u⟩,115657932800,61311840⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree01_bank_checked 155 215 47 u 115657932800 61311840
    (by decide) (by decide) (by decide) (by decide) pole_215_47

end Research6970.Height2308.SeedOnePrimary
namespace Research6970.Height2308.SeedOnePrimary
open Research6969

abbrev bank3 : P1_7.Bank := ⟨⟨134,186,41,1974⟩,75585814528,34768135⟩
theorem free3 : TransitionSources.Free 2372 3 bank3 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 3 bank3) 2372 = 22863252002800 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 3 bank3) 2373 = 24046916748750 := by decide +kernel
  refine ⟨bank_134_186_41 1974, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank4 : P1_7.Bank := ⟨⟨143,198,44,2135⟩,92044001280,44802338⟩
theorem free4 : TransitionSources.Free 2372 4 bank4 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 4 bank4) 2372 = 30652324366728 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 4 bank4) 2373 = 32306489377452 := by decide +kernel
  refine ⟨bank_143_198_44 2135, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank5 : P1_7.Bank := ⟨⟨155,215,47,2251⟩,115657932800,61311840⟩
theorem free5 : TransitionSources.Free 2372 5 bank5 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bank5) 2372 = 40321248217056 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bank5) 2373 = 42594317064288 := by decide +kernel
  refine ⟨bank_155_215_47 2251, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedOnePrimary
end Pack_R6970Height2308SeedOnePrimaryFree01

section Pack_R6970Height2308SeedOnePrimaryFree02

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedOnePrimary

private theorem pack_R6970Height2308SeedOnePrimaryFree02_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedOnePrimary.pack_R6970Height2308SeedOnePrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_247_55 :
    P1_7_1.groupedPoleMoment 247 55 ≤ 107778015 :=
  _root_.PoleAffine6970.certified 247 55 107778015 (by decide) (by decide +kernel)

private theorem pole_285_64 :
    P1_7_1.groupedPoleMoment 285 64 ≤ 191426557 :=
  _root_.PoleAffine6970.certified 285 64 191426557 (by decide) (by decide +kernel)

private theorem pole_373_84 :
    P1_7_1.groupedPoleMoment 373 84 ≤ 559058208 :=
  _root_.PoleAffine6970.certified 373 84 559058208 (by decide) (by decide +kernel)

theorem bank_178_247_55 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨178,247,55,u⟩,176946151424,107778015⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree02_bank_checked 178 247 55 u 176946151424 107778015
    (by decide) (by decide) (by decide) (by decide) pole_247_55

theorem bank_206_285_64 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨206,285,64,u⟩,274418892800,191426557⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree02_bank_checked 206 285 64 u 274418892800 191426557
    (by decide) (by decide) (by decide) (by decide) pole_285_64

theorem bank_269_373_84 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨269,373,84,u⟩,610154577920,559058208⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree02_bank_checked 269 373 84 u 610154577920 559058208
    (by decide) (by decide) (by decide) (by decide) pole_373_84

end Research6970.Height2308.SeedOnePrimary
namespace Research6970.Height2308.SeedOnePrimary
open Research6969

abbrev bank6 : P1_7.Bank := ⟨⟨178,247,55,2421⟩,176946151424,107778015⟩
theorem free6 : TransitionSources.Free 2372 7 bank6 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 7 bank6) 2372 = 64400499150652 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 7 bank6) 2373 = 68322571617720 := by decide +kernel
  refine ⟨bank_178_247_55 2421, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank7 : P1_7.Bank := ⟨⟨206,285,64,2879⟩,274418892800,191426557⟩
theorem free7 : TransitionSources.Free 2372 10 bank7 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 10 bank7) 2372 = 124894539329760 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 10 bank7) 2373 = 133230887346240 := by decide +kernel
  refine ⟨bank_206_285_64 2879, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank8 : P1_7.Bank := ⟨⟨269,373,84,3612⟩,610154577920,559058208⟩
theorem free8 : TransitionSources.Free 2372 16 bank8 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 16 bank8) 2372 = 365122616696389 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 16 bank8) 2373 = 393249885859656 := by decide +kernel
  refine ⟨bank_269_373_84 3612, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedOnePrimary
end Pack_R6970Height2308SeedOnePrimaryFree02

section Pack_R6970Height2308SeedOnePrimaryFree03

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedOnePrimary

private theorem pack_R6970Height2308SeedOnePrimaryFree03_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedOnePrimary.pack_R6970Height2308SeedOnePrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_395_87 :
    P1_7_1.groupedPoleMoment 395 87 ≤ 690338549 :=
  _root_.PoleAffine6970.certified 395 87 690338549 (by decide) (by decide +kernel)

private theorem pole_517_117 :
    P1_7_1.groupedPoleMoment 517 117 ≤ 2058521540 :=
  _root_.PoleAffine6970.certified 517 117 2058521540 (by decide) (by decide +kernel)

private theorem pole_527_118 :
    P1_7_1.groupedPoleMoment 527 118 ≤ 2203657519 :=
  _root_.PoleAffine6970.certified 527 118 2203657519 (by decide) (by decide +kernel)

theorem bank_285_395_87 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨285,395,87,u⟩,712706621440,690338549⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree03_bank_checked 285 395 87 u 712706621440 690338549
    (by decide) (by decide) (by decide) (by decide) pole_395_87

theorem bank_373_517_117 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨373,517,117,u⟩,1624384208896,2058521540⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree03_bank_checked 373 517 117 u 1624384208896 2058521540
    (by decide) (by decide) (by decide) (by decide) pole_517_117

theorem bank_380_527_118 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨380,527,118,u⟩,1704221474816,2203657519⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree03_bank_checked 380 527 118 u 1704221474816 2203657519
    (by decide) (by decide) (by decide) (by decide) pole_527_118

end Research6970.Height2308.SeedOnePrimary
namespace Research6970.Height2308.SeedOnePrimary
open Research6969

abbrev bank9 : P1_7.Bank := ⟨⟨285,395,87,5551⟩,712706621440,690338549⟩
theorem free9 : TransitionSources.Free 2372 21 bank9 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bank9) 2372 = 956584850916224 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bank9) 2373 = 1033238601975840 := by decide +kernel
  refine ⟨bank_285_395_87 5551, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank10 : P1_7.Bank := ⟨⟨373,517,117,3694⟩,1624384208896,2058521540⟩
theorem free10 : TransitionSources.Free 2372 21 bank10 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bank10) 2372 = 818317735221200 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bank10) 2373 = 893624432096760 := by decide +kernel
  refine ⟨bank_373_517_117 3694, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank11 : P1_7.Bank := ⟨⟨380,527,118,7501⟩,1704221474816,2203657519⟩
theorem free11 : TransitionSources.Free 2372 32 bank11 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 32 bank11) 2372 = 3471413998041682 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 32 bank11) 2373 = 3796071746426883 := by decide +kernel
  refine ⟨bank_380_527_118 7501, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedOnePrimary
end Pack_R6970Height2308SeedOnePrimaryFree03

section Pack_R6970Height2308SeedOnePrimaryFree04

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedOnePrimary

private theorem pack_R6970Height2308SeedOnePrimaryFree04_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedOnePrimary.pack_R6970Height2308SeedOnePrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_642_142 :
    P1_7_1.groupedPoleMoment 642 142 ≤ 4794203956 :=
  _root_.PoleAffine6970.certified 642 142 4794203956 (by decide) (by decide +kernel)

private theorem pole_875_196 :
    P1_7_1.groupedPoleMoment 875 196 ≤ 16648066377 :=
  _root_.PoleAffine6970.certified 875 196 16648066377 (by decide) (by decide +kernel)

private theorem pole_1450_323 :
    P1_7_1.groupedPoleMoment 1450 323 ≤ 124538640464 :=
  _root_.PoleAffine6970.certified 1450 323 124538640464 (by decide) (by decide +kernel)

theorem bank_463_642_142 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨463,642,142,u⟩,3047210090496,4794203956⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree04_bank_checked 463 642 142 u 3047210090496 4794203956
    (by decide) (by decide) (by decide) (by decide) pole_642_142

theorem bank_631_875_196 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨631,875,196,u⟩,7766805577728,16648066377⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree04_bank_checked 631 875 196 u 7766805577728 16648066377
    (by decide) (by decide) (by decide) (by decide) pole_875_196

theorem bank_1045_1450_323 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨1045,1450,323,u⟩,35043840884736,124538640464⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree04_bank_checked 1045 1450 323 u 35043840884736 124538640464
    (by decide) (by decide) (by decide) (by decide) pole_1450_323

end Research6970.Height2308.SeedOnePrimary
namespace Research6970.Height2308.SeedOnePrimary
open Research6969

abbrev bank12 : P1_7.Bank := ⟨⟨463,642,142,39647⟩,3047210090496,4794203956⟩
theorem free12 : TransitionSources.Free 2372 51 bank12 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 51 bank12) 2372 = 153494036570669088 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 51 bank12) 2373 = 169380375484531008 := by decide +kernel
  refine ⟨bank_463_642_142 39647, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank13 : P1_7.Bank := ⟨⟨631,875,196,7832⟩,7766805577728,16648066377⟩
theorem free13 : TransitionSources.Free 2372 50 bank13 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 50 bank13) 2372 = 12986763726475224 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 50 bank13) 2373 = 14533692323225502 := by decide +kernel
  refine ⟨bank_631_875_196 7832, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank14 : P1_7.Bank := ⟨⟨1045,1450,323,13037⟩,35043840884736,124538640464⟩
theorem free14 : TransitionSources.Free 2372 90 bank14 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 90 bank14) 2372 = 130923868467912594 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 90 bank14) 2373 = 149778416123913906 := by decide +kernel
  refine ⟨bank_1045_1450_323 13037, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedOnePrimary
end Pack_R6970Height2308SeedOnePrimaryFree04

section Pack_R6970Height2308SeedOnePrimaryFree05

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedOnePrimary

private theorem pack_R6970Height2308SeedOnePrimaryFree05_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.SeedOnePrimary.pack_R6970Height2308SeedOnePrimaryFree00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_210_41 :
    P1_7_1.groupedPoleMoment 210 41 ≤ 51220963 :=
  _root_.PoleAffine6970.certified 210 41 51220963 (by decide) (by decide +kernel)

private theorem pole_1149_254 :
    P1_7_1.groupedPoleMoment 1149 254 ≤ 48886547370 :=
  _root_.PoleAffine6970.certified 1149 254 48886547370 (by decide) (by decide +kernel)

private theorem pole_1169_258 :
    P1_7_1.groupedPoleMoment 1169 258 ≤ 52307500448 :=
  _root_.PoleAffine6970.certified 1169 258 52307500448 (by decide) (by decide +kernel)

theorem bank_842_1169_258 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨842,1169,258,u⟩,18230973300736,52307500448⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree05_bank_checked 842 1169 258 u 18230973300736 52307500448
    (by decide) (by decide) (by decide) (by decide) pole_1169_258

theorem bank_828_1149_254 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨828,1149,254,u⟩,17353252536320,48886547370⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree05_bank_checked 828 1149 254 u 17353252536320 48886547370
    (by decide) (by decide) (by decide) (by decide) pole_1149_254

theorem bank_151_210_41 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨151,210,41,u⟩,98514239488,51220963⟩ :=
  pack_R6970Height2308SeedOnePrimaryFree05_bank_checked 151 210 41 u 98514239488 51220963
    (by decide) (by decide) (by decide) (by decide) pole_210_41

end Research6970.Height2308.SeedOnePrimary
namespace Research6970.Height2308.SeedOnePrimary
open Research6969

abbrev bank15 : P1_7.Bank := ⟨⟨842,1169,258,97723⟩,18230973300736,52307500448⟩
theorem free15 : TransitionSources.Free 2372 103 bank15 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 103 bank15) 2372 = 4189345405297653062 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 103 bank15) 2373 = 4746001797789394758 := by decide +kernel
  refine ⟨bank_842_1169_258 97723, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank16 : P1_7.Bank := ⟨⟨828,1149,254,184588⟩,17353252536320,48886547370⟩
theorem free16 : TransitionSources.Free 2372 103 bank16 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 103 bank16) 2372 = 14251068577357868355 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 103 bank16) 2373 = 16141172318729820495 := by decide +kernel
  refine ⟨bank_828_1149_254 184588, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bank17 : P1_7.Bank := ⟨⟨151,210,41,4495⟩,98514239488,51220963⟩
theorem free17 : TransitionSources.Free 2372 5 bank17 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bank17) 2372 = 159391854770776 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bank17) 2373 = 167413143840600 := by decide +kernel
  refine ⟨bank_151_210_41 4495, by decide, by decide,
    by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.SeedOnePrimary
end Pack_R6970Height2308SeedOnePrimaryFree05

end ZMerged_Bundle6970_7770307a6db1e05b

section ZMerged_R6970Height2308SeedOnePrimary
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedOnePrimary
open Research6970.Height2313.Lower6960.Prefix6969Main
open _root_.Lower6960
open _root_.Research6969
open _root_.Research6969.PhysicalWindow

def head : Request :=
  ⟨_root_.Research6969.TransitionBanks.bank154 9838,12,3,2,436852,2⟩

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
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 21, 32, 51, 50, 90, 103, 103, 5] i
  bank i := ![bank0, bank1, bank2, bank3, bank4, bank5, bank6, bank7, bank8, bank9, bank10, bank11, bank12, bank13, bank14, bank15, bank16, bank17] i
  head := head
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14235, 177506, 825552, 4513999],
    ![23965/2, 158035, 715350, 8327867/2],
    ![17372/3, 228428/3, 630208, 3356224],
    ![28151/8, 369469/8, 372644, 6473404/3],
    ![60148/25, 795822/25, 224759, 10502065/8],
    ![16211/9, 211264/9, 224759, 5067001/4],
    ![18775/16, 238165/16, 132886, 1323211/2],
    ![86978/121, 1119062/121, 820515/8, 8288641/16],
    ![86978/121, 1119062/121, 3229019/36, 1480619/3],
    ![64151/121, 3915559/484, 5447588/75, 109221476/225],
    ![64151/121, 1828895/242, 15876028/225, 9085393/32],
    ![240939/512, 3654081/512, 7906054/121, 9085393/32],
    ![588122/1875, 3654081/512, 7906054/121, 9085393/32],
    ![588122/1875, 13038752/2401, 58618216/1225, 958441/4],
    ![588122/1875, 188840888/37845, 42576912/961, 448903021/2048],
    ![210851/726, 188840888/37845, 42576912/961, 448903021/2048],
    ![5606713/19602, 188840888/37845, 42576912/961, 448903021/2048],
    ![5606713/19602, 188840888/37845, 42576912/961, 448903021/2048]]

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 5, 5, 0, 0, 7, 7, 0, 0, 7, 6, 1, 1, 10, 0, 2, 0, 0, 0, 0, 2, 16, 15, 0, 4, 29, 27, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)


theorem sources (U : ℕ) (hU : 9838 ≤ U) :
    plan.Sources 2372 (Band.near).last (_root_.Research6969.TransitionBanks.bank154 U) 128595 2 1 308257 := by
  refine {
    free := ?_
    rank := _root_.Research6969.TransitionBanks.rank154 9838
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
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨360969211098403/689630775083008, 484849945960485586581989/709176585499974654492672, [387246382, 334630405, 209941824, 125770715, 81041865, 70060669, 43095857, 60150646, 55775050, 44867785, 65281902, 80273560, 73959665, 101428609, 114937938, 137895240, 26305018, 208090159], [885297, 1029515, 1777774, 3102585, 4920738, 5722015, 9431079, 6702492, 7240897, 9051029, 6156194, 4967629, 5412094, 3894852, 3407035, 2816444, 15573730, 1793000], ![110458418200380, 1634518429976, 187537526400, 4631903640], 206703154155816394⟩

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
    · exact Pricing.height_from_critical Band.near _ 13 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 25 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 18 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 19 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 41 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Research6970.Height2308.SeedOnePrimary

end ZMerged_R6970Height2308SeedOnePrimary

section ZMerged_R6970Height2308PrimaryExactSeed01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed01

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2308.SeedOnePrimary (plan price)

private def prepared : Frame :=
  ⟨34982592512/179701,128696/46253,177506,825552,
    [(177506,241831873850),
    (158035,0),
    (228428/3,0),
    (369469/8,0),
    (795822/25,0),
    (211264/9,0),
    (238165/16,0),
    (1119062/121,0),
    (1119062/121,0),
    (3915559/484,0),
    (1828895/242,57761150878),
    (3654081/512,90657294715),
    (3654081/512,821276965),
    (13038752/2401,304571439750),
    (188840888/37845,190843754555),
    (188840888/37845,297498450199),
    (188840888/37845,0),
    (188840888/37845,451143101244)],
    [(825552,65831884940),
    (715350,0),
    (630208,0),
    (372644,0),
    (224759,0),
    (224759,0),
    (132886,0),
    (820515/8,0),
    (3229019/36,0),
    (5447588/75,0),
    (15876028/225,0),
    (7906054/121,0),
    (7906054/121,0),
    (58618216/1225,54868159770),
    (42576912/961,35615550970),
    (42576912/961,31221930720),
    (42576912/961,0),
    (42576912/961,0)]⟩

private def first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def rest : List Vertex :=
  [
   ⟨952682984/1225,413153154/2401,33611700922248773163101672/71272916276975⟩,
   ⟨750778560/961,413153154/2401,1299600488377794881558269992/2739730901686919⟩,
   ⟨825552,413153154/2401,1450696896064437377808936/2850916651079⟩]

private def limit : ℚ := 17219574785555728339011665786054626592441/156126743520475036041040

def lossCap : ℕ := 199124783165466039

private theorem checked' : ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 200910400829768872 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed01

end ZMerged_R6970Height2308PrimaryExactSeed01
