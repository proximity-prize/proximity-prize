import ProximityPrize.SubmissionLower.Band78A1_Helper5
import ProximityPrize.SubmissionLower.Z6969Pack0590

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Koala6978.Band78A1.WideData

open _root_.Lower6960 _root_.Research6969
open _root_.Research6969.TransitionBanks
open Koala6978.Band78A1.Banks
open Koala6978.Band78A1.Helper5 (helperBank helperReserve)
open K1 (p)
open K1_14 (Shape)
open Lower6960.HelperSource
open HelperPrefix (timesShape)
open P1_7_4 (ODEGuard)

abbrev count : ℕ := 25
abbrev firstHeight : ℕ := 2381
abbrev lastHeight : ℕ := 2384
abbrev agreement : ℕ := 179623

abbrev bankwideFree0 : P1_7.Bank := bankR_121_168_37 1808
theorem wideFree0 : Research6969.TransitionSources.Free 2381 0 bankwideFree0 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2381 = 11126590983045 := _root_.ZVol.value_ofFast _ 179623 2381 11126590983045 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2382 = 11911872673125 := _root_.ZVol.value_ofFast _ 179623 2382 11911872673125 (by decide +kernel)
  refine ⟨bankR_121_168_37_ok 1808, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree1 : P1_7.Bank := bankR_131_182_40 2014
theorem wideFree1 : Research6969.TransitionSources.Free 2381 1 bankwideFree1 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2381 = 16350118976490 := _root_.ZVol.value_ofFast _ 179623 2381 16350118976490 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2382 = 17559830412540 := _root_.ZVol.value_ofFast _ 179623 2382 17559830412540 (by decide +kernel)
  refine ⟨bankR_131_182_40_ok 2014, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree2 : P1_7.Bank := bankR_148_205_44 1844
theorem wideFree2 : Research6969.TransitionSources.Free 2381 1 bankwideFree2 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree2) 2381 = 16886691710730 := _root_.ZVol.value_ofFast _ 179623 2381 16886691710730 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree2) 2382 = 18267664965435 := _root_.ZVol.value_ofFast _ 179623 2382 18267664965435 (by decide +kernel)
  refine ⟨bankR_148_205_44_ok 1844, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree3 : P1_7.Bank := bankR_139_193_43 2248
theorem wideFree3 : Research6969.TransitionSources.Free 2381 2 bankwideFree3 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree3) 2381 = 23158539170364 := _root_.ZVol.value_ofFast _ 179623 2381 23158539170364 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree3) 2382 = 24949863973008 := _root_.ZVol.value_ofFast _ 179623 2382 24949863973008 (by decide +kernel)
  refine ⟨bankR_139_193_43_ok 2248, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree4 : P1_7.Bank := bankR_198_275_61 2372
theorem wideFree4 : Research6969.TransitionSources.Free 2381 5 bankwideFree4 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 5 bankwideFree4) 2381 = 52579243012065 := _root_.ZVol.value_ofFast _ 179623 2381 52579243012065 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 5 bankwideFree4) 2382 = 57890502651261 := _root_.ZVol.value_ofFast _ 179623 2382 57890502651261 (by decide +kernel)
  refine ⟨bankR_198_275_61_ok 2372, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree5 : P1_7.Bank := bankR_169_235_52 2880
theorem wideFree5 : Research6969.TransitionSources.Free 2381 5 bankwideFree5 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 5 bankwideFree5) 2381 = 55997798913964 := _root_.ZVol.value_ofFast _ 179623 2381 55997798913964 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 5 bankwideFree5) 2382 = 61032657135576 := _root_.ZVol.value_ofFast _ 179623 2382 61032657135576 (by decide +kernel)
  refine ⟨bankR_169_235_52_ok 2880, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree6 : P1_7.Bank := bankR_271_376_85 2328
theorem wideFree6 : Research6969.TransitionSources.Free 2381 6 bankwideFree6 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree6) 2381 = 95114791211219 := _root_.ZVol.value_ofFast _ 179623 2381 95114791211219 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree6) 2382 = 107742547966383 := _root_.ZVol.value_ofFast _ 179623 2382 107742547966383 (by decide +kernel)
  refine ⟨bankR_271_376_85_ok 2328, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree7 : P1_7.Bank := bankR_217_301_68 2460
theorem wideFree7 : Research6969.TransitionSources.Free 2381 6 bankwideFree7 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree7) 2381 = 68238368293678 := _root_.ZVol.value_ofFast _ 179623 2381 68238368293678 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree7) 2382 = 75732355084467 := _root_.ZVol.value_ofFast _ 179623 2382 75732355084467 (by decide +kernel)
  refine ⟨bankR_217_301_68_ok 2460, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree8 : P1_7.Bank := bankR_99_137_30 7726
theorem wideFree8 : Research6969.TransitionSources.Free 2381 1 bankwideFree8 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree8) 2381 = 133921937181110 := _root_.ZVol.value_ofFast _ 179623 2381 133921937181110 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree8) 2382 = 142149607357956 := _root_.ZVol.value_ofFast _ 179623 2382 142149607357956 (by decide +kernel)
  refine ⟨bankR_99_137_30_ok 7726, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree9 : P1_7.Bank := bankR_166_230_51 3722
theorem wideFree9 : Research6969.TransitionSources.Free 2381 6 bankwideFree9 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree9) 2381 = 88115521863966 := _root_.ZVol.value_ofFast _ 179623 2381 88115521863966 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree9) 2382 = 96046514103012 := _root_.ZVol.value_ofFast _ 179623 2382 96046514103012 (by decide +kernel)
  refine ⟨bankR_166_230_51_ok 3722, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree10 : P1_7.Bank := bankR_261_362_81 3732
theorem wideFree10 : Research6969.TransitionSources.Free 2381 12 bankwideFree10 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 12 bankwideFree10) 2381 = 219981760140245 := _root_.ZVol.value_ofFast _ 179623 2381 219981760140245 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 12 bankwideFree10) 2382 = 248803239123057 := _root_.ZVol.value_ofFast _ 179623 2382 248803239123057 (by decide +kernel)
  refine ⟨bankR_261_362_81_ok 3732, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree11 : P1_7.Bank := bankR_106_147_33 10018
theorem wideFree11 : Research6969.TransitionSources.Free 2381 2 bankwideFree11 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree11) 2381 = 267064950970696 := _root_.ZVol.value_ofFast _ 179623 2381 267064950970696 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree11) 2382 = 284152883011122 := _root_.ZVol.value_ofFast _ 179623 2382 284152883011122 (by decide +kernel)
  refine ⟨bankR_106_147_33_ok 10018, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree12 : P1_7.Bank := bankR_205_285_64 4614
theorem wideFree12 : Research6969.TransitionSources.Free 2381 10 bankwideFree12 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree12) 2381 = 213398647632690 := _root_.ZVol.value_ofFast _ 179623 2381 213398647632690 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree12) 2382 = 235865838038480 := _root_.ZVol.value_ofFast _ 179623 2382 235865838038480 (by decide +kernel)
  refine ⟨bankR_205_285_64_ok 4614, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree13 : P1_7.Bank := bankR_293_406_92 3350
theorem wideFree13 : Research6969.TransitionSources.Free 2381 12 bankwideFree13 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 12 bankwideFree13) 2381 = 224920848244740 := _root_.ZVol.value_ofFast _ 179623 2381 224920848244740 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 12 bankwideFree13) 2382 = 257545830982320 := _root_.ZVol.value_ofFast _ 179623 2382 257545830982320 (by decide +kernel)
  refine ⟨bankR_293_406_92_ok 3350, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree14 : P1_7.Bank := bankR_176_244_52 1928
theorem wideFree14 : Research6969.TransitionSources.Free 2381 2 bankwideFree14 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree14) 2381 = 26206248652392 := _root_.ZVol.value_ofFast _ 179623 2381 26206248652392 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree14) 2382 = 28642057962804 := _root_.ZVol.value_ofFast _ 179623 2382 28642057962804 (by decide +kernel)
  refine ⟨bankR_176_244_52_ok 1928, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree15 : P1_7.Bank := bankR_372_516_116 3300
theorem wideFree15 : Research6969.TransitionSources.Free 2381 13 bankwideFree15 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 13 bankwideFree15) 2381 = 367297677153650 := _root_.ZVol.value_ofFast _ 179623 2381 367297677153650 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 13 bankwideFree15) 2382 = 429906054761268 := _root_.ZVol.value_ofFast _ 179623 2382 429906054761268 (by decide +kernel)
  refine ⟨bankR_372_516_116_ok 3300, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree16 : P1_7.Bank := bankR_207_287_65 5554
theorem wideFree16 : Research6969.TransitionSources.Free 2381 11 bankwideFree16 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 11 bankwideFree16) 2381 = 312307785064770 := _root_.ZVol.value_ofFast _ 179623 2381 312307785064770 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 11 bankwideFree16) 2382 = 345768230518920 := _root_.ZVol.value_ofFast _ 179623 2382 345768230518920 (by decide +kernel)
  refine ⟨bankR_207_287_65_ok 5554, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree17 : P1_7.Bank := bankR_417_578_131 4204
theorem wideFree17 : Research6969.TransitionSources.Free 2381 19 bankwideFree17 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 19 bankwideFree17) 2381 = 717963035768710 := _root_.ZVol.value_ofFast _ 179623 2381 717963035768710 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 19 bankwideFree17) 2382 = 860164911395850 := _root_.ZVol.value_ofFast _ 179623 2382 860164911395850 (by decide +kernel)
  refine ⟨bankR_417_578_131_ok 4204, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree18 : P1_7.Bank := bankR_243_337_74 5800
theorem wideFree18 : Research6969.TransitionSources.Free 2381 14 bankwideFree18 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree18) 2381 = 451809814669092 := _root_.ZVol.value_ofFast _ 179623 2381 451809814669092 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree18) 2382 = 507670479093474 := _root_.ZVol.value_ofFast _ 179623 2382 507670479093474 (by decide +kernel)
  refine ⟨bankR_243_337_74_ok 5800, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree19 : P1_7.Bank := bankR_248_344_73 1940
theorem wideFree19 : Research6969.TransitionSources.Free 2381 2 bankwideFree19 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree19) 2381 = 56825990650818 := _root_.ZVol.value_ofFast _ 179623 2381 56825990650818 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree19) 2382 = 63305060611260 := _root_.ZVol.value_ofFast _ 179623 2382 63305060611260 (by decide +kernel)
  refine ⟨bankR_248_344_73_ok 1940, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree20 : P1_7.Bank := bankR_622_863_194 8028
theorem wideFree20 : Research6969.TransitionSources.Free 2381 41 bankwideFree20 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 41 bankwideFree20) 2381 = 5767694326118347 := _root_.ZVol.value_ofFast _ 179623 2381 5767694326118347 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 41 bankwideFree20) 2382 = 7422971700208134 := _root_.ZVol.value_ofFast _ 179623 2382 7422971700208134 (by decide +kernel)
  refine ⟨bankR_622_863_194_ok 8028, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree21 : P1_7.Bank := bankR_439_610_134 34566
theorem wideFree21 : Research6969.TransitionSources.Free 2381 41 bankwideFree21 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 41 bankwideFree21) 2381 = 53175224499831954 := _root_.ZVol.value_ofFast _ 179623 2381 53175224499831954 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 41 bankwideFree21) 2382 = 64099580037340068 := _root_.ZVol.value_ofFast _ 179623 2382 64099580037340068 (by decide +kernel)
  refine ⟨bankR_439_610_134_ok 34566, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree22 : P1_7.Bank := bankR_788_1093_240 46314
theorem wideFree22 : Research6969.TransitionSources.Free 2381 80 bankwideFree22 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 80 bankwideFree22) 2381 = 300209783525050970 := _root_.ZVol.value_ofFast _ 179623 2381 300209783525050970 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 80 bankwideFree22) 2382 = 408308104081601670 := _root_.ZVol.value_ofFast _ 179623 2382 408308104081601670 (by decide +kernel)
  refine ⟨bankR_788_1093_240_ok 46314, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree23 : P1_7.Bank := bankR_2710_3759_848 45726
theorem wideFree23 : Research6969.TransitionSources.Free 2381 242 bankwideFree23 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 242 bankwideFree23) 2381 = 3394960752882230136 := _root_.ZVol.value_ofFast _ 179623 2381 3394960752882230136 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 242 bankwideFree23) 2382 = 7610655976538168400 := _root_.ZVol.value_ofFast _ 179623 2382 7610655976538168400 (by decide +kernel)
  refine ⟨bankR_2710_3759_848_ok 45726, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree24 : P1_7.Bank := bankR_2135_2961_660 171160
theorem wideFree24 : Research6969.TransitionSources.Free 2381 242 bankwideFree24 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 242 bankwideFree24) 2381 = 28462566629335188104 := _root_.ZVol.value_ofFast _ 179623 2381 28462566629335188104 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 242 bankwideFree24) 2382 = 57146555499157705479 := _root_.ZVol.value_ofFast _ 179623 2382 57146555499157705479 (by decide +kernel)
  refine ⟨bankR_2135_2961_660_ok 171160, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

def bank (i : Fin count) : P1_7.Bank :=
  match i.val with
  | 0 => bankwideFree0
  | 1 => bankwideFree1
  | 2 => bankwideFree2
  | 3 => bankwideFree3
  | 4 => bankwideFree4
  | 5 => bankwideFree5
  | 6 => bankwideFree6
  | 7 => bankwideFree7
  | 8 => bankwideFree8
  | 9 => bankwideFree9
  | 10 => bankwideFree10
  | 11 => bankwideFree11
  | 12 => bankwideFree12
  | 13 => bankwideFree13
  | 14 => bankwideFree14
  | 15 => bankwideFree15
  | 16 => bankwideFree16
  | 17 => bankwideFree17
  | 18 => bankwideFree18
  | 19 => bankwideFree19
  | 20 => bankwideFree20
  | 21 => bankwideFree21
  | 22 => bankwideFree22
  | 23 => bankwideFree23
  | 24 => bankwideFree24
  | _ => bankwideFree0

def freeShape (i : Fin count) : Shape := (bank i).shape

def reserve (i : Fin count) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 5
  | 5 => 5
  | 6 => 6
  | 7 => 6
  | 8 => 1
  | 9 => 6
  | 10 => 12
  | 11 => 2
  | 12 => 10
  | 13 => 12
  | 14 => 2
  | 15 => 13
  | 16 => 11
  | 17 => 19
  | 18 => 14
  | 19 => 2
  | 20 => 41
  | 21 => 41
  | 22 => 80
  | 23 => 242
  | 24 => 242
  | _ => 0

def copies (i : Fin count) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 2
  | 11 => 1
  | 12 => 1
  | 13 => 2
  | 14 => 1
  | 15 => 3
  | 16 => 3
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 2
  | 21 => 2
  | 22 => 1
  | 23 => 3
  | 24 => 3
  | _ => 1

def helperIdx (i : Fin count) : Fin 5 :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨1, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨2, by decide⟩
  | 8 => ⟨1, by decide⟩
  | 9 => ⟨2, by decide⟩
  | 10 => ⟨2, by decide⟩
  | 11 => ⟨1, by decide⟩
  | 12 => ⟨3, by decide⟩
  | 13 => ⟨2, by decide⟩
  | 14 => ⟨1, by decide⟩
  | 15 => ⟨2, by decide⟩
  | 16 => ⟨2, by decide⟩
  | 17 => ⟨3, by decide⟩
  | 18 => ⟨3, by decide⟩
  | 19 => ⟨1, by decide⟩
  | 20 => ⟨3, by decide⟩
  | 21 => ⟨3, by decide⟩
  | 22 => ⟨4, by decide⟩
  | 23 => ⟨4, by decide⟩
  | 24 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

def introIndices : List (Fin count) := [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩]

abbrev terminalShape : Shape := ⟨2978, 4145, 900, 231000⟩

theorem free_checked (i : Fin count) : Research6969.TransitionSources.Free firstHeight (reserve i) (bank i) := by
  fin_cases i
  · exact wideFree0
  · exact wideFree1
  · exact wideFree2
  · exact wideFree3
  · exact wideFree4
  · exact wideFree5
  · exact wideFree6
  · exact wideFree7
  · exact wideFree8
  · exact wideFree9
  · exact wideFree10
  · exact wideFree11
  · exact wideFree12
  · exact wideFree13
  · exact wideFree14
  · exact wideFree15
  · exact wideFree16
  · exact wideFree17
  · exact wideFree18
  · exact wideFree19
  · exact wideFree20
  · exact wideFree21
  · exact wideFree22
  · exact wideFree23
  · exact wideFree24

theorem free_U_even (i : Fin count) : (freeShape i).U % 2 = 0 := by fin_cases i <;> decide
def cutoff (h : ℕ) (i : Fin count) : ℕ := cutoffCount (freeShape i) agreement h (reserve i) - 1

theorem free_width (i : Fin count) {h : ℕ} (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) :
    WidthGuard (bank i) agreement h (reserve i) :=
  width_at_height (bank i) agreement firstHeight h (reserve i) lo (by simp only [lastHeight] at hi; omega)
    (free_checked i).reserve_fit (free_checked i).width

theorem cutoff_fit (i : Fin count) {h : ℕ} (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) :
    cutoff h i + 2 * h * reserve i < (freeShape i).m * agreement :=
  FreeSource.buffered_fit (bank i) agreement h (reserve i) (free_width i lo hi)

theorem copies_fit (i : Fin count) : reserve i + 1 ≤ copies i * (helperReserve (helperIdx i) + 1) := by
  fin_cases i <;> decide

theorem copies_pos (i : Fin count) : 0 < copies i := by fin_cases i <;> decide

theorem reserve_small (i : Fin count) : reserve i + 1 < p := by fin_cases i <;> decide

theorem reserve_pos {i : Fin count} (hi : 0 < i.val) : 0 < reserve i := by
  fin_cases i <;> simp at hi <;> decide

theorem free_ode_guard (i : Fin count) : ODEGuard (freeShape i).B (freeShape i).J := by
  fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩

theorem free_seed_small (i : Fin count) : (freeShape i).U < p := by fin_cases i <;> decide

abbrev contentLimit : ℕ := (freeShape 0).U * (p + 1)

end Koala6978.Band78A1.WideData
