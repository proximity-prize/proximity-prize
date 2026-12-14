import ProximityPrize.SubmissionLower.Band78A1_Helper5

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
abbrev firstHeight : ℕ := 2368
abbrev lastHeight : ℕ := 2511
abbrev agreement : ℕ := 179613

abbrev bankwideFree0 : P1_7.Bank := bankR_121_168_37 1970
theorem wideFree0 : Research6969.TransitionSources.Free 2368 0 bankwideFree0 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2368 = 7053089389218 := _root_.ZVol.value_ofFast _ 179613 2368 7053089389218 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2369 = 7993471409550 := _root_.ZVol.value_ofFast _ 179613 2369 7993471409550 (by decide +kernel)
  refine ⟨bankR_121_168_37_ok 1970, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree1 : P1_7.Bank := bankR_131_182_40 2200
theorem wideFree1 : Research6969.TransitionSources.Free 2368 1 bankwideFree1 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2368 = 10142798902470 := _root_.ZVol.value_ofFast _ 179613 2368 10142798902470 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2369 = 11599016909211 := _root_.ZVol.value_ofFast _ 179613 2369 11599016909211 (by decide +kernel)
  refine ⟨bankR_131_182_40_ok 2200, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree2 : P1_7.Bank := bankR_148_205_44 1982
theorem wideFree2 : Research6969.TransitionSources.Free 2368 1 bankwideFree2 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree2) 2368 = 9813341013216 := _root_.ZVol.value_ofFast _ 179613 2368 9813341013216 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree2) 2369 = 11423408740878 := _root_.ZVol.value_ofFast _ 179613 2369 11423408740878 (by decide +kernel)
  refine ⟨bankR_148_205_44_ok 1982, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree3 : P1_7.Bank := bankR_139_193_43 2470
theorem wideFree3 : Research6969.TransitionSources.Free 2368 2 bankwideFree3 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree3) 2368 = 14465715271728 := _root_.ZVol.value_ofFast _ 179613 2368 14465715271728 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree3) 2369 = 16647834803124 := _root_.ZVol.value_ofFast _ 179613 2369 16647834803124 (by decide +kernel)
  refine ⟨bankR_139_193_43_ok 2470, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree4 : P1_7.Bank := bankR_198_275_61 2544
theorem wideFree4 : Research6969.TransitionSources.Free 2368 5 bankwideFree4 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 5 bankwideFree4) 2368 = 27126231936135 := _root_.ZVol.value_ofFast _ 179613 2368 27126231936135 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 5 bankwideFree4) 2369 = 33295850132375 := _root_.ZVol.value_ofFast _ 179613 2369 33295850132375 (by decide +kernel)
  refine ⟨bankR_198_275_61_ok 2544, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree5 : P1_7.Bank := bankR_169_235_52 3184
theorem wideFree5 : Research6969.TransitionSources.Free 2368 5 bankwideFree5 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 5 bankwideFree5) 2368 = 33087173998060 := _root_.ZVol.value_ofFast _ 179613 2368 33087173998060 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 5 bankwideFree5) 2369 = 39299587778360 := _root_.ZVol.value_ofFast _ 179613 2369 39299587778360 (by decide +kernel)
  refine ⟨bankR_169_235_52_ok 3184, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree6 : P1_7.Bank := bankR_271_376_85 2450
theorem wideFree6 : Research6969.TransitionSources.Free 2368 6 bankwideFree6 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree6) 2368 = 41100119803230 := _root_.ZVol.value_ofFast _ 179613 2368 41100119803230 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree6) 2369 = 55233763332258 := _root_.ZVol.value_ofFast _ 179613 2369 55233763332258 (by decide +kernel)
  refine ⟨bankR_271_376_85_ok 2450, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree7 : P1_7.Bank := bankR_217_301_68 2632
theorem wideFree7 : Research6969.TransitionSources.Free 2368 6 bankwideFree7 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree7) 2368 = 35570556057179 := _root_.ZVol.value_ofFast _ 179613 2368 35570556057179 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree7) 2369 = 44236324770394 := _root_.ZVol.value_ofFast _ 179613 2369 44236324770394 (by decide +kernel)
  refine ⟨bankR_217_301_68_ok 2632, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree8 : P1_7.Bank := bankR_99_137_30 13320
theorem wideFree8 : Research6969.TransitionSources.Free 2368 1 bankwideFree8 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree8) 2368 = 217553599457194 := _root_.ZVol.value_ofFast _ 179613 2368 217553599457194 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree8) 2369 = 242204559301166 := _root_.ZVol.value_ofFast _ 179613 2369 242204559301166 (by decide +kernel)
  refine ⟨bankR_99_137_30_ok 13320, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree9 : P1_7.Bank := bankR_166_230_51 4262
theorem wideFree9 : Research6969.TransitionSources.Free 2368 6 bankwideFree9 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree9) 2368 = 56178382581888 := _root_.ZVol.value_ofFast _ 179613 2368 56178382581888 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree9) 2369 = 66676668748494 := _root_.ZVol.value_ofFast _ 179613 2369 66676668748494 (by decide +kernel)
  refine ⟨bankR_166_230_51_ok 4262, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree10 : P1_7.Bank := bankR_261_362_81 4070
theorem wideFree10 : Research6969.TransitionSources.Free 2368 12 bankwideFree10 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 12 bankwideFree10) 2368 = 105838654499292 := _root_.ZVol.value_ofFast _ 179613 2368 105838654499292 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 12 bankwideFree10) 2369 = 140478846332730 := _root_.ZVol.value_ofFast _ 179613 2369 140478846332730 (by decide +kernel)
  refine ⟨bankR_261_362_81_ok 4070, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree11 : P1_7.Bank := bankR_106_147_33 20498
theorem wideFree11 : Research6969.TransitionSources.Free 2368 2 bankwideFree11 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree11) 2368 = 605041038804198 := _root_.ZVol.value_ofFast _ 179613 2368 605041038804198 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree11) 2369 = 677166950982384 := _root_.ZVol.value_ofFast _ 179613 2369 677166950982384 (by decide +kernel)
  refine ⟨bankR_106_147_33_ok 20498, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree12 : P1_7.Bank := bankR_205_285_64 5292
theorem wideFree12 : Research6969.TransitionSources.Free 2368 10 bankwideFree12 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree12) 2368 = 127140971558859 := _root_.ZVol.value_ofFast _ 179613 2368 127140971558859 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree12) 2369 = 156991311112802 := _root_.ZVol.value_ofFast _ 179613 2369 156991311112802 (by decide +kernel)
  refine ⟨bankR_205_285_64_ok 5292, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree13 : P1_7.Bank := bankR_293_406_92 3590
theorem wideFree13 : Research6969.TransitionSources.Free 2368 12 bankwideFree13 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 12 bankwideFree13) 2368 = 95227210128960 := _root_.ZVol.value_ofFast _ 179613 2368 95227210128960 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 12 bankwideFree13) 2369 = 133096756991940 := _root_.ZVol.value_ofFast _ 179613 2369 133096756991940 (by decide +kernel)
  refine ⟨bankR_293_406_92_ok 3590, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankR_243_337_76 (u : ℕ) : P1_7.Bank := ⟨⟨243, 337, 76, u⟩, 451136716800, 373792851⟩
theorem bankR_243_337_76_ok (u : ℕ) : P3_7_1.BankOK (bankR_243_337_76 u) :=
  bank_ok_fast 243 337 76 u 451136716800 373792851 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankwideFree14 : P1_7.Bank := bankR_243_337_76 3240
theorem wideFree14 : Research6969.TransitionSources.Free 2368 9 bankwideFree14 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 9 bankwideFree14) 2368 = 63054188186633 := _root_.ZVol.value_ofFast _ 179613 2368 63054188186633 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 9 bankwideFree14) 2369 = 81101790510342 := _root_.ZVol.value_ofFast _ 179613 2369 81101790510342 (by decide +kernel)
  refine ⟨bankR_243_337_76_ok 3240, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree15 : P1_7.Bank := bankR_372_516_116 3480
theorem wideFree15 : Research6969.TransitionSources.Free 2368 13 bankwideFree15 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 13 bankwideFree15) 2368 = 119033533027696 := _root_.ZVol.value_ofFast _ 179613 2368 119033533027696 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 13 bankwideFree15) 2369 = 189426196945214 := _root_.ZVol.value_ofFast _ 179613 2369 189426196945214 (by decide +kernel)
  refine ⟨bankR_372_516_116_ok 3480, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree16 : P1_7.Bank := bankR_207_287_65 6564
theorem wideFree16 : Research6969.TransitionSources.Free 2368 11 bankwideFree16 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 11 bankwideFree16) 2368 = 196005996092660 := _root_.ZVol.value_ofFast _ 179613 2368 196005996092660 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 11 bankwideFree16) 2369 = 243211550075260 := _root_.ZVol.value_ofFast _ 179613 2369 243211550075260 (by decide +kernel)
  refine ⟨bankR_207_287_65_ok 6564, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree17 : P1_7.Bank := bankR_417_578_131 4472
theorem wideFree17 : Research6969.TransitionSources.Free 2368 19 bankwideFree17 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 19 bankwideFree17) 2368 = 231032245292226 := _root_.ZVol.value_ofFast _ 179613 2368 231032245292226 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 19 bankwideFree17) 2369 = 393767728287822 := _root_.ZVol.value_ofFast _ 179613 2369 393767728287822 (by decide +kernel)
  refine ⟨bankR_417_578_131_ok 4472, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree18 : P1_7.Bank := bankR_243_337_74 6726
theorem wideFree18 : Research6969.TransitionSources.Free 2368 14 bankwideFree18 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree18) 2368 = 251786278018352 := _root_.ZVol.value_ofFast _ 179613 2368 251786278018352 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree18) 2369 = 327688736636716 := _root_.ZVol.value_ofFast _ 179613 2369 327688736636716 (by decide +kernel)
  refine ⟨bankR_243_337_74_ok 6726, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankR_329_456_103 (u : ℕ) : P1_7.Bank := ⟨⟨329, 456, 103, u⟩, 1114919403520, 1246642509⟩
theorem bankR_329_456_103_ok (u : ℕ) : P3_7_1.BankOK (bankR_329_456_103 u) :=
  bank_ok_fast 329 456 103 u 1114919403520 1246642509 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankwideFree19 : P1_7.Bank := bankR_329_456_103 4390
theorem wideFree19 : Research6969.TransitionSources.Free 2368 16 bankwideFree19 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 16 bankwideFree19) 2368 = 164456151172656 := _root_.ZVol.value_ofFast _ 179613 2368 164456151172656 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 16 bankwideFree19) 2369 = 243230704688154 := _root_.ZVol.value_ofFast _ 179613 2369 243230704688154 (by decide +kernel)
  refine ⟨bankR_329_456_103_ok 4390, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree20 : P1_7.Bank := bankR_622_863_194 8696
theorem wideFree20 : Research6969.TransitionSources.Free 2368 41 bankwideFree20 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 41 bankwideFree20) 2368 = 466149982084488 := _root_.ZVol.value_ofFast _ 179613 2368 466149982084488 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 41 bankwideFree20) 2369 = 2431159904924829 := _root_.ZVol.value_ofFast _ 179613 2369 2431159904924829 (by decide +kernel)
  refine ⟨bankR_622_863_194_ok 8696, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree21 : P1_7.Bank := bankR_439_610_134 64212
theorem wideFree21 : Research6969.TransitionSources.Free 2368 41 bankwideFree21 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 41 bankwideFree21) 2368 = 43150987410219018 := _root_.ZVol.value_ofFast _ 179613 2368 43150987410219018 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 41 bankwideFree21) 2369 = 81276873137771814 := _root_.ZVol.value_ofFast _ 179613 2369 81276873137771814 (by decide +kernel)
  refine ⟨bankR_439_610_134_ok 64212, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree22 : P1_7.Bank := bankR_787_1093_240 71266
theorem wideFree22 : Research6969.TransitionSources.Free 2368 80 bankwideFree22 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 80 bankwideFree22) 2368 = 33317640048790454 := _root_.ZVol.value_ofFast _ 179613 2368 33317640048790454 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 80 bankwideFree22) 2369 = 292323174929287726 := _root_.ZVol.value_ofFast _ 179613 2369 292323174929287726 (by decide +kernel)
  refine ⟨bankR_787_1093_240_ok 71266, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree23 : P1_7.Bank := bankR_2719_3778_835 52014
theorem wideFree23 : Research6969.TransitionSources.Free 2368 242 bankwideFree23 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 242 bankwideFree23) 2368 = 544215914872880 := _root_.ZVol.value_ofFast _ 179613 2368 544215914872880 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 242 bankwideFree23) 2369 = 5511199675164910360 := _root_.ZVol.value_ofFast _ 179613 2369 5511199675164910360 (by decide +kernel)
  refine ⟨bankR_2719_3778_835_ok 52014, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree24 : P1_7.Bank := bankR_2134_2965_661 330826
theorem wideFree24 : Research6969.TransitionSources.Free 2368 242 bankwideFree24 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 242 bankwideFree24) 2368 = 18182713450792814 := _root_.ZVol.value_ofFast _ 179613 2368 18182713450792814 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 242 bankwideFree24) 2369 = 109029541305247646398 := _root_.ZVol.value_ofFast _ 179613 2369 109029541305247646398 (by decide +kernel)
  refine ⟨bankR_2134_2965_661_ok 330826, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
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
  | 14 => 9
  | 15 => 13
  | 16 => 11
  | 17 => 19
  | 18 => 14
  | 19 => 16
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
  | 14 => 2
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
  | 14 => ⟨2, by decide⟩
  | 15 => ⟨2, by decide⟩
  | 16 => ⟨2, by decide⟩
  | 17 => ⟨3, by decide⟩
  | 18 => ⟨3, by decide⟩
  | 19 => ⟨3, by decide⟩
  | 20 => ⟨3, by decide⟩
  | 21 => ⟨3, by decide⟩
  | 22 => ⟨4, by decide⟩
  | 23 => ⟨4, by decide⟩
  | 24 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

def introIndices : List (Fin count) := [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩]

abbrev terminalShape : Shape := ⟨2978, 4145, 900, 416000⟩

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
