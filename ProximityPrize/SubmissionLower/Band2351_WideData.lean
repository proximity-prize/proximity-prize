import ProximityPrize.SubmissionLower.Band2351_Helper5
import ProximityPrize.SubmissionLower.Band2351_LowWeight
import ProximityPrize.SubmissionLower.Band2351_ZCoverFast

set_option autoImplicit true
set_option Elab.async true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Koala6976.Band2351.WideData
open B2351

open _root_.Lower6960 B2351.Lower6960 B2351.Research6969
open B2351.Research6969.TransitionBanks
open Koala6976.Band2351.Helper5 (helperBank helperReserve)
open K1 (p)
open K1_14 (Shape)
open _root_.Lower6960.HelperSource
open HelperPrefix (timesShape)
open P1_7_4 (Mass ODEGuard dotQ weightedBill)
open Far6969RescueGeometry (beforeCuts)
open _root_.B2351.Lower6960.Prefix6969Rates (RateOK curveUnit endpointDegree fixedFee)
open scoped BigOperators

abbrev count : ℕ := 21
abbrev firstHeight : ℕ := 2351
abbrev lastHeight : ℕ := 2428
abbrev agreement : ℕ := 179672

private theorem bank_ok_fast (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega,
    ZPoleFast.certified_of_fast b j P jb pole, small⟩

abbrev bankwideFree0 : P1_7.Bank := ⟨⟨114, 158, 35, 1582⟩, 46942126080, 18313194⟩
theorem wideFree0 : Research6969.TransitionSources.Free 2351 0 bankwideFree0 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2351 = 41353209228 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 41353209228 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2352 = 541356366240 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 541356366240 (by decide +kernel)
  refine ⟨bank_ok_fast 114 158 35 1582 46942126080 18313194 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree1 : P1_7.Bank := ⟨⟨127, 176, 39, 1696⟩, 64644710400, 28054113⟩
theorem wideFree1 : Research6969.TransitionSources.Free 2351 1 bankwideFree1 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2351 = 35986843338 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 35986843338 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2352 = 806029805496 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 806029805496 (by decide +kernel)
  refine ⟨bank_ok_fast 127 176 39 1696 64644710400 28054113 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree2 : P1_7.Bank := ⟨⟨140, 194, 43, 1814⟩, 86317203456, 41244492⟩
theorem wideFree2 : Research6969.TransitionSources.Free 2351 2 bankwideFree2 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2351 = 147638212920 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 147638212920 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2352 = 1297351516560 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 1297351516560 (by decide +kernel)
  refine ⟨bank_ok_fast 140 194 43 1814 86317203456 41244492 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree3 : P1_7.Bank := ⟨⟨150, 208, 46, 1977⟩, 105810755584, 54254747⟩
theorem wideFree3 : Research6969.TransitionSources.Free 2351 3 bankwideFree3 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2351 = 147744761670 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 147744761670 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2352 = 1798207333213 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 1798207333213 (by decide +kernel)
  refine ⟨bank_ok_fast 150 208 46 1977 105810755584 54254747 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree4 : P1_7.Bank := ⟨⟨159, 220, 49, 2158⟩, 126261657600, 68121522⟩
theorem wideFree4 : Research6969.TransitionSources.Free 2351 4 bankwideFree4 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2351 = 144047521404 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 144047521404 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2352 = 2455129545408 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 2455129545408 (by decide +kernel)
  refine ⟨bank_ok_fast 159 220 49 2158 126261657600 68121522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree5 : P1_7.Bank := ⟨⟨178, 247, 55, 2492⟩, 176946151424, 107778015⟩
theorem wideFree5 : Research6969.TransitionSources.Free 2351 6 bankwideFree5 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2351 = 330845596218 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 330845596218 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2352 = 4578708568140 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 4578708568140 (by decide +kernel)
  refine ⟨bank_ok_fast 178 247 55 2492 176946151424 107778015 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree6 : P1_7.Bank := ⟨⟨199, 276, 62, 2794⟩, 248100421632, 168569383⟩
theorem wideFree6 : Research6969.TransitionSources.Free 2351 8 bankwideFree6 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2351 = 320604706630 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 320604706630 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2352 = 7664195297850 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 7664195297850 (by decide +kernel)
  refine ⟨bank_ok_fast 199 276 62 2794 248100421632 168569383 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree7 : P1_7.Bank := ⟨⟨212, 294, 65, 3322⟩, 295979712512, 214017359⟩
theorem wideFree7 : Research6969.TransitionSources.Free 2351 10 bankwideFree7 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2351 = 83823532334 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 83823532334 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2352 = 12301905504000 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 12301905504000 (by decide +kernel)
  refine ⟨bank_ok_fast 212 294 65 3322 295979712512 214017359 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree8 : P1_7.Bank := ⟨⟨259, 359, 80, 3799⟩, 540538306560, 476279615⟩
theorem wideFree8 : Research6969.TransitionSources.Free 2351 14 bankwideFree8 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2351 = 749224910000 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 749224910000 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2352 = 29072974602000 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 29072974602000 (by decide +kernel)
  refine ⟨bank_ok_fast 259 359 80 3799 540538306560 476279615 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree9 : P1_7.Bank := ⟨⟨310, 430, 95, 5094⟩, 918657433600, 970134630⟩
theorem wideFree9 : Research6969.TransitionSources.Free 2351 20 bankwideFree9 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2351 = 1900946028500 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 1900946028500 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2352 = 86528825208000 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 86528825208000 (by decide +kernel)
  refine ⟨bank_ok_fast 310 430 95 5094 918657433600 970134630 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree10 : P1_7.Bank := ⟨⟨239, 332, 75, 28565⟩, 430435205120, 352686630⟩
theorem wideFree10 : Research6969.TransitionSources.Free 2351 20 bankwideFree10 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2351 = 485915772744 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 485915772744 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2352 = 1299272092589772 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 1299272092589772 (by decide +kernel)
  refine ⟨bank_ok_fast 239 332 75 28565 430435205120 352686630 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree11 : P1_7.Bank := ⟨⟨622, 863, 195, 5040⟩, 7492033052672, 15861706470⟩
theorem wideFree11 : Research6969.TransitionSources.Free 2351 30 bankwideFree11 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2351 = 41546987065894 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 41546987065894 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2352 = 679995391347230 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 679995391347230 (by decide +kernel)
  refine ⟨bank_ok_fast 622 863 195 5040 7492033052672 15861706470 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree12 : P1_7.Bank := ⟨⟨411, 570, 128, 23955⟩, 2159008022528, 3018995326⟩
theorem wideFree12 : Research6969.TransitionSources.Free 2351 40 bankwideFree12 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2351 = 6414751973088 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 6414751973088 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2352 = 4284082516662942 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 4284082516662942 (by decide +kernel)
  refine ⟨bank_ok_fast 411 570 128 23955 2159008022528 3018995326 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree13 : P1_7.Bank := ⟨⟨660, 916, 207, 6436⟩, 8949753446400, 20122793066⟩
theorem wideFree13 : Research6969.TransitionSources.Free 2351 40 bankwideFree13 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2351 = 46984216401764 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 46984216401764 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2352 = 1286904453271056 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 1286904453271056 (by decide +kernel)
  refine ⟨bank_ok_fast 660 916 207 6436 8949753446400 20122793066 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree14 : P1_7.Bank := ⟨⟨563, 781, 175, 43419⟩, 5524531707904, 10581248240⟩
theorem wideFree14 : Research6969.TransitionSources.Free 2351 60 bankwideFree14 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2351 = 15677357370480 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 15677357370480 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2352 = 35091950927145840 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 35091950927145840 (by decide +kernel)
  refine ⟨bank_ok_fast 563 781 175 43419 5524531707904 10581248240 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree15 : P1_7.Bank := ⟨⟨784, 1088, 246, 10040⟩, 14989589741568, 40011359946⟩
theorem wideFree15 : Research6969.TransitionSources.Free 2351 60 bankwideFree15 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2351 = 75954634156134 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 75954634156134 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2352 = 5081029112210379 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 5081029112210379 (by decide +kernel)
  refine ⟨bank_ok_fast 784 1088 246 10040 14989589741568 40011359946 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree16 : P1_7.Bank := ⟨⟨777, 1079, 242, 28840⟩, 14510937341952, 38464827595⟩
theorem wideFree16 : Research6969.TransitionSources.Free 2351 81 bankwideFree16 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2351 = 84527791358287 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 84527791358287 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2352 = 40069777638856542 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 40069777638856542 (by decide +kernel)
  refine ⟨bank_ok_fast 777 1079 242 28840 14510937341952 38464827595 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree17 : P1_7.Bank := ⟨⟨1656, 2303, 517, 13748⟩, 140285600071680, 795601694874⟩
theorem wideFree17 : Research6969.TransitionSources.Free 2351 100 bankwideFree17 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2351 = 468303304846923 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 468303304846923 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2352 = 86286050054319171 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 86286050054319171 (by decide +kernel)
  refine ⟨bank_ok_fast 1656 2303 517 13748 140285600071680 795601694874 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree18 : P1_7.Bank := ⟨⟨1368, 1901, 427, 20487⟩, 79119021244416, 369804105552⟩
theorem wideFree18 : Research6969.TransitionSources.Free 2351 121 bankwideFree18 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2351 = 1548981428936760 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 1548981428936760 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2352 = 109369298994288424 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 109369298994288424 (by decide +kernel)
  refine ⟨bank_ok_fast 1368 1901 427 20487 79119021244416 369804105552 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree19 : P1_7.Bank := ⟨⟨1047, 1456, 328, 81063⟩, 35605196046336, 127716668533⟩
theorem wideFree19 : Research6969.TransitionSources.Free 2351 121 bankwideFree19 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2351 = 378493367181656 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 378493367181656 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2352 = 768712031702008912 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 768712031702008912 (by decide +kernel)
  refine ⟨bank_ok_fast 1047 1456 328 81063 35605196046336 127716668533 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree20 : P1_7.Bank := ⟨⟨1575, 2190, 492, 82412⟩, 120761630064640, 651071311866⟩
theorem wideFree20 : Research6969.TransitionSources.Free 2351 182 bankwideFree20 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2351 = 1558078739411832 := _root_.B2351.ZVol.value_ofFast _ 179672 2351 1558078739411832 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2352 = 2658226515034887405 := _root_.B2351.ZVol.value_ofFast _ 179672 2352 2658226515034887405 (by decide +kernel)
  refine ⟨bank_ok_fast 1575 2190 492 82412 120761630064640 651071311866 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

def reserve (i : Fin count) : ℕ := ![0, 1, 2, 3, 4, 6, 8, 10, 14, 20, 20, 30, 40, 40, 60, 60, 81, 100, 121, 121, 182] i
def bank (i : Fin count) : P1_7.Bank := ![bankwideFree0, bankwideFree1, bankwideFree2, bankwideFree3, bankwideFree4, bankwideFree5, bankwideFree6, bankwideFree7, bankwideFree8, bankwideFree9, bankwideFree10, bankwideFree11, bankwideFree12, bankwideFree13, bankwideFree14, bankwideFree15, bankwideFree16, bankwideFree17, bankwideFree18, bankwideFree19, bankwideFree20] i
def helperIdx (i : Fin count) : Fin 5 := ![0, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 3, 4, 4, 3, 4] i
def copies (i : Fin count) : ℕ := ![1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 4, 2, 2, 6, 3] i

theorem free_checked (i : Fin count) : TransitionSources.Free firstHeight (reserve i) (bank i) := by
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

def cutoff (h : ℕ) (i : Fin count) : ℕ :=
  cutoffCount (bank i).shape agreement h (reserve i) - 1

theorem cutoff_fit {h : ℕ} (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (i : Fin count) :
    cutoff h i + 2 * h * reserve i < (bank i).shape.m * agreement := by
  have cert := free_checked i
  have hw := width_at_height _ _ _ _ _ lo (hi.trans (by decide)) cert.reserve_fit cert.width
  exact FreeSource.buffered_fit (bank i) agreement h (reserve i) hw

theorem copies_fit (i : Fin count) :
    reserve i + 1 ≤ copies i * (helperReserve (helperIdx i) + 1) := by
  fin_cases i <;> decide

def terminalShape : Shape := ⟨2978, 4145, 900, 502000⟩

theorem reserve_small (i : Fin count) : reserve i < K1.p := by
  fin_cases i <;> decide +kernel

def freeShape (i : Fin 21) : Shape := (bank i).shape
def movingShape (i : Fin 21) : Shape := timesShape (copies i) (helperBank (helperIdx i)).shape
def stage (i : Fin 21) : P1_7.Stage := ⟨reserve i, bank i, ⟨movingShape i, 0, 0⟩⟩

def cutShape (i : ℕ) : Shape :=
  if hi : i + 1 < 21 then HighCore82258_3.envelope (stage ⟨i + 1, hi⟩) else terminalShape

theorem cutShape_fit (i : ℕ) : (cutShape i).J ≤ (cutShape i).B := by
  unfold cutShape
  split
  · exact Nat.le_add_left _ _
  · decide

def introIndices : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8, 9]

def introAccount (k : Fin 4) : List (Fin 21) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℕ
  | [], cap, old =>
      P1_7_4.introJump cap old (movingShape 0) k +
        K1_14_2_2_2.ordinaryBudget (cap 2) (cap 0) k
  | i :: rest, cap, old =>
      let s := freeShape i
      P1_7_4.introJump cap old s k + introAccount k rest
        (fun j => min (cap j) (P1_7_4.degreeVector s j / (reserve i + 1)))
        (fun j => max (old j) (P1_7_4.introWeight s k j))

def initialCap (k : Fin 4) : ℕ :=
  introAccount k introIndices (P1_7_4.degreeVector (freeShape 0)) (fun _ => 0)

def initialMass : Mass := fun k => (initialCap k : ℚ)

theorem initial_small (k : Fin 4) : initialCap k < K1.p := by
  fin_cases k <;> decide +kernel

theorem free_ode_guard (i : Fin 21) : ODEGuard (freeShape i).B (freeShape i).J := by
  fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩

theorem moving_ode_guard (i : Fin 21) : ODEGuard (movingShape i).B (movingShape i).J := by
  fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩

theorem free_seed_small (i : Fin 21) : (freeShape i).U < K1.p := by
  fin_cases i <;> decide +kernel

theorem moving_seed_small (i : Fin 21) : (movingShape i).U < K1.p := by
  fin_cases i <;> decide +kernel

theorem reserve_pos {i : Fin 21} (hi : 0 < i.val) : 0 < reserve i := by
  have checks (j : Fin 21) : (j.val = 0) ∨ 0 < reserve j := by
    fin_cases j <;> decide +kernel
  exact (checks i).resolve_left (by omega)

private theorem foldl_min_le_init (f : ℕ → ℚ) (xs : List ℕ) (a : ℚ) :
    xs.foldl (fun acc r => min acc (f r)) a ≤ a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x rest ih => exact (ih (min a (f x))).trans (min_le_left _ _)

private theorem foldl_min_le_mem (f : ℕ → ℚ) (xs : List ℕ) (a : ℚ) {x : ℕ} (hx : x ∈ xs) :
    xs.foldl (fun acc r => min acc (f r)) a ≤ f x := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons y rest ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact (foldl_min_le_init f rest (min a (f x))).trans (min_le_right _ _)
    · exact ih (min a (f y)) hrest

private theorem pairedCap_le_witness (s t : Shape) (r : ℕ) (sq : Bool) (k : Fin 4)
    (w : ℕ) (hw : w < r + 1) :
    HighCore82258_3.pairedCap s t r sq k ≤
      HighCore82258_3.cornerBound s t (w + 1) (r + 1) sq k :=
  foldl_min_le_mem (fun x => HighCore82258_3.cornerBound s t (x + 1) (r + 1) sq k)
    (List.range (r + 1)) _ (List.mem_range.mpr hw)


def contentLimit : ℕ := (K1.p + 1) * (freeShape 0).U

end Koala6976.Band2351.WideData
