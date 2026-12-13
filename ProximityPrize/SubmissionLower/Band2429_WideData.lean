import ProximityPrize.SubmissionLower.Band2429_Helper5
import ProximityPrize.SubmissionLower.Z6969Pack0590
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6978.Band2429.WideData

open _root_.Lower6960 _root_.Research6969
open _root_.Research6969.TransitionBanks
open Koala6978.Band2429.Helper5 (helperBank helperReserve)
open K1 (p)
open K1_14 (Shape)
open Lower6960.HelperSource
open HelperPrefix (timesShape)
open P1_7_4 (ODEGuard)

abbrev count : ℕ := 21
abbrev firstHeight : ℕ := 2487
abbrev lastHeight : ℕ := 2641
abbrev agreement : ℕ := 179623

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


abbrev bankwideFree0 : P1_7.Bank := ⟨⟨109, 151, 33, 1428⟩, 40687370240, 15158299⟩
theorem wideFree0 : Research6969.TransitionSources.Free 2487 0 bankwideFree0 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2487 = 5418640753266 := _root_.ZVol.value_ofFast _ 179623 2487 5418640753266 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2488 = 5767868921724 := _root_.ZVol.value_ofFast _ 179623 2488 5767868921724 (by decide +kernel)
  refine ⟨bank_ok_fast 109 151 33 1428 40687370240 15158299 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree1 : P1_7.Bank := ⟨⟨121, 168, 37, 1536⟩, 55834050560, 23234370⟩
theorem wideFree1 : Research6969.TransitionSources.Free 2487 1 bankwideFree1 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2487 = 7813379208395 := _root_.ZVol.value_ofFast _ 179623 2487 7813379208395 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2488 = 8356068803037 := _root_.ZVol.value_ofFast _ 179623 2488 8356068803037 (by decide +kernel)
  refine ⟨bank_ok_fast 121 168 37 1536 55834050560 23234370 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree2 : P1_7.Bank := ⟨⟨130, 180, 40, 1698⟩, 69377720320, 30727249⟩
theorem wideFree2 : Research6969.TransitionSources.Free 2487 2 bankwideFree2 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2487 = 10908027132626 := _root_.ZVol.value_ofFast _ 179623 2487 10908027132626 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2488 = 11714623308424 := _root_.ZVol.value_ofFast _ 179623 2488 11714623308424 (by decide +kernel)
  refine ⟨bank_ok_fast 130 180 40 1698 69377720320 30727249 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree3 : P1_7.Bank := ⟨⟨143, 198, 44, 1802⟩, 92044001280, 44802338⟩
theorem wideFree3 : Research6969.TransitionSources.Free 2487 3 bankwideFree3 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2487 = 14730471556434 := _root_.ZVol.value_ofFast _ 179623 2487 14730471556434 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2488 = 15909909332496 := _root_.ZVol.value_ofFast _ 179623 2488 15909909332496 (by decide +kernel)
  refine ⟨bank_ok_fast 143 198 44 1802 92044001280 44802338 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree4 : P1_7.Bank := ⟨⟨155, 215, 47, 1945⟩, 115657932800, 61311840⟩
theorem wideFree4 : Research6969.TransitionSources.Free 2487 4 bankwideFree4 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2487 = 20148890367312 := _root_.ZVol.value_ofFast _ 179623 2487 20148890367312 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2488 = 21848919283296 := _root_.ZVol.value_ofFast _ 179623 2488 21848919283296 (by decide +kernel)
  refine ⟨bank_ok_fast 155 215 47 1945 115657932800 61311840 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree5 : P1_7.Bank := ⟨⟨174, 241, 54, 2223⟩, 165921423360, 98228328⟩
theorem wideFree5 : Research6969.TransitionSources.Free 2487 6 bankwideFree5 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2487 = 33179929593272 := _root_.ZVol.value_ofFast _ 179623 2487 33179929593272 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2488 = 36295268414328 := _root_.ZVol.value_ofFast _ 179623 2488 36295268414328 (by decide +kernel)
  refine ⟨bank_ok_fast 174 241 54 2223 165921423360 98228328 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree6 : P1_7.Bank := ⟨⟨193, 268, 60, 2529⟩, 226125676544, 149605064⟩
theorem wideFree6 : Research6969.TransitionSources.Free 2487 8 bankwideFree6 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2487 = 53603515512195 := _root_.ZVol.value_ofFast _ 179623 2487 53603515512195 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2488 = 59024389470035 := _root_.ZVol.value_ofFast _ 179623 2488 59024389470035 (by decide +kernel)
  refine ⟨bank_ok_fast 193 268 60 2529 226125676544 149605064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree7 : P1_7.Bank := ⟨⟨204, 283, 63, 3020⟩, 265373614080, 184912224⟩
theorem wideFree7 : Research6969.TransitionSources.Free 2487 10 bankwideFree7 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2487 = 83791035741984 := _root_.ZVol.value_ofFast _ 179623 2487 83791035741984 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2488 = 92748339990816 := _root_.ZVol.value_ofFast _ 179623 2488 92748339990816 (by decide +kernel)
  refine ⟨bank_ok_fast 204 283 63 3020 265373614080 184912224 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree8 : P1_7.Bank := ⟨⟨237, 328, 74, 3827⟩, 418217984000, 335760609⟩
theorem wideFree8 : Research6969.TransitionSources.Free 2487 14 bankwideFree8 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2487 = 179207118936252 := _root_.ZVol.value_ofFast _ 179623 2487 179207118936252 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2488 = 201304776892098 := _root_.ZVol.value_ofFast _ 179623 2488 201304776892098 (by decide +kernel)
  refine ⟨bank_ok_fast 237 328 74 3827 418217984000 335760609 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree9 : P1_7.Bank := ⟨⟨252, 350, 78, 8429⟩, 498909577216, 430562752⟩
theorem wideFree9 : Research6969.TransitionSources.Free 2487 20 bankwideFree9 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2487 = 985689455830560 := _root_.ZVol.value_ofFast _ 179623 2487 985689455830560 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2488 = 1113027987305880 := _root_.ZVol.value_ofFast _ 179623 2488 1113027987305880 (by decide +kernel)
  refine ⟨bank_ok_fast 252 350 78 8429 498909577216 430562752 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree10 : P1_7.Bank := ⟨⟨344, 477, 107, 3881⟩, 1267512901632, 1483537364⟩
theorem wideFree10 : Research6969.TransitionSources.Free 2487 20 bankwideFree10 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2487 = 376296328472814 := _root_.ZVol.value_ofFast _ 179623 2487 376296328472814 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2488 = 442214757904902 := _root_.ZVol.value_ofFast _ 179623 2488 442214757904902 (by decide +kernel)
  refine ⟨bank_ok_fast 344 477 107 3881 1267512901632 1483537364 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree11 : P1_7.Bank := ⟨⟨313, 433, 97, 23317⟩, 953437126656, 1008070710⟩
theorem wideFree11 : Research6969.TransitionSources.Free 2487 30 bankwideFree11 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2487 = 11105935643485314 := _root_.ZVol.value_ofFast _ 179623 2487 11105935643485314 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2488 = 12904783903890336 := _root_.ZVol.value_ofFast _ 179623 2488 12904783903890336 (by decide +kernel)
  refine ⟨bank_ok_fast 313 433 97 23317 953437126656 1008070710 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree12 : P1_7.Bank := ⟨⟨563, 781, 175, 6518⟩, 5524531707904, 10581248240⟩
theorem wideFree12 : Research6969.TransitionSources.Free 2487 40 bankwideFree12 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2487 = 2716849281065760 := _root_.ZVol.value_ofFast _ 179623 2487 2716849281065760 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2488 = 3494287169172480 := _root_.ZVol.value_ofFast _ 179623 2488 3494287169172480 (by decide +kernel)
  refine ⟨bank_ok_fast 563 781 175 6518 5524531707904 10581248240 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree13 : P1_7.Bank := ⟨⟨387, 536, 120, 33532⟩, 1797793513472, 2357242900⟩
theorem wideFree13 : Research6969.TransitionSources.Free 2487 40 bankwideFree13 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2487 = 34545208802390331 := _root_.ZVol.value_ofFast _ 179623 2487 34545208802390331 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2488 = 41419992444961187 := _root_.ZVol.value_ofFast _ 179623 2488 41419992444961187 (by decide +kernel)
  refine ⟨bank_ok_fast 387 536 120 33532 1797793513472 2357242900 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree14 : P1_7.Bank := ⟨⟨534, 740, 166, 61582⟩, 4716471779328, 8540674317⟩
theorem wideFree14 : Research6969.TransitionSources.Free 2487 60 bankwideFree14 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2487 = 213760667168384550 := _root_.ZVol.value_ofFast _ 179623 2487 213760667168384550 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2488 = 273081450867060168 := _root_.ZVol.value_ofFast _ 179623 2488 273081450867060168 (by decide +kernel)
  refine ⟨bank_ok_fast 534 740 166 61582 4716471779328 8540674317 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree15 : P1_7.Bank := ⟨⟨820, 1139, 255, 8813⟩, 17030719733760, 47675541672⟩
theorem wideFree15 : Research6969.TransitionSources.Free 2487 60 bankwideFree15 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2487 = 9991293259235808 := _root_.ZVol.value_ofFast _ 179623 2487 9991293259235808 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2488 = 14291793836990592 := _root_.ZVol.value_ofFast _ 179623 2488 14291793836990592 (by decide +kernel)
  refine ⟨bank_ok_fast 820 1139 255 8813 17030719733760 47675541672 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree16 : P1_7.Bank := ⟨⟨777, 1079, 242, 22197⟩, 14510937341952, 38464827595⟩
theorem wideFree16 : Research6969.TransitionSources.Free 2487 81 bankwideFree16 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2487 = 57258249991017636 := _root_.ZVol.value_ofFast _ 179623 2487 57258249991017636 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2488 = 80552001832393861 := _root_.ZVol.value_ofFast _ 179623 2488 80552001832393861 (by decide +kernel)
  refine ⟨bank_ok_fast 777 1079 242 22197 14510937341952 38464827595 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree17 : P1_7.Bank := ⟨⟨865, 1201, 269, 52079⟩, 19985667194880, 58933082332⟩
theorem wideFree17 : Research6969.TransitionSources.Free 2487 100 bankwideFree17 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2487 = 378704027762670960 := _root_.ZVol.value_ofFast _ 179623 2487 378704027762670960 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2488 = 554291023803851040 := _root_.ZVol.value_ofFast _ 179623 2488 554291023803851040 (by decide +kernel)
  refine ⟨bank_ok_fast 865 1201 269 52079 19985667194880 58933082332 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree18 : P1_7.Bank := ⟨⟨1258, 1749, 391, 21349⟩, 61347730554880, 264101254943⟩
theorem wideFree18 : Research6969.TransitionSources.Free 2487 121 bankwideFree18 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2487 = 129156836785200000 := _root_.ZVol.value_ofFast _ 179623 2487 129156836785200000 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2488 = 218730203607170500 := _root_.ZVol.value_ofFast _ 179623 2488 218730203607170500 (by decide +kernel)
  refine ⟨bank_ok_fast 1258 1749 391 21349 61347730554880 264101254943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree19 : P1_7.Bank := ⟨⟨1258, 1749, 391, 21349⟩, 61347730554880, 264101254943⟩
theorem wideFree19 : Research6969.TransitionSources.Free 2487 121 bankwideFree19 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2487 = 129156836785200000 := _root_.ZVol.value_ofFast _ 179623 2487 129156836785200000 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2488 = 218730203607170500 := _root_.ZVol.value_ofFast _ 179623 2488 218730203607170500 (by decide +kernel)
  refine ⟨bank_ok_fast 1258 1749 391 21349 61347730554880 264101254943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree20 : P1_7.Bank := ⟨⟨2387, 3322, 747, 23266⟩, 420533089861632, 3445098204118⟩
theorem wideFree20 : Research6969.TransitionSources.Free 2487 182 bankwideFree20 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2487 = 496784975284259160 := _root_.ZVol.value_ofFast _ 179623 2487 496784975284259160 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2488 = 1217845338704719700 := _root_.ZVol.value_ofFast _ 179623 2488 1217845338704719700 (by decide +kernel)
  refine ⟨bank_ok_fast 2387 3322 747 23266 420533089861632 3445098204118 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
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

def terminalShape : Shape := ⟨3000, 4184, 900, 530820⟩

theorem reserve_small (i : Fin count) : reserve i < K1.p := by
  fin_cases i <;> decide +kernel

def freeShape (i : Fin 21) : Shape := (bank i).shape
def movingShape (i : Fin 21) : Shape := timesShape (copies i) (helperBank (helperIdx i)).shape
def introIndices : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8]
def contentLimit : ℕ := (K1.p + 1) * (freeShape 0).U

theorem free_ode_guard (i : Fin 21) : ODEGuard (freeShape i).B (freeShape i).J := by
  fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩

theorem free_seed_small (i : Fin 21) : (freeShape i).U < K1.p := by
  fin_cases i <;> decide +kernel

theorem reserve_pos {i : Fin 21} (hi : 0 < i.val) : 0 < reserve i := by
  have checks (j : Fin 21) : (j.val = 0) ∨ 0 < reserve j := by
    fin_cases j <;> decide +kernel
  exact (checks i).resolve_left (by omega)

end Koala6978.Band2429.WideData
