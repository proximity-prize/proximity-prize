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
abbrev firstHeight : ℕ := 2512
abbrev lastHeight : ℕ := 2665
abbrev agreement : ℕ := 179613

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
theorem wideFree0 : Research6969.TransitionSources.Free 2512 0 bankwideFree0 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2512 = 9018569836666 := _root_.ZVol.value_ofFast _ 179613 2512 9018569836666 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2513 = 9367798005124 := _root_.ZVol.value_ofFast _ 179613 2513 9367798005124 (by decide +kernel)
  refine ⟨bank_ok_fast 109 151 33 1428 40687370240 15158299 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree1 : P1_7.Bank := ⟨⟨121, 168, 37, 1536⟩, 55834050560, 23234370⟩
theorem wideFree1 : Research6969.TransitionSources.Free 2512 1 bankwideFree1 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2512 = 13201516133975 := _root_.ZVol.value_ofFast _ 179613 2512 13201516133975 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2513 = 13744205728617 := _root_.ZVol.value_ofFast _ 179613 2513 13744205728617 (by decide +kernel)
  refine ⟨bank_ok_fast 121 168 37 1536 55834050560 23234370 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree2 : P1_7.Bank := ⟨⟨130, 180, 40, 1698⟩, 69377720320, 30727249⟩
theorem wideFree2 : Research6969.TransitionSources.Free 2512 2 bankwideFree2 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2512 = 18680247132576 := _root_.ZVol.value_ofFast _ 179613 2512 18680247132576 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2513 = 19486843308374 := _root_.ZVol.value_ofFast _ 179613 2513 19486843308374 (by decide +kernel)
  refine ⟨bank_ok_fast 130 180 40 1698 69377720320 30727249 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree3 : P1_7.Bank := ⟨⟨143, 198, 44, 1802⟩, 92044001280, 44802338⟩
theorem wideFree3 : Research6969.TransitionSources.Free 2512 3 bankwideFree3 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2512 = 25692871933284 := _root_.ZVol.value_ofFast _ 179613 2512 25692871933284 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2513 = 26872309709346 := _root_.ZVol.value_ofFast _ 179613 2513 26872309709346 (by decide +kernel)
  refine ⟨bank_ok_fast 143 198 44 1802 92044001280 44802338 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree4 : P1_7.Bank := ⟨⟨155, 215, 47, 1945⟩, 115657932800, 61311840⟩
theorem wideFree4 : Research6969.TransitionSources.Free 2512 4 bankwideFree4 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2512 = 35517572484912 := _root_.ZVol.value_ofFast _ 179613 2512 35517572484912 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2513 = 37217601400896 := _root_.ZVol.value_ofFast _ 179613 2513 37217601400896 (by decide +kernel)
  refine ⟨bank_ok_fast 155 215 47 1945 115657932800 61311840 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree5 : P1_7.Bank := ⟨⟨174, 241, 54, 2223⟩, 165921423360, 98228328⟩
theorem wideFree5 : Research6969.TransitionSources.Free 2512 6 bankwideFree5 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2512 = 60155498019672 := _root_.ZVol.value_ofFast _ 179613 2512 60155498019672 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2513 = 63270836840728 := _root_.ZVol.value_ofFast _ 179613 2513 63270836840728 (by decide +kernel)
  refine ⟨bank_ok_fast 174 241 54 2223 165921423360 98228328 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree6 : P1_7.Bank := ⟨⟨193, 268, 60, 2529⟩, 226125676544, 149605064⟩
theorem wideFree6 : Research6969.TransitionSources.Free 2512 8 bankwideFree6 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2512 = 99037204697145 := _root_.ZVol.value_ofFast _ 179613 2512 99037204697145 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2513 = 104458078654985 := _root_.ZVol.value_ofFast _ 179613 2513 104458078654985 (by decide +kernel)
  refine ⟨bank_ok_fast 193 268 60 2529 226125676544 149605064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree7 : P1_7.Bank := ⟨⟨204, 283, 63, 3020⟩, 265373614080, 184912224⟩
theorem wideFree7 : Research6969.TransitionSources.Free 2512 10 bankwideFree7 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2512 = 157240893924384 := _root_.ZVol.value_ofFast _ 179613 2512 157240893924384 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2513 = 166198198173216 := _root_.ZVol.value_ofFast _ 179613 2513 166198198173216 (by decide +kernel)
  refine ⟨bank_ok_fast 204 283 63 3020 265373614080 184912224 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree8 : P1_7.Bank := ⟨⟨237, 328, 74, 3827⟩, 418217984000, 335760609⟩
theorem wideFree8 : Research6969.TransitionSources.Free 2512 14 bankwideFree8 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2512 = 351266740314402 := _root_.ZVol.value_ofFast _ 179613 2512 351266740314402 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2513 = 373364398270248 := _root_.ZVol.value_ofFast _ 179613 2513 373364398270248 (by decide +kernel)
  refine ⟨bank_ok_fast 237 328 74 3827 418217984000 335760609 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree9 : P1_7.Bank := ⟨⟨252, 350, 78, 8429⟩, 498909577216, 430562752⟩
theorem wideFree9 : Research6969.TransitionSources.Free 2512 20 bankwideFree9 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2512 = 1961865291035160 := _root_.ZVol.value_ofFast _ 179613 2512 1961865291035160 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2513 = 2089203822510480 := _root_.ZVol.value_ofFast _ 179613 2513 2089203822510480 (by decide +kernel)
  refine ⟨bank_ok_fast 252 350 78 8429 498909577216 430562752 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree10 : P1_7.Bank := ⟨⟨344, 477, 107, 3881⟩, 1267512901632, 1483537364⟩
theorem wideFree10 : Research6969.TransitionSources.Free 2512 20 bankwideFree10 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2512 = 835610283288294 := _root_.ZVol.value_ofFast _ 179613 2512 835610283288294 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2513 = 901528712720382 := _root_.ZVol.value_ofFast _ 179613 2513 901528712720382 (by decide +kernel)
  refine ⟨bank_ok_fast 344 477 107 3881 1267512901632 1483537364 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree11 : P1_7.Bank := ⟨⟨313, 433, 97, 23317⟩, 953437126656, 1008070710⟩
theorem wideFree11 : Research6969.TransitionSources.Free 2512 30 bankwideFree11 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2512 = 23928249366223194 := _root_.ZVol.value_ofFast _ 179613 2512 23928249366223194 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2513 = 25727097626628216 := _root_.ZVol.value_ofFast _ 179613 2513 25727097626628216 (by decide +kernel)
  refine ⟨bank_ok_fast 313 433 97 23317 953437126656 1008070710 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree12 : P1_7.Bank := ⟨⟨563, 781, 175, 6518⟩, 5524531707904, 10581248240⟩
theorem wideFree12 : Research6969.TransitionSources.Free 2512 40 bankwideFree12 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2512 = 7527930541383360 := _root_.ZVol.value_ofFast _ 179613 2512 7527930541383360 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2513 = 8305368429490080 := _root_.ZVol.value_ofFast _ 179613 2513 8305368429490080 (by decide +kernel)
  refine ⟨bank_ok_fast 563 781 175 6518 5524531707904 10581248240 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree13 : P1_7.Bank := ⟨⟨387, 536, 120, 33532⟩, 1797793513472, 2357242900⟩
theorem wideFree13 : Research6969.TransitionSources.Free 2512 40 bankwideFree13 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2512 = 80828435634687041 := _root_.ZVol.value_ofFast _ 179613 2512 80828435634687041 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2513 = 87703219277257897 := _root_.ZVol.value_ofFast _ 179613 2513 87703219277257897 (by decide +kernel)
  refine ⟨bank_ok_fast 387 536 120 33532 1797793513472 2357242900 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree14 : P1_7.Bank := ⟨⟨534, 740, 166, 61582⟩, 4716471779328, 8540674317⟩
theorem wideFree14 : Research6969.TransitionSources.Free 2512 60 bankwideFree14 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2512 = 584069310620802360 := _root_.ZVol.value_ofFast _ 179613 2512 584069310620802360 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2513 = 643390094319477978 := _root_.ZVol.value_ofFast _ 179613 2513 643390094319477978 (by decide +kernel)
  refine ⟨bank_ok_fast 534 740 166 61582 4716471779328 8540674317 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree15 : P1_7.Bank := ⟨⟨820, 1139, 255, 8813⟩, 17030719733760, 47675541672⟩
theorem wideFree15 : Research6969.TransitionSources.Free 2512 60 bankwideFree15 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2512 = 34935341587905408 := _root_.ZVol.value_ofFast _ 179613 2512 34935341587905408 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2513 = 39235842165660192 := _root_.ZVol.value_ofFast _ 179613 2513 39235842165660192 (by decide +kernel)
  refine ⟨bank_ok_fast 820 1139 255 8813 17030719733760 47675541672 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree16 : P1_7.Bank := ⟨⟨777, 1079, 242, 22197⟩, 14510937341952, 38464827595⟩
theorem wideFree16 : Research6969.TransitionSources.Free 2512 81 bankwideFree16 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2512 = 193470264955342771 := _root_.ZVol.value_ofFast _ 179613 2512 193470264955342771 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2513 = 216764016796718996 := _root_.ZVol.value_ofFast _ 179613 2513 216764016796718996 (by decide +kernel)
  refine ⟨bank_ok_fast 777 1079 242 22197 14510937341952 38464827595 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree17 : P1_7.Bank := ⟨⟨865, 1201, 269, 52079⟩, 19985667194880, 58933082332⟩
theorem wideFree17 : Research6969.TransitionSources.Free 2512 100 bankwideFree17 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2512 = 1387200810795822960 := _root_.ZVol.value_ofFast _ 179613 2512 1387200810795822960 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2513 = 1562787806837003040 := _root_.ZVol.value_ofFast _ 179613 2513 1562787806837003040 (by decide +kernel)
  refine ⟨bank_ok_fast 865 1201 269 52079 19985667194880 58933082332 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree18 : P1_7.Bank := ⟨⟨1258, 1749, 391, 21349⟩, 61347730554880, 264101254943⟩
theorem wideFree18 : Research6969.TransitionSources.Free 2512 121 bankwideFree18 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2512 = 621287315240756500 := _root_.ZVol.value_ofFast _ 179613 2512 621287315240756500 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2513 = 710860682062727000 := _root_.ZVol.value_ofFast _ 179613 2513 710860682062727000 (by decide +kernel)
  refine ⟨bank_ok_fast 1258 1749 391 21349 61347730554880 264101254943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree19 : P1_7.Bank := ⟨⟨1258, 1749, 391, 21349⟩, 61347730554880, 264101254943⟩
theorem wideFree19 : Research6969.TransitionSources.Free 2512 121 bankwideFree19 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2512 = 621287315240756500 := _root_.ZVol.value_ofFast _ 179613 2512 621287315240756500 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2513 = 710860682062727000 := _root_.ZVol.value_ofFast _ 179613 2513 710860682062727000 (by decide +kernel)
  refine ⟨bank_ok_fast 1258 1749 391 21349 61347730554880 264101254943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree20 : P1_7.Bank := ⟨⟨2387, 3322, 747, 23266⟩, 420533089861632, 3445098204118⟩
theorem wideFree20 : Research6969.TransitionSources.Free 2512 182 bankwideFree20 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2512 = 4268141594330348300 := _root_.ZVol.value_ofFast _ 179613 2512 4268141594330348300 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2513 = 4989201957750808840 := _root_.ZVol.value_ofFast _ 179613 2513 4989201957750808840 (by decide +kernel)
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
