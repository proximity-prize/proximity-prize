import ProximityPrize.SubmissionLower.Band2581_Helper5
import ProximityPrize.SubmissionLower.Z6969Pack0590
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6978.Band2581.WideData

open _root_.Lower6960 _root_.Research6969
open _root_.Research6969.TransitionBanks
open Koala6978.Band2581.Helper5 (helperBank helperReserve)
open K1 (p)
open K1_14 (Shape)
open Lower6960.HelperSource
open HelperPrefix (timesShape)
open P1_7_4 (ODEGuard)

abbrev count : ℕ := 21
abbrev firstHeight : ℕ := 2645
abbrev lastHeight : ℕ := 2799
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


abbrev bankwideFree0 : P1_7.Bank := ⟨⟨109, 151, 33, 968⟩, 40687370240, 15158299⟩
theorem wideFree0 : Research6969.TransitionSources.Free 2645 0 bankwideFree0 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2645 = 2877597158190 := _root_.ZVol.value_ofFast _ 179623 2645 2877597158190 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2646 = 3028780927728 := _root_.ZVol.value_ofFast _ 179623 2646 3028780927728 (by decide +kernel)
  refine ⟨bank_ok_fast 109 151 33 968 40687370240 15158299 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree1 : P1_7.Bank := ⟨⟨121, 168, 37, 1061⟩, 55834050560, 23234370⟩
theorem wideFree1 : Research6969.TransitionSources.Free 2645 1 bankwideFree1 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2645 = 4366379706831 := _root_.ZVol.value_ofFast _ 179623 2645 4366379706831 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2646 = 4610305007973 := _root_.ZVol.value_ofFast _ 179623 2646 4610305007973 (by decide +kernel)
  refine ⟨bank_ok_fast 121 168 37 1061 55834050560 23234370 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree2 : P1_7.Bank := ⟨⟨130, 180, 40, 1167⟩, 69377720320, 30727249⟩
theorem wideFree2 : Research6969.TransitionSources.Free 2645 2 bankwideFree2 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2645 = 6100796582160 := _root_.ZVol.value_ofFast _ 179623 2645 6100796582160 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2646 = 6459680115392 := _root_.ZVol.value_ofFast _ 179623 2646 6459680115392 (by decide +kernel)
  refine ⟨bank_ok_fast 130 180 40 1167 69377720320 30727249 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree3 : P1_7.Bank := ⟨⟨143, 198, 44, 1260⟩, 92044001280, 44802338⟩
theorem wideFree3 : Research6969.TransitionSources.Free 2645 3 bankwideFree3 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2645 = 8590477250095 := _root_.ZVol.value_ofFast _ 179623 2645 8590477250095 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2646 = 9133584703074 := _root_.ZVol.value_ofFast _ 179623 2646 9133584703074 (by decide +kernel)
  refine ⟨bank_ok_fast 143 198 44 1260 92044001280 44802338 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree4 : P1_7.Bank := ⟨⟨155, 215, 47, 1370⟩, 115657932800, 61311840⟩
theorem wideFree4 : Research6969.TransitionSources.Free 2645 4 bankwideFree4 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2645 = 12031483471584 := _root_.ZVol.value_ofFast _ 179623 2645 12031483471584 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2646 = 12825827578368 := _root_.ZVol.value_ofFast _ 179623 2646 12825827578368 (by decide +kernel)
  refine ⟨bank_ok_fast 155 215 47 1370 115657932800 61311840 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree5 : P1_7.Bank := ⟨⟨174, 241, 54, 1565⟩, 165921423360, 98228328⟩
theorem wideFree5 : Research6969.TransitionSources.Free 2645 6 bankwideFree5 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2645 = 19901903247765 := _root_.ZVol.value_ofFast _ 179623 2645 19901903247765 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2646 = 21355824571389 := _root_.ZVol.value_ofFast _ 179623 2646 21355824571389 (by decide +kernel)
  refine ⟨bank_ok_fast 174 241 54 1565 165921423360 98228328 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree6 : P1_7.Bank := ⟨⟨193, 268, 60, 1778⟩, 226125676544, 149605064⟩
theorem wideFree6 : Research6969.TransitionSources.Free 2645 8 bankwideFree6 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2645 = 32303950739070 := _root_.ZVol.value_ofFast _ 179623 2645 32303950739070 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2646 = 34826734898478 := _root_.ZVol.value_ofFast _ 179623 2646 34826734898478 (by decide +kernel)
  refine ⟨bank_ok_fast 193 268 60 1778 226125676544 149605064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree7 : P1_7.Bank := ⟨⟨204, 283, 63, 2051⟩, 265373614080, 184912224⟩
theorem wideFree7 : Research6969.TransitionSources.Free 2645 10 bankwideFree7 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2645 = 48111059522880 := _root_.ZVol.value_ofFast _ 179623 2645 48111059522880 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2646 = 52001040256704 := _root_.ZVol.value_ofFast _ 179623 2646 52001040256704 (by decide +kernel)
  refine ⟨bank_ok_fast 204 283 63 2051 265373614080 184912224 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree8 : P1_7.Bank := ⟨⟨237, 328, 74, 2540⟩, 418217984000, 335760609⟩
theorem wideFree8 : Research6969.TransitionSources.Free 2645 14 bankwideFree8 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2645 = 100582864949490 := _root_.ZVol.value_ofFast _ 179623 2645 100582864949490 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2646 = 109747319420277 := _root_.ZVol.value_ofFast _ 179623 2646 109747319420277 (by decide +kernel)
  refine ⟨bank_ok_fast 237 328 74 2540 418217984000 335760609 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree9 : P1_7.Bank := ⟨⟨252, 350, 78, 4145⟩, 498909577216, 430562752⟩
theorem wideFree9 : Research6969.TransitionSources.Free 2645 20 bankwideFree9 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2645 = 307238320399248 := _root_.ZVol.value_ofFast _ 179623 2645 307238320399248 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2646 = 336228866073720 := _root_.ZVol.value_ofFast _ 179623 2646 336228866073720 (by decide +kernel)
  refine ⟨bank_ok_fast 252 350 78 4145 498909577216 430562752 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree10 : P1_7.Bank := ⟨⟨344, 477, 107, 2903⟩, 1267512901632, 1483537364⟩
theorem wideFree10 : Research6969.TransitionSources.Free 2645 20 bankwideFree10 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2645 = 299321016866520 := _root_.ZVol.value_ofFast _ 179623 2645 299321016866520 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2646 = 334042363820088 := _root_.ZVol.value_ofFast _ 179623 2646 334042363820088 (by decide +kernel)
  refine ⟨bank_ok_fast 344 477 107 2903 1267512901632 1483537364 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree11 : P1_7.Bank := ⟨⟨313, 433, 97, 7166⟩, 953437126656, 1008070710⟩
theorem wideFree11 : Research6969.TransitionSources.Free 2645 30 bankwideFree11 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2645 = 1430645127469020 := _root_.ZVol.value_ofFast _ 179623 2645 1430645127469020 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2646 = 1590590065296456 := _root_.ZVol.value_ofFast _ 179623 2646 1590590065296456 (by decide +kernel)
  refine ⟨bank_ok_fast 313 433 97 7166 953437126656 1008070710 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree12 : P1_7.Bank := ⟨⟨563, 781, 175, 4893⟩, 5524531707904, 10581248240⟩
theorem wideFree12 : Research6969.TransitionSources.Free 2645 40 bankwideFree12 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2645 = 2488818985691520 := _root_.ZVol.value_ofFast _ 179623 2645 2488818985691520 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2646 = 2901187341906240 := _root_.ZVol.value_ofFast _ 179623 2646 2901187341906240 (by decide +kernel)
  refine ⟨bank_ok_fast 563 781 175 4893 5524531707904 10581248240 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree13 : P1_7.Bank := ⟨⟨387, 536, 120, 9415⟩, 1797793513472, 2357242900⟩
theorem wideFree13 : Research6969.TransitionSources.Free 2645 40 bankwideFree13 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2645 = 3932844258758404 := _root_.ZVol.value_ofFast _ 179623 2645 3932844258758404 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2646 = 4443019782630660 := _root_.ZVol.value_ofFast _ 179623 2646 4443019782630660 (by decide +kernel)
  refine ⟨bank_ok_fast 387 536 120 9415 1797793513472 2357242900 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree14 : P1_7.Bank := ⟨⟨534, 740, 166, 14250⟩, 4716471779328, 8540674317⟩
theorem wideFree14 : Research6969.TransitionSources.Free 2645 60 bankwideFree14 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2645 = 18535568631134114 := _root_.ZVol.value_ofFast _ 179623 2645 18535568631134114 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2646 = 21525345895840570 := _root_.ZVol.value_ofFast _ 179623 2646 21525345895840570 (by decide +kernel)
  refine ⟨bank_ok_fast 534 740 166 14250 4716471779328 8540674317 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree15 : P1_7.Bank := ⟨⟨820, 1139, 255, 6772⟩, 17030719733760, 47675541672⟩
theorem wideFree15 : Research6969.TransitionSources.Free 2645 60 bankwideFree15 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2645 = 11636581338448560 := _root_.ZVol.value_ofFast _ 179623 2645 11636581338448560 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2646 = 14026561591999008 := _root_.ZVol.value_ofFast _ 179623 2646 14026561591999008 (by decide +kernel)
  refine ⟨bank_ok_fast 820 1139 255 6772 17030719733760 47675541672 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree16 : P1_7.Bank := ⟨⟨777, 1079, 242, 12309⟩, 14510937341952, 38464827595⟩
theorem wideFree16 : Research6969.TransitionSources.Free 2645 81 bankwideFree16 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2645 = 33776835609100130 := _root_.ZVol.value_ofFast _ 179623 2645 33776835609100130 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2646 = 40518817825571955 := _root_.ZVol.value_ofFast _ 179623 2646 40518817825571955 (by decide +kernel)
  refine ⟨bank_ok_fast 777 1079 242 12309 14510937341952 38464827595 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree17 : P1_7.Bank := ⟨⟨865, 1201, 269, 19399⟩, 19985667194880, 58933082332⟩
theorem wideFree17 : Research6969.TransitionSources.Free 2645 100 bankwideFree17 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2645 = 107167893493123000 := _root_.ZVol.value_ofFast _ 179623 2645 107167893493123000 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2646 = 130098169594202400 := _root_.ZVol.value_ofFast _ 179623 2646 130098169594202400 (by decide +kernel)
  refine ⟨bank_ok_fast 865 1201 269 19399 19985667194880 58933082332 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree18 : P1_7.Bank := ⟨⟨1258, 1749, 391, 14545⟩, 61347730554880, 264101254943⟩
theorem wideFree18 : Research6969.TransitionSources.Free 2645 121 bankwideFree18 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2645 = 153389788740654200 := _root_.ZVol.value_ofFast _ 179623 2645 153389788740654200 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2646 = 192520898437747236 := _root_.ZVol.value_ofFast _ 179623 2646 192520898437747236 (by decide +kernel)
  refine ⟨bank_ok_fast 1258 1749 391 14545 61347730554880 264101254943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree19 : P1_7.Bank := ⟨⟨1258, 1749, 391, 14545⟩, 61347730554880, 264101254943⟩
theorem wideFree19 : Research6969.TransitionSources.Free 2645 121 bankwideFree19 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2645 = 153389788740654200 := _root_.ZVol.value_ofFast _ 179623 2645 153389788740654200 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2646 = 192520898437747236 := _root_.ZVol.value_ofFast _ 179623 2646 192520898437747236 (by decide +kernel)
  refine ⟨bank_ok_fast 1258 1749 391 14545 61347730554880 264101254943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree20 : P1_7.Bank := ⟨⟨2387, 3322, 747, 18393⟩, 420533089861632, 3445098204118⟩
theorem wideFree20 : Research6969.TransitionSources.Free 2645 182 bankwideFree20 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2645 = 1309178876130814170 := _root_.ZVol.value_ofFast _ 179623 2645 1309178876130814170 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2646 = 1733295281271610146 := _root_.ZVol.value_ofFast _ 179623 2646 1733295281271610146 (by decide +kernel)
  refine ⟨bank_ok_fast 2387 3322 747 18393 420533089861632 3445098204118 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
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

end Koala6978.Band2581.WideData
