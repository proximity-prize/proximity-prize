import ProximityPrize.SubmissionLower.Band2371_Helper5
import ProximityPrize.SubmissionLower.Z6969Pack0590
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Koala6977.Band2371.WideData

open _root_.Lower6960 _root_.Research6969
open _root_.Research6969.TransitionBanks
open Koala6977.Band2371.Helper5 (helperBank helperReserve)
open K1 (p)
open K1_14 (Shape)
open Lower6960.HelperSource
open HelperPrefix (timesShape)
open P1_7_4 (Mass ODEGuard dotQ weightedBill)
open Far6969RescueGeometry (beforeCuts)
open _root_.Lower6960.Prefix6969Rates (RateOK curveUnit endpointDegree fixedFee)
open scoped BigOperators

abbrev count : ℕ := 21
abbrev firstHeight : ℕ := 2371
abbrev lastHeight : ℕ := 2454
abbrev agreement : ℕ := 179662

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

abbrev bankwideFree0 := Research6969.TransitionBanks.bank6 1609
theorem wideFree0 : Research6969.TransitionSources.Free 2371 0 bankwideFree0 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2371 = 34354965680 := _root_.ZVol.value_ofFast _ 179662 2371 34354965680 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2372 = 514438801660 := _root_.ZVol.value_ofFast _ 179662 2372 514438801660 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank6 1609, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree1 := Research6969.TransitionBanks.bank13 1781
theorem wideFree1 : Research6969.TransitionSources.Free 2371 1 bankwideFree1 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2371 = 39068225856 := _root_.ZVol.value_ofFast _ 179662 2371 39068225856 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2372 = 781683724998 := _root_.ZVol.value_ofFast _ 179662 2372 781683724998 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank13 1781, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree2 := Research6969.TransitionBanks.bank20 1887
theorem wideFree2 : Research6969.TransitionSources.Free 2371 2 bankwideFree2 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2371 = 71680818080 := _root_.ZVol.value_ofFast _ 179662 2371 71680818080 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2372 = 1172545099840 := _root_.ZVol.value_ofFast _ 179662 2372 1172545099840 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank20 1887, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree3 := Research6969.TransitionBanks.bank28 1971
theorem wideFree3 : Research6969.TransitionSources.Free 2371 3 bankwideFree3 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2371 = 22483664330 := _root_.ZVol.value_ofFast _ 179662 2371 22483664330 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2372 = 1616889198202 := _root_.ZVol.value_ofFast _ 179662 2372 1616889198202 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank28 1971, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree4 := Research6969.TransitionBanks.bank34 2128
theorem wideFree4 : Research6969.TransitionSources.Free 2371 4 bankwideFree4 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2371 = 113996082954 := _root_.ZVol.value_ofFast _ 179662 2371 113996082954 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2372 = 2357283902778 := _root_.ZVol.value_ofFast _ 179662 2372 2357283902778 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank34 2128, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree5 := Research6969.TransitionBanks.bank43 2512
theorem wideFree5 : Research6969.TransitionSources.Free 2371 6 bankwideFree5 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2371 = 312898967612 := _root_.ZVol.value_ofFast _ 179662 2371 312898967612 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2372 = 4454855846749 := _root_.ZVol.value_ofFast _ 179662 2372 4454855846749 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank43 2512, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree6 := Research6969.TransitionBanks.bank50 2890
theorem wideFree6 : Research6969.TransitionSources.Free 2371 8 bankwideFree6 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2371 = 224578858588 := _root_.ZVol.value_ofFast _ 179662 2371 224578858588 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2372 = 7425834545612 := _root_.ZVol.value_ofFast _ 179662 2372 7425834545612 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank50 2890, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree7 := Research6969.TransitionBanks.bank54 3282
theorem wideFree7 : Research6969.TransitionSources.Free 2371 10 bankwideFree7 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2371 = 508221985054 := _root_.ZVol.value_ofFast _ 179662 2371 508221985054 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2372 = 12417062009240 := _root_.ZVol.value_ofFast _ 179662 2372 12417062009240 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank54 3282, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree8 := Research6969.TransitionBanks.bank64 4307
theorem wideFree8 : Research6969.TransitionSources.Free 2371 14 bankwideFree8 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2371 = 1673842423326 := _root_.ZVol.value_ofFast _ 179662 2371 1673842423326 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2372 = 31670889100482 := _root_.ZVol.value_ofFast _ 179662 2372 31670889100482 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank64 4307, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree9 := Research6969.TransitionBanks.bank91 5243
theorem wideFree9 : Research6969.TransitionSources.Free 2371 20 bankwideFree9 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2371 = 2271872908080 := _root_.ZVol.value_ofFast _ 179662 2371 2271872908080 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2372 = 87440289092640 := _root_.ZVol.value_ofFast _ 179662 2372 87440289092640 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank91 5243, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree10 := Research6969.TransitionBanks.bank62 37177
theorem wideFree10 : Research6969.TransitionSources.Free 2371 20 bankwideFree10 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2371 = 1379452400466 := _root_.ZVol.value_ofFast _ 179662 2371 1379452400466 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2372 = 2121081280026087 := _root_.ZVol.value_ofFast _ 179662 2372 2121081280026087 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank62 37177, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree11 := Research6969.TransitionBanks.bank166 5033
theorem wideFree11 : Research6969.TransitionSources.Free 2371 30 bankwideFree11 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2371 = 26544765168354 := _root_.ZVol.value_ofFast _ 179662 2371 26544765168354 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2372 = 570952404434148 := _root_.ZVol.value_ofFast _ 179662 2372 570952404434148 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank166 5033, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree12 := Research6969.TransitionBanks.bank132 37627
theorem wideFree12 : Research6969.TransitionSources.Free 2371 40 bankwideFree12 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2371 = 8727306208092 := _root_.ZVol.value_ofFast _ 179662 2371 8727306208092 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2372 = 9655107920846694 := _root_.ZVol.value_ofFast _ 179662 2372 9655107920846694 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank132 37627, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree13 := Research6969.TransitionBanks.bank187 6427
theorem wideFree13 : Research6969.TransitionSources.Free 2371 40 bankwideFree13 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2371 = 87666450571024 := _root_.ZVol.value_ofFast _ 179662 2371 87666450571024 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2372 = 1323012259600184 := _root_.ZVol.value_ofFast _ 179662 2372 1323012259600184 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank187 6427, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree14 := Research6969.TransitionBanks.bank151 64339
theorem wideFree14 : Research6969.TransitionSources.Free 2371 60 bankwideFree14 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2371 = 23637994138260 := _root_.ZVol.value_ofFast _ 179662 2371 23637994138260 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2372 = 72708505038909630 := _root_.ZVol.value_ofFast _ 179662 2372 72708505038909630 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank151 64339, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree15 := Research6969.TransitionBanks.bank198 10141
theorem wideFree15 : Research6969.TransitionSources.Free 2371 60 bankwideFree15 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2371 = 54294169934873 := _root_.ZVol.value_ofFast _ 179662 2371 54294169934873 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2372 = 4996743534827440 := _root_.ZVol.value_ofFast _ 179662 2372 4996743534827440 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank198 10141, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree16 := Research6969.TransitionBanks.bank230 11500
theorem wideFree16 : Research6969.TransitionSources.Free 2371 81 bankwideFree16 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2371 = 430339886997034 := _root_.ZVol.value_ofFast _ 179662 2371 430339886997034 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2372 = 26846365634847500 := _root_.ZVol.value_ofFast _ 179662 2372 26846365634847500 (by decide +kernel)
  refine ⟨bank_ok_fast 1258 1749 391 11500 61347730554880 264101254943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree17 := Research6969.TransitionBanks.bank207 74091
theorem wideFree17 : Research6969.TransitionSources.Free 2371 100 bankwideFree17 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2371 = 87237419384792 := _root_.ZVol.value_ofFast _ 179662 2371 87237419384792 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2372 = 374910149990001310 := _root_.ZVol.value_ofFast _ 179662 2372 374910149990001310 (by decide +kernel)
  refine ⟨Research6969.TransitionBanks.rank207 74091, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree18 := Research6969.TransitionBanks.bank230 24510
theorem wideFree18 : Research6969.TransitionSources.Free 2371 121 bankwideFree18 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2371 = 1063980071997754 := _root_.ZVol.value_ofFast _ 179662 2371 1063980071997754 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2372 = 121040685176611320 := _root_.ZVol.value_ofFast _ 179662 2372 121040685176611320 (by decide +kernel)
  refine ⟨bank_ok_fast 1258 1749 391 24510 61347730554880 264101254943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree19 := Research6969.TransitionBanks.bank230 24510
theorem wideFree19 : Research6969.TransitionSources.Free 2371 121 bankwideFree19 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2371 = 1063980071997754 := _root_.ZVol.value_ofFast _ 179662 2371 1063980071997754 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2372 = 121040685176611320 := _root_.ZVol.value_ofFast _ 179662 2372 121040685176611320 (by decide +kernel)
  refine ⟨bank_ok_fast 1258 1749 391 24510 61347730554880 264101254943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bankwideFree20 := Research6969.TransitionBanks.bank256 25085
theorem wideFree20 : Research6969.TransitionSources.Free 2371 182 bankwideFree20 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2371 = 10932145243900656 := _root_.ZVol.value_ofFast _ 179662 2371 10932145243900656 (by decide +kernel)
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2372 = 862653687120282504 := _root_.ZVol.value_ofFast _ 179662 2372 862653687120282504 (by decide +kernel)
  refine ⟨bank_ok_fast 2387 3322 747 25085 420533089861632 3445098204118 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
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

def terminalShape : Shape := ⟨2978, 4145, 900, 530000⟩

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

end Koala6977.Band2371.WideData
