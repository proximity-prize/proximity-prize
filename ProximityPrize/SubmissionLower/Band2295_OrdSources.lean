import ProximityPrize.SubmissionLower.Band2295_OrdCore
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6971.Band2295.OrdSources
open _root_.Research6969
open PhysicalWindow
open Koala6971.Band2295.OrdinaryBounds (Source)
open Koala6971.Band2295.RectPower (Positive entry)

private theorem bank_ok (m b j u N P : ℕ)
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

private theorem bank_720_1001_214 (u : ℕ) : P3_7_1.BankOK ⟨⟨720,1001,214,u⟩,11149381468160,27467889943⟩ :=
  bank_ok 720 1001 214 u 11149381468160 27467889943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bank_2000_2782_600 (u : ℕ) : P3_7_1.BankOK ⟨⟨2000,2782,600,u⟩,239647090278400,1641131699053⟩ :=
  bank_ok 2000 2782 600 u 239647090278400 1641131699053 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bank_2808_3906_854 (u : ℕ) : P3_7_1.BankOK ⟨⟨2808,3906,854,u⟩,669724928901120,6440035562832⟩ :=
  bank_ok 2808 3906 854 u 669724928901120 6440035562832 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bank_2913_4045_897 (u : ℕ) : P3_7_1.BankOK ⟨⟨2913,4045,897,u⟩,754736031072256,7488345307134⟩ :=
  bank_ok 2913 4045 897 u 754736031072256 7488345307134 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bank_2924_4062_893 (u : ℕ) : P3_7_1.BankOK ⟨⟨2924,4062,893,u⟩,758553969950720,7563813743010⟩ :=
  bank_ok 2924 4062 893 u 758553969950720 7563813743010 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bank_2955_4109_900 (u : ℕ) : P3_7_1.BankOK ⟨⟨2955,4109,900,u⟩,781296308060160,7897067162757⟩ :=
  bank_ok 2955 4109 900 u 781296308060160 7897067162757 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def req_src_0 : Request := ⟨⟨⟨2808,3906,854,32946⟩,669724928901120,6440035562832⟩,46,2,1,257491,40⟩
def src_0 : Source 2295 2325 := .tri ⟨req_src_0, ⟨bank_2808_3906_854 32946, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2319, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_1 : Request := ⟨⟨⟨2913,4045,897,76433⟩,754736031072256,7488345307134⟩,21,3,1,386237,22⟩
def src_1 : Source 2295 2325 := .tri ⟨req_src_1, ⟨bank_2913_4045_897 76433, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2319, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_2 : Request := ⟨⟨⟨2924,4062,893,61527⟩,758553969950720,7563813743010⟩,25,3,1,386237,25⟩
def src_2 : Source 2295 2325 := .tri ⟨req_src_2, ⟨bank_2924_4062_893 61527, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2319, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_3 : Request := ⟨⟨⟨2913,4045,897,82285⟩,754736031072256,7488345307134⟩,118,3,1,386237,31⟩
def src_3 : Source 2295 2325 := .rect req_src_3 10000 ⟨bank_2913_4045_897 82285, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2325], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_4 : Request := ⟨⟨⟨2913,4045,897,98412⟩,754736031072256,7488345307134⟩,44,4,1,514983,15⟩
def src_4 : Source 2295 2325 := .tri ⟨req_src_4, ⟨bank_2913_4045_897 98412, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2309, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_5 : Request := ⟨⟨⟨2924,4062,893,38007⟩,758553969950720,7563813743010⟩,171,4,1,514983,115⟩
def src_5 : Source 2295 2325 := .tri ⟨req_src_5, ⟨bank_2924_4062_893 38007, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2300, 2318, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_6 : Request := ⟨⟨⟨2000,2782,600,98157⟩,239647090278400,1641131699053⟩,51,5,1,643729,11⟩
def src_6 : Source 2295 2325 := .tri ⟨req_src_6, ⟨bank_2000_2782_600 98157, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2306, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_7 : Request := ⟨⟨⟨2808,3906,854,40898⟩,669724928901120,6440035562832⟩,207,5,1,643729,212⟩
def src_7 : Source 2295 2325 := .tri ⟨req_src_7, ⟨bank_2808_3906_854 40898, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2302, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_8 : Request := ⟨⟨⟨720,1001,214,39128⟩,11149381468160,27467889943⟩,19,6,1,772475,9⟩
def src_8 : Source 2295 2325 := .tri ⟨req_src_8, ⟨bank_720_1001_214 39128, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2311, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_9 : Request := ⟨⟨⟨2808,3906,854,40679⟩,669724928901120,6440035562832⟩,207,6,1,772475,210⟩
def src_9 : Source 2295 2325 := .tri ⟨req_src_9, ⟨bank_2808_3906_854 40679, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2302, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_10 : Request := ⟨⟨⟨2913,4045,897,28930⟩,754736031072256,7488345307134⟩,43,2,1,257491,39⟩
def src_10 : Source 2295 2325 := .tri ⟨req_src_10, ⟨bank_2913_4045_897 28930, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2299, 2313, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_11 : Request := ⟨⟨⟨2913,4045,897,65415⟩,754736031072256,7488345307134⟩,21,3,1,386237,23⟩
def src_11 : Source 2295 2325 := .tri ⟨req_src_11, ⟨bank_2913_4045_897 65415, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2319, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_12 : Request := ⟨⟨⟨2913,4045,897,56883⟩,754736031072256,7488345307134⟩,24,3,1,386237,25⟩
def src_12 : Source 2295 2325 := .tri ⟨req_src_12, ⟨bank_2913_4045_897 56883, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2319, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_13 : Request := ⟨⟨⟨2913,4045,897,42594⟩,754736031072256,7488345307134⟩,31,3,1,386237,29⟩
def src_13 : Source 2295 2325 := .tri ⟨req_src_13, ⟨bank_2913_4045_897 42594, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2305, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_14 : Request := ⟨⟨⟨2913,4045,897,31244⟩,754736031072256,7488345307134⟩,105,3,1,386237,62⟩
def src_14 : Source 2295 2325 := .tri ⟨req_src_14, ⟨bank_2913_4045_897 31244, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2300, 2318, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_15 : Request := ⟨⟨⟨2913,4045,897,34130⟩,754736031072256,7488345307134⟩,80,4,1,514983,44⟩
def src_15 : Source 2295 2325 := .tri ⟨req_src_15, ⟨bank_2913_4045_897 34130, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2299, 2313, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_16 : Request := ⟨⟨⟨2913,4045,897,94338⟩,754736031072256,7488345307134⟩,70,5,1,643729,11⟩
def src_16 : Source 2295 2325 := .tri ⟨req_src_16, ⟨bank_2913_4045_897 94338, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2299, 2313, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_17 : Request := ⟨⟨⟨2913,4045,897,40168⟩,754736031072256,7488345307134⟩,189,5,1,643729,137⟩
def src_17 : Source 2295 2325 := .tri ⟨req_src_17, ⟨bank_2913_4045_897 40168, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2300, 2318, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_18 : Request := ⟨⟨⟨2913,4045,897,32366⟩,754736031072256,7488345307134⟩,102,2,1,257491,62⟩
def src_18 : Source 2295 2325 := .tri ⟨req_src_18, ⟨bank_2913_4045_897 32366, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2299, 2313, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_19 : Request := ⟨⟨⟨2913,4045,897,493068⟩,754736031072256,7488345307134⟩,128,2,1,257491,31⟩
def src_19 : Source 2295 2325 := .rect req_src_19 10000 ⟨bank_2913_4045_897 493068, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2325], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_20 : Request := ⟨⟨⟨2808,3906,854,66262⟩,669724928901120,6440035562832⟩,18,3,1,386237,22⟩
def src_20 : Source 2295 2325 := .tri ⟨req_src_20, ⟨bank_2808_3906_854 66262, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2305, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_21 : Request := ⟨⟨⟨2913,4045,897,34728⟩,754736031072256,7488345307134⟩,52,3,1,386237,37⟩
def src_21 : Source 2295 2325 := .tri ⟨req_src_21, ⟨bank_2913_4045_897 34728, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2306, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_22 : Request := ⟨⟨⟨2913,4045,897,29815⟩,754736031072256,7488345307134⟩,119,3,1,386237,74⟩
def src_22 : Source 2295 2325 := .tri ⟨req_src_22, ⟨bank_2913_4045_897 29815, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2303, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_23 : Request := ⟨⟨⟨2913,4045,897,391069⟩,754736031072256,7488345307134⟩,149,3,1,386237,37⟩
def src_23 : Source 2295 2325 := .rect req_src_23 10000 ⟨bank_2913_4045_897 391069, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2325], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_24 : Request := ⟨⟨⟨2808,3906,854,80661⟩,669724928901120,6440035562832⟩,37,4,1,514983,15⟩
def src_24 : Source 2295 2325 := .tri ⟨req_src_24, ⟨bank_2808_3906_854 80661, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_25 : Request := ⟨⟨⟨2913,4045,897,57126⟩,754736031072256,7488345307134⟩,46,4,1,514983,24⟩
def src_25 : Source 2295 2325 := .tri ⟨req_src_25, ⟨bank_2913_4045_897 57126, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2309, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_26 : Request := ⟨⟨⟨2913,4045,897,49072⟩,754736031072256,7488345307134⟩,70,4,1,514983,36⟩
def src_26 : Source 2295 2325 := .tri ⟨req_src_26, ⟨bank_2913_4045_897 49072, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2319, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_27 : Request := ⟨⟨⟨2913,4045,897,39598⟩,754736031072256,7488345307134⟩,55,4,1,514983,32⟩
def src_27 : Source 2295 2325 := .tri ⟨req_src_27, ⟨bank_2913_4045_897 39598, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_28 : Request := ⟨⟨⟨2913,4045,897,28395⟩,754736031072256,7488345307134⟩,39,2,1,257491,38⟩
def src_28 : Source 2295 2325 := .tri ⟨req_src_28, ⟨bank_2913_4045_897 28395, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2299, 2314, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_29 : Request := ⟨⟨⟨2913,4045,897,32477⟩,754736031072256,7488345307134⟩,47,3,1,386237,36⟩
def src_29 : Source 2295 2325 := .tri ⟨req_src_29, ⟨bank_2913_4045_897 32477, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_30 : Request := ⟨⟨⟨2808,3906,854,28145⟩,669724928901120,6440035562832⟩,36,2,1,257491,38⟩
def src_30 : Source 2295 2325 := .tri ⟨req_src_30, ⟨bank_2808_3906_854 28145, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2299, 2313, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_31 : Request := ⟨⟨⟨2808,3906,854,32495⟩,669724928901120,6440035562832⟩,44,3,1,386237,36⟩
def src_31 : Source 2295 2325 := .tri ⟨req_src_31, ⟨bank_2808_3906_854 32495, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_32 : Request := ⟨⟨⟨2808,3906,854,29550⟩,669724928901120,6440035562832⟩,31,2,1,257491,36⟩
def src_32 : Source 2295 2325 := .tri ⟨req_src_32, ⟨bank_2808_3906_854 29550, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2309, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_33 : Request := ⟨⟨⟨2913,4045,897,430956⟩,754736031072256,7488345307134⟩,58,2,1,257491,18⟩
def src_33 : Source 2295 2325 := .rect req_src_33 10000 ⟨bank_2913_4045_897 430956, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2325], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_34 : Request := ⟨⟨⟨2808,3906,854,81064⟩,669724928901120,6440035562832⟩,21,3,1,386237,22⟩
def src_34 : Source 2295 2325 := .tri ⟨req_src_34, ⟨bank_2808_3906_854 81064, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2319, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_35 : Request := ⟨⟨⟨2808,3906,854,33556⟩,669724928901120,6440035562832⟩,55,2,1,257491,43⟩
def src_35 : Source 2295 2325 := .tri ⟨req_src_35, ⟨bank_2808_3906_854 33556, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2301, 2316, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_36 : Request := ⟨⟨⟨2913,4045,897,68183⟩,754736031072256,7488345307134⟩,24,3,1,386237,24⟩
def src_36 : Source 2295 2325 := .tri ⟨req_src_36, ⟨bank_2913_4045_897 68183, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2319, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_37 : Request := ⟨⟨⟨2913,4045,897,43418⟩,754736031072256,7488345307134⟩,25,3,1,386237,27⟩
def src_37 : Source 2295 2325 := .tri ⟨req_src_37, ⟨bank_2913_4045_897 43418, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2306, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_38 : Request := ⟨⟨⟨2913,4045,897,35907⟩,754736031072256,7488345307134⟩,37,3,1,386237,32⟩
def src_38 : Source 2295 2325 := .tri ⟨req_src_38, ⟨bank_2913_4045_897 35907, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2309, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_39 : Request := ⟨⟨⟨2913,4045,897,30022⟩,754736031072256,7488345307134⟩,123,3,1,386237,77⟩
def src_39 : Source 2295 2325 := .tri ⟨req_src_39, ⟨bank_2913_4045_897 30022, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2303, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_40 : Request := ⟨⟨⟨2913,4045,897,73560⟩,754736031072256,7488345307134⟩,39,4,1,514983,17⟩
def src_40 : Source 2295 2325 := .tri ⟨req_src_40, ⟨bank_2913_4045_897 73560, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_41 : Request := ⟨⟨⟨2913,4045,897,37309⟩,754736031072256,7488345307134⟩,76,4,1,514983,41⟩
def src_41 : Source 2295 2325 := .tri ⟨req_src_41, ⟨bank_2913_4045_897 37309, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_42 : Request := ⟨⟨⟨2913,4045,897,88074⟩,754736031072256,7488345307134⟩,70,5,1,643729,13⟩
def src_42 : Source 2295 2325 := .tri ⟨req_src_42, ⟨bank_2913_4045_897 88074, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2299, 2313, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_43 : Request := ⟨⟨⟨2913,4045,897,39146⟩,754736031072256,7488345307134⟩,178,5,1,643729,119⟩
def src_43 : Source 2295 2325 := .tri ⟨req_src_43, ⟨bank_2913_4045_897 39146, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2300, 2318, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_44 : Request := ⟨⟨⟨2913,4045,897,31547⟩,754736031072256,7488345307134⟩,55,2,1,257491,42⟩
def src_44 : Source 2295 2325 := .tri ⟨req_src_44, ⟨bank_2913_4045_897 31547, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2306, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_45 : Request := ⟨⟨⟨2913,4045,897,30625⟩,754736031072256,7488345307134⟩,115,2,1,257491,72⟩
def src_45 : Source 2295 2325 := .tri ⟨req_src_45, ⟨bank_2913_4045_897 30625, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2301, 2321, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_46 : Request := ⟨⟨⟨2808,3906,854,400966⟩,669724928901120,6440035562832⟩,136,2,1,257491,36⟩
def src_46 : Source 2295 2325 := .rect req_src_46 10000 ⟨bank_2808_3906_854 400966, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2325], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_47 : Request := ⟨⟨⟨2808,3906,854,50343⟩,669724928901120,6440035562832⟩,26,3,1,386237,27⟩
def src_47 : Source 2295 2325 := .tri ⟨req_src_47, ⟨bank_2808_3906_854 50343, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2320, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_48 : Request := ⟨⟨⟨2913,4045,897,48692⟩,754736031072256,7488345307134⟩,36,3,1,386237,30⟩
def src_48 : Source 2295 2325 := .tri ⟨req_src_48, ⟨bank_2913_4045_897 48692, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2319, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_49 : Request := ⟨⟨⟨2913,4045,897,32300⟩,754736031072256,7488345307134⟩,96,3,1,386237,56⟩
def src_49 : Source 2295 2325 := .tri ⟨req_src_49, ⟨bank_2913_4045_897 32300, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2299, 2314, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_50 : Request := ⟨⟨⟨2913,4045,897,45415⟩,754736031072256,7488345307134⟩,54,4,1,514983,30⟩
def src_50 : Source 2295 2325 := .tri ⟨req_src_50, ⟨bank_2913_4045_897 45415, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2309, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_51 : Request := ⟨⟨⟨2913,4045,897,31668⟩,754736031072256,7488345307134⟩,97,4,1,514983,54⟩
def src_51 : Source 2295 2325 := .tri ⟨req_src_51, ⟨bank_2913_4045_897 31668, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2301, 2321, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_52 : Request := ⟨⟨⟨2808,3906,854,31172⟩,669724928901120,6440035562832⟩,51,2,1,257491,42⟩
def src_52 : Source 2295 2325 := .tri ⟨req_src_52, ⟨bank_2808_3906_854 31172, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2306, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_53 : Request := ⟨⟨⟨2913,4045,897,36856⟩,754736031072256,7488345307134⟩,31,3,1,386237,30⟩
def src_53 : Source 2295 2325 := .tri ⟨req_src_53, ⟨bank_2913_4045_897 36856, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2309, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_54 : Request := ⟨⟨⟨2913,4045,897,29070⟩,754736031072256,7488345307134⟩,65,3,1,386237,44⟩
def src_54 : Source 2295 2325 := .tri ⟨req_src_54, ⟨bank_2913_4045_897 29070, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2301, 2321, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_55 : Request := ⟨⟨⟨2808,3906,854,72119⟩,669724928901120,6440035562832⟩,37,4,1,514983,17⟩
def src_55 : Source 2295 2325 := .tri ⟨req_src_55, ⟨bank_2808_3906_854 72119, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_56 : Request := ⟨⟨⟨2913,4045,897,38346⟩,754736031072256,7488345307134⟩,67,4,1,514983,37⟩
def src_56 : Source 2295 2325 := .tri ⟨req_src_56, ⟨bank_2913_4045_897 38346, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_57 : Request := ⟨⟨⟨2913,4045,897,27522⟩,754736031072256,7488345307134⟩,47,2,1,257491,41⟩
def src_57 : Source 2295 2325 := .tri ⟨req_src_57, ⟨bank_2913_4045_897 27522, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2300, 2318, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_58 : Request := ⟨⟨⟨2913,4045,897,36513⟩,754736031072256,7488345307134⟩,47,3,1,386237,35⟩
def src_58 : Source 2295 2325 := .tri ⟨req_src_58, ⟨bank_2913_4045_897 36513, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2306, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_59 : Request := ⟨⟨⟨2808,3906,854,28667⟩,669724928901120,6440035562832⟩,56,3,1,386237,42⟩
def src_59 : Source 2295 2325 := .tri ⟨req_src_59, ⟨bank_2808_3906_854 28667, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2300, 2318, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_60 : Request := ⟨⟨⟨2913,4045,897,512476⟩,754736031072256,7488345307134⟩,66,2,1,257491,19⟩
def src_60 : Source 2295 2325 := .rect req_src_60 10000 ⟨bank_2913_4045_897 512476, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2325], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_61 : Request := ⟨⟨⟨2913,4045,897,55129⟩,754736031072256,7488345307134⟩,29,3,1,386237,27⟩
def src_61 : Source 2295 2325 := .tri ⟨req_src_61, ⟨bank_2913_4045_897 55129, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2319, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_62 : Request := ⟨⟨⟨2808,3906,854,43092⟩,669724928901120,6440035562832⟩,32,3,1,386237,30⟩
def src_62 : Source 2295 2325 := .tri ⟨req_src_62, ⟨bank_2808_3906_854 43092, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2320, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_63 : Request := ⟨⟨⟨2913,4045,897,33943⟩,754736031072256,7488345307134⟩,42,3,1,386237,34⟩
def src_63 : Source 2295 2325 := .tri ⟨req_src_63, ⟨bank_2913_4045_897 33943, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2309, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_64 : Request := ⟨⟨⟨2913,4045,897,474584⟩,754736031072256,7488345307134⟩,61,3,1,386237,17⟩
def src_64 : Source 2295 2325 := .rect req_src_64 10000 ⟨bank_2913_4045_897 474584, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2325], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_65 : Request := ⟨⟨⟨2913,4045,897,30648⟩,754736031072256,7488345307134⟩,60,2,1,257491,44⟩
def src_65 : Source 2295 2325 := .tri ⟨req_src_65, ⟨bank_2913_4045_897 30648, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_66 : Request := ⟨⟨⟨2913,4045,897,50867⟩,754736031072256,7488345307134⟩,25,3,1,386237,26⟩
def src_66 : Source 2295 2325 := .tri ⟨req_src_66, ⟨bank_2913_4045_897 50867, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2305, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_67 : Request := ⟨⟨⟨2913,4045,897,45296⟩,754736031072256,7488345307134⟩,29,3,1,386237,28⟩
def src_67 : Source 2295 2325 := .tri ⟨req_src_67, ⟨bank_2913_4045_897 45296, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2305, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_68 : Request := ⟨⟨⟨2955,4109,900,38345⟩,781296308060160,7897067162757⟩,170,3,1,386237,115⟩
def src_68 : Source 2295 2325 := .tri ⟨req_src_68, ⟨bank_2955_4109_900 38345, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2300, 2317, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_69 : Request := ⟨⟨⟨2000,2782,600,306064⟩,239647090278400,1641131699053⟩,125,3,1,386237,58⟩
def src_69 : Source 2295 2325 := .rect req_src_69 10000 ⟨bank_2000_2782_600 306064, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2325], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_70 : Request := ⟨⟨⟨2913,4045,897,85235⟩,754736031072256,7488345307134⟩,45,4,1,514983,18⟩
def src_70 : Source 2295 2325 := .tri ⟨req_src_70, ⟨bank_2913_4045_897 85235, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2309, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_71 : Request := ⟨⟨⟨2913,4045,897,37119⟩,754736031072256,7488345307134⟩,71,4,1,514983,39⟩
def src_71 : Source 2295 2325 := .tri ⟨req_src_71, ⟨bank_2913_4045_897 37119, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_72 : Request := ⟨⟨⟨2924,4062,893,38377⟩,758553969950720,7563813743010⟩,169,5,1,643729,108⟩
def src_72 : Source 2295 2325 := .tri ⟨req_src_72, ⟨bank_2924_4062_893 38377, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2300, 2318, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_73 : Request := ⟨⟨⟨2913,4045,897,32087⟩,754736031072256,7488345307134⟩,110,2,1,257491,67⟩
def src_73 : Source 2295 2325 := .tri ⟨req_src_73, ⟨bank_2913_4045_897 32087, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2299, 2314, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_74 : Request := ⟨⟨⟨2913,4045,897,479845⟩,754736031072256,7488345307134⟩,138,2,1,257491,34⟩
def src_74 : Source 2295 2325 := .rect req_src_74 10000 ⟨bank_2913_4045_897 479845, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2325], Compact.rectangleCover (by decide +kernel)⟩
private def req_src_75 : Request := ⟨⟨⟨2808,3906,854,42771⟩,669724928901120,6440035562832⟩,26,3,1,386237,28⟩
def src_75 : Source 2295 2325 := .tri ⟨req_src_75, ⟨bank_2808_3906_854 42771, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2306, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_76 : Request := ⟨⟨⟨2913,4045,897,41905⟩,754736031072256,7488345307134⟩,37,3,1,386237,31⟩
def src_76 : Source 2295 2325 := .tri ⟨req_src_76, ⟨bank_2913_4045_897 41905, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2296, 2302, 2320, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_77 : Request := ⟨⟨⟨2913,4045,897,34285⟩,754736031072256,7488345307134⟩,100,3,1,386237,57⟩
def src_77 : Source 2295 2325 := .tri ⟨req_src_77, ⟨bank_2913_4045_897 34285, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_78 : Request := ⟨⟨⟨2913,4045,897,69200⟩,754736031072256,7488345307134⟩,39,4,1,514983,18⟩
def src_78 : Source 2295 2325 := .tri ⟨req_src_78, ⟨bank_2913_4045_897 69200, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_79 : Request := ⟨⟨⟨2913,4045,897,49801⟩,754736031072256,7488345307134⟩,54,4,1,514983,29⟩
def src_79 : Source 2295 2325 := .tri ⟨req_src_79, ⟨bank_2913_4045_897 49801, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2306, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_80 : Request := ⟨⟨⟨2808,3906,854,45116⟩,669724928901120,6440035562832⟩,27,3,1,386237,28⟩
def src_80 : Source 2295 2325 := .tri ⟨req_src_80, ⟨bank_2808_3906_854 45116, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2305, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_81 : Request := ⟨⟨⟨2808,3906,854,40755⟩,669724928901120,6440035562832⟩,34,3,1,386237,31⟩
def src_81 : Source 2295 2325 := .tri ⟨req_src_81, ⟨bank_2808_3906_854 40755, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2297, 2305, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_82 : Request := ⟨⟨⟨2913,4045,897,30695⟩,754736031072256,7488345307134⟩,65,3,1,386237,43⟩
def src_82 : Source 2295 2325 := .tri ⟨req_src_82, ⟨bank_2913_4045_897 30695, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2299, 2314, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_83 : Request := ⟨⟨⟨2808,3906,854,40336⟩,669724928901120,6440035562832⟩,45,4,1,514983,29⟩
def src_83 : Source 2295 2325 := .tri ⟨req_src_83, ⟨bank_2808_3906_854 40336, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2299, 2313, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_84 : Request := ⟨⟨⟨2913,4045,897,38814⟩,754736031072256,7488345307134⟩,57,4,1,514983,33⟩
def src_84 : Source 2295 2325 := .tri ⟨req_src_84, ⟨bank_2913_4045_897 38814, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2298, 2310, 2325], Compact.triangleCover (by decide +kernel)⟩⟩
private def req_src_85 : Request := ⟨⟨⟨2913,4045,897,396376⟩,754736031072256,7488345307134⟩,79,2,1,257491,21⟩
def src_85 : Source 2295 2325 := .rect req_src_85 10000 ⟨bank_2913_4045_897 396376, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2325], Compact.rectangleCover (by decide +kernel)⟩

theorem rp_0 : Cover (Positive (entry 26 1 9 217 128745 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_1 : Cover (Positive (entry 26 2 8 207 257491 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_2 : Cover (Positive (entry 26 3 7 497 386237 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_3 : Cover (Positive (entry 26 4 6 817 514983 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_4 : Cover (Positive (entry 26 5 5 1039 643729 265410 265410)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_5 : Cover (Positive (entry 26 6 4 1040 772475 265410 265410)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_6 : Cover (Positive (entry 28 1 9 217 128745 470820 60000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_7 : Cover (Positive (entry 28 2 8 118 257491 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_8 : Cover (Positive (entry 28 3 7 326 386237 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_9 : Cover (Positive (entry 28 4 6 238 514983 470820 60000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_10 : Cover (Positive (entry 28 5 5 602 643729 265410 265410)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_11 : Cover (Positive (entry 33 1 9 218 128745 470820 60000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_12 : Cover (Positive (entry 33 2 8 208 257491 470820 60000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_13 : Cover (Positive (entry 33 3 7 250 386237 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_14 : Cover (Positive (entry 33 4 6 96 514983 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_15 : Cover (Positive (entry 41 1 9 220 128745 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_16 : Cover (Positive (entry 41 2 8 61 257491 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_17 : Cover (Positive (entry 41 3 7 55 386237 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_18 : Cover (Positive (entry 41 4 6 55 514983 470820 60000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_19 : Cover (Positive (entry 45 1 9 221 128745 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_20 : Cover (Positive (entry 45 2 8 58 257491 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_21 : Cover (Positive (entry 45 3 7 47 386237 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_22 : Cover (Positive (entry 45 4 6 24 514983 265410 265410)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_23 : Cover (Positive (entry 50 1 11 218 128745 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_24 : Cover (Positive (entry 50 2 10 55 257491 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_25 : Cover (Positive (entry 50 3 9 45 386237 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_26 : Cover (Positive (entry 64 1 11 221 128745 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_27 : Cover (Positive (entry 64 2 10 50 257491 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_28 : Cover (Positive (entry 64 3 9 35 386237 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_29 : Cover (Positive (entry 101 1 11 229 128745 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_30 : Cover (Positive (entry 101 2 10 35 257491 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_31 : Cover (Positive (entry 101 3 9 23 386237 265410 265410)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_32 : Cover (Positive (entry 161 1 11 241 128745 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_33 : Cover (Positive (entry 161 2 10 33 257491 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_34 : Cover (Positive (entry 161 3 9 23 386237 265410 265410)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_35 : Cover (Positive (entry 28 1 9 206 128745 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_36 : Cover (Positive (entry 28 2 8 141 257491 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_37 : Cover (Positive (entry 28 3 7 346 386237 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_38 : Cover (Positive (entry 28 4 6 194 514983 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_39 : Cover (Positive (entry 28 5 5 504 643729 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_40 : Cover (Positive (entry 33 1 9 207 128745 470820 60000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_41 : Cover (Positive (entry 33 2 8 280 257491 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_42 : Cover (Positive (entry 33 3 7 149 386237 470820 60000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_43 : Cover (Positive (entry 33 4 6 152 514983 470820 60000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_44 : Cover (Positive (entry 41 1 9 209 128745 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_45 : Cover (Positive (entry 41 3 7 72 386237 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_46 : Cover (Positive (entry 41 4 6 65 514983 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_47 : Cover (Positive (entry 45 1 9 209 128745 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_48 : Cover (Positive (entry 45 3 7 52 386237 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_49 : Cover (Positive (entry 50 1 11 207 128745 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_50 : Cover (Positive (entry 50 2 10 54 257491 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_51 : Cover (Positive (entry 50 3 9 47 386237 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_52 : Cover (Positive (entry 64 1 11 210 128745 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_53 : Cover (Positive (entry 64 2 10 51 257491 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_54 : Cover (Positive (entry 64 3 9 39 386237 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_55 : Cover (Positive (entry 101 1 11 218 128745 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_56 : Cover (Positive (entry 101 2 10 36 257491 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_57 : Cover (Positive (entry 101 3 9 25 386237 265410 265410)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_58 : Cover (Positive (entry 161 1 11 231 128745 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_59 : Cover (Positive (entry 161 3 9 25 386237 265410 265410)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_60 : Cover (Positive (entry 28 1 9 200 128745 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_61 : Cover (Positive (entry 28 2 8 143 257491 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_62 : Cover (Positive (entry 28 3 7 487 386237 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_63 : Cover (Positive (entry 28 4 6 167 514983 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_64 : Cover (Positive (entry 28 5 5 452 643729 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_65 : Cover (Positive (entry 33 1 9 201 128745 470820 60000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_66 : Cover (Positive (entry 33 2 8 231 257491 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_67 : Cover (Positive (entry 33 3 7 144 386237 470820 60000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_68 : Cover (Positive (entry 33 4 6 108 514983 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_69 : Cover (Positive (entry 41 1 9 203 128745 470820 60000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_70 : Cover (Positive (entry 41 2 8 60 257491 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_71 : Cover (Positive (entry 41 3 7 65 386237 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_72 : Cover (Positive (entry 41 4 6 84 514983 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_73 : Cover (Positive (entry 45 1 9 204 128745 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_74 : Cover (Positive (entry 45 3 7 49 386237 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_75 : Cover (Positive (entry 50 1 11 202 128745 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_76 : Cover (Positive (entry 50 3 9 46 386237 515820 15000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_77 : Cover (Positive (entry 64 1 11 205 128745 430820 100000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_78 : Cover (Positive (entry 64 3 9 38 386237 500820 30000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_79 : Cover (Positive (entry 101 1 11 213 128745 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_80 : Cover (Positive (entry 101 3 9 26 386237 265410 265410)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_81 : Cover (Positive (entry 161 1 11 225 128745 380820 150000)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_82 : Cover (Positive (entry 161 3 9 26 386237 265410 265410)) 2325 2295 [2325] := ⟨by decide, by decide, by decide +kernel, rfl⟩

end Koala6971.Band2295.OrdSources
