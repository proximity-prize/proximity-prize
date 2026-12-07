import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band2316_OrdCore
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6972.Band2316.BooksSrc
open _root_.Research6969
open PhysicalWindow
open Koala6972.Band2316.OrdinaryBounds (Source)
open Koala6972.Band2316.RectPower (Positive entry)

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

private def req_src_0 : Request := ⟨⟨⟨2000,2782,600,20000⟩,239647090278400,1641131699053⟩,28,2,1,257441,41⟩
def src_0 : Source 2316 2350 := .tri ⟨req_src_0, ⟨bank_2000_2782_600 20000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2341, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_1 : Request := ⟨⟨⟨2808,3906,854,57867⟩,669724928901120,6440035562832⟩,19,3,1,386162,23⟩
def src_1 : Source 2316 2350 := .tri ⟨req_src_1, ⟨bank_2808_3906_854 57867, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_2 : Request := ⟨⟨⟨2913,4045,897,53353⟩,754736031072256,7488345307134⟩,24,3,1,386162,25⟩
def src_2 : Source 2316 2350 := .tri ⟨req_src_2, ⟨bank_2913_4045_897 53353, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_3 : Request := ⟨⟨⟨2913,4045,897,44951⟩,754736031072256,7488345307134⟩,33,3,1,386162,29⟩
def src_3 : Source 2316 2350 := .tri ⟨req_src_3, ⟨bank_2913_4045_897 44951, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_4 : Request := ⟨⟨⟨720,1001,214,7335⟩,11149381468160,27467889943⟩,16,3,1,386162,63⟩
def src_4 : Source 2316 2350 := .tri ⟨req_src_4, ⟨bank_720_1001_214 7335, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2323, 2349, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_5 : Request := ⟨⟨⟨2913,4045,897,82260⟩,754736031072256,7488345307134⟩,40,4,1,514883,15⟩
def src_5 : Source 2316 2350 := .tri ⟨req_src_5, ⟨bank_2913_4045_897 82260, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_6 : Request := ⟨⟨⟨2000,2782,600,18268⟩,239647090278400,1641131699053⟩,40,4,1,514883,45⟩
def src_6 : Source 2316 2350 := .tri ⟨req_src_6, ⟨bank_2000_2782_600 18268, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2324, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_7 : Request := ⟨⟨⟨2913,4045,897,88423⟩,754736031072256,7488345307134⟩,70,5,1,643604,12⟩
def src_7 : Source 2316 2350 := .tri ⟨req_src_7, ⟨bank_2913_4045_897 88423, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2319, 2330, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_8 : Request := ⟨⟨⟨720,1001,214,5104⟩,11149381468160,27467889943⟩,16,5,1,643604,137⟩
def src_8 : Source 2316 2350 := .tri ⟨req_src_8, ⟨bank_720_1001_214 5104, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_9 : Request := ⟨⟨⟨2913,4045,897,29482⟩,754736031072256,7488345307134⟩,48,2,1,257441,40⟩
def src_9 : Source 2316 2350 := .tri ⟨req_src_9, ⟨bank_2913_4045_897 29482, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2319, 2330, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_10 : Request := ⟨⟨⟨720,1001,214,6935⟩,11149381468160,27467889943⟩,16,2,1,257441,68⟩
def src_10 : Source 2316 2350 := .tri ⟨req_src_10, ⟨bank_720_1001_214 6935, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2325, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_11 : Request := ⟨⟨⟨2000,2782,600,16888⟩,239647090278400,1641131699053⟩,19,2,1,257441,40⟩
def src_11 : Source 2316 2350 := .tri ⟨req_src_11, ⟨bank_2000_2782_600 16888, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2323, 2347, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_12 : Request := ⟨⟨⟨2000,2782,600,16585⟩,239647090278400,1641131699053⟩,16,2,1,257441,39⟩
def src_12 : Source 2316 2350 := .tri ⟨req_src_12, ⟨bank_2000_2782_600 16585, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2323, 2347, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_13 : Request := ⟨⟨⟨2808,3906,854,32000⟩,669724928901120,6440035562832⟩,48,3,1,386162,37⟩
def src_13 : Source 2316 2350 := .tri ⟨req_src_13, ⟨bank_2808_3906_854 32000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2316, 2319, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_14 : Request := ⟨⟨⟨720,1001,214,6592⟩,11149381468160,27467889943⟩,16,3,1,386162,69⟩
def src_14 : Source 2316 2350 := .tri ⟨req_src_14, ⟨bank_720_1001_214 6592, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_15 : Request := ⟨⟨⟨2913,4045,897,35989⟩,754736031072256,7488345307134⟩,28,3,1,386162,29⟩
def src_15 : Source 2316 2350 := .tri ⟨req_src_15, ⟨bank_2913_4045_897 35989, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_16 : Request := ⟨⟨⟨2913,4045,897,32000⟩,754736031072256,7488345307134⟩,48,3,1,386162,36⟩
def src_16 : Source 2316 2350 := .tri ⟨req_src_16, ⟨bank_2913_4045_897 32000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2316, 2319, 2328, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_17 : Request := ⟨⟨⟨2000,2782,600,16102⟩,239647090278400,1641131699053⟩,33,3,1,386162,48⟩
def src_17 : Source 2316 2350 := .tri ⟨req_src_17, ⟨bank_2000_2782_600 16102, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2326, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_18 : Request := ⟨⟨⟨2924,4062,893,33407⟩,758553969950720,7563813743010⟩,48,3,1,386162,36⟩
def src_18 : Source 2316 2350 := .tri ⟨req_src_18, ⟨bank_2924_4062_893 33407, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_19 : Request := ⟨⟨⟨2000,2782,600,16820⟩,239647090278400,1641131699053⟩,33,3,1,386162,46⟩
def src_19 : Source 2316 2350 := .tri ⟨req_src_19, ⟨bank_2000_2782_600 16820, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2325, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_20 : Request := ⟨⟨⟨2808,3906,854,81447⟩,669724928901120,6440035562832⟩,40,4,1,514883,16⟩
def src_20 : Source 2316 2350 := .tri ⟨req_src_20, ⟨bank_2808_3906_854 81447, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_21 : Request := ⟨⟨⟨2913,4045,897,54384⟩,754736031072256,7488345307134⟩,48,4,1,514883,25⟩
def src_21 : Source 2316 2350 := .tri ⟨req_src_21, ⟨bank_2913_4045_897 54384, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_22 : Request := ⟨⟨⟨2000,2782,600,21823⟩,239647090278400,1641131699053⟩,40,4,1,514883,40⟩
def src_22 : Source 2316 2350 := .tri ⟨req_src_22, ⟨bank_2000_2782_600 21823, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2320, 2335, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_23 : Request := ⟨⟨⟨2808,3906,854,32000⟩,669724928901120,6440035562832⟩,48,4,1,514883,33⟩
def src_23 : Source 2316 2350 := .tri ⟨req_src_23, ⟨bank_2808_3906_854 32000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_24 : Request := ⟨⟨⟨2000,2782,600,17295⟩,239647090278400,1641131699053⟩,16,2,1,257441,38⟩
def src_24 : Source 2316 2350 := .tri ⟨req_src_24, ⟨bank_2000_2782_600 17295, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2322, 2343, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_25 : Request := ⟨⟨⟨2000,2782,600,18219⟩,239647090278400,1641131699053⟩,16,2,1,257441,37⟩
def src_25 : Source 2316 2350 := .tri ⟨req_src_25, ⟨bank_2000_2782_600 18219, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2321, 2339, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_26 : Request := ⟨⟨⟨2808,3906,854,28349⟩,669724928901120,6440035562832⟩,40,3,1,386162,36⟩
def src_26 : Source 2316 2350 := .tri ⟨req_src_26, ⟨bank_2808_3906_854 28349, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2320, 2335, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_27 : Request := ⟨⟨⟨2955,4109,900,47363⟩,781296308060160,7897067162757⟩,21,3,1,386162,25⟩
def src_27 : Source 2316 2350 := .tri ⟨req_src_27, ⟨bank_2955_4109_900 47363, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2326, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_28 : Request := ⟨⟨⟨2913,4045,897,40923⟩,754736031072256,7488345307134⟩,28,3,1,386162,28⟩
def src_28 : Source 2316 2350 := .tri ⟨req_src_28, ⟨bank_2913_4045_897 40923, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2326, 2349, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_29 : Request := ⟨⟨⟨2000,2782,600,21680⟩,239647090278400,1641131699053⟩,19,3,1,386162,33⟩
def src_29 : Source 2316 2350 := .tri ⟨req_src_29, ⟨bank_2000_2782_600 21680, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2320, 2334, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_30 : Request := ⟨⟨⟨2000,2782,600,17622⟩,239647090278400,1641131699053⟩,19,2,1,257441,39⟩
def src_30 : Source 2316 2350 := .tri ⟨req_src_30, ⟨bank_2000_2782_600 17622, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2322, 2343, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_31 : Request := ⟨⟨⟨2924,4062,893,81419⟩,758553969950720,7563813743010⟩,21,3,1,386162,21⟩
def src_31 : Source 2316 2350 := .tri ⟨req_src_31, ⟨bank_2924_4062_893 81419, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_32 : Request := ⟨⟨⟨2000,2782,600,13963⟩,239647090278400,1641131699053⟩,21,3,1,386162,48⟩
def src_32 : Source 2316 2350 := .tri ⟨req_src_32, ⟨bank_2000_2782_600 13963, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2330, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_33 : Request := ⟨⟨⟨2924,4062,893,117430⟩,758553969950720,7563813743010⟩,48,4,1,514883,14⟩
def src_33 : Source 2316 2350 := .tri ⟨req_src_33, ⟨bank_2924_4062_893 117430, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2326, 2349, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_34 : Request := ⟨⟨⟨720,1001,214,5104⟩,11149381468160,27467889943⟩,16,4,1,514883,178⟩
def src_34 : Source 2316 2350 := .tri ⟨req_src_34, ⟨bank_720_1001_214 5104, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_35 : Request := ⟨⟨⟨2000,2782,600,57626⟩,239647090278400,1641131699053⟩,40,5,1,643604,11⟩
def src_35 : Source 2316 2350 := .tri ⟨req_src_35, ⟨bank_2000_2782_600 57626, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2319, 2331, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_36 : Request := ⟨⟨⟨720,1001,214,37006⟩,11149381468160,27467889943⟩,19,6,1,772325,9⟩
def src_36 : Source 2316 2350 := .tri ⟨req_src_36, ⟨bank_720_1001_214 37006, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2328, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_37 : Request := ⟨⟨⟨2000,2782,600,20391⟩,239647090278400,1641131699053⟩,24,2,1,257441,39⟩
def src_37 : Source 2316 2350 := .tri ⟨req_src_37, ⟨bank_2000_2782_600 20391, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2319, 2331, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_38 : Request := ⟨⟨⟨2808,3906,854,75264⟩,669724928901120,6440035562832⟩,19,3,1,386162,21⟩
def src_38 : Source 2316 2350 := .tri ⟨req_src_38, ⟨bank_2808_3906_854 75264, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_39 : Request := ⟨⟨⟨2913,4045,897,58067⟩,754736031072256,7488345307134⟩,28,3,1,386162,26⟩
def src_39 : Source 2316 2350 := .tri ⟨req_src_39, ⟨bank_2913_4045_897 58067, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2322, 2337, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_40 : Request := ⟨⟨⟨720,1001,214,8024⟩,11149381468160,27467889943⟩,16,3,1,386162,60⟩
def src_40 : Source 2316 2350 := .tri ⟨req_src_40, ⟨bank_720_1001_214 8024, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2321, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_41 : Request := ⟨⟨⟨2955,4109,900,116369⟩,781296308060160,7897067162757⟩,48,4,1,514883,14⟩
def src_41 : Source 2316 2350 := .tri ⟨req_src_41, ⟨bank_2955_4109_900 116369, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2326, 2349, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_42 : Request := ⟨⟨⟨720,1001,214,5838⟩,11149381468160,27467889943⟩,16,4,1,514883,80⟩
def src_42 : Source 2316 2350 := .tri ⟨req_src_42, ⟨bank_720_1001_214 5838, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2333, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_43 : Request := ⟨⟨⟨2808,3906,854,31312⟩,669724928901120,6440035562832⟩,40,2,1,257441,38⟩
def src_43 : Source 2316 2350 := .tri ⟨req_src_43, ⟨bank_2808_3906_854 31312, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_44 : Request := ⟨⟨⟨2913,4045,897,45684⟩,754736031072256,7488345307134⟩,24,3,1,386162,26⟩
def src_44 : Source 2316 2350 := .tri ⟨req_src_44, ⟨bank_2913_4045_897 45684, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2341, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_45 : Request := ⟨⟨⟨2000,2782,600,24155⟩,239647090278400,1641131699053⟩,28,3,1,386162,36⟩
def src_45 : Source 2316 2350 := .tri ⟨req_src_45, ⟨bank_2000_2782_600 24155, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_46 : Request := ⟨⟨⟨2000,2782,600,20568⟩,239647090278400,1641131699053⟩,24,3,1,386162,36⟩
def src_46 : Source 2316 2350 := .tri ⟨req_src_46, ⟨bank_2000_2782_600 20568, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2320, 2335, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_47 : Request := ⟨⟨⟨2808,3906,854,72720⟩,669724928901120,6440035562832⟩,33,4,1,514883,14⟩
def src_47 : Source 2316 2350 := .tri ⟨req_src_47, ⟨bank_2808_3906_854 72720, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2319, 2330, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_48 : Request := ⟨⟨⟨2913,4045,897,63315⟩,754736031072256,7488345307134⟩,58,4,1,514883,28⟩
def src_48 : Source 2316 2350 := .tri ⟨req_src_48, ⟨bank_2913_4045_897 63315, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_49 : Request := ⟨⟨⟨2808,3906,854,90808⟩,669724928901120,6440035562832⟩,40,4,1,514883,14⟩
def src_49 : Source 2316 2350 := .tri ⟨req_src_49, ⟨bank_2808_3906_854 90808, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_50 : Request := ⟨⟨⟨2808,3906,854,36858⟩,669724928901120,6440035562832⟩,40,4,1,514883,28⟩
def src_50 : Source 2316 2350 := .tri ⟨req_src_50, ⟨bank_2808_3906_854 36858, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2320, 2334, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_51 : Request := ⟨⟨⟨2000,2782,600,19519⟩,239647090278400,1641131699053⟩,16,2,1,257441,36⟩
def src_51 : Source 2316 2350 := .tri ⟨req_src_51, ⟨bank_2000_2782_600 19519, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2320, 2334, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_52 : Request := ⟨⟨⟨2808,3906,854,49376⟩,669724928901120,6440035562832⟩,24,3,1,386162,26⟩
def src_52 : Source 2316 2350 := .tri ⟨req_src_52, ⟨bank_2808_3906_854 49376, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_53 : Request := ⟨⟨⟨2000,2782,600,19029⟩,239647090278400,1641131699053⟩,19,3,1,386162,35⟩
def src_53 : Source 2316 2350 := .tri ⟨req_src_53, ⟨bank_2000_2782_600 19029, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2321, 2339, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_54 : Request := ⟨⟨⟨2000,2782,600,18680⟩,239647090278400,1641131699053⟩,16,3,1,386162,34⟩
def src_54 : Source 2316 2350 := .tri ⟨req_src_54, ⟨bank_2000_2782_600 18680, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2322, 2343, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_55 : Request := ⟨⟨⟨720,1001,214,6903⟩,11149381468160,27467889943⟩,16,3,1,386162,66⟩
def src_55 : Source 2316 2350 := .tri ⟨req_src_55, ⟨bank_720_1001_214 6903, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2325, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_56 : Request := ⟨⟨⟨2808,3906,854,127474⟩,669724928901120,6440035562832⟩,48,4,1,514883,14⟩
def src_56 : Source 2316 2350 := .tri ⟨req_src_56, ⟨bank_2808_3906_854 127474, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2341, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_57 : Request := ⟨⟨⟨2000,2782,600,46338⟩,239647090278400,1641131699053⟩,33,5,1,643604,11⟩
def src_57 : Source 2316 2350 := .tri ⟨req_src_57, ⟨bank_2000_2782_600 46338, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2320, 2335, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_58 : Request := ⟨⟨⟨720,1001,214,25356⟩,11149381468160,27467889943⟩,16,6,1,772325,9⟩
def src_58 : Source 2316 2350 := .tri ⟨req_src_58, ⟨bank_720_1001_214 25356, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2320, 2336, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_59 : Request := ⟨⟨⟨2000,2782,600,18591⟩,239647090278400,1641131699053⟩,19,2,1,257441,38⟩
def src_59 : Source 2316 2350 := .tri ⟨req_src_59, ⟨bank_2000_2782_600 18591, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2321, 2338, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_60 : Request := ⟨⟨⟨2913,4045,897,56662⟩,754736031072256,7488345307134⟩,33,3,1,386162,28⟩
def src_60 : Source 2316 2350 := .tri ⟨req_src_60, ⟨bank_2913_4045_897 56662, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2316, 2319, 2328, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_61 : Request := ⟨⟨⟨720,1001,214,5331⟩,11149381468160,27467889943⟩,16,3,1,386162,101⟩
def src_61 : Source 2316 2350 := .tri ⟨req_src_61, ⟨bank_720_1001_214 5331, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2338, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_62 : Request := ⟨⟨⟨720,1001,214,5222⟩,11149381468160,27467889943⟩,16,4,1,514883,106⟩
def src_62 : Source 2316 2350 := .tri ⟨req_src_62, ⟨bank_720_1001_214 5222, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2339, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_63 : Request := ⟨⟨⟨2808,3906,854,25636⟩,669724928901120,6440035562832⟩,33,2,1,257441,38⟩
def src_63 : Source 2316 2350 := .tri ⟨req_src_63, ⟨bank_2808_3906_854 25636, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2321, 2338, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_64 : Request := ⟨⟨⟨2808,3906,854,45006⟩,669724928901120,6440035562832⟩,28,3,1,386162,28⟩
def src_64 : Source 2316 2350 := .tri ⟨req_src_64, ⟨bank_2808_3906_854 45006, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_65 : Request := ⟨⟨⟨2000,2782,600,15785⟩,239647090278400,1641131699053⟩,24,3,1,386162,43⟩
def src_65 : Source 2316 2350 := .tri ⟨req_src_65, ⟨bank_2000_2782_600 15785, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2326, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_66 : Request := ⟨⟨⟨2000,2782,600,15167⟩,239647090278400,1641131699053⟩,21,3,1,386162,43⟩
def src_66 : Source 2316 2350 := .tri ⟨req_src_66, ⟨bank_2000_2782_600 15167, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_67 : Request := ⟨⟨⟨2000,2782,600,14796⟩,239647090278400,1641131699053⟩,19,3,1,386162,43⟩
def src_67 : Source 2316 2350 := .tri ⟨req_src_67, ⟨bank_2000_2782_600 14796, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2328, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_68 : Request := ⟨⟨⟨2913,4045,897,86875⟩,754736031072256,7488345307134⟩,40,4,1,514883,14⟩
def src_68 : Source 2316 2350 := .tri ⟨req_src_68, ⟨bank_2913_4045_897 86875, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_69 : Request := ⟨⟨⟨2000,2782,600,25026⟩,239647090278400,1641131699053⟩,28,4,1,514883,31⟩
def src_69 : Source 2316 2350 := .tri ⟨req_src_69, ⟨bank_2000_2782_600 25026, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2320, 2335, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_70 : Request := ⟨⟨⟨2000,2782,600,22248⟩,239647090278400,1641131699053⟩,24,4,1,514883,31⟩
def src_70 : Source 2316 2350 := .tri ⟨req_src_70, ⟨bank_2000_2782_600 22248, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2321, 2339, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_71 : Request := ⟨⟨⟨2000,2782,600,14553⟩,239647090278400,1641131699053⟩,16,3,1,386162,42⟩
def src_71 : Source 2316 2350 := .tri ⟨req_src_71, ⟨bank_2000_2782_600 14553, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2328, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_72 : Request := ⟨⟨⟨2000,2782,600,33165⟩,239647090278400,1641131699053⟩,16,3,1,386162,28⟩
def src_72 : Source 2316 2350 := .tri ⟨req_src_72, ⟨bank_2000_2782_600 33165, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2341, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_73 : Request := ⟨⟨⟨2924,4062,893,92735⟩,758553969950720,7563813743010⟩,21,3,1,386162,20⟩
def src_73 : Source 2316 2350 := .tri ⟨req_src_73, ⟨bank_2924_4062_893 92735, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_74 : Request := ⟨⟨⟨720,1001,214,6507⟩,11149381468160,27467889943⟩,16,3,1,386162,70⟩
def src_74 : Source 2316 2350 := .tri ⟨req_src_74, ⟨bank_720_1001_214 6507, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2328, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_75 : Request := ⟨⟨⟨2808,3906,854,42996⟩,669724928901120,6440035562832⟩,33,3,1,386162,30⟩
def src_75 : Source 2316 2350 := .tri ⟨req_src_75, ⟨bank_2808_3906_854 42996, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_76 : Request := ⟨⟨⟨720,1001,214,5104⟩,11149381468160,27467889943⟩,16,4,1,514883,131⟩
def src_76 : Source 2316 2350 := .tri ⟨req_src_76, ⟨bank_720_1001_214 5104, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_77 : Request := ⟨⟨⟨2000,2782,600,40667⟩,239647090278400,1641131699053⟩,28,5,1,643604,11⟩
def src_77 : Source 2316 2350 := .tri ⟨req_src_77, ⟨bank_2000_2782_600 40667, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2321, 2339, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_78 : Request := ⟨⟨⟨2000,2782,600,19787⟩,239647090278400,1641131699053⟩,21,2,1,257441,38⟩
def src_78 : Source 2316 2350 := .tri ⟨req_src_78, ⟨bank_2000_2782_600 19787, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2319, 2331, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_79 : Request := ⟨⟨⟨2913,4045,897,38200⟩,754736031072256,7488345307134⟩,33,3,1,386162,30⟩
def src_79 : Source 2316 2350 := .tri ⟨req_src_79, ⟨bank_2913_4045_897 38200, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2326, 2349, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_80 : Request := ⟨⟨⟨2955,4109,900,39878⟩,781296308060160,7897067162757⟩,33,3,1,386162,30⟩
def src_80 : Source 2316 2350 := .tri ⟨req_src_80, ⟨bank_2955_4109_900 39878, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2326, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_81 : Request := ⟨⟨⟨2000,2782,600,13364⟩,239647090278400,1641131699053⟩,19,3,1,386162,50⟩
def src_81 : Source 2316 2350 := .tri ⟨req_src_81, ⟨bank_2000_2782_600 13364, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2332, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_82 : Request := ⟨⟨⟨2808,3906,854,34374⟩,669724928901120,6440035562832⟩,28,3,1,386162,30⟩
def src_82 : Source 2316 2350 := .tri ⟨req_src_82, ⟨bank_2808_3906_854 34374, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_83 : Request := ⟨⟨⟨2000,2782,600,16905⟩,239647090278400,1641131699053⟩,24,4,1,514883,38⟩
def src_83 : Source 2316 2350 := .tri ⟨req_src_83, ⟨bank_2000_2782_600 16905, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2325, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_84 : Request := ⟨⟨⟨2000,2782,600,18246⟩,239647090278400,1641131699053⟩,19,4,1,514883,33⟩
def src_84 : Source 2316 2350 := .tri ⟨req_src_84, ⟨bank_2000_2782_600 18246, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2324, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_85 : Request := ⟨⟨⟨2000,2782,600,30600⟩,239647090278400,1641131699053⟩,19,3,1,386162,30⟩
def src_85 : Source 2316 2350 := .tri ⟨req_src_85, ⟨bank_2000_2782_600 30600, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2341, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_86 : Request := ⟨⟨⟨2913,4045,897,72508⟩,754736031072256,7488345307134⟩,19,3,1,386162,21⟩
def src_86 : Source 2316 2350 := .tri ⟨req_src_86, ⟨bank_2913_4045_897 72508, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_87 : Request := ⟨⟨⟨2000,2782,600,25411⟩,239647090278400,1641131699053⟩,16,3,1,386162,30⟩
def src_87 : Source 2316 2350 := .tri ⟨req_src_87, ⟨bank_2000_2782_600 25411, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_88 : Request := ⟨⟨⟨720,1001,214,5834⟩,11149381468160,27467889943⟩,16,3,1,386162,82⟩
def src_88 : Source 2316 2350 := .tri ⟨req_src_88, ⟨bank_720_1001_214 5834, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2333, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_89 : Request := ⟨⟨⟨2000,2782,600,78537⟩,239647090278400,1641131699053⟩,28,4,1,514883,14⟩
def src_89 : Source 2316 2350 := .tri ⟨req_src_89, ⟨bank_2000_2782_600 78537, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2318, 2327, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_90 : Request := ⟨⟨⟨2000,2782,600,41950⟩,239647090278400,1641131699053⟩,28,5,1,643604,10⟩
def src_90 : Source 2316 2350 := .tri ⟨req_src_90, ⟨bank_2000_2782_600 41950, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2321, 2339, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_91 : Request := ⟨⟨⟨2913,4045,897,82591⟩,754736031072256,7488345307134⟩,19,3,1,386162,20⟩
def src_91 : Source 2316 2350 := .tri ⟨req_src_91, ⟨bank_2913_4045_897 82591, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_92 : Request := ⟨⟨⟨2000,2782,600,13667⟩,239647090278400,1641131699053⟩,21,4,1,514883,48⟩
def src_92 : Source 2316 2350 := .tri ⟨req_src_92, ⟨bank_2000_2782_600 13667, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2331, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_93 : Request := ⟨⟨⟨2000,2782,600,17055⟩,239647090278400,1641131699053⟩,19,4,1,514883,35⟩
def src_93 : Source 2316 2350 := .tri ⟨req_src_93, ⟨bank_2000_2782_600 17055, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2325, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_94 : Request := ⟨⟨⟨2924,4062,893,81689⟩,758553969950720,7563813743010⟩,19,3,1,386162,20⟩
def src_94 : Source 2316 2350 := .tri ⟨req_src_94, ⟨bank_2924_4062_893 81689, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2317, 2323, 2340, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_95 : Request := ⟨⟨⟨2000,2782,600,22995⟩,239647090278400,1641131699053⟩,16,3,1,386162,31⟩
def src_95 : Source 2316 2350 := .tri ⟨req_src_95, ⟨bank_2000_2782_600 22995, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2319, 2331, 2350], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩

theorem rp_0 : Cover (Positive (entry 28 1 9 95 128720 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_1 : Cover (Positive (entry 28 2 8 111 257441 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_2 : Cover (Positive (entry 28 3 7 135 386162 500820 30000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_3 : Cover (Positive (entry 28 4 6 145 514883 500820 30000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_4 : Cover (Positive (entry 28 5 5 163 643604 500820 30000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_5 : Cover (Positive (entry 33 1 9 69 128720 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_6 : Cover (Positive (entry 41 1 9 55 128720 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_7 : Cover (Positive (entry 45 1 9 51 128720 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_8 : Cover (Positive (entry 33 2 8 73 257441 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_9 : Cover (Positive (entry 41 2 8 53 257441 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_10 : Cover (Positive (entry 45 2 8 49 257441 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_11 : Cover (Positive (entry 33 3 7 77 386162 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_12 : Cover (Positive (entry 41 3 7 53 386162 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_13 : Cover (Positive (entry 45 3 7 47 386162 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_14 : Cover (Positive (entry 33 4 6 85 514883 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_15 : Cover (Positive (entry 41 4 6 51 514883 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_16 : Cover (Positive (entry 45 4 6 9 514883 265410 265410)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_17 : Cover (Positive (entry 50 1 11 49 128720 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_18 : Cover (Positive (entry 64 1 11 43 128720 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_19 : Cover (Positive (entry 101 1 11 37 128720 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_20 : Cover (Positive (entry 161 1 11 33 128720 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_21 : Cover (Positive (entry 50 2 10 45 257441 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_22 : Cover (Positive (entry 64 2 10 39 257441 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_23 : Cover (Positive (entry 101 2 10 33 257441 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_24 : Cover (Positive (entry 161 2 10 29 257441 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_25 : Cover (Positive (entry 50 3 9 43 386162 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_26 : Cover (Positive (entry 64 3 9 35 386162 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_27 : Cover (Positive (entry 101 3 9 1 386162 380820 150000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_28 : Cover (Positive (entry 161 3 9 1 386162 430820 100000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_29 : Cover (Positive (entry 26 1 9 121 128720 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_30 : Cover (Positive (entry 26 2 8 157 257441 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_31 : Cover (Positive (entry 26 3 7 177 386162 500820 30000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_32 : Cover (Positive (entry 26 4 6 211 514883 500820 30000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_33 : Cover (Positive (entry 26 5 5 277 643604 500820 30000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_34 : Cover (Positive (entry 26 6 4 351 772325 470820 60000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_35 : Cover (Positive (entry 301 1 11 31 128720 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_36 : Cover (Positive (entry 301 2 10 27 257441 515820 15000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_37 : Cover (Positive (entry 301 3 9 1 386162 470820 60000)) 2350 2316 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩

end Koala6972.Band2316.BooksSrc
