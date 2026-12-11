import ProximityPrize.SubmissionLower.Band2429_OrdCore
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969CoverFast

set_option Elab.async true
-- merged module: Band2429_BooksSrc
section
set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band2429.BooksSrc
open _root_.Research6969
open PhysicalWindow
open Koala6978.Band2429.OrdinaryBounds (Source)
open Koala6978.Band2429.RectPower (Positive entry)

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

private def req_src_0 : Request := ⟨⟨⟨2000,2782,600,19415⟩,239647090278400,1641131699053⟩,28,2,1,256981,42⟩
def src_0 : Source 2429 2580 := .tri ⟨req_src_0, ⟨bank_2000_2782_600 19415, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2435, 2456, 2518, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_1 : Request := ⟨⟨⟨2808,3906,854,62475⟩,669724928901120,6440035562832⟩,19,3,1,385472,23⟩
def src_1 : Source 2429 2580 := .tri ⟨req_src_1, ⟨bank_2808_3906_854 62475, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2439, 2463, 2533, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_2 : Request := ⟨⟨⟨2808,3906,854,61054⟩,669724928901120,6440035562832⟩,21,3,1,385472,24⟩
def src_2 : Source 2429 2580 := .tri ⟨req_src_2, ⟨bank_2808_3906_854 61054, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2439, 2463, 2532, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_3 : Request := ⟨⟨⟨2913,4045,897,49265⟩,754736031072256,7488345307134⟩,24,3,1,385472,26⟩
def src_3 : Source 2429 2580 := .tri ⟨req_src_3, ⟨bank_2913_4045_897 49265, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2541, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_4 : Request := ⟨⟨⟨2913,4045,897,40949⟩,754736031072256,7488345307134⟩,33,3,1,385472,30⟩
def src_4 : Source 2429 2580 := .tri ⟨req_src_4, ⟨bank_2913_4045_897 40949, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2541, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_5 : Request := ⟨⟨⟨720,1001,214,6616⟩,11149381468160,27467889943⟩,16,3,1,385472,69⟩
def src_5 : Source 2429 2580 := .tri ⟨req_src_5, ⟨bank_720_1001_214 6616, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2446, 2504, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_6 : Request := ⟨⟨⟨2913,4045,897,81814⟩,754736031072256,7488345307134⟩,40,4,1,513963,16⟩
def src_6 : Source 2429 2580 := .tri ⟨req_src_6, ⟨bank_2913_4045_897 81814, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_7 : Request := ⟨⟨⟨2000,2782,600,17703⟩,239647090278400,1641131699053⟩,40,4,1,513963,47⟩
def src_7 : Source 2429 2580 := .tri ⟨req_src_7, ⟨bank_2000_2782_600 17703, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2441, 2480, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_8 : Request := ⟨⟨⟨2913,4045,897,92377⟩,754736031072256,7488345307134⟩,70,5,1,642454,12⟩
def src_8 : Source 2429 2580 := .tri ⟨req_src_8, ⟨bank_2913_4045_897 92377, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2491, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_9 : Request := ⟨⟨⟨720,1001,214,4932⟩,11149381468160,27467889943⟩,16,5,1,642454,136⟩
def src_9 : Source 2429 2580 := .tri ⟨req_src_9, ⟨bank_720_1001_214 4932, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2470, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_10 : Request := ⟨⟨⟨2913,4045,897,28390⟩,754736031072256,7488345307134⟩,48,2,1,256981,41⟩
def src_10 : Source 2429 2580 := .tri ⟨req_src_10, ⟨bank_2913_4045_897 28390, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2504, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_11 : Request := ⟨⟨⟨720,1001,214,6625⟩,11149381468160,27467889943⟩,16,2,1,256981,71⟩
def src_11 : Source 2429 2580 := .tri ⟨req_src_11, ⟨bank_720_1001_214 6625, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2445, 2500, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_12 : Request := ⟨⟨⟨2808,3906,854,21763⟩,669724928901120,6440035562832⟩,28,2,1,256981,41⟩
def src_12 : Source 2429 2580 := .tri ⟨req_src_12, ⟨bank_2808_3906_854 21763, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2442, 2483, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_13 : Request := ⟨⟨⟨2000,2782,600,16286⟩,239647090278400,1641131699053⟩,16,2,1,256981,40⟩
def src_13 : Source 2429 2580 := .tri ⟨req_src_13, ⟨bank_2000_2782_600 16286, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2441, 2480, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_14 : Request := ⟨⟨⟨2808,3906,854,30959⟩,669724928901120,6440035562832⟩,48,3,1,385472,38⟩
def src_14 : Source 2429 2580 := .tri ⟨req_src_14, ⟨bank_2808_3906_854 30959, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2492, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_15 : Request := ⟨⟨⟨720,1001,214,6453⟩,11149381468160,27467889943⟩,16,3,1,385472,71⟩
def src_15 : Source 2429 2580 := .tri ⟨req_src_15, ⟨bank_720_1001_214 6453, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2447, 2509, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_16 : Request := ⟨⟨⟨2913,4045,897,31023⟩,754736031072256,7488345307134⟩,48,3,1,385472,37⟩
def src_16 : Source 2429 2580 := .tri ⟨req_src_16, ⟨bank_2913_4045_897 31023, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2451, 2500, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_17 : Request := ⟨⟨⟨2808,3906,854,68231⟩,669724928901120,6440035562832⟩,33,4,1,513963,16⟩
def src_17 : Source 2429 2580 := .tri ⟨req_src_17, ⟨bank_2808_3906_854 68231, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2491, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_18 : Request := ⟨⟨⟨2913,4045,897,62585⟩,754736031072256,7488345307134⟩,48,4,1,513963,24⟩
def src_18 : Source 2429 2580 := .tri ⟨req_src_18, ⟨bank_2913_4045_897 62585, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2443, 2475, 2568, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_19 : Request := ⟨⟨⟨2913,4045,897,40588⟩,754736031072256,7488345307134⟩,58,4,1,513963,33⟩
def src_19 : Source 2429 2580 := .tri ⟨req_src_19, ⟨bank_2913_4045_897 40588, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_20 : Request := ⟨⟨⟨720,1001,214,5949⟩,11149381468160,27467889943⟩,16,4,1,513963,78⟩
def src_20 : Source 2429 2580 := .tri ⟨req_src_20, ⟨bank_720_1001_214 5949, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2453, 2534, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_21 : Request := ⟨⟨⟨2808,3906,854,50709⟩,669724928901120,6440035562832⟩,40,4,1,513963,24⟩
def src_21 : Source 2429 2580 := .tri ⟨req_src_21, ⟨bank_2808_3906_854 50709, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2447, 2488, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_22 : Request := ⟨⟨⟨2913,4045,897,49098⟩,754736031072256,7488345307134⟩,58,4,1,513963,31⟩
def src_22 : Source 2429 2580 := .tri ⟨req_src_22, ⟨bank_2913_4045_897 49098, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2542, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_23 : Request := ⟨⟨⟨2000,2782,600,16017⟩,239647090278400,1641131699053⟩,33,4,1,513963,47⟩
def src_23 : Source 2429 2580 := .tri ⟨req_src_23, ⟨bank_2000_2782_600 16017, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2445, 2496, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_24 : Request := ⟨⟨⟨2000,2782,600,27118⟩,239647090278400,1641131699053⟩,16,4,1,513963,24⟩
def src_24 : Source 2429 2580 := .tri ⟨req_src_24, ⟨bank_2000_2782_600 27118, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2435, 2456, 2519, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_25 : Request := ⟨⟨⟨2808,3906,854,21416⟩,669724928901120,6440035562832⟩,21,2,1,256981,39⟩
def src_25 : Source 2429 2580 := .tri ⟨req_src_25, ⟨bank_2808_3906_854 21416, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2442, 2483, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_26 : Request := ⟨⟨⟨2808,3906,854,21612⟩,669724928901120,6440035562832⟩,16,2,1,256981,37⟩
def src_26 : Source 2429 2580 := .tri ⟨req_src_26, ⟨bank_2808_3906_854 21612, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2442, 2483, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_27 : Request := ⟨⟨⟨2000,2782,600,22699⟩,239647090278400,1641131699053⟩,28,3,1,385472,37⟩
def src_27 : Source 2429 2580 := .tri ⟨req_src_27, ⟨bank_2000_2782_600 22699, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2493, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_28 : Request := ⟨⟨⟨2808,3906,854,45354⟩,669724928901120,6440035562832⟩,21,3,1,385472,26⟩
def src_28 : Source 2429 2580 := .tri ⟨req_src_28, ⟨bank_2808_3906_854 45354, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2542, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_29 : Request := ⟨⟨⟨2913,4045,897,38000⟩,754736031072256,7488345307134⟩,28,3,1,385472,29⟩
def src_29 : Source 2429 2580 := .tri ⟨req_src_29, ⟨bank_2913_4045_897 38000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2443, 2475, 2568, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_30 : Request := ⟨⟨⟨2000,2782,600,20695⟩,239647090278400,1641131699053⟩,19,3,1,385472,34⟩
def src_30 : Source 2429 2580 := .tri ⟨req_src_30, ⟨bank_2000_2782_600 20695, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2435, 2456, 2518, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_31 : Request := ⟨⟨⟨2000,2782,600,20861⟩,239647090278400,1641131699053⟩,28,2,1,256981,41⟩
def src_31 : Source 2429 2580 := .tri ⟨req_src_31, ⟨bank_2000_2782_600 20861, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2493, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_32 : Request := ⟨⟨⟨2913,4045,897,59652⟩,754736031072256,7488345307134⟩,19,3,1,385472,23⟩
def src_32 : Source 2429 2580 := .tri ⟨req_src_32, ⟨bank_2913_4045_897 59652, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2541, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_33 : Request := ⟨⟨⟨2913,4045,897,49278⟩,754736031072256,7488345307134⟩,21,3,1,385472,25⟩
def src_33 : Source 2429 2580 := .tri ⟨req_src_33, ⟨bank_2913_4045_897 49278, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2541, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_34 : Request := ⟨⟨⟨2913,4045,897,50004⟩,754736031072256,7488345307134⟩,33,3,1,385472,29⟩
def src_34 : Source 2429 2580 := .tri ⟨req_src_34, ⟨bank_2913_4045_897 50004, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2436, 2453, 2502, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_35 : Request := ⟨⟨⟨2000,2782,600,13559⟩,239647090278400,1641131699053⟩,33,3,1,385472,64⟩
def src_35 : Source 2429 2580 := .tri ⟨req_src_35, ⟨bank_2000_2782_600 13559, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2454, 2532, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_36 : Request := ⟨⟨⟨2000,2782,600,14731⟩,239647090278400,1641131699053⟩,33,4,1,513963,53⟩
def src_36 : Source 2429 2580 := .tri ⟨req_src_36, ⟨bank_2000_2782_600 14731, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2449, 2512, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_37 : Request := ⟨⟨⟨720,1001,214,4868⟩,11149381468160,27467889943⟩,16,5,1,642454,146⟩
def src_37 : Source 2429 2580 := .tri ⟨req_src_37, ⟨bank_720_1001_214 4868, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2472, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_38 : Request := ⟨⟨⟨2913,4045,897,31023⟩,754736031072256,7488345307134⟩,48,2,1,256981,40⟩
def src_38 : Source 2429 2580 := .tri ⟨req_src_38, ⟨bank_2913_4045_897 31023, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2443, 2475, 2568, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_39 : Request := ⟨⟨⟨720,1001,214,6537⟩,11149381468160,27467889943⟩,16,2,1,256981,72⟩
def src_39 : Source 2429 2580 := .tri ⟨req_src_39, ⟨bank_720_1001_214 6537, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2446, 2504, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_40 : Request := ⟨⟨⟨2808,3906,854,22420⟩,669724928901120,6440035562832⟩,28,2,1,256981,40⟩
def src_40 : Source 2429 2580 := .tri ⟨req_src_40, ⟨bank_2808_3906_854 22420, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2441, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_41 : Request := ⟨⟨⟨2808,3906,854,41290⟩,669724928901120,6440035562832⟩,28,3,1,385472,29⟩
def src_41 : Source 2429 2580 := .tri ⟨req_src_41, ⟨bank_2808_3906_854 41290, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2542, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_42 : Request := ⟨⟨⟨2913,4045,897,34053⟩,754736031072256,7488345307134⟩,48,3,1,385472,36⟩
def src_42 : Source 2429 2580 := .tri ⟨req_src_42, ⟨bank_2913_4045_897 34053, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2478, 2577, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_43 : Request := ⟨⟨⟨2000,2782,600,14838⟩,239647090278400,1641131699053⟩,28,3,1,385472,50⟩
def src_43 : Source 2429 2580 := .tri ⟨req_src_43, ⟨bank_2000_2782_600 14838, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2447, 2504, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_44 : Request := ⟨⟨⟨2913,4045,897,57540⟩,754736031072256,7488345307134⟩,48,4,1,513963,25⟩
def src_44 : Source 2429 2580 := .tri ⟨req_src_44, ⟨bank_2913_4045_897 57540, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2443, 2475, 2568, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_45 : Request := ⟨⟨⟨2000,2782,600,20481⟩,239647090278400,1641131699053⟩,40,4,1,513963,42⟩
def src_45 : Source 2429 2580 := .tri ⟨req_src_45, ⟨bank_2000_2782_600 20481, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2437, 2464, 2544, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_46 : Request := ⟨⟨⟨2808,3906,854,47174⟩,669724928901120,6440035562832⟩,40,4,1,513963,25⟩
def src_46 : Source 2429 2580 := .tri ⟨req_src_46, ⟨bank_2808_3906_854 47174, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2491, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_47 : Request := ⟨⟨⟨2808,3906,854,33410⟩,669724928901120,6440035562832⟩,48,4,1,513963,33⟩
def src_47 : Source 2429 2580 := .tri ⟨req_src_47, ⟨bank_2808_3906_854 33410, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2505, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_48 : Request := ⟨⟨⟨2808,3906,854,20990⟩,669724928901120,6440035562832⟩,19,2,1,256981,39⟩
def src_48 : Source 2429 2580 := .tri ⟨req_src_48, ⟨bank_2808_3906_854 20990, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2443, 2487, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_49 : Request := ⟨⟨⟨2913,4045,897,58547⟩,754736031072256,7488345307134⟩,24,3,1,385472,25⟩
def src_49 : Source 2429 2580 := .tri ⟨req_src_49, ⟨bank_2913_4045_897 58547, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2436, 2454, 2506, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_50 : Request := ⟨⟨⟨2808,3906,854,29289⟩,669724928901120,6440035562832⟩,40,3,1,385472,36⟩
def src_50 : Source 2429 2580 := .tri ⟨req_src_50, ⟨bank_2808_3906_854 29289, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2504, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_51 : Request := ⟨⟨⟨2808,3906,854,52386⟩,669724928901120,6440035562832⟩,21,3,1,385472,25⟩
def src_51 : Source 2429 2580 := .tri ⟨req_src_51, ⟨bank_2808_3906_854 52386, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2542, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_52 : Request := ⟨⟨⟨2913,4045,897,37250⟩,754736031072256,7488345307134⟩,24,3,1,385472,28⟩
def src_52 : Source 2429 2580 := .tri ⟨req_src_52, ⟨bank_2913_4045_897 37250, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_53 : Request := ⟨⟨⟨2000,2782,600,22332⟩,239647090278400,1641131699053⟩,19,3,1,385472,33⟩
def src_53 : Source 2429 2580 := .tri ⟨req_src_53, ⟨bank_2000_2782_600 22332, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2505, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_54 : Request := ⟨⟨⟨2000,2782,600,19453⟩,239647090278400,1641131699053⟩,24,2,1,256981,40⟩
def src_54 : Source 2429 2580 := .tri ⟨req_src_54, ⟨bank_2000_2782_600 19453, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2435, 2456, 2518, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_55 : Request := ⟨⟨⟨2924,4062,893,68788⟩,758553969950720,7563813743010⟩,19,3,1,385472,22⟩
def src_55 : Source 2429 2580 := .tri ⟨req_src_55, ⟨bank_2924_4062_893 68788, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2439, 2463, 2532, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_56 : Request := ⟨⟨⟨2808,3906,854,31755⟩,669724928901120,6440035562832⟩,40,3,1,385472,35⟩
def src_56 : Source 2429 2580 := .tri ⟨req_src_56, ⟨bank_2808_3906_854 31755, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2447, 2488, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_57 : Request := ⟨⟨⟨2955,4109,900,117630⟩,781296308060160,7897067162757⟩,48,4,1,513963,15⟩
def src_57 : Source 2429 2580 := .tri ⟨req_src_57, ⟨bank_2955_4109_900 117630, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2542, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_58 : Request := ⟨⟨⟨720,1001,214,4915⟩,11149381468160,27467889943⟩,16,4,1,513963,140⟩
def src_58 : Source 2429 2580 := .tri ⟨req_src_58, ⟨bank_720_1001_214 4915, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2471, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_59 : Request := ⟨⟨⟨2808,3906,854,104117⟩,669724928901120,6440035562832⟩,70,5,1,642454,11⟩
def src_59 : Source 2429 2580 := .tri ⟨req_src_59, ⟨bank_2808_3906_854 104117, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2447, 2488, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_60 : Request := ⟨⟨⟨2000,2782,600,58479⟩,239647090278400,1641131699053⟩,58,6,1,770945,9⟩
def src_60 : Source 2429 2580 := .tri ⟨req_src_60, ⟨bank_2000_2782_600 58479, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2435, 2455, 2515, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_61 : Request := ⟨⟨⟨2808,3906,854,26911⟩,669724928901120,6440035562832⟩,40,2,1,256981,40⟩
def src_61 : Source 2429 2580 := .tri ⟨req_src_61, ⟨bank_2808_3906_854 26911, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2435, 2455, 2514, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_62 : Request := ⟨⟨⟨2808,3906,854,71876⟩,669724928901120,6440035562832⟩,19,3,1,385472,22⟩
def src_62 : Source 2429 2580 := .tri ⟨req_src_62, ⟨bank_2808_3906_854 71876, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2439, 2463, 2532, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_63 : Request := ⟨⟨⟨2913,4045,897,43933⟩,754736031072256,7488345307134⟩,28,3,1,385472,28⟩
def src_63 : Source 2429 2580 := .tri ⟨req_src_63, ⟨bank_2913_4045_897 43933, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2541, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_64 : Request := ⟨⟨⟨2000,2782,600,13270⟩,239647090278400,1641131699053⟩,28,3,1,385472,61⟩
def src_64 : Source 2429 2580 := .tri ⟨req_src_64, ⟨bank_2000_2782_600 13270, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2454, 2532, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_65 : Request := ⟨⟨⟨2913,4045,897,86627⟩,754736031072256,7488345307134⟩,40,4,1,513963,15⟩
def src_65 : Source 2429 2580 := .tri ⟨req_src_65, ⟨bank_2913_4045_897 86627, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_66 : Request := ⟨⟨⟨720,1001,214,7781⟩,11149381468160,27467889943⟩,16,4,1,513963,58⟩
def src_66 : Source 2429 2580 := .tri ⟨req_src_66, ⟨bank_720_1001_214 7781, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2439, 2474, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_67 : Request := ⟨⟨⟨2913,4045,897,95566⟩,754736031072256,7488345307134⟩,70,5,1,642454,11⟩
def src_67 : Source 2429 2580 := .tri ⟨req_src_67, ⟨bank_2913_4045_897 95566, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2491, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_68 : Request := ⟨⟨⟨720,1001,214,4789⟩,11149381468160,27467889943⟩,16,5,1,642454,161⟩
def src_68 : Source 2429 2580 := .tri ⟨req_src_68, ⟨bank_720_1001_214 4789, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2474, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_69 : Request := ⟨⟨⟨2808,3906,854,29110⟩,669724928901120,6440035562832⟩,40,2,1,256981,39⟩
def src_69 : Source 2429 2580 := .tri ⟨req_src_69, ⟨bank_2808_3906_854 29110, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2447, 2488, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_70 : Request := ⟨⟨⟨2000,2782,600,12878⟩,239647090278400,1641131699053⟩,28,2,1,256981,67⟩
def src_70 : Source 2429 2580 := .tri ⟨req_src_70, ⟨bank_2000_2782_600 12878, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2456, 2540, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_71 : Request := ⟨⟨⟨2808,3906,854,22119⟩,669724928901120,6440035562832⟩,24,2,1,256981,39⟩
def src_71 : Source 2429 2580 := .tri ⟨req_src_71, ⟨bank_2808_3906_854 22119, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2441, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_72 : Request := ⟨⟨⟨2808,3906,854,48959⟩,669724928901120,6440035562832⟩,28,3,1,385472,28⟩
def src_72 : Source 2429 2580 := .tri ⟨req_src_72, ⟨bank_2808_3906_854 48959, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2436, 2454, 2506, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_73 : Request := ⟨⟨⟨720,1001,214,6085⟩,11149381468160,27467889943⟩,16,3,1,385472,77⟩
def src_73 : Source 2429 2580 := .tri ⟨req_src_73, ⟨bank_720_1001_214 6085, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2451, 2526, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_74 : Request := ⟨⟨⟨2808,3906,854,60423⟩,669724928901120,6440035562832⟩,16,3,1,385472,22⟩
def src_74 : Source 2429 2580 := .tri ⟨req_src_74, ⟨bank_2808_3906_854 60423, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2542, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_75 : Request := ⟨⟨⟨2913,4045,897,52876⟩,754736031072256,7488345307134⟩,48,4,1,513963,26⟩
def src_75 : Source 2429 2580 := .tri ⟨req_src_75, ⟨bank_2913_4045_897 52876, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2478, 2577, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_76 : Request := ⟨⟨⟨2000,2782,600,15356⟩,239647090278400,1641131699053⟩,40,4,1,513963,56⟩
def src_76 : Source 2429 2580 := .tri ⟨req_src_76, ⟨bank_2000_2782_600 15356, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2448, 2507, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_77 : Request := ⟨⟨⟨2924,4062,893,53849⟩,758553969950720,7563813743010⟩,48,4,1,513963,26⟩
def src_77 : Source 2429 2580 := .tri ⟨req_src_77, ⟨bank_2924_4062_893 53849, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_78 : Request := ⟨⟨⟨2000,2782,600,22399⟩,239647090278400,1641131699053⟩,33,4,1,513963,36⟩
def src_78 : Source 2429 2580 := .tri ⟨req_src_78, ⟨bank_2000_2782_600 22399, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2435, 2456, 2519, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_79 : Request := ⟨⟨⟨2808,3906,854,72021⟩,669724928901120,6440035562832⟩,33,4,1,513963,15⟩
def src_79 : Source 2429 2580 := .tri ⟨req_src_79, ⟨bank_2808_3906_854 72021, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2491, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_80 : Request := ⟨⟨⟨2808,3906,854,21614⟩,669724928901120,6440035562832⟩,19,2,1,256981,38⟩
def src_80 : Source 2429 2580 := .tri ⟨req_src_80, ⟨bank_2808_3906_854 21614, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2442, 2483, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_81 : Request := ⟨⟨⟨2913,4045,897,22329⟩,754736031072256,7488345307134⟩,16,2,1,256981,36⟩
def src_81 : Source 2429 2580 := .tri ⟨req_src_81, ⟨bank_2913_4045_897 22329, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2441, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_82 : Request := ⟨⟨⟨2000,2782,600,21125⟩,239647090278400,1641131699053⟩,24,3,1,385472,36⟩
def src_82 : Source 2429 2580 := .tri ⟨req_src_82, ⟨bank_2000_2782_600 21125, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2435, 2455, 2515, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_83 : Request := ⟨⟨⟨2913,4045,897,51675⟩,754736031072256,7488345307134⟩,19,3,1,385472,24⟩
def src_83 : Source 2429 2580 := .tri ⟨req_src_83, ⟨bank_2913_4045_897 51675, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2541, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_84 : Request := ⟨⟨⟨2000,2782,600,19051⟩,239647090278400,1641131699053⟩,19,2,1,256981,38⟩
def src_84 : Source 2429 2580 := .tri ⟨req_src_84, ⟨bank_2000_2782_600 19051, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2435, 2456, 2519, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_85 : Request := ⟨⟨⟨2924,4062,893,89430⟩,758553969950720,7563813743010⟩,19,3,1,385472,20⟩
def src_85 : Source 2429 2580 := .tri ⟨req_src_85, ⟨bank_2924_4062_893 89430, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2436, 2454, 2506, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_86 : Request := ⟨⟨⟨2000,2782,600,15005⟩,239647090278400,1641131699053⟩,19,3,1,385472,43⟩
def src_86 : Source 2429 2580 := .tri ⟨req_src_86, ⟨bank_2000_2782_600 15005, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2446, 2500, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_87 : Request := ⟨⟨⟨2924,4062,893,125693⟩,758553969950720,7563813743010⟩,48,4,1,513963,14⟩
def src_87 : Source 2429 2580 := .tri ⟨req_src_87, ⟨bank_2924_4062_893 125693, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2542, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_88 : Request := ⟨⟨⟨720,1001,214,4633⟩,11149381468160,27467889943⟩,16,4,1,513963,208⟩
def src_88 : Source 2429 2580 := .tri ⟨req_src_88, ⟨bank_720_1001_214 4633, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2478, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_89 : Request := ⟨⟨⟨2000,2782,600,61367⟩,239647090278400,1641131699053⟩,40,5,1,642454,10⟩
def src_89 : Source 2429 2580 := .tri ⟨req_src_89, ⟨bank_2000_2782_600 61367, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2505, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_90 : Request := ⟨⟨⟨720,1001,214,25871⟩,11149381468160,27467889943⟩,16,6,1,770945,8⟩
def src_90 : Source 2429 2580 := .tri ⟨req_src_90, ⟨bank_720_1001_214 25871, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2454, 2518, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_91 : Request := ⟨⟨⟨2808,3906,854,25481⟩,669724928901120,6440035562832⟩,28,2,1,256981,37⟩
def src_91 : Source 2429 2580 := .tri ⟨req_src_91, ⟨bank_2808_3906_854 25481, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2436, 2459, 2527, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_92 : Request := ⟨⟨⟨2808,3906,854,76960⟩,669724928901120,6440035562832⟩,16,3,1,385472,20⟩
def src_92 : Source 2429 2580 := .tri ⟨req_src_92, ⟨bank_2808_3906_854 76960, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2541, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_93 : Request := ⟨⟨⟨2000,2782,600,13000⟩,239647090278400,1641131699053⟩,21,3,1,385472,56⟩
def src_93 : Source 2429 2580 := .tri ⟨req_src_93, ⟨bank_2000_2782_600 13000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2455, 2536, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_94 : Request := ⟨⟨⟨720,1001,214,5408⟩,11149381468160,27467889943⟩,16,4,1,513963,97⟩
def src_94 : Source 2429 2580 := .tri ⟨req_src_94, ⟨bank_720_1001_214 5408, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2461, 2569, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_95 : Request := ⟨⟨⟨2808,3906,854,28551⟩,669724928901120,6440035562832⟩,33,2,1,256981,37⟩
def src_95 : Source 2429 2580 := .tri ⟨req_src_95, ⟨bank_2808_3906_854 28551, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2491, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_96 : Request := ⟨⟨⟨2913,4045,897,22274⟩,754736031072256,7488345307134⟩,19,2,1,256981,37⟩
def src_96 : Source 2429 2580 := .tri ⟨req_src_96, ⟨bank_2913_4045_897 22274, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2441, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_97 : Request := ⟨⟨⟨2000,2782,600,22887⟩,239647090278400,1641131699053⟩,24,3,1,385472,35⟩
def src_97 : Source 2429 2580 := .tri ⟨req_src_97, ⟨bank_2000_2782_600 22887, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2493, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_98 : Request := ⟨⟨⟨2000,2782,600,19456⟩,239647090278400,1641131699053⟩,19,3,1,385472,35⟩
def src_98 : Source 2429 2580 := .tri ⟨req_src_98, ⟨bank_2000_2782_600 19456, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2436, 2460, 2532, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_99 : Request := ⟨⟨⟨2913,4045,897,91520⟩,754736031072256,7488345307134⟩,40,4,1,513963,14⟩
def src_99 : Source 2429 2580 := .tri ⟨req_src_99, ⟨bank_2913_4045_897 91520, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_100 : Request := ⟨⟨⟨2000,2782,600,34689⟩,239647090278400,1641131699053⟩,33,4,1,513963,30⟩
def src_100 : Source 2429 2580 := .tri ⟨req_src_100, ⟨bank_2000_2782_600 34689, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_101 : Request := ⟨⟨⟨2000,2782,600,27532⟩,239647090278400,1641131699053⟩,28,4,1,513963,30⟩
def src_101 : Source 2429 2580 := .tri ⟨req_src_101, ⟨bank_2000_2782_600 27532, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2505, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_102 : Request := ⟨⟨⟨2000,2782,600,47115⟩,239647090278400,1641131699053⟩,16,4,1,513963,14⟩
def src_102 : Source 2429 2580 := .tri ⟨req_src_102, ⟨bank_2000_2782_600 47115, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2505, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_103 : Request := ⟨⟨⟨2808,3906,854,23381⟩,669724928901120,6440035562832⟩,16,2,1,256981,35⟩
def src_103 : Source 2429 2580 := .tri ⟨req_src_103, ⟨bank_2808_3906_854 23381, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2438, 2468, 2555, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_104 : Request := ⟨⟨⟨2913,4045,897,23473⟩,754736031072256,7488345307134⟩,24,3,1,385472,35⟩
def src_104 : Source 2429 2580 := .tri ⟨req_src_104, ⟨bank_2913_4045_897 23473, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2441, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_105 : Request := ⟨⟨⟨2808,3906,854,22330⟩,669724928901120,6440035562832⟩,16,3,1,385472,34⟩
def src_105 : Source 2429 2580 := .tri ⟨req_src_105, ⟨bank_2808_3906_854 22330, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2441, 2480, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_106 : Request := ⟨⟨⟨2000,2782,600,20635⟩,239647090278400,1641131699053⟩,19,2,1,256981,37⟩
def src_106 : Source 2429 2580 := .tri ⟨req_src_106, ⟨bank_2000_2782_600 20635, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2493, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_107 : Request := ⟨⟨⟨2000,2782,600,18648⟩,239647090278400,1641131699053⟩,16,2,1,256981,37⟩
def src_107 : Source 2429 2580 := .tri ⟨req_src_107, ⟨bank_2000_2782_600 18648, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2436, 2460, 2531, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_108 : Request := ⟨⟨⟨2955,4109,900,101651⟩,781296308060160,7897067162757⟩,21,3,1,385472,20⟩
def src_108 : Source 2429 2580 := .tri ⟨req_src_108, ⟨bank_2955_4109_900 101651, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2436, 2453, 2503, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_109 : Request := ⟨⟨⟨720,1001,214,5664⟩,11149381468160,27467889943⟩,16,3,1,385472,88⟩
def src_109 : Source 2429 2580 := .tri ⟨req_src_109, ⟨bank_720_1001_214 5664, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2457, 2551, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_110 : Request := ⟨⟨⟨2000,2782,600,12891⟩,239647090278400,1641131699053⟩,19,3,1,385472,55⟩
def src_110 : Source 2429 2580 := .tri ⟨req_src_110, ⟨bank_2000_2782_600 12891, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2455, 2536, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_111 : Request := ⟨⟨⟨2808,3906,854,144739⟩,669724928901120,6440035562832⟩,48,4,1,513963,13⟩
def src_111 : Source 2429 2580 := .tri ⟨req_src_111, ⟨bank_2808_3906_854 144739, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2541, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_112 : Request := ⟨⟨⟨720,1001,214,4479⟩,11149381468160,27467889943⟩,16,4,1,513963,301⟩
def src_112 : Source 2429 2580 := .tri ⟨req_src_112, ⟨bank_720_1001_214 4479, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2482, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_113 : Request := ⟨⟨⟨2913,4045,897,169189⟩,754736031072256,7488345307134⟩,85,5,1,642454,10⟩
def src_113 : Source 2429 2580 := .tri ⟨req_src_113, ⟨bank_2913_4045_897 169189, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2541, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_114 : Request := ⟨⟨⟨720,1001,214,4326⟩,11149381468160,27467889943⟩,16,5,1,642454,597⟩
def src_114 : Source 2429 2580 := .tri ⟨req_src_114, ⟨bank_720_1001_214 4326, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2487, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_115 : Request := ⟨⟨⟨2000,2782,600,49064⟩,239647090278400,1641131699053⟩,33,5,1,642454,10⟩
def src_115 : Source 2429 2580 := .tri ⟨req_src_115, ⟨bank_2000_2782_600 49064, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2435, 2456, 2519, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_116 : Request := ⟨⟨⟨2913,4045,897,206796⟩,754736031072256,7488345307134⟩,120,6,1,770945,8⟩
def src_116 : Source 2429 2580 := .tri ⟨req_src_116, ⟨bank_2913_4045_897 206796, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2541, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_117 : Request := ⟨⟨⟨720,1001,214,5727⟩,11149381468160,27467889943⟩,33,6,1,770945,875⟩
def src_117 : Source 2429 2580 := .tri ⟨req_src_117, ⟨bank_720_1001_214 5727, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2468, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_118 : Request := ⟨⟨⟨2913,4045,897,52763⟩,754736031072256,7488345307134⟩,28,3,1,385472,27⟩
def src_118 : Source 2429 2580 := .tri ⟨req_src_118, ⟨bank_2913_4045_897 52763, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2436, 2453, 2503, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_119 : Request := ⟨⟨⟨720,1001,214,5555⟩,11149381468160,27467889943⟩,16,3,1,385472,92⟩
def src_119 : Source 2429 2580 := .tri ⟨req_src_119, ⟨bank_720_1001_214 5555, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2459, 2559, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_120 : Request := ⟨⟨⟨2955,4109,900,131012⟩,781296308060160,7897067162757⟩,48,4,1,513963,13⟩
def src_120 : Source 2429 2580 := .tri ⟨req_src_120, ⟨bank_2955_4109_900 131012, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2542, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_121 : Request := ⟨⟨⟨720,1001,214,5226⟩,11149381468160,27467889943⟩,16,4,1,513963,108⟩
def src_121 : Source 2429 2580 := .tri ⟨req_src_121, ⟨bank_720_1001_214 5226, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2464, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_122 : Request := ⟨⟨⟨2000,2782,600,15730⟩,239647090278400,1641131699053⟩,21,3,1,385472,42⟩
def src_122 : Source 2429 2580 := .tri ⟨req_src_122, ⟨bank_2000_2782_600 15730, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2444, 2492, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_123 : Request := ⟨⟨⟨2000,2782,600,15316⟩,239647090278400,1641131699053⟩,19,3,1,385472,42⟩
def src_123 : Source 2429 2580 := .tri ⟨req_src_123, ⟨bank_2000_2782_600 15316, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2445, 2496, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_124 : Request := ⟨⟨⟨2913,4045,897,42350⟩,754736031072256,7488345307134⟩,24,3,1,385472,27⟩
def src_124 : Source 2429 2580 := .tri ⟨req_src_124, ⟨bank_2913_4045_897 42350, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2443, 2475, 2568, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_125 : Request := ⟨⟨⟨2000,2782,600,15061⟩,239647090278400,1641131699053⟩,16,3,1,385472,41⟩
def src_125 : Source 2429 2580 := .tri ⟨req_src_125, ⟨bank_2000_2782_600 15061, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2445, 2496, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_126 : Request := ⟨⟨⟨2913,4045,897,96480⟩,754736031072256,7488345307134⟩,40,4,1,513963,13⟩
def src_126 : Source 2429 2580 := .tri ⟨req_src_126, ⟨bank_2913_4045_897 96480, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_127 : Request := ⟨⟨⟨2000,2782,600,25742⟩,239647090278400,1641131699053⟩,28,4,1,513963,31⟩
def src_127 : Source 2429 2580 := .tri ⟨req_src_127, ⟨bank_2000_2782_600 25742, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2506, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_128 : Request := ⟨⟨⟨2000,2782,600,22777⟩,239647090278400,1641131699053⟩,24,4,1,513963,31⟩
def src_128 : Source 2429 2580 := .tri ⟨req_src_128, ⟨bank_2000_2782_600 22777, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2436, 2460, 2531, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_129 : Request := ⟨⟨⟨2000,2782,600,49441⟩,239647090278400,1641131699053⟩,16,4,1,513963,13⟩
def src_129 : Source 2429 2580 := .tri ⟨req_src_129, ⟨bank_2000_2782_600 49441, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2505, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_130 : Request := ⟨⟨⟨2955,4109,900,88816⟩,781296308060160,7897067162757⟩,19,3,1,385472,20⟩
def src_130 : Source 2429 2580 := .tri ⟨req_src_130, ⟨bank_2955_4109_900 88816, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2439, 2462, 2529, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_131 : Request := ⟨⟨⟨2808,3906,854,33877⟩,669724928901120,6440035562832⟩,16,3,1,385472,27⟩
def src_131 : Source 2429 2580 := .tri ⟨req_src_131, ⟨bank_2808_3906_854 33877, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2451, 2501, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_132 : Request := ⟨⟨⟨2955,4109,900,114863⟩,781296308060160,7897067162757⟩,21,3,1,385472,19⟩
def src_132 : Source 2429 2580 := .tri ⟨req_src_132, ⟨bank_2955_4109_900 114863, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2436, 2453, 2503, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_133 : Request := ⟨⟨⟨720,1001,214,5865⟩,11149381468160,27467889943⟩,16,3,1,385472,82⟩
def src_133 : Source 2429 2580 := .tri ⟨req_src_133, ⟨bank_720_1001_214 5865, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2454, 2539, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_134 : Request := ⟨⟨⟨2955,4109,900,99875⟩,781296308060160,7897067162757⟩,19,3,1,385472,19⟩
def src_134 : Source 2429 2580 := .tri ⟨req_src_134, ⟨bank_2955_4109_900 99875, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2436, 2454, 2506, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_135 : Request := ⟨⟨⟨2000,2782,600,13861⟩,239647090278400,1641131699053⟩,19,3,1,385472,48⟩
def src_135 : Source 2429 2580 := .tri ⟨req_src_135, ⟨bank_2000_2782_600 13861, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2450, 2516, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_136 : Request := ⟨⟨⟨720,1001,214,4459⟩,11149381468160,27467889943⟩,16,4,1,513963,321⟩
def src_136 : Source 2429 2580 := .tri ⟨req_src_136, ⟨bank_720_1001_214 4459, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2483, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_137 : Request := ⟨⟨⟨2808,3906,854,100796⟩,669724928901120,6440035562832⟩,40,4,1,513963,13⟩
def src_137 : Source 2429 2580 := .tri ⟨req_src_137, ⟨bank_2808_3906_854 100796, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_138 : Request := ⟨⟨⟨720,1001,214,5196⟩,11149381468160,27467889943⟩,28,6,1,770945,923⟩
def src_138 : Source 2429 2580 := .tri ⟨req_src_138, ⟨bank_720_1001_214 5196, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2474, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_139 : Request := ⟨⟨⟨2924,4062,893,100884⟩,758553969950720,7563813743010⟩,19,3,1,385472,19⟩
def src_139 : Source 2429 2580 := .tri ⟨req_src_139, ⟨bank_2924_4062_893 100884, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2436, 2454, 2506, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_140 : Request := ⟨⟨⟨2955,4109,900,65802⟩,781296308060160,7897067162757⟩,28,3,1,385472,26⟩
def src_140 : Source 2429 2580 := .tri ⟨req_src_140, ⟨bank_2955_4109_900 65802, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2436, 2453, 2503, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_141 : Request := ⟨⟨⟨720,1001,214,5791⟩,11149381468160,27467889943⟩,16,3,1,385472,84⟩
def src_141 : Source 2429 2580 := .tri ⟨req_src_141, ⟨bank_720_1001_214 5791, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2455, 2543, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_142 : Request := ⟨⟨⟨720,1001,214,5092⟩,11149381468160,27467889943⟩,16,4,1,513963,119⟩
def src_142 : Source 2429 2580 := .tri ⟨req_src_142, ⟨bank_720_1001_214 5092, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2467, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_143 : Request := ⟨⟨⟨2913,4045,897,29380⟩,754736031072256,7488345307134⟩,33,2,1,256981,36⟩
def src_143 : Source 2429 2580 := .tri ⟨req_src_143, ⟨bank_2913_4045_897 29380, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2447, 2488, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_144 : Request := ⟨⟨⟨2808,3906,854,53579⟩,669724928901120,6440035562832⟩,24,3,1,385472,26⟩
def src_144 : Source 2429 2580 := .tri ⟨req_src_144, ⟨bank_2808_3906_854 53579, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2439, 2463, 2532, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_145 : Request := ⟨⟨⟨2000,2782,600,16565⟩,239647090278400,1641131699053⟩,21,3,1,385472,40⟩
def src_145 : Source 2429 2580 := .tri ⟨req_src_145, ⟨bank_2000_2782_600 16565, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2442, 2483, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_146 : Request := ⟨⟨⟨2000,2782,600,16067⟩,239647090278400,1641131699053⟩,19,3,1,385472,40⟩
def src_146 : Source 2429 2580 := .tri ⟨req_src_146, ⟨bank_2000_2782_600 16067, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2443, 2488, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_147 : Request := ⟨⟨⟨2000,2782,600,15406⟩,239647090278400,1641131699053⟩,16,3,1,385472,40⟩
def src_147 : Source 2429 2580 := .tri ⟨req_src_147, ⟨bank_2000_2782_600 15406, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2444, 2492, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_148 : Request := ⟨⟨⟨2000,2782,600,21613⟩,239647090278400,1641131699053⟩,24,4,1,513963,32⟩
def src_148 : Source 2429 2580 := .tri ⟨req_src_148, ⟨bank_2000_2782_600 21613, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2437, 2463, 2541, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_149 : Request := ⟨⟨⟨2808,3906,854,79797⟩,669724928901120,6440035562832⟩,33,4,1,513963,13⟩
def src_149 : Source 2429 2580 := .tri ⟨req_src_149, ⟨bank_2808_3906_854 79797, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2491, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_150 : Request := ⟨⟨⟨2000,2782,600,21114⟩,239647090278400,1641131699053⟩,21,4,1,513963,31⟩
def src_150 : Source 2429 2580 := .tri ⟨req_src_150, ⟨bank_2000_2782_600 21114, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2437, 2464, 2544, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_151 : Request := ⟨⟨⟨2000,2782,600,14757⟩,239647090278400,1641131699053⟩,16,3,1,385472,42⟩
def src_151 : Source 2429 2580 := .tri ⟨req_src_151, ⟨bank_2000_2782_600 14757, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2446, 2500, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_152 : Request := ⟨⟨⟨2000,2782,600,20100⟩,239647090278400,1641131699053⟩,16,2,1,256981,36⟩
def src_152 : Source 2429 2580 := .tri ⟨req_src_152, ⟨bank_2000_2782_600 20100, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2505, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_153 : Request := ⟨⟨⟨720,1001,214,5634⟩,11149381468160,27467889943⟩,16,3,1,385472,89⟩
def src_153 : Source 2429 2580 := .tri ⟨req_src_153, ⟨bank_720_1001_214 5634, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2457, 2552, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_154 : Request := ⟨⟨⟨2000,2782,600,12682⟩,239647090278400,1641131699053⟩,16,3,1,385472,54⟩
def src_154 : Source 2429 2580 := .tri ⟨req_src_154, ⟨bank_2000_2782_600 12682, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2456, 2540, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_155 : Request := ⟨⟨⟨720,1001,214,4443⟩,11149381468160,27467889943⟩,16,4,1,513963,339⟩
def src_155 : Source 2429 2580 := .tri ⟨req_src_155, ⟨bank_720_1001_214 4443, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2484, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_156 : Request := ⟨⟨⟨2808,3906,854,208365⟩,669724928901120,6440035562832⟩,85,5,1,642454,10⟩
def src_156 : Source 2429 2580 := .tri ⟨req_src_156, ⟨bank_2808_3906_854 208365, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2439, 2463, 2532, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_157 : Request := ⟨⟨⟨720,1001,214,5189⟩,11149381468160,27467889943⟩,28,6,1,770945,964⟩
def src_157 : Source 2429 2580 := .tri ⟨req_src_157, ⟨bank_720_1001_214 5189, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2474, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_158 : Request := ⟨⟨⟨2808,3906,854,25147⟩,669724928901120,6440035562832⟩,24,2,1,256981,36⟩
def src_158 : Source 2429 2580 := .tri ⟨req_src_158, ⟨bank_2808_3906_854 25147, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2436, 2460, 2530, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_159 : Request := ⟨⟨⟨2808,3906,854,86141⟩,669724928901120,6440035562832⟩,16,3,1,385472,19⟩
def src_159 : Source 2429 2580 := .tri ⟨req_src_159, ⟨bank_2808_3906_854 86141, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2439, 2463, 2533, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_160 : Request := ⟨⟨⟨2913,4045,897,66305⟩,754736031072256,7488345307134⟩,28,3,1,385472,26⟩
def src_160 : Source 2429 2580 := .tri ⟨req_src_160, ⟨bank_2913_4045_897 66305, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2435, 2450, 2493, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_161 : Request := ⟨⟨⟨720,1001,214,5007⟩,11149381468160,27467889943⟩,16,4,1,513963,128⟩
def src_161 : Source 2429 2580 := .tri ⟨req_src_161, ⟨bank_720_1001_214 5007, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2469, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_162 : Request := ⟨⟨⟨2000,2782,600,42933⟩,239647090278400,1641131699053⟩,28,5,1,642454,10⟩
def src_162 : Source 2429 2580 := .tri ⟨req_src_162, ⟨bank_2000_2782_600 42933, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2436, 2460, 2532, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_163 : Request := ⟨⟨⟨2808,3906,854,27297⟩,669724928901120,6440035562832⟩,28,2,1,256981,36⟩
def src_163 : Source 2429 2580 := .tri ⟨req_src_163, ⟨bank_2808_3906_854 27297, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2504, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_164 : Request := ⟨⟨⟨2000,2782,600,16119⟩,239647090278400,1641131699053⟩,21,3,1,385472,41⟩
def src_164 : Source 2429 2580 := .tri ⟨req_src_164, ⟨bank_2000_2782_600 16119, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2443, 2488, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_165 : Request := ⟨⟨⟨2000,2782,600,15667⟩,239647090278400,1641131699053⟩,19,3,1,385472,41⟩
def src_165 : Source 2429 2580 := .tri ⟨req_src_165, ⟨bank_2000_2782_600 15667, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2444, 2492, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_166 : Request := ⟨⟨⟨2913,4045,897,24671⟩,754736031072256,7488345307134⟩,33,4,1,513963,34⟩
def src_166 : Source 2429 2580 := .tri ⟨req_src_166, ⟨bank_2913_4045_897 24671, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2441, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_167 : Request := ⟨⟨⟨2913,4045,897,24964⟩,754736031072256,7488345307134⟩,28,4,1,513963,32⟩
def src_167 : Source 2429 2580 := .tri ⟨req_src_167, ⟨bank_2913_4045_897 24964, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2441, 2478, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_168 : Request := ⟨⟨⟨2808,3906,854,37442⟩,669724928901120,6440035562832⟩,16,3,1,385472,26⟩
def src_168 : Source 2429 2580 := .tri ⟨req_src_168, ⟨bank_2808_3906_854 37442, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2447, 2488, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_169 : Request := ⟨⟨⟨720,1001,214,5421⟩,11149381468160,27467889943⟩,16,3,1,385472,98⟩
def src_169 : Source 2429 2580 := .tri ⟨req_src_169, ⟨bank_720_1001_214 5421, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2461, 2568, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_170 : Request := ⟨⟨⟨2000,2782,600,12153⟩,239647090278400,1641131699053⟩,16,3,1,385472,60⟩
def src_170 : Source 2429 2580 := .tri ⟨req_src_170, ⟨bank_2000_2782_600 12153, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2459, 2552, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_171 : Request := ⟨⟨⟨720,1001,214,4427⟩,11149381468160,27467889943⟩,16,4,1,513963,359⟩
def src_171 : Source 2429 2580 := .tri ⟨req_src_171, ⟨bank_720_1001_214 4427, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2484, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_172 : Request := ⟨⟨⟨2808,3906,854,107579⟩,669724928901120,6440035562832⟩,70,5,1,642454,10⟩
def src_172 : Source 2429 2580 := .tri ⟨req_src_172, ⟨bank_2808_3906_854 107579, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2447, 2488, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_173 : Request := ⟨⟨⟨720,1001,214,5182⟩,11149381468160,27467889943⟩,28,6,1,770945,1010⟩
def src_173 : Source 2429 2580 := .tri ⟨req_src_173, ⟨bank_720_1001_214 5182, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2475, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_174 : Request := ⟨⟨⟨2000,2782,600,33591⟩,239647090278400,1641131699053⟩,33,6,1,770945,8⟩
def src_174 : Source 2429 2580 := .tri ⟨req_src_174, ⟨bank_2000_2782_600 33591, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2440, 2476, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_175 : Request := ⟨⟨⟨2913,4045,897,103408⟩,754736031072256,7488345307134⟩,19,3,1,385472,19⟩
def src_175 : Source 2429 2580 := .tri ⟨req_src_175, ⟨bank_2913_4045_897 103408, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2430, 2436, 2453, 2503, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_176 : Request := ⟨⟨⟨720,1001,214,5220⟩,11149381468160,27467889943⟩,16,3,1,385472,110⟩
def src_176 : Source 2429 2580 := .tri ⟨req_src_176, ⟨bank_720_1001_214 5220, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2464, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_177 : Request := ⟨⟨⟨720,1001,214,4922⟩,11149381468160,27467889943⟩,16,4,1,513963,139⟩
def src_177 : Source 2429 2580 := .tri ⟨req_src_177, ⟨bank_720_1001_214 4922, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2471, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_178 : Request := ⟨⟨⟨2000,2782,600,14569⟩,239647090278400,1641131699053⟩,21,3,1,385472,46⟩
def src_178 : Source 2429 2580 := .tri ⟨req_src_178, ⟨bank_2000_2782_600 14569, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2448, 2507, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_179 : Request := ⟨⟨⟨2000,2782,600,14479⟩,239647090278400,1641131699053⟩,19,3,1,385472,45⟩
def src_179 : Source 2429 2580 := .tri ⟨req_src_179, ⟨bank_2000_2782_600 14479, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2448, 2508, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_180 : Request := ⟨⟨⟨2000,2782,600,14728⟩,239647090278400,1641131699053⟩,19,3,1,385472,44⟩
def src_180 : Source 2429 2580 := .tri ⟨req_src_180, ⟨bank_2000_2782_600 14728, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2447, 2504, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_181 : Request := ⟨⟨⟨2000,2782,600,15686⟩,239647090278400,1641131699053⟩,21,4,1,513963,40⟩
def src_181 : Source 2429 2580 := .tri ⟨req_src_181, ⟨bank_2000_2782_600 15686, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2445, 2496, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_182 : Request := ⟨⟨⟨2000,2782,600,18576⟩,239647090278400,1641131699053⟩,19,4,1,513963,33⟩
def src_182 : Source 2429 2580 := .tri ⟨req_src_182, ⟨bank_2000_2782_600 18576, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2440, 2475, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_183 : Request := ⟨⟨⟨2808,3906,854,24651⟩,669724928901120,6440035562832⟩,16,2,1,256981,34⟩
def src_183 : Source 2429 2580 := .tri ⟨req_src_183, ⟨bank_2808_3906_854 24651, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2437, 2463, 2539, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_184 : Request := ⟨⟨⟨2808,3906,854,45553⟩,669724928901120,6440035562832⟩,24,3,1,385472,27⟩
def src_184 : Source 2429 2580 := .tri ⟨req_src_184, ⟨bank_2808_3906_854 45553, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2431, 2440, 2466, 2542, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_185 : Request := ⟨⟨⟨720,1001,214,5168⟩,11149381468160,27467889943⟩,16,3,1,385472,114⟩
def src_185 : Source 2429 2580 := .tri ⟨req_src_185, ⟨bank_720_1001_214 5168, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2465, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_186 : Request := ⟨⟨⟨720,1001,214,6250⟩,11149381468160,27467889943⟩,16,3,1,385472,74⟩
def src_186 : Source 2429 2580 := .tri ⟨req_src_186, ⟨bank_720_1001_214 6250, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2449, 2517, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_187 : Request := ⟨⟨⟨720,1001,214,4403⟩,11149381468160,27467889943⟩,16,4,1,513963,396⟩
def src_187 : Source 2429 2580 := .tri ⟨req_src_187, ⟨bank_720_1001_214 4403, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2485, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_188 : Request := ⟨⟨⟨2000,2782,600,69261⟩,239647090278400,1641131699053⟩,24,4,1,513963,13⟩
def src_188 : Source 2429 2580 := .tri ⟨req_src_188, ⟨bank_2000_2782_600 69261, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2480, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_189 : Request := ⟨⟨⟨2000,2782,600,86143⟩,239647090278400,1641131699053⟩,48,5,1,642454,10⟩
def src_189 : Source 2429 2580 := .tri ⟨req_src_189, ⟨bank_2000_2782_600 86143, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2432, 2444, 2480, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_190 : Request := ⟨⟨⟨720,1001,214,4826⟩,11149381468160,27467889943⟩,24,6,1,770945,1098⟩
def src_190 : Source 2429 2580 := .tri ⟨req_src_190, ⟨bank_720_1001_214 4826, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2480, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_191 : Request := ⟨⟨⟨2955,4109,900,67542⟩,781296308060160,7897067162757⟩,33,3,1,385472,28⟩
def src_191 : Source 2429 2580 := .tri ⟨req_src_191, ⟨bank_2955_4109_900 67542, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2429, 2432, 2441, 2467, 2543, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_192 : Request := ⟨⟨⟨720,1001,214,4954⟩,11149381468160,27467889943⟩,16,3,1,385472,136⟩
def src_192 : Source 2429 2580 := .tri ⟨req_src_192, ⟨bank_720_1001_214 4954, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2470, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_193 : Request := ⟨⟨⟨2000,2782,600,39040⟩,239647090278400,1641131699053⟩,24,5,1,642454,10⟩
def src_193 : Source 2429 2580 := .tri ⟨req_src_193, ⟨bank_2000_2782_600 39040, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2437, 2464, 2544, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_194 : Request := ⟨⟨⟨2913,4045,897,28282⟩,754736031072256,7488345307134⟩,28,2,1,256981,35⟩
def src_194 : Source 2429 2580 := .tri ⟨req_src_194, ⟨bank_2913_4045_897 28282, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2451, 2500, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_195 : Request := ⟨⟨⟨720,1001,214,7346⟩,11149381468160,27467889943⟩,16,3,1,385472,63⟩
def src_195 : Source 2429 2580 := .tri ⟨req_src_195, ⟨bank_720_1001_214 7346, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2440, 2479, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_196 : Request := ⟨⟨⟨2000,2782,600,13308⟩,239647090278400,1641131699053⟩,16,3,1,385472,49⟩
def src_196 : Source 2429 2580 := .tri ⟨req_src_196, ⟨bank_2000_2782_600 13308, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2452, 2524, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_197 : Request := ⟨⟨⟨2000,2782,600,13298⟩,239647090278400,1641131699053⟩,19,4,1,513963,50⟩
def src_197 : Source 2429 2580 := .tri ⟨req_src_197, ⟨bank_2000_2782_600 13298, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2453, 2528, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_198 : Request := ⟨⟨⟨2000,2782,600,16557⟩,239647090278400,1641131699053⟩,16,4,1,513963,35⟩
def src_198 : Source 2429 2580 := .tri ⟨req_src_198, ⟨bank_2000_2782_600 16557, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2443, 2488, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_199 : Request := ⟨⟨⟨2808,3906,854,33455⟩,669724928901120,6440035562832⟩,19,3,1,385472,28⟩
def src_199 : Source 2429 2580 := .tri ⟨req_src_199, ⟨bank_2808_3906_854 33455, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2433, 2448, 2492, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩
private def req_src_200 : Request := ⟨⟨⟨2808,3906,854,31004⟩,669724928901120,6440035562832⟩,16,3,1,385472,28⟩
def src_200 : Source 2429 2580 := .tri ⟨req_src_200, ⟨bank_2808_3906_854 31004, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2434, 2452, 2504, 2580], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩

theorem rp_0 : Cover (Positive (entry 28 1 9 97 128490 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_1 : Cover (Positive (entry 28 2 8 113 256981 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_2 : Cover (Positive (entry 28 3 7 137 385472 500820 30000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_3 : Cover (Positive (entry 28 4 6 147 513963 500820 30000)) 2580 2429 [2455, 2490, 2530, 2580] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩⟩⟩
theorem rp_4 : Cover (Positive (entry 28 5 5 167 642454 500820 30000)) 2580 2429 [2455, 2490, 2530, 2580] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩⟩⟩
theorem rp_5 : Cover (Positive (entry 33 1 9 71 128490 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_6 : Cover (Positive (entry 41 1 9 55 128490 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_7 : Cover (Positive (entry 45 1 9 51 128490 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_8 : Cover (Positive (entry 33 2 8 73 256981 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_9 : Cover (Positive (entry 41 2 8 55 256981 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_10 : Cover (Positive (entry 45 2 8 49 256981 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_11 : Cover (Positive (entry 33 3 7 79 385472 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_12 : Cover (Positive (entry 41 3 7 53 385472 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_13 : Cover (Positive (entry 45 3 7 47 385472 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_14 : Cover (Positive (entry 33 4 6 87 513963 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_15 : Cover (Positive (entry 41 4 6 53 513963 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_16 : Cover (Positive (entry 45 4 6 25 513963 265410 265410)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_17 : Cover (Positive (entry 50 1 11 49 128490 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_18 : Cover (Positive (entry 64 1 11 43 128490 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_19 : Cover (Positive (entry 101 1 11 37 128490 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_20 : Cover (Positive (entry 161 1 11 33 128490 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_21 : Cover (Positive (entry 50 2 10 47 256981 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_22 : Cover (Positive (entry 64 2 10 39 256981 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_23 : Cover (Positive (entry 101 2 10 33 256981 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_24 : Cover (Positive (entry 161 2 10 29 256981 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_25 : Cover (Positive (entry 50 3 9 43 385472 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_26 : Cover (Positive (entry 64 3 9 35 385472 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_27 : Cover (Positive (entry 101 3 9 1 385472 265410 265410)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_28 : Cover (Positive (entry 161 3 9 1 385472 430820 100000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_29 : Cover (Positive (entry 26 1 9 123 128490 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_30 : Cover (Positive (entry 26 2 8 161 256981 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_31 : Cover (Positive (entry 26 3 7 181 385472 500820 30000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_32 : Cover (Positive (entry 26 4 6 217 513963 500820 30000)) 2580 2429 [2455, 2490, 2530, 2580] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩⟩⟩
theorem rp_33 : Cover (Positive (entry 26 5 5 289 642454 500820 30000)) 2580 2429 [2455, 2490, 2530, 2580] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩⟩⟩
theorem rp_34 : Cover (Positive (entry 26 6 4 367 770945 470820 60000)) 2580 2429 [2455, 2490, 2530, 2580] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩⟩⟩
theorem rp_35 : Cover (Positive (entry 301 1 11 31 128490 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_36 : Cover (Positive (entry 301 2 10 27 256981 515820 15000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_37 : Cover (Positive (entry 301 3 9 1 385472 470820 60000)) 2580 2429 [2580] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_38 : Cover (Positive (entry 24 1 9 181 128490 515820 15000)) 2580 2429 [2455, 2490, 2530, 2580] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩⟩⟩
theorem rp_39 : Cover (Positive (entry 24 2 8 223 256981 500820 30000)) 2580 2429 [2455, 2490, 2530, 2580] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩⟩⟩
theorem rp_40 : Cover (Positive (entry 24 3 7 291 385472 500820 30000)) 2580 2429 [2445, 2465, 2490, 2520, 2550, 2580] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩⟩⟩⟩⟩
theorem rp_41 : Cover (Positive (entry 24 4 6 445 513963 470820 60000)) 2580 2429 [2455, 2490, 2530, 2580] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩⟩⟩
theorem rp_42 : Cover (Positive (entry 24 5 5 621 642454 470820 60000)) 2580 2429 [2445, 2465, 2490, 2520, 2550, 2580] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩⟩⟩⟩⟩
theorem rp_43 : Cover (Positive (entry 24 6 4 1113 770945 430820 100000)) 2580 2429 [2445, 2465, 2490, 2520, 2550, 2580] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩⟩⟩⟩⟩

end Koala6978.Band2429.BooksSrc

end

-- merged module: Band2429_BooksRoutes
section
set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band2429.BooksRoutes
open _root_.Research6969
open JointLedger (Book)
open Koala6978.Band2429.OrdinaryCell (Row)
open Koala6978.Band2429.OrdinaryRoute (Done Tail plain power_rect join grade_split)
open Koala6978.Band2429.BooksSrc

def b4229 : Book := ⟨225000000000000000, 4229, 99239000000000, 1965000000000⟩
def b4541 : Book := ⟨222800000000000000, 4541, 99239000000000, 1965000000000⟩
def b5200 : Book := ⟨218700000000000000, 5200, 99239000000000, 1965000000000⟩
def b7450 : Book := ⟨202200000000000000, 7450, 99239000000000, 1965000000000⟩
def b8200 : Book := ⟨196500000000000000, 8200, 99239000000000, 1965000000000⟩
def b8700 : Book := ⟨193000000000000000, 8700, 99239000000000, 1965000000000⟩
def b9150 : Book := ⟨190000000000000000, 9150, 99239000000000, 1965000000000⟩
def b9650 : Book := ⟨186600000000000000, 9650, 99239000000000, 1965000000000⟩
def b10550 : Book := ⟨180200000000000000, 10550, 99239000000000, 1965000000000⟩

namespace B4229
private theorem band0_a1_sub0 : Tail 2429 2580 b4229 260 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2429 2580 b4229 260 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2429 2580 b4229 260 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2429 2580 b4229 260 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2429 2580 b4229 260 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2429 2580 b4229 260 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2429 2580 b4229 260 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2429 2580 b4229 260 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2429 2580 b4229 260 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2429 2580 b4229 260 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2429 2580 b4229 260 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2429 2580 b4229 260 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2429 2580 b4229 260 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899436, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2429 2580 b4229 260 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2429 2580 b4229 260 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2429 2580 b4229 260 26 27 10 1 0 :=
  (plain ⟨26, 27, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2429 2580 b4229 260 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2429 2580 b4229 260 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2429 2580 b4229 260 26 27 10 2 0 :=
  (plain ⟨26, 27, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a2 : Tail 2429 2580 b4229 260 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2429 2580 b4229 260 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2429 2580 b4229 260 26 27 10 3 0 :=
  (plain ⟨26, 27, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a3 : Tail 2429 2580 b4229 260 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2429 2580 b4229 260 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2429 2580 b4229 260 26 27 10 4 0 :=
  (plain ⟨26, 27, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a4 : Tail 2429 2580 b4229 260 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2429 2580 b4229 260 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2429 2580 b4229 260 26 27 10 5 0 :=
  (plain ⟨26, 27, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a5 : Tail 2429 2580 b4229 260 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2429 2580 b4229 260 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2429 2580 b4229 260 26 27 10 6 0 :=
  (plain ⟨26, 27, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a6 : Tail 2429 2580 b4229 260 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2429 2580 b4229 260 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128490 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2429 2580 b4229 260 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2429 2580 b4229 260 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 41, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 42, some 112, 256981, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256981 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2429 2580 b4229 260 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2429 2580 b4229 260 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 23, some 23, 385472, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 24, some 25, 385472, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 29, 385472, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 30, some 68, 385472, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 69, some 136, 385472, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385472 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))))
theorem band2_a3 : Tail 2429 2580 b4229 260 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2429 2580 b4229 260 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 15, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 16, some 46, 513963, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 47, some 146, 513963, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513963 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2429 2580 b4229 260 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2429 2580 b4229 260 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 11, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 12, some 135, 642454, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 136, some 166, 642454, [src_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642454 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2429 2580 b4229 260 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2429 2580 b4229 260 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128490 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2429 2580 b4229 260 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128490 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2429 2580 b4229 260 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128490 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2429 2580 b4229 260 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2429 2580 b4229 260 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 40, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 41, some 70, 256981, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 71, some 72, 256981, [src_11], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256981 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2429 2580 b4229 260 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 40, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 41, some 54, 256981, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256981 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2429 2580 b4229 260 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 39, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 40, some 48, 256981, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256981 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2429 2580 b4229 260 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2429 2580 b4229 260 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 23, some 23, 385472, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 24, some 25, 385472, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 29, 385472, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 30, some 37, 385472, [src_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 38, some 70, 385472, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 71, some 78, 385472, [src_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385472 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide)))))))))
private theorem band3_a3_sub1 : Tail 2429 2580 b4229 260 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 23, some 23, 385472, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 24, some 25, 385472, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 29, 385472, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 30, some 37, 385472, [src_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 38, some 52, 385472, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385472 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub2 : Tail 2429 2580 b4229 260 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 23, some 23, 385472, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 24, some 25, 385472, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 29, 385472, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 30, some 36, 385472, [src_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 37, some 46, 385472, [src_16], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385472 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))))
theorem band3_a3 : Tail 2429 2580 b4229 260 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2429 2580 b4229 260 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 15, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 16, some 23, 513963, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 24, some 32, 513963, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 33, some 77, 513963, [src_19], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 78, some 86, 513963, [src_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513963 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))))
private theorem band3_a4_sub1 : Tail 2429 2580 b4229 260 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 15, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 16, some 23, 513963, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 24, some 30, 513963, [src_21], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 31, some 46, 513963, [src_22], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 47, some 52, 513963, [src_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513963 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))))
private theorem band3_a4_sub2 : Tail 2429 2580 b4229 260 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 15, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 16, some 23, 513963, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 24, some 24, 513963, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513963 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2429 2580 b4229 260 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2429 2580 b4229 260 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128490 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2429 2580 b4229 260 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128490 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2429 2580 b4229 260 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128490 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2429 2580 b4229 260 161 260 12 1 0 :=
  (join (plain ⟨161, 260, 12, 1, 0, some 32, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 1, 33, none⟩ 128490 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2429 2580 b4229 260 50 260 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 band4_a1_sub3)))
private theorem band4_a2_sub0 : Tail 2429 2580 b4229 260 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 38, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 39, some 46, 256981, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256981 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2429 2580 b4229 260 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 37, some 38, 256981, [src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256981 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2429 2580 b4229 260 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256981 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2429 2580 b4229 260 161 260 12 2 0 :=
  (join (plain ⟨161, 260, 12, 2, 0, some 28, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 2, 29, none⟩ 256981 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2429 2580 b4229 260 50 260 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 band4_a2_sub3)))
private theorem band4_a3_sub0 : Tail 2429 2580 b4229 260 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 23, some 23, 385472, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 24, some 25, 385472, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 26, some 29, 385472, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 30, some 36, 385472, [src_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 37, some 42, 385472, [src_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385472 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))))
private theorem band4_a3_sub1 : Tail 2429 2580 b4229 260 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 23, some 23, 385472, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 24, some 25, 385472, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 26, some 28, 385472, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 33, 385472, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 34, some 34, 385472, [src_30], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385472 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide))))))))
private theorem band4_a3_sub2 : Tail 2429 2580 b4229 260 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385472 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2429 2580 b4229 260 161 260 12 3 0 :=
  (join (plain ⟨161, 260, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 3, 1, none⟩ 385472 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2429 2580 b4229 260 50 260 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 band4_a3_sub3)))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2429 2580 b4229 260 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B4229

namespace B4541
private theorem band0_a1_sub0 : Tail 2429 2580 b4541 260 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2429 2580 b4541 260 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2429 2580 b4541 260 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2429 2580 b4541 260 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2429 2580 b4541 260 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2429 2580 b4541 260 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2429 2580 b4541 260 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2429 2580 b4541 260 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2429 2580 b4541 260 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2429 2580 b4541 260 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2429 2580 b4541 260 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2429 2580 b4541 260 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2429 2580 b4541 260 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899436, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2429 2580 b4541 260 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2429 2580 b4541 260 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2429 2580 b4541 260 26 27 10 1 0 :=
  (plain ⟨26, 27, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2429 2580 b4541 260 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2429 2580 b4541 260 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2429 2580 b4541 260 26 27 10 2 0 :=
  (plain ⟨26, 27, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a2 : Tail 2429 2580 b4541 260 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2429 2580 b4541 260 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2429 2580 b4541 260 26 27 10 3 0 :=
  (plain ⟨26, 27, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a3 : Tail 2429 2580 b4541 260 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2429 2580 b4541 260 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2429 2580 b4541 260 26 27 10 4 0 :=
  (plain ⟨26, 27, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a4 : Tail 2429 2580 b4541 260 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2429 2580 b4541 260 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2429 2580 b4541 260 26 27 10 5 0 :=
  (plain ⟨26, 27, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a5 : Tail 2429 2580 b4541 260 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2429 2580 b4541 260 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2429 2580 b4541 260 26 27 10 6 0 :=
  (plain ⟨26, 27, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a6 : Tail 2429 2580 b4541 260 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2429 2580 b4541 260 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128490 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2429 2580 b4541 260 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2429 2580 b4541 260 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 40, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 41, some 112, 256981, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256981 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2429 2580 b4541 260 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2429 2580 b4541 260 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 23, some 24, 385472, [src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 25, some 28, 385472, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 29, some 63, 385472, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 64, some 136, 385472, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385472 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide)))))))
theorem band2_a3 : Tail 2429 2580 b4541 260 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2429 2580 b4541 260 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 15, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 16, some 52, 513963, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 53, some 146, 513963, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513963 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2429 2580 b4541 260 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2429 2580 b4541 260 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 11, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 12, some 145, 642454, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 146, some 166, 642454, [src_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642454 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2429 2580 b4541 260 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2429 2580 b4541 260 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128490 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2429 2580 b4541 260 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128490 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2429 2580 b4541 260 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128490 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2429 2580 b4541 260 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2429 2580 b4541 260 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 39, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 40, some 71, 256981, [src_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 72, some 72, 256981, [src_39], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256981 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2429 2580 b4541 260 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 39, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 40, some 54, 256981, [src_40], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256981 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2429 2580 b4541 260 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 39, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 40, some 48, 256981, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256981 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2429 2580 b4541 260 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2429 2580 b4541 260 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 23, some 24, 385472, [src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 25, some 28, 385472, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 29, some 35, 385472, [src_41], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 36, some 68, 385472, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 69, some 78, 385472, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385472 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub1 : Tail 2429 2580 b4541 260 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 23, some 24, 385472, [src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 25, some 28, 385472, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 29, some 35, 385472, [src_41], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 36, some 49, 385472, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 50, some 52, 385472, [src_43], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385472 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub2 : Tail 2429 2580 b4541 260 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 23, some 24, 385472, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 25, some 28, 385472, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 29, some 35, 385472, [src_41], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 36, some 46, 385472, [src_42], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385472 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide)))))))
theorem band3_a3 : Tail 2429 2580 b4541 260 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2429 2580 b4541 260 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 15, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 16, some 24, 513963, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 25, some 41, 513963, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 42, some 86, 513963, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513963 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2429 2580 b4541 260 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 15, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 16, some 24, 513963, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 25, some 32, 513963, [src_46], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 33, some 52, 513963, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513963 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub2 : Tail 2429 2580 b4541 260 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 15, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 16, some 24, 513963, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513963 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2429 2580 b4541 260 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2429 2580 b4541 260 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128490 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2429 2580 b4541 260 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128490 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2429 2580 b4541 260 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128490 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2429 2580 b4541 260 161 260 12 1 0 :=
  (join (plain ⟨161, 260, 12, 1, 0, some 32, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 1, 33, none⟩ 128490 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2429 2580 b4541 260 50 260 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 band4_a1_sub3)))
private theorem band4_a2_sub0 : Tail 2429 2580 b4541 260 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 38, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 39, some 46, 256981, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256981 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2429 2580 b4541 260 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 37, some 38, 256981, [src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256981 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2429 2580 b4541 260 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256981 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2429 2580 b4541 260 161 260 12 2 0 :=
  (join (plain ⟨161, 260, 12, 2, 0, some 28, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 2, 29, none⟩ 256981 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2429 2580 b4541 260 50 260 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 band4_a2_sub3)))
private theorem band4_a3_sub0 : Tail 2429 2580 b4541 260 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 23, some 24, 385472, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 25, some 28, 385472, [src_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 29, some 35, 385472, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 42, 385472, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385472 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub1 : Tail 2429 2580 b4541 260 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 22, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 23, some 24, 385472, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 27, 385472, [src_51], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 32, 385472, [src_52], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 33, some 34, 385472, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385472 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub2 : Tail 2429 2580 b4541 260 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385472 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2429 2580 b4541 260 161 260 12 3 0 :=
  (join (plain ⟨161, 260, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 3, 1, none⟩ 385472 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2429 2580 b4541 260 50 260 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 band4_a3_sub3)))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2429 2580 b4541 260 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B4541

namespace B5200
private theorem band0_a1_sub0 : Tail 2429 2580 b5200 400 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2429 2580 b5200 400 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2429 2580 b5200 400 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2429 2580 b5200 400 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2429 2580 b5200 400 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2429 2580 b5200 400 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2429 2580 b5200 400 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2429 2580 b5200 400 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2429 2580 b5200 400 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2429 2580 b5200 400 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2429 2580 b5200 400 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2429 2580 b5200 400 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2429 2580 b5200 400 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899436, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2429 2580 b5200 400 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2429 2580 b5200 400 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2429 2580 b5200 400 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128490 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2429 2580 b5200 400 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2429 2580 b5200 400 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2429 2580 b5200 400 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 39, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 40, some 160, 256981, [src_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256981 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2429 2580 b5200 400 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2429 2580 b5200 400 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2429 2580 b5200 400 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 21, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 22, some 34, 385472, [src_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 35, some 180, 385472, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385472 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2429 2580 b5200 400 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2429 2580 b5200 400 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2429 2580 b5200 400 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 14, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 15, some 139, 513963, [src_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 140, some 216, 513963, [src_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513963 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2429 2580 b5200 400 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2429 2580 b5200 400 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2429 2580 b5200 400 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 288, 642454, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642454 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2429 2580 b5200 400 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2429 2580 b5200 400 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2429 2580 b5200 400 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 366, 770945, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770945 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2429 2580 b5200 400 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2429 2580 b5200 400 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128490 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2429 2580 b5200 400 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2429 2580 b5200 400 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 39, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 40, some 112, 256981, [src_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256981 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2429 2580 b5200 400 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2429 2580 b5200 400 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 21, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 22, some 23, 385472, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 24, some 27, 385472, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 28, some 60, 385472, [src_63], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 61, some 136, 385472, [src_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385472 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide)))))))
theorem band2_a3 : Tail 2429 2580 b5200 400 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2429 2580 b5200 400 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 14, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 15, some 57, 513963, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 58, some 146, 513963, [src_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513963 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2429 2580 b5200 400 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2429 2580 b5200 400 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 160, 642454, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 161, some 166, 642454, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642454 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2429 2580 b5200 400 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2429 2580 b5200 400 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128490 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2429 2580 b5200 400 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128490 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2429 2580 b5200 400 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128490 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2429 2580 b5200 400 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2429 2580 b5200 400 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 38, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 39, some 66, 256981, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 67, some 72, 256981, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256981 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2429 2580 b5200 400 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 38, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 39, some 54, 256981, [src_71], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256981 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2429 2580 b5200 400 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 38, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 39, some 48, 256981, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256981 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2429 2580 b5200 400 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2429 2580 b5200 400 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 21, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 22, some 23, 385472, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 24, some 27, 385472, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 28, some 35, 385472, [src_72], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 36, some 76, 385472, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 77, some 78, 385472, [src_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385472 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub1 : Tail 2429 2580 b5200 400 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 21, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 22, some 23, 385472, [src_74], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 24, some 27, 385472, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 28, some 35, 385472, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 36, some 52, 385472, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385472 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide)))))))
private theorem band3_a3_sub2 : Tail 2429 2580 b5200 400 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 21, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 22, some 23, 385472, [src_74], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 24, some 27, 385472, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 28, some 35, 385472, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 36, some 46, 385472, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385472 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide)))))))
theorem band3_a3 : Tail 2429 2580 b5200 400 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2429 2580 b5200 400 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 14, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 15, some 25, 513963, [src_65], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 26, some 55, 513963, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 56, some 86, 513963, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513963 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2429 2580 b5200 400 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 14, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 15, some 25, 513963, [src_65], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 26, some 35, 513963, [src_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 36, some 52, 513963, [src_78], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513963 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub2 : Tail 2429 2580 b5200 400 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 14, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 15, some 24, 513963, [src_79], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513963 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2429 2580 b5200 400 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2429 2580 b5200 400 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128490 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2429 2580 b5200 400 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128490 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2429 2580 b5200 400 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128490 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2429 2580 b5200 400 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128490 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2429 2580 b5200 400 301 400 12 1 0 :=
  (join (plain ⟨301, 400, 12, 1, 0, some 30, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 400, 12, 1, 31, none⟩ 128490 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2429 2580 b5200 400 50 400 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2429 2580 b5200 400 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 37, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 38, some 46, 256981, [src_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256981 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2429 2580 b5200 400 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 38, 256981, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256981 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2429 2580 b5200 400 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256981 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2429 2580 b5200 400 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256981 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2429 2580 b5200 400 301 400 12 2 0 :=
  (join (plain ⟨301, 400, 12, 2, 0, some 26, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 400, 12, 2, 27, none⟩ 256981 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2429 2580 b5200 400 50 400 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2429 2580 b5200 400 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 21, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 22, some 23, 385472, [src_74], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 24, some 27, 385472, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 28, some 35, 385472, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 42, 385472, [src_82], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385472 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub1 : Tail 2429 2580 b5200 400 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 21, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 22, some 23, 385472, [src_74], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 24, some 27, 385472, [src_83], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 34, 385472, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385472 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub2 : Tail 2429 2580 b5200 400 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385472 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2429 2580 b5200 400 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385472 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2429 2580 b5200 400 301 400 12 3 0 :=
  (join (plain ⟨301, 400, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 400, 12, 3, 1, none⟩ 385472 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2429 2580 b5200 400 50 400 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2429 2580 b5200 400 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B5200

namespace B7450
private theorem band0_a1_sub0 : Tail 2429 2580 b7450 560 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2429 2580 b7450 560 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2429 2580 b7450 560 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2429 2580 b7450 560 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2429 2580 b7450 560 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2429 2580 b7450 560 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2429 2580 b7450 560 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2429 2580 b7450 560 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2429 2580 b7450 560 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2429 2580 b7450 560 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2429 2580 b7450 560 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2429 2580 b7450 560 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2429 2580 b7450 560 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899436, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2429 2580 b7450 560 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2429 2580 b7450 560 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2429 2580 b7450 560 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128490 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2429 2580 b7450 560 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2429 2580 b7450 560 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2429 2580 b7450 560 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 37, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 38, some 160, 256981, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256981 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2429 2580 b7450 560 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2429 2580 b7450 560 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2429 2580 b7450 560 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 20, some 42, 385472, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 43, some 180, 385472, [src_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385472 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2429 2580 b7450 560 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2429 2580 b7450 560 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2429 2580 b7450 560 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 207, 513963, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 208, some 216, 513963, [src_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513963 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2429 2580 b7450 560 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2429 2580 b7450 560 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2429 2580 b7450 560 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642454, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642454 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2429 2580 b7450 560 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2429 2580 b7450 560 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2429 2580 b7450 560 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770945, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770945 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2429 2580 b7450 560 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2429 2580 b7450 560 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128490 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2429 2580 b7450 560 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2429 2580 b7450 560 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 37, some 112, 256981, [src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256981 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2429 2580 b7450 560 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2429 2580 b7450 560 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 20, some 24, 385472, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 25, some 55, 385472, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 56, some 136, 385472, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385472 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2429 2580 b7450 560 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2429 2580 b7450 560 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 96, 513963, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 97, some 146, 513963, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513963 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2429 2580 b7450 560 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2429 2580 b7450 560 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642454, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642454 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2429 2580 b7450 560 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2429 2580 b7450 560 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128490 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2429 2580 b7450 560 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128490 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2429 2580 b7450 560 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128490 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2429 2580 b7450 560 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2429 2580 b7450 560 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 37, some 72, 256981, [src_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256981 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2429 2580 b7450 560 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 37, some 54, 256981, [src_96], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256981 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2429 2580 b7450 560 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 37, some 48, 256981, [src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256981 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2429 2580 b7450 560 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2429 2580 b7450 560 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 20, some 24, 385472, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 25, some 34, 385472, [src_51], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 35, some 78, 385472, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385472 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2429 2580 b7450 560 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 20, some 24, 385472, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 25, some 34, 385472, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 35, some 52, 385472, [src_97], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385472 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2429 2580 b7450 560 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 20, some 24, 385472, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 25, some 34, 385472, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 35, some 46, 385472, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385472 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2429 2580 b7450 560 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2429 2580 b7450 560 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 29, 513963, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 30, some 86, 513963, [src_100], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513963 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2429 2580 b7450 560 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 29, 513963, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 30, some 52, 513963, [src_101], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513963 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2429 2580 b7450 560 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 24, 513963, [src_102], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513963 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2429 2580 b7450 560 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2429 2580 b7450 560 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128490 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2429 2580 b7450 560 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128490 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2429 2580 b7450 560 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128490 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2429 2580 b7450 560 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128490 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2429 2580 b7450 560 301 560 12 1 0 :=
  (join (plain ⟨301, 560, 12, 1, 0, some 30, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 560, 12, 1, 31, none⟩ 128490 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2429 2580 b7450 560 50 560 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2429 2580 b7450 560 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 36, some 46, 256981, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256981 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2429 2580 b7450 560 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 34, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 35, some 38, 256981, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256981 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2429 2580 b7450 560 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256981 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2429 2580 b7450 560 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256981 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2429 2580 b7450 560 301 560 12 2 0 :=
  (join (plain ⟨301, 560, 12, 2, 0, some 26, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 560, 12, 2, 27, none⟩ 256981 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2429 2580 b7450 560 50 560 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2429 2580 b7450 560 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 20, some 24, 385472, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 25, some 34, 385472, [src_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 35, some 42, 385472, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385472 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2429 2580 b7450 560 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 20, some 24, 385472, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 33, 385472, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 34, some 34, 385472, [src_105], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385472 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub2 : Tail 2429 2580 b7450 560 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385472 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2429 2580 b7450 560 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385472 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2429 2580 b7450 560 301 560 12 3 0 :=
  (join (plain ⟨301, 560, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 560, 12, 3, 1, none⟩ 385472 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2429 2580 b7450 560 50 560 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2429 2580 b7450 560 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B7450

namespace B8200
private theorem band0_a1_sub0 : Tail 2429 2580 b8200 600 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2429 2580 b8200 600 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2429 2580 b8200 600 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2429 2580 b8200 600 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2429 2580 b8200 600 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2429 2580 b8200 600 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2429 2580 b8200 600 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2429 2580 b8200 600 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2429 2580 b8200 600 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2429 2580 b8200 600 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2429 2580 b8200 600 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2429 2580 b8200 600 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2429 2580 b8200 600 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899436, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2429 2580 b8200 600 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2429 2580 b8200 600 24 25 10 1 0 :=
  (join (plain ⟨24, 25, 10, 1, 0, some 180, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 1, 181, none⟩ 128490 515820 15000 (by decide) (by decide) rp_38 (by decide) (by decide) (by decide)))
private theorem band1_a1_sub1 : Tail 2429 2580 b8200 600 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128490 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2429 2580 b8200 600 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2429 2580 b8200 600 24 25 10 2 0 :=
  (join (plain ⟨24, 25, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 2, 37, some 222, 256981, [src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 2, 223, none⟩ 256981 500820 30000 (by decide) (by decide) rp_39 (by decide) (by decide) (by decide))))
private theorem band1_a2_sub1 : Tail 2429 2580 b8200 600 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 37, some 160, 256981, [src_107], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256981 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2429 2580 b8200 600 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2429 2580 b8200 600 24 25 10 3 0 :=
  (join (plain ⟨24, 25, 10, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 20, some 87, 385472, [src_108], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 88, some 290, 385472, [src_109], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 3, 291, none⟩ 385472 500820 30000 (by decide) (by decide) rp_40 (by decide) (by decide) (by decide)))))
private theorem band1_a3_sub1 : Tail 2429 2580 b8200 600 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 20, some 54, 385472, [src_108], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 55, some 180, 385472, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385472 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2429 2580 b8200 600 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2429 2580 b8200 600 24 25 10 4 0 :=
  (join (plain ⟨24, 25, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 13, some 300, 513963, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 301, some 444, 513963, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 4, 445, none⟩ 513963 470820 60000 (by decide) (by decide) rp_41 (by decide) (by decide) (by decide)))))
private theorem band1_a4_sub1 : Tail 2429 2580 b8200 600 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 13, some 216, 513963, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513963 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2429 2580 b8200 600 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2429 2580 b8200 600 24 25 10 5 0 :=
  (join (plain ⟨24, 25, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 10, some 596, 642454, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 597, some 620, 642454, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 5, 621, none⟩ 642454 470820 60000 (by decide) (by decide) rp_42 (by decide) (by decide) (by decide)))))
private theorem band1_a5_sub1 : Tail 2429 2580 b8200 600 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642454, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642454 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2429 2580 b8200 600 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2429 2580 b8200 600 24 25 10 6 0 :=
  (join (plain ⟨24, 25, 10, 6, 0, some 7, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 8, some 874, 770945, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 875, some 1112, 770945, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 6, 1113, none⟩ 770945 430820 100000 (by decide) (by decide) rp_43 (by decide) (by decide) (by decide)))))
private theorem band1_a6_sub1 : Tail 2429 2580 b8200 600 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770945, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770945 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2429 2580 b8200 600 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2429 2580 b8200 600 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128490 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2429 2580 b8200 600 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2429 2580 b8200 600 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 37, some 112, 256981, [src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256981 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2429 2580 b8200 600 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2429 2580 b8200 600 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 20, some 26, 385472, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 27, some 91, 385472, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 92, some 136, 385472, [src_119], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385472 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2429 2580 b8200 600 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2429 2580 b8200 600 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 13, some 107, 513963, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 108, some 146, 513963, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513963 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2429 2580 b8200 600 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2429 2580 b8200 600 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642454, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642454 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2429 2580 b8200 600 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2429 2580 b8200 600 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128490 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2429 2580 b8200 600 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128490 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2429 2580 b8200 600 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128490 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2429 2580 b8200 600 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2429 2580 b8200 600 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 37, some 72, 256981, [src_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256981 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2429 2580 b8200 600 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 37, some 54, 256981, [src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256981 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2429 2580 b8200 600 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 36, some 48, 256981, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256981 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2429 2580 b8200 600 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2429 2580 b8200 600 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 20, some 26, 385472, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 27, some 41, 385472, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 42, some 78, 385472, [src_122], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385472 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2429 2580 b8200 600 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 20, some 26, 385472, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 27, some 41, 385472, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 42, some 52, 385472, [src_123], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385472 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2429 2580 b8200 600 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 20, some 26, 385472, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 27, some 40, 385472, [src_124], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 41, some 46, 385472, [src_125], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385472 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2429 2580 b8200 600 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2429 2580 b8200 600 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 13, some 30, 513963, [src_126], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 31, some 86, 513963, [src_127], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513963 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2429 2580 b8200 600 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 13, some 30, 513963, [src_126], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 31, some 52, 513963, [src_128], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513963 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2429 2580 b8200 600 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 13, some 24, 513963, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513963 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2429 2580 b8200 600 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2429 2580 b8200 600 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128490 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2429 2580 b8200 600 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128490 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2429 2580 b8200 600 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128490 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2429 2580 b8200 600 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128490 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2429 2580 b8200 600 301 600 12 1 0 :=
  (join (plain ⟨301, 600, 12, 1, 0, some 30, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 600, 12, 1, 31, none⟩ 128490 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2429 2580 b8200 600 50 600 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2429 2580 b8200 600 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 36, some 46, 256981, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256981 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2429 2580 b8200 600 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 34, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 35, some 38, 256981, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256981 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2429 2580 b8200 600 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256981 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2429 2580 b8200 600 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256981 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2429 2580 b8200 600 301 600 12 2 0 :=
  (join (plain ⟨301, 600, 12, 2, 0, some 26, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 600, 12, 2, 27, none⟩ 256981 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2429 2580 b8200 600 50 600 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2429 2580 b8200 600 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 20, some 26, 385472, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 40, 385472, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 41, some 42, 385472, [src_125], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385472 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2429 2580 b8200 600 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 20, some 26, 385472, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 34, 385472, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385472 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2429 2580 b8200 600 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385472 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2429 2580 b8200 600 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385472 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2429 2580 b8200 600 301 600 12 3 0 :=
  (join (plain ⟨301, 600, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 600, 12, 3, 1, none⟩ 385472 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2429 2580 b8200 600 50 600 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2429 2580 b8200 600 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B8200

namespace B8700
private theorem band0_a1_sub0 : Tail 2429 2580 b8700 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2429 2580 b8700 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2429 2580 b8700 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2429 2580 b8700 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2429 2580 b8700 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2429 2580 b8700 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2429 2580 b8700 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2429 2580 b8700 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2429 2580 b8700 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2429 2580 b8700 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2429 2580 b8700 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2429 2580 b8700 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2429 2580 b8700 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899436, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2429 2580 b8700 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2429 2580 b8700 620 24 25 10 1 0 :=
  (join (plain ⟨24, 25, 10, 1, 0, some 180, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 1, 181, none⟩ 128490 515820 15000 (by decide) (by decide) rp_38 (by decide) (by decide) (by decide)))
private theorem band1_a1_sub1 : Tail 2429 2580 b8700 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128490 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2429 2580 b8700 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2429 2580 b8700 620 24 25 10 2 0 :=
  (join (plain ⟨24, 25, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 2, 37, some 222, 256981, [src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 2, 223, none⟩ 256981 500820 30000 (by decide) (by decide) rp_39 (by decide) (by decide) (by decide))))
private theorem band1_a2_sub1 : Tail 2429 2580 b8700 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 37, some 160, 256981, [src_107], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256981 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2429 2580 b8700 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2429 2580 b8700 620 24 25 10 3 0 :=
  (join (plain ⟨24, 25, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 19, some 81, 385472, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 82, some 290, 385472, [src_133], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 3, 291, none⟩ 385472 500820 30000 (by decide) (by decide) rp_40 (by decide) (by decide) (by decide)))))
private theorem band1_a3_sub1 : Tail 2429 2580 b8700 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 19, some 47, 385472, [src_134], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 48, some 180, 385472, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385472 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2429 2580 b8700 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2429 2580 b8700 620 24 25 10 4 0 :=
  (join (plain ⟨24, 25, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 13, some 320, 513963, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 321, some 444, 513963, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 4, 445, none⟩ 513963 470820 60000 (by decide) (by decide) rp_41 (by decide) (by decide) (by decide)))))
private theorem band1_a4_sub1 : Tail 2429 2580 b8700 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 13, some 216, 513963, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513963 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2429 2580 b8700 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2429 2580 b8700 620 24 25 10 5 0 :=
  (join (plain ⟨24, 25, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 10, some 620, 642454, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 5, 621, none⟩ 642454 470820 60000 (by decide) (by decide) rp_42 (by decide) (by decide) (by decide))))
private theorem band1_a5_sub1 : Tail 2429 2580 b8700 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642454, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642454 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2429 2580 b8700 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2429 2580 b8700 620 24 25 10 6 0 :=
  (join (plain ⟨24, 25, 10, 6, 0, some 7, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 8, some 922, 770945, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 923, some 1112, 770945, [src_138], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 6, 1113, none⟩ 770945 430820 100000 (by decide) (by decide) rp_43 (by decide) (by decide) (by decide)))))
private theorem band1_a6_sub1 : Tail 2429 2580 b8700 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770945, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770945 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2429 2580 b8700 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2429 2580 b8700 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128490 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2429 2580 b8700 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2429 2580 b8700 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 37, some 112, 256981, [src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256981 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2429 2580 b8700 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2429 2580 b8700 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 19, some 25, 385472, [src_139], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 83, 385472, [src_140], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 84, some 136, 385472, [src_141], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385472 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2429 2580 b8700 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2429 2580 b8700 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 13, some 118, 513963, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 119, some 146, 513963, [src_142], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513963 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2429 2580 b8700 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2429 2580 b8700 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642454, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642454 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2429 2580 b8700 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2429 2580 b8700 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128490 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2429 2580 b8700 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128490 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2429 2580 b8700 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128490 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2429 2580 b8700 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2429 2580 b8700 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 36, some 72, 256981, [src_143], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256981 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2429 2580 b8700 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 36, some 54, 256981, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256981 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2429 2580 b8700 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 36, some 48, 256981, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256981 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2429 2580 b8700 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2429 2580 b8700 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 19, some 25, 385472, [src_139], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 39, 385472, [src_144], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 40, some 78, 385472, [src_145], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385472 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2429 2580 b8700 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 19, some 25, 385472, [src_139], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 39, 385472, [src_144], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 40, some 52, 385472, [src_146], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385472 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2429 2580 b8700 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 19, some 25, 385472, [src_139], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 39, 385472, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 40, some 46, 385472, [src_147], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385472 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2429 2580 b8700 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2429 2580 b8700 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 13, some 31, 513963, [src_126], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 32, some 86, 513963, [src_148], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513963 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2429 2580 b8700 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 13, some 30, 513963, [src_149], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 31, some 52, 513963, [src_150], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513963 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2429 2580 b8700 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 13, some 24, 513963, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513963 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2429 2580 b8700 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2429 2580 b8700 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128490 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2429 2580 b8700 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128490 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2429 2580 b8700 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128490 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2429 2580 b8700 620 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128490 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2429 2580 b8700 620 301 620 12 1 0 :=
  (join (plain ⟨301, 620, 12, 1, 0, some 30, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 1, 31, none⟩ 128490 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2429 2580 b8700 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2429 2580 b8700 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 36, some 46, 256981, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256981 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2429 2580 b8700 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 34, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 35, some 38, 256981, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256981 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2429 2580 b8700 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256981 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2429 2580 b8700 620 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256981 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2429 2580 b8700 620 301 620 12 2 0 :=
  (join (plain ⟨301, 620, 12, 2, 0, some 26, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 2, 27, none⟩ 256981 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2429 2580 b8700 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2429 2580 b8700 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 20, some 26, 385472, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 41, 385472, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 42, some 42, 385472, [src_151], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385472 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2429 2580 b8700 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 19, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 20, some 26, 385472, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 34, 385472, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385472 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2429 2580 b8700 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385472 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2429 2580 b8700 620 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385472 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2429 2580 b8700 620 301 620 12 3 0 :=
  (join (plain ⟨301, 620, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 3, 1, none⟩ 385472 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2429 2580 b8700 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2429 2580 b8700 620 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B8700

namespace B9150
private theorem band0_a1_sub0 : Tail 2429 2580 b9150 650 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2429 2580 b9150 650 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2429 2580 b9150 650 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2429 2580 b9150 650 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2429 2580 b9150 650 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2429 2580 b9150 650 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2429 2580 b9150 650 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2429 2580 b9150 650 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2429 2580 b9150 650 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2429 2580 b9150 650 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2429 2580 b9150 650 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2429 2580 b9150 650 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2429 2580 b9150 650 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899436, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2429 2580 b9150 650 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2429 2580 b9150 650 24 25 10 1 0 :=
  (join (plain ⟨24, 25, 10, 1, 0, some 180, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 1, 181, none⟩ 128490 515820 15000 (by decide) (by decide) rp_38 (by decide) (by decide) (by decide)))
private theorem band1_a1_sub1 : Tail 2429 2580 b9150 650 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128490 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2429 2580 b9150 650 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2429 2580 b9150 650 24 25 10 2 0 :=
  (join (plain ⟨24, 25, 10, 2, 0, some 36, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 2, 37, some 222, 256981, [src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 2, 223, none⟩ 256981 500820 30000 (by decide) (by decide) rp_39 (by decide) (by decide) (by decide))))
private theorem band1_a2_sub1 : Tail 2429 2580 b9150 650 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 36, some 160, 256981, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256981 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2429 2580 b9150 650 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2429 2580 b9150 650 24 25 10 3 0 :=
  (join (plain ⟨24, 25, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 19, some 88, 385472, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 89, some 290, 385472, [src_153], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 3, 291, none⟩ 385472 500820 30000 (by decide) (by decide) rp_40 (by decide) (by decide) (by decide)))))
private theorem band1_a3_sub1 : Tail 2429 2580 b9150 650 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 19, some 53, 385472, [src_134], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 54, some 180, 385472, [src_154], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385472 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2429 2580 b9150 650 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2429 2580 b9150 650 24 25 10 4 0 :=
  (join (plain ⟨24, 25, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 13, some 338, 513963, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 339, some 444, 513963, [src_155], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 4, 445, none⟩ 513963 470820 60000 (by decide) (by decide) rp_41 (by decide) (by decide) (by decide)))))
private theorem band1_a4_sub1 : Tail 2429 2580 b9150 650 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 13, some 216, 513963, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513963 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2429 2580 b9150 650 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2429 2580 b9150 650 24 25 10 5 0 :=
  (join (plain ⟨24, 25, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 10, some 620, 642454, [src_156], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 5, 621, none⟩ 642454 470820 60000 (by decide) (by decide) rp_42 (by decide) (by decide) (by decide))))
private theorem band1_a5_sub1 : Tail 2429 2580 b9150 650 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642454, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642454 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2429 2580 b9150 650 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2429 2580 b9150 650 24 25 10 6 0 :=
  (join (plain ⟨24, 25, 10, 6, 0, some 7, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 8, some 963, 770945, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 964, some 1112, 770945, [src_157], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 6, 1113, none⟩ 770945 430820 100000 (by decide) (by decide) rp_43 (by decide) (by decide) (by decide)))))
private theorem band1_a6_sub1 : Tail 2429 2580 b9150 650 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770945, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770945 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2429 2580 b9150 650 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2429 2580 b9150 650 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128490 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2429 2580 b9150 650 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2429 2580 b9150 650 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 36, some 112, 256981, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256981 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2429 2580 b9150 650 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2429 2580 b9150 650 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 19, some 25, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 88, 385472, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 89, some 136, 385472, [src_153], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385472 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2429 2580 b9150 650 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2429 2580 b9150 650 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 13, some 127, 513963, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 128, some 146, 513963, [src_161], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513963 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2429 2580 b9150 650 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2429 2580 b9150 650 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642454, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642454 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2429 2580 b9150 650 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2429 2580 b9150 650 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128490 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2429 2580 b9150 650 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128490 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2429 2580 b9150 650 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128490 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2429 2580 b9150 650 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2429 2580 b9150 650 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 36, some 72, 256981, [src_163], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256981 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2429 2580 b9150 650 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 36, some 54, 256981, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256981 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2429 2580 b9150 650 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 36, some 48, 256981, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256981 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2429 2580 b9150 650 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2429 2580 b9150 650 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 19, some 25, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 40, 385472, [src_144], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 41, some 78, 385472, [src_164], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385472 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2429 2580 b9150 650 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 19, some 25, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 40, 385472, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 41, some 52, 385472, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385472 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2429 2580 b9150 650 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 19, some 25, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 40, 385472, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 41, some 46, 385472, [src_125], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385472 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2429 2580 b9150 650 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2429 2580 b9150 650 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 13, some 33, 513963, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 34, some 86, 513963, [src_166], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513963 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2429 2580 b9150 650 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 13, some 31, 513963, [src_149], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 32, some 52, 513963, [src_167], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513963 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2429 2580 b9150 650 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 13, some 24, 513963, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513963 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2429 2580 b9150 650 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2429 2580 b9150 650 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128490 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2429 2580 b9150 650 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128490 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2429 2580 b9150 650 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128490 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2429 2580 b9150 650 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128490 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2429 2580 b9150 650 301 650 12 1 0 :=
  (join (plain ⟨301, 650, 12, 1, 0, some 30, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 650, 12, 1, 31, none⟩ 128490 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2429 2580 b9150 650 50 650 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2429 2580 b9150 650 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 34, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 35, some 46, 256981, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256981 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2429 2580 b9150 650 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 34, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 35, some 38, 256981, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256981 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2429 2580 b9150 650 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256981 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2429 2580 b9150 650 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256981 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2429 2580 b9150 650 301 650 12 2 0 :=
  (join (plain ⟨301, 650, 12, 2, 0, some 26, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 650, 12, 2, 27, none⟩ 256981 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2429 2580 b9150 650 50 650 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2429 2580 b9150 650 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 19, some 25, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 26, some 39, 385472, [src_144], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 40, some 42, 385472, [src_147], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385472 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2429 2580 b9150 650 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 19, some 25, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 26, some 34, 385472, [src_168], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385472 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2429 2580 b9150 650 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385472 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2429 2580 b9150 650 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385472 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2429 2580 b9150 650 301 650 12 3 0 :=
  (join (plain ⟨301, 650, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 650, 12, 3, 1, none⟩ 385472 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2429 2580 b9150 650 50 650 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2429 2580 b9150 650 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B9150

namespace B9650
private theorem band0_a1_sub0 : Tail 2429 2580 b9650 660 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2429 2580 b9650 660 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2429 2580 b9650 660 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2429 2580 b9650 660 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2429 2580 b9650 660 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2429 2580 b9650 660 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2429 2580 b9650 660 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2429 2580 b9650 660 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2429 2580 b9650 660 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2429 2580 b9650 660 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2429 2580 b9650 660 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2429 2580 b9650 660 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2429 2580 b9650 660 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899436, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2429 2580 b9650 660 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2429 2580 b9650 660 24 25 10 1 0 :=
  (join (plain ⟨24, 25, 10, 1, 0, some 180, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 1, 181, none⟩ 128490 515820 15000 (by decide) (by decide) rp_38 (by decide) (by decide) (by decide)))
private theorem band1_a1_sub1 : Tail 2429 2580 b9650 660 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128490 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2429 2580 b9650 660 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2429 2580 b9650 660 24 25 10 2 0 :=
  (join (plain ⟨24, 25, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 2, 36, some 222, 256981, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 2, 223, none⟩ 256981 500820 30000 (by decide) (by decide) rp_39 (by decide) (by decide) (by decide))))
private theorem band1_a2_sub1 : Tail 2429 2580 b9650 660 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 36, some 160, 256981, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256981 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2429 2580 b9650 660 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2429 2580 b9650 660 24 25 10 3 0 :=
  (join (plain ⟨24, 25, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 19, some 97, 385472, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 98, some 290, 385472, [src_169], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 3, 291, none⟩ 385472 500820 30000 (by decide) (by decide) rp_40 (by decide) (by decide) (by decide)))))
private theorem band1_a3_sub1 : Tail 2429 2580 b9650 660 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 19, some 59, 385472, [src_134], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 60, some 180, 385472, [src_170], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385472 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2429 2580 b9650 660 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2429 2580 b9650 660 24 25 10 4 0 :=
  (join (plain ⟨24, 25, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 13, some 358, 513963, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 359, some 444, 513963, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 4, 445, none⟩ 513963 470820 60000 (by decide) (by decide) rp_41 (by decide) (by decide) (by decide)))))
private theorem band1_a4_sub1 : Tail 2429 2580 b9650 660 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 13, some 216, 513963, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513963 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2429 2580 b9650 660 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2429 2580 b9650 660 24 25 10 5 0 :=
  (join (plain ⟨24, 25, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 10, some 620, 642454, [src_172], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 5, 621, none⟩ 642454 470820 60000 (by decide) (by decide) rp_42 (by decide) (by decide) (by decide))))
private theorem band1_a5_sub1 : Tail 2429 2580 b9650 660 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642454, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642454 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2429 2580 b9650 660 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2429 2580 b9650 660 24 25 10 6 0 :=
  (join (plain ⟨24, 25, 10, 6, 0, some 7, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 8, some 1009, 770945, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 1010, some 1112, 770945, [src_173], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 6, 1113, none⟩ 770945 430820 100000 (by decide) (by decide) rp_43 (by decide) (by decide) (by decide)))))
private theorem band1_a6_sub1 : Tail 2429 2580 b9650 660 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770945, [src_174], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770945 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2429 2580 b9650 660 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2429 2580 b9650 660 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128490 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2429 2580 b9650 660 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2429 2580 b9650 660 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 36, some 112, 256981, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256981 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2429 2580 b9650 660 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2429 2580 b9650 660 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 19, some 26, 385472, [src_175], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 27, some 109, 385472, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 110, some 136, 385472, [src_176], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385472 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2429 2580 b9650 660 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2429 2580 b9650 660 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 13, some 138, 513963, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 139, some 146, 513963, [src_177], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513963 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2429 2580 b9650 660 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2429 2580 b9650 660 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642454, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642454 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2429 2580 b9650 660 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2429 2580 b9650 660 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128490 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2429 2580 b9650 660 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128490 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2429 2580 b9650 660 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128490 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2429 2580 b9650 660 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2429 2580 b9650 660 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 36, some 72, 256981, [src_163], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256981 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2429 2580 b9650 660 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 36, some 54, 256981, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256981 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2429 2580 b9650 660 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 36, some 48, 256981, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256981 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2429 2580 b9650 660 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2429 2580 b9650 660 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 19, some 26, 385472, [src_175], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 27, some 45, 385472, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 46, some 78, 385472, [src_178], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385472 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2429 2580 b9650 660 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 19, some 26, 385472, [src_175], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 27, some 44, 385472, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 45, some 52, 385472, [src_179], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385472 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2429 2580 b9650 660 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 19, some 26, 385472, [src_175], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 27, some 43, 385472, [src_124], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 44, some 46, 385472, [src_180], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385472 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2429 2580 b9650 660 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2429 2580 b9650 660 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 13, some 39, 513963, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 40, some 86, 513963, [src_181], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513963 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2429 2580 b9650 660 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 13, some 32, 513963, [src_137], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 33, some 52, 513963, [src_182], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513963 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2429 2580 b9650 660 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 13, some 24, 513963, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513963 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2429 2580 b9650 660 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2429 2580 b9650 660 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128490 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2429 2580 b9650 660 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128490 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2429 2580 b9650 660 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128490 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2429 2580 b9650 660 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128490 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2429 2580 b9650 660 301 660 12 1 0 :=
  (join (plain ⟨301, 660, 12, 1, 0, some 30, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 660, 12, 1, 31, none⟩ 128490 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2429 2580 b9650 660 50 660 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2429 2580 b9650 660 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 34, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 35, some 46, 256981, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256981 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2429 2580 b9650 660 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 33, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 34, some 38, 256981, [src_183], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256981 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2429 2580 b9650 660 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256981 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2429 2580 b9650 660 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256981 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2429 2580 b9650 660 301 660 12 2 0 :=
  (join (plain ⟨301, 660, 12, 2, 0, some 26, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 660, 12, 2, 27, none⟩ 256981 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2429 2580 b9650 660 50 660 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2429 2580 b9650 660 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 19, some 26, 385472, [src_175], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 42, 385472, [src_184], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385472 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2429 2580 b9650 660 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 19, some 26, 385472, [src_175], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 34, 385472, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385472 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2429 2580 b9650 660 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385472 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2429 2580 b9650 660 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385472 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2429 2580 b9650 660 301 660 12 3 0 :=
  (join (plain ⟨301, 660, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 660, 12, 3, 1, none⟩ 385472 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2429 2580 b9650 660 50 660 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2429 2580 b9650 660 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B9650

namespace B10550
private theorem band0_a1_sub0 : Tail 2429 2580 b10550 700 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128490, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2429 2580 b10550 700 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2429 2580 b10550 700 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256981, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2429 2580 b10550 700 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2429 2580 b10550 700 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385472, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2429 2580 b10550 700 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2429 2580 b10550 700 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513963, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2429 2580 b10550 700 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2429 2580 b10550 700 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642454, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2429 2580 b10550 700 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2429 2580 b10550 700 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770945, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2429 2580 b10550 700 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2429 2580 b10550 700 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899436, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2429 2580 b10550 700 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2429 2580 b10550 700 24 25 10 1 0 :=
  (join (plain ⟨24, 25, 10, 1, 0, some 180, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 1, 181, none⟩ 128490 515820 15000 (by decide) (by decide) rp_38 (by decide) (by decide) (by decide)))
private theorem band1_a1_sub1 : Tail 2429 2580 b10550 700 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128490 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2429 2580 b10550 700 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2429 2580 b10550 700 24 25 10 2 0 :=
  (join (plain ⟨24, 25, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 2, 36, some 222, 256981, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 2, 223, none⟩ 256981 500820 30000 (by decide) (by decide) rp_39 (by decide) (by decide) (by decide))))
private theorem band1_a2_sub1 : Tail 2429 2580 b10550 700 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 36, some 160, 256981, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256981 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2429 2580 b10550 700 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2429 2580 b10550 700 24 25 10 3 0 :=
  (join (plain ⟨24, 25, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 19, some 113, 385472, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 114, some 290, 385472, [src_185], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 3, 291, none⟩ 385472 500820 30000 (by decide) (by decide) rp_40 (by decide) (by decide) (by decide)))))
private theorem band1_a3_sub1 : Tail 2429 2580 b10550 700 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 19, some 73, 385472, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 74, some 180, 385472, [src_186], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385472 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2429 2580 b10550 700 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2429 2580 b10550 700 24 25 10 4 0 :=
  (join (plain ⟨24, 25, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 13, some 395, 513963, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 396, some 444, 513963, [src_187], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 4, 445, none⟩ 513963 470820 60000 (by decide) (by decide) rp_41 (by decide) (by decide) (by decide)))))
private theorem band1_a4_sub1 : Tail 2429 2580 b10550 700 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 13, some 216, 513963, [src_188], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513963 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2429 2580 b10550 700 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2429 2580 b10550 700 24 25 10 5 0 :=
  (join (plain ⟨24, 25, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 10, some 620, 642454, [src_189], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 5, 621, none⟩ 642454 470820 60000 (by decide) (by decide) rp_42 (by decide) (by decide) (by decide))))
private theorem band1_a5_sub1 : Tail 2429 2580 b10550 700 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642454, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642454 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2429 2580 b10550 700 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2429 2580 b10550 700 24 25 10 6 0 :=
  (join (plain ⟨24, 25, 10, 6, 0, some 7, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 8, some 1097, 770945, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 1098, some 1112, 770945, [src_190], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 6, 1113, none⟩ 770945 430820 100000 (by decide) (by decide) rp_43 (by decide) (by decide) (by decide)))))
private theorem band1_a6_sub1 : Tail 2429 2580 b10550 700 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770945, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770945, [src_174], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770945 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2429 2580 b10550 700 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2429 2580 b10550 700 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128490 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2429 2580 b10550 700 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2429 2580 b10550 700 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 35, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 36, some 112, 256981, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256981 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2429 2580 b10550 700 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2429 2580 b10550 700 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 19, some 27, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 28, some 135, 385472, [src_191], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 136, some 136, 385472, [src_192], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385472 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2429 2580 b10550 700 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2429 2580 b10550 700 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 13, some 146, 513963, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513963 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide))))
theorem band2_a4 : Tail 2429 2580 b10550 700 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2429 2580 b10550 700 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642454, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642454, [src_193], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642454 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2429 2580 b10550 700 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2429 2580 b10550 700 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128490 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2429 2580 b10550 700 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128490 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2429 2580 b10550 700 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128490 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2429 2580 b10550 700 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2429 2580 b10550 700 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 34, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 35, some 72, 256981, [src_194], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256981 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2429 2580 b10550 700 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 34, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 35, some 54, 256981, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256981 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2429 2580 b10550 700 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 34, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 35, some 48, 256981, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256981 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2429 2580 b10550 700 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2429 2580 b10550 700 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 19, some 27, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 28, some 62, 385472, [src_63], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 63, some 78, 385472, [src_195], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385472 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2429 2580 b10550 700 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 19, some 27, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 28, some 48, 385472, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 49, some 52, 385472, [src_196], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385472 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2429 2580 b10550 700 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 19, some 27, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 28, some 46, 385472, [src_52], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385472 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2429 2580 b10550 700 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2429 2580 b10550 700 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 13, some 49, 513963, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 50, some 86, 513963, [src_197], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513963 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2429 2580 b10550 700 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 13, some 34, 513963, [src_126], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 35, some 52, 513963, [src_198], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513963 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2429 2580 b10550 700 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 12, 513963, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 13, some 24, 513963, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513963 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2429 2580 b10550 700 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2429 2580 b10550 700 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128490 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2429 2580 b10550 700 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128490 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2429 2580 b10550 700 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128490 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2429 2580 b10550 700 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128490 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2429 2580 b10550 700 301 700 12 1 0 :=
  (join (plain ⟨301, 700, 12, 1, 0, some 30, 128490, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 700, 12, 1, 31, none⟩ 128490 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2429 2580 b10550 700 50 700 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2429 2580 b10550 700 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 34, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 35, some 46, 256981, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256981 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2429 2580 b10550 700 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 33, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 34, some 38, 256981, [src_183], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256981 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2429 2580 b10550 700 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256981 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2429 2580 b10550 700 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256981 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2429 2580 b10550 700 301 700 12 2 0 :=
  (join (plain ⟨301, 700, 12, 2, 0, some 26, 256981, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 700, 12, 2, 27, none⟩ 256981 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2429 2580 b10550 700 50 700 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2429 2580 b10550 700 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 19, some 27, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 28, some 42, 385472, [src_199], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385472 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2429 2580 b10550 700 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 18, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 19, some 27, 385472, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 34, 385472, [src_200], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385472 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2429 2580 b10550 700 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385472 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2429 2580 b10550 700 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385472 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2429 2580 b10550 700 301 700 12 3 0 :=
  (join (plain ⟨301, 700, 12, 3, 0, some 0, 385472, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 700, 12, 3, 1, none⟩ 385472 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2429 2580 b10550 700 50 700 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2429 2580 b10550 700 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B10550

end Koala6978.Band2429.BooksRoutes

end

-- merged module: Band2429_Books
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6978.Band2429.Books
noncomputable section

open K1 (K I p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960
open _root_.Research6969
open Far6969RescueGeometry (Model Family)
open Koala6978.Band2429.BooksRoutes (b4229 b4541 b5200 b7450 b8200 b8700 b9150 b9650 b10550)
open scoped Classical

private theorem small_b4229 : Koala6978.Band2429.OrdinaryCell.prices b4229 22 = true := by decide +kernel

theorem count_b4229 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt b4229.fee b4229.ordinateCredit
      b4229.seedCredit 260 b4229.seedMass)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274798000000000000 :=
  Koala6978.Band2429.OrdinaryComplete.count (by decide) (by decide)
    Koala6978.Band2429.BooksRoutes.B4229.catalogue small_b4229 (by decide) F Crt P lo hi noPole res

private theorem small_b4541 : Koala6978.Band2429.OrdinaryCell.prices b4541 22 = true := by decide +kernel

theorem count_b4541 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt b4541.fee b4541.ordinateCredit
      b4541.seedCredit 260 b4541.seedMass)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274798000000000000 :=
  Koala6978.Band2429.OrdinaryComplete.count (by decide) (by decide)
    Koala6978.Band2429.BooksRoutes.B4541.catalogue small_b4541 (by decide) F Crt P lo hi noPole res

private theorem small_b5200 : Koala6978.Band2429.OrdinaryCell.prices b5200 22 = true := by decide +kernel

theorem count_b5200 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt b5200.fee b5200.ordinateCredit
      b5200.seedCredit 400 b5200.seedMass)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274798000000000000 :=
  Koala6978.Band2429.OrdinaryComplete.count (by decide) (by decide)
    Koala6978.Band2429.BooksRoutes.B5200.catalogue small_b5200 (by decide) F Crt P lo hi noPole res

private theorem small_b7450 : Koala6978.Band2429.OrdinaryCell.prices b7450 22 = true := by decide +kernel

theorem count_b7450 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt b7450.fee b7450.ordinateCredit
      b7450.seedCredit 560 b7450.seedMass)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274798000000000000 :=
  Koala6978.Band2429.OrdinaryComplete.count (by decide) (by decide)
    Koala6978.Band2429.BooksRoutes.B7450.catalogue small_b7450 (by decide) F Crt P lo hi noPole res

private theorem small_b8200 : Koala6978.Band2429.OrdinaryCell.prices b8200 22 = true := by decide +kernel

theorem count_b8200 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt b8200.fee b8200.ordinateCredit
      b8200.seedCredit 600 b8200.seedMass)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274798000000000000 :=
  Koala6978.Band2429.OrdinaryComplete.count (by decide) (by decide)
    Koala6978.Band2429.BooksRoutes.B8200.catalogue small_b8200 (by decide) F Crt P lo hi noPole res

private theorem small_b8700 : Koala6978.Band2429.OrdinaryCell.prices b8700 22 = true := by decide +kernel

theorem count_b8700 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt b8700.fee b8700.ordinateCredit
      b8700.seedCredit 620 b8700.seedMass)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274798000000000000 :=
  Koala6978.Band2429.OrdinaryComplete.count (by decide) (by decide)
    Koala6978.Band2429.BooksRoutes.B8700.catalogue small_b8700 (by decide) F Crt P lo hi noPole res

private theorem small_b9150 : Koala6978.Band2429.OrdinaryCell.prices b9150 22 = true := by decide +kernel

theorem count_b9150 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt b9150.fee b9150.ordinateCredit
      b9150.seedCredit 650 b9150.seedMass)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274798000000000000 :=
  Koala6978.Band2429.OrdinaryComplete.count (by decide) (by decide)
    Koala6978.Band2429.BooksRoutes.B9150.catalogue small_b9150 (by decide) F Crt P lo hi noPole res

private theorem small_b9650 : Koala6978.Band2429.OrdinaryCell.prices b9650 22 = true := by decide +kernel

theorem count_b9650 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt b9650.fee b9650.ordinateCredit
      b9650.seedCredit 660 b9650.seedMass)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274798000000000000 :=
  Koala6978.Band2429.OrdinaryComplete.count (by decide) (by decide)
    Koala6978.Band2429.BooksRoutes.B9650.catalogue small_b9650 (by decide) F Crt P lo hi noPole res

private theorem small_b10550 : Koala6978.Band2429.OrdinaryCell.prices b10550 22 = true := by decide +kernel

theorem count_b10550 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt b10550.fee b10550.ordinateCredit
      b10550.seedCredit 700 b10550.seedMass)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274798000000000000 :=
  Koala6978.Band2429.OrdinaryComplete.count (by decide) (by decide)
    Koala6978.Band2429.BooksRoutes.B10550.catalogue small_b10550 (by decide) F Crt P lo hi noPole res

end
end Koala6978.Band2429.Books

end
