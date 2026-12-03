import ProximityPrize.SubmissionLower.CP_MidJoinStockFast
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockFreeRows0_b4ef5cc009453c8a
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockPhysical32_a582b04017a8037b
set_option Elab.async false
theorem speedCardI_v3 : Fintype.card K1.I = 2^18 := Fintype.card_fin _
theorem speedSeedWeight_v3 (d U : ℕ) : Checkpoint.MidJoinStockWords.Rates.seedWeight d U =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (U:ℚ)⌉₊ + 4 := by
  unfold Checkpoint.MidJoinStockWords.Rates.seedWeight; rw [speedCardI_v3]
theorem speedOrdWeight_v3 (d r : ℕ) : Checkpoint.MidJoinStockWords.Rates.ordWeight d r =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (r:ℚ) + ((2^18-d:ℕ):ℚ)/(179720-d:ℕ)⌉₊ + 4 := by
  unfold Checkpoint.MidJoinStockWords.Rates.ordWeight; rw [speedCardI_v3]

/- Transported from Checkpoint.MidJoinStockVariants3. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle24
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 9, 13, 15, 21, 30, 40, 40, 65, 65, 105, 75, 75] i
  bank i := ![bank3 1102, bank11 1192, bank19 1276, bank24 1404, bank33 1472, bank37 1587, bank45 1806, bank55 1948, bank72 2320, bank65 2772, bank123 3043, bank168 3916, bank136 8209, bank159 5020, bank199 7608, bank167 13649, bank230 11634, bank172 23613, bank171 27879] i
  head := src3215
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15979, 122179, 560384, 1876187],
    ![12581, 342093/4, 393360, 1420864],
    ![6218, 371449/9, 393360, 1202311],
    ![29433/8, 400747/16, 1815074/9, 587964],
    ![65616/25, 431152/25, 158976, 541696],
    ![17323/9, 154003/12, 2080727/16, 5981403/16],
    ![38747/32, 521853/64, 2351558/25, 6806814/25],
    ![45497/50, 583683/100, 72563, 1835503/9],
    ![45497/50, 583683/100, 342432/5, 1835503/9],
    ![13307/16, 583683/100, 6918268/121, 1835503/9],
    ![84176/121, 503053/121, 2184690/49, 11469067/98],
    ![84176/121, 503053/121, 2184690/49, 11069553/100],
    ![86337/200, 503053/121, 2184690/49, 11069553/100],
    ![86337/200, 60519/16, 27276116/729, 11069553/100],
    ![86337/200, 71570/21, 17331024/529, 4779092/49],
    ![55840/147, 71570/21, 17331024/529, 4779092/49],
    ![55840/147, 1015135/306, 1130437/36, 33837489/361],
    ![1872696/5329, 1015135/306, 1130437/36, 33837489/361],
    ![1826342/5329, 1015135/306, 1130437/36, 33837489/361]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 3, 4, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 8, 8, 0, 0, 0, 11, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 24, 3, 0, 0, 0, 0, 4, 35, 37, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 6 41 770951 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 3769, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3215⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_11_1192
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_33_1472
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_45_1806
    · exact Checkpoint.MidJoinStockFreeRows.free_9_55_1948
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_40_136_8209
    · exact Checkpoint.MidJoinStockFreeRows.free_40_159_5020
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_65_167_13649
    · exact Checkpoint.MidJoinStockFreeRows.free_105_230_11634
    · exact Checkpoint.MidJoinStockFreeRows.free_75_172_23613
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [229041889, 291013950, 289408217, 289263478, 289818284, 290342834, 290880095, 115201093, 115398663, 114337204, 96818562, 51941938, 55000000, 61588402, 72880497, 118347785, 95727120, 100000000, 221076728], [1622999, 1238192, 1246420, 1247161, 1244319, 1241631, 1238878, 3402870, 3397339, 3432717, 4095202, 7802006, 7355627, 6546181, 5505614, 3314772, 4141337, 3960723, 1688587],
  ![117351948756960, 1621950426172, 201191234500, 6674112960], 122386343839269878⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 9, 9, 10, 11, 21, 20, 18, 15, 9, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle24

namespace Lower6960.Stock6971RescueData.Middle24
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,56⟩
  bank i := ![bank78 2196, bank100 2467, bank100 2648, bank101 2779, bank134 3437, bank156 4950, bank225 10568, bank231 19132, bank240 16270, bank319 42990, bank318 66149] i
  reserve i := ![0, 1, 2, 3, 6, 13, 40, 65, 65, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 770951
  seedFloor := 41

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank78 2196
    · exact Checkpoint.Stock6971Ranks.rank100 2467
    · exact Checkpoint.Stock6971Ranks.rank100 2648
    · exact Checkpoint.Stock6971Ranks.rank101 2779
    · exact Checkpoint.Stock6971Ranks.rank134 3437
    · exact Checkpoint.Stock6971Ranks.rank156 4950
    · exact Checkpoint.Stock6971Ranks.rank225 10568
    · exact Checkpoint.Stock6971Ranks.rank231 19132
    · exact Checkpoint.Stock6971Ranks.rank240 16270
    · exact Checkpoint.Stock6971Ranks.rank319 42990
    · exact Checkpoint.Stock6971Ranks.rank318 66149
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3116⟩
    · exact ⟨_, cover3117⟩
    · exact ⟨_, cover3118⟩
    · exact ⟨_, cover3119⟩
    · exact ⟨_, cover3120⟩
    · exact ⟨_, cover3121⟩
    · exact ⟨_, cover3122⟩
    · exact ⟨_, cover3123⟩
    · exact ⟨_, cover3124⟩
    · exact ⟨_, cover3125⟩
    · exact ⟨_, cover3126⟩

def price : EarlyPrice := ⟨6, 56, 10, 65/100, 70/100, ![1443641266367, 241902117088, 32998013496, 2946262032], 766895963020606⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle24

namespace Lower6960.Stock6971Transfer.Saved24
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle24.price Lower6960.Stock6971RescueData.Middle24.price :=
  ⟨342, 3317, 57, 613, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle24.plan Lower6960.Stock6971RescueData.Middle24.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 6 41 56 :=
  ⟨Lower6960.Stock6971MainCases.Middle24.plan, Lower6960.Stock6971MainCases.Middle24.price, Lower6960.Stock6971MainCases.Middle24.valid, Lower6960.Stock6971MainCases.Middle24.priced, Lower6960.Stock6971MainCases.Middle24.sources,
   Lower6960.Stock6971RescueData.Middle24.plan, Lower6960.Stock6971RescueData.Middle24.price, Lower6960.Stock6971RescueData.Middle24.sources, Lower6960.Stock6971RescueData.Middle24.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved24


namespace Lower6960.Stock6971MainCases.Middle25
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 11
  reserve i := ![0, 1, 2, 3, 5, 8, 12, 18, 21, 65, 75, 75] i
  bank i := ![bank3 1102, bank11 1192, bank19 1276, bank24 1404, bank37 1587, bank50 1914, bank63 2304, bank89 2959, bank123 3043, bank167 13649, bank215 8473, bank171 27879] i
  head := src3222
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8]
  historyValues := [![15999, 122301, 560552, 1891334],
    ![12581, 169955/2, 393360, 1420864],
    ![6218, 123010/3, 393360, 1183490],
    ![29433/8, 199105/8, 1803628/9, 578760],
    ![17323/9, 12750, 1033667/8, 2943885/8],
    ![81680/81, 182660/27, 617972/9, 915849/4],
    ![81680/81, 182660/27, 617972/9, 5308416/25],
    ![250508/361, 1688700/361, 2432298/49, 5488945/36],
    ![250508/361, 499513/121, 2168878/49, 806395/7],
    ![55840/147, 499513/121, 22466254/529, 806395/7],
    ![55840/147, 17847900/5329, 40254991/1250, 4490690/49],
    ![1826342/5329, 17847900/5329, 40254991/1250, 4490690/49]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 4, 0, 0, 6, 7, 0, 0, 8, 8, 3, 0, 22, 0, 0, 3, 26, 27, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 7 41 899443 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 3710, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3222⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_11_1192
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_12_63_2304
    · exact Checkpoint.MidJoinStockFreeRows.free_18_89_2959
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_65_167_13649
    · exact Checkpoint.MidJoinStockFreeRows.free_75_215_8473
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [228275332, 288787889, 288382082, 288585773, 288405855, 152048894, 152076826, 152011655, 75505992, 95395549, 96732670, 221903722], [1629311, 1249598, 1251677, 1250634, 1251555, 2536700, 2536235, 2537321, 5304391, 4155353, 4098833, 1681778],
  ![117790933712040, 1621052982728, 199713349800, 5408055300], 121965059984880960⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 7, 7, 7, 14, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle25

namespace Lower6960.Stock6971RescueData.Middle25
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,56⟩
  bank i := ![bank59 2104, bank78 2284, bank78 2499, bank100 2931, bank134 3697, bank193 6110, bank225 12583, bank295 32563, bank294 59468, bank335 51085, bank305 85612] i
  reserve i := ![0, 1, 2, 4, 8, 20, 50, 145, 190, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 899443
  seedFloor := 41

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank59 2104
    · exact Checkpoint.Stock6971Ranks.rank78 2284
    · exact Checkpoint.Stock6971Ranks.rank78 2499
    · exact Checkpoint.Stock6971Ranks.rank100 2931
    · exact Checkpoint.Stock6971Ranks.rank134 3697
    · exact Checkpoint.Stock6971Ranks.rank193 6110
    · exact Checkpoint.Stock6971Ranks.rank225 12583
    · exact Checkpoint.Stock6971Ranks.rank295 32563
    · exact Checkpoint.Stock6971Ranks.rank294 59468
    · exact Checkpoint.Stock6971Ranks.rank335 51085
    · exact Checkpoint.Stock6971Ranks.rank305 85612
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3198⟩
    · exact ⟨_, cover3199⟩
    · exact ⟨_, cover3200⟩
    · exact ⟨_, cover3201⟩
    · exact ⟨_, cover3202⟩
    · exact ⟨_, cover3203⟩
    · exact ⟨_, cover3204⟩
    · exact ⟨_, cover3205⟩
    · exact ⟨_, cover3206⟩
    · exact ⟨_, cover3208⟩
    · exact ⟨_, cover3207⟩

def price : EarlyPrice := ⟨7, 56, 10, 65/100, 60/100, ![1868403393796, 293157218792, 39196053068, 4199588596], 805713676045493⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle25

namespace Lower6960.Stock6971Transfer.Saved25
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle25.price Lower6960.Stock6971RescueData.Middle25.price :=
  ⟨342, 3349, 52, 599, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle25.plan Lower6960.Stock6971RescueData.Middle25.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 7 41 56 :=
  ⟨Lower6960.Stock6971MainCases.Middle25.plan, Lower6960.Stock6971MainCases.Middle25.price, Lower6960.Stock6971MainCases.Middle25.valid, Lower6960.Stock6971MainCases.Middle25.priced, Lower6960.Stock6971MainCases.Middle25.sources,
   Lower6960.Stock6971RescueData.Middle25.plan, Lower6960.Stock6971RescueData.Middle25.price, Lower6960.Stock6971RescueData.Middle25.sources, Lower6960.Stock6971RescueData.Middle25.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved25


namespace Lower6960.Stock6971MainCases.Middle26
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 21, 30, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank66 2733, bank91 3297, bank116 3050, bank168 3916, bank130 10521, bank166 5048, bank199 7608, bank181 21723, bank214 8650, bank170 28384] i
  head := src2963
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15985, 122279, 564561, 1902616],
    ![25417/2, 174111/2, 397488, 1399489],
    ![54680/9, 379190/9, 397488, 1287230],
    ![29433/8, 25603, 1855232/9, 620256],
    ![64334/25, 440342/25, 158046, 2223081/4],
    ![17323/9, 78761/6, 531929/4, 788739/2],
    ![18775/16, 66605/8, 2408728/25, 7347648/25],
    ![89110/121, 623770/121, 403996/7, 4618201/25],
    ![89110/121, 623770/121, 403996/7, 4618201/25],
    ![258784/441, 38698/9, 1381443/32, 26217744/169],
    ![258784/441, 513659/121, 1381443/32, 866200/7],
    ![258784/441, 513659/121, 1381443/32, 2919378/25],
    ![33463/82, 513659/121, 1381443/32, 2919378/25],
    ![33463/82, 6374880/1681, 8258528/225, 80283392/729],
    ![33463/82, 512720/147, 17331024/529, 100489],
    ![474397/1369, 512720/147, 17331024/529, 100489],
    ![474397/1369, 4632943/1369, 83399344/2601, 2407468/25],
    ![920087/2738, 4632943/1369, 83399344/2601, 2407468/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 8, 0, 0, 0, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 22, 23, 3, 0, 0, 0, 0, 3, 26, 27, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 41 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 3976, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2963⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_31_1491
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_15_66_2733
    · exact Checkpoint.MidJoinStockFreeRows.free_20_91_3297
    · exact Checkpoint.MidJoinStockFreeRows.free_21_116_3050
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_130_10521
    · exact Checkpoint.MidJoinStockFreeRows.free_41_166_5048
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [233143688, 298625235, 297473215, 297733845, 298237450, 297990051, 297138544, 149124934, 149346789, 149369215, 99363361, 65001395, 66834179, 76861113, 82416144, 89326314, 120277570, 227399835], [1589223, 1199195, 1205098, 1203762, 1201182, 1202449, 1206812, 2585390, 2581695, 2581322, 3987634, 6193656, 6020663, 5210658, 4845936, 4456132, 3260744, 1636520],
  ![120708380414700, 1615089513480, 204659851500, 5764081540], 125285981325139155⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 11, 17, 16, 14, 13, 12, 9, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle26

namespace Lower6960.Stock6971RescueData.Middle26
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,56⟩
  bank i := ![bank135 2698, bank142 3089, bank142 3229, bank142 3389, bank156 3807, bank157 4080, bank194 5063, bank222 6953, bank234 10612, bank264 19305, bank352 50425] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 32, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 41

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank135 2698
    · exact Checkpoint.Stock6971Ranks.rank142 3089
    · exact Checkpoint.Stock6971Ranks.rank142 3229
    · exact Checkpoint.Stock6971Ranks.rank142 3389
    · exact Checkpoint.Stock6971Ranks.rank156 3807
    · exact Checkpoint.Stock6971Ranks.rank157 4080
    · exact Checkpoint.Stock6971Ranks.rank194 5063
    · exact Checkpoint.Stock6971Ranks.rank222 6953
    · exact Checkpoint.Stock6971Ranks.rank234 10612
    · exact Checkpoint.Stock6971Ranks.rank264 19305
    · exact Checkpoint.Stock6971Ranks.rank352 50425
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2732⟩
    · exact ⟨_, cover2733⟩
    · exact ⟨_, cover2734⟩
    · exact ⟨_, cover2735⟩
    · exact ⟨_, cover2736⟩
    · exact ⟨_, cover2737⟩
    · exact ⟨_, cover2738⟩
    · exact ⟨_, cover2739⟩
    · exact ⟨_, cover2740⟩
    · exact ⟨_, cover2741⟩
    · exact ⟨_, cover2742⟩

def price : EarlyPrice := ⟨3, 56, 10, 60/100, 60/100, ![1100479385275, 201870805842, 47445556442, 1694500386], 957032711415456⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle26

namespace Lower6960.Stock6971Transfer.Saved26
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle26.price Lower6960.Stock6971RescueData.Middle26.price :=
  ⟨336, 3384, 73, 901, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle26.plan Lower6960.Stock6971RescueData.Middle26.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 41 56 :=
  ⟨Lower6960.Stock6971MainCases.Middle26.plan, Lower6960.Stock6971MainCases.Middle26.price, Lower6960.Stock6971MainCases.Middle26.valid, Lower6960.Stock6971MainCases.Middle26.priced, Lower6960.Stock6971MainCases.Middle26.sources,
   Lower6960.Stock6971RescueData.Middle26.plan, Lower6960.Stock6971RescueData.Middle26.price, Lower6960.Stock6971RescueData.Middle26.sources, Lower6960.Stock6971RescueData.Middle26.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved26


namespace Lower6960.Stock6971MainCases.Middle27
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 20, 23, 30, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank112 2964, bank92 3992, bank168 3916, bank129 10859, bank161 5142, bank199 7608, bank181 21723, bank212 8810, bank170 28384] i
  head := src3132
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15718, 123771, 573032, 1950355],
    ![25417/2, 90589, 411355, 1399489],
    ![54680/9, 43830, 411355, 1399489],
    ![29433/8, 213037/8, 1929340/9, 679848],
    ![64334/25, 458296/25, 158046, 2223081/4],
    ![17323/9, 13668, 1107215/8, 3458073/8],
    ![18775/16, 276925/32, 2503082/25, 8053584/25],
    ![89110/121, 648600/121, 420040/7, 1337906/7],
    ![89110/121, 648600/121, 116003/2, 1337906/7],
    ![308092/441, 1992668/441, 187473/4, 549081/4],
    ![21715/32, 1992668/441, 187473/4, 549081/4],
    ![21715/32, 1992668/441, 187473/4, 126736],
    ![33263/82, 1992668/441, 187473/4, 126736],
    ![33263/82, 6582024/1681, 3699685/98, 2937796/25],
    ![33263/82, 1603100/441, 16255707/484, 198933984/1849],
    ![474397/1369, 1603100/441, 16255707/484, 198933984/1849],
    ![474397/1369, 9619561/2738, 5616375/169, 77616100/729],
    ![920087/2738, 9619561/2738, 5616375/169, 77616100/729]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 5 26 642459 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4358, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3132⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_31_1491
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_20_112_2964
    · exact Checkpoint.MidJoinStockFreeRows.free_23_92_3992
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_129_10859
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [240424626, 307367631, 307104066, 306257631, 306421857, 307258212, 307333763, 154634755, 154674012, 102741354, 102690242, 62441880, 59185654, 79698389, 85453181, 93049500, 129603014, 229135653], [1529269, 1154402, 1155753, 1160089, 1159248, 1154963, 1154576, 2493641, 2492987, 3844846, 3847006, 6456405, 6823174, 5014407, 4665321, 4268095, 3002494, 1622227],
  ![121629787325460, 1613206114452, 206222087700, 5549246080], 130328322630516550⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 11, 11, 17, 18, 14, 13, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle27

namespace Lower6960.Stock6971RescueData.Middle27
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,40⟩
  bank i := ![bank101 3389, bank134 3762, bank141 4617, bank156 5438, bank204 7861, bank233 14231, bank297 32168, bank296 44420, bank352 66602, bank319 85405, bank307 59170] i
  reserve i := ![0, 1, 3, 6, 13, 32, 85, 110, 190, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 642459
  seedFloor := 26

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank101 3389
    · exact Checkpoint.Stock6971Ranks.rank134 3762
    · exact Checkpoint.Stock6971Ranks.rank141 4617
    · exact Checkpoint.Stock6971Ranks.rank156 5438
    · exact Checkpoint.Stock6971Ranks.rank204 7861
    · exact Checkpoint.Stock6971Ranks.rank233 14231
    · exact Checkpoint.Stock6971Ranks.rank297 32168
    · exact Checkpoint.Stock6971Ranks.rank296 44420
    · exact Checkpoint.Stock6971Ranks.rank352 66602
    · exact Checkpoint.Stock6971Ranks.rank319 85405
    · exact Checkpoint.Stock6971Ranks.rank307 59170
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3016⟩
    · exact ⟨_, cover3017⟩
    · exact ⟨_, cover3018⟩
    · exact ⟨_, cover3019⟩
    · exact ⟨_, cover3020⟩
    · exact ⟨_, cover3021⟩
    · exact ⟨_, cover3022⟩
    · exact ⟨_, cover3023⟩
    · exact ⟨_, cover3026⟩
    · exact ⟨_, cover3025⟩
    · exact ⟨_, cover3024⟩

def price : EarlyPrice := ⟨5, 40, 10, 70/100, 70/100, ![1331347115960, 219943579508, 33889685968, 3388983380], 870797679284682⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle27

namespace Lower6960.Stock6971Transfer.Saved27
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle27.price Lower6960.Stock6971RescueData.Middle27.price :=
  ⟨336, 3513, 65, 746, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle27.plan Lower6960.Stock6971RescueData.Middle27.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 5 26 40 :=
  ⟨Lower6960.Stock6971MainCases.Middle27.plan, Lower6960.Stock6971MainCases.Middle27.price, Lower6960.Stock6971MainCases.Middle27.valid, Lower6960.Stock6971MainCases.Middle27.priced, Lower6960.Stock6971MainCases.Middle27.sources,
   Lower6960.Stock6971RescueData.Middle27.plan, Lower6960.Stock6971RescueData.Middle27.price, Lower6960.Stock6971RescueData.Middle27.sources, Lower6960.Stock6971RescueData.Middle27.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved27


namespace Lower6960.Stock6971MainCases.Middle28
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 9, 10, 16, 17, 20, 23, 21, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank39 1564, bank46 1778, bank55 1948, bank53 2196, bank74 2799, bank98 2688, bank91 3297, bank138 3222, bank118 3051, bank168 3916, bank131 10228, bank153 5200, bank216 8567, bank183 20877, bank174 26788, bank169 29097] i
  head := src3133
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  historyValues := [![16116, 121824, 560535, 1857143],
    ![25417/2, 171447/2, 397488, 1399489],
    ![54680/9, 373430/9, 397488, 1240610],
    ![29433/8, 25216, 1827296/9, 597792],
    ![64334/25, 433574/25, 158046, 2223081/4],
    ![11819/6, 38762/3, 262533/2, 374578],
    ![2483/2, 131129/16, 95064, 6813296/25],
    ![45497/50, 146976/25, 72563, 1866184/9],
    ![86808/121, 618568/121, 2783600/49, 4822416/25],
    ![86808/121, 618568/121, 2783600/49, 21451536/121],
    ![86808/121, 618568/121, 471110/9, 147456],
    ![258784/441, 1868842/441, 1381443/32, 147456],
    ![258784/441, 1868842/441, 1381443/32, 2315007/16],
    ![258784/441, 1010509/242, 1381443/32, 5845716/49],
    ![258784/441, 1010509/242, 1381443/32, 2813646/25],
    ![688141/1681, 1010509/242, 1381443/32, 2813646/25],
    ![688141/1681, 6203072/1681, 319904/9, 79705600/729],
    ![688141/1681, 9147789/2738, 9143764/289, 73393489/784],
    ![954471/2738, 9147789/2738, 9143764/289, 73393489/784],
    ![462882/1369, 9147789/2738, 9143764/289, 73393489/784],
    ![459151/1369, 9147789/2738, 9143764/289, 73393489/784]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 3, 4, 0, 0, 4, 4, 0, 0, 0, 6, 0, 0, 6, 6, 0, 0, 7, 0, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 5 41 642459 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 3832, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3133⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_31_1491
    · exact Checkpoint.MidJoinStockFreeRows.free_5_39_1564
    · exact Checkpoint.MidJoinStockFreeRows.free_7_46_1778
    · exact Checkpoint.MidJoinStockFreeRows.free_9_55_1948
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_17_98_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_20_91_3297
    · exact Checkpoint.MidJoinStockFreeRows.free_23_138_3222
    · exact Checkpoint.MidJoinStockFreeRows.free_21_118_3051
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_131_10228
    · exact Checkpoint.MidJoinStockFreeRows.free_41_153_5200
    · exact Checkpoint.MidJoinStockFreeRows.free_76_216_8567
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨50/100, 80/100, [230385510, 291289622, 291209183, 291384821, 291559315, 291749292, 291569748, 220000000, 187029729, 187124563, 147276174, 124283109, 90899666, 124541129, 61809081, 57531987, 85073073, 84469319, 114433491, 100000000, 217479921], [1611935, 1236780, 1237192, 1236292, 1235398, 1234425, 1235345, 1697454, 2030023, 2028878, 2616175, 3148601, 4376671, 3141377, 6521365, 7025079, 4687927, 4723833, 3429370, 3960723, 1718205],
  ![115442691665220, 1625852907264, 195731928900, 5618843230], 120105355108687630⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 5, 6, 6, 7, 9, 12, 9, 17, 19, 13, 13, 10, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle28

namespace Lower6960.Stock6971RescueData.Middle28
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,56⟩
  bank i := ![bank79 2264, bank101 2500, bank134 2996, bank142 3643, bank156 4531, bank224 9521, bank247 16935, bank307 34502, bank334 60361, bank336 45252, bank307 34502] i
  reserve i := ![0, 1, 3, 6, 10, 32, 65, 145, 237, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 642459
  seedFloor := 41

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank79 2264
    · exact Checkpoint.Stock6971Ranks.rank101 2500
    · exact Checkpoint.Stock6971Ranks.rank134 2996
    · exact Checkpoint.Stock6971Ranks.rank142 3643
    · exact Checkpoint.Stock6971Ranks.rank156 4531
    · exact Checkpoint.Stock6971Ranks.rank224 9521
    · exact Checkpoint.Stock6971Ranks.rank247 16935
    · exact Checkpoint.Stock6971Ranks.rank307 34502
    · exact Checkpoint.Stock6971Ranks.rank334 60361
    · exact Checkpoint.Stock6971Ranks.rank336 45252
    · exact Checkpoint.Stock6971Ranks.rank307 34502
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3027⟩
    · exact ⟨_, cover3028⟩
    · exact ⟨_, cover3029⟩
    · exact ⟨_, cover3030⟩
    · exact ⟨_, cover3031⟩
    · exact ⟨_, cover3032⟩
    · exact ⟨_, cover3033⟩
    · exact ⟨_, cover3034⟩
    · exact ⟨_, cover3036⟩
    · exact ⟨_, cover3035⟩
    · exact ⟨_, cover3034⟩

def price : EarlyPrice := ⟨5, 56, 10, 60/100, 50/100, ![1317323473963, 227549219615, 38192145250, 2728022500], 801120165847730⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle28

namespace Lower6960.Stock6971Transfer.Saved28
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle28.price Lower6960.Stock6971RescueData.Middle28.price :=
  ⟨335, 3341, 61, 658, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle28.plan Lower6960.Stock6971RescueData.Middle28.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 5 41 56 :=
  ⟨Lower6960.Stock6971MainCases.Middle28.plan, Lower6960.Stock6971MainCases.Middle28.price, Lower6960.Stock6971MainCases.Middle28.valid, Lower6960.Stock6971MainCases.Middle28.priced, Lower6960.Stock6971MainCases.Middle28.sources,
   Lower6960.Stock6971RescueData.Middle28.plan, Lower6960.Stock6971RescueData.Middle28.price, Lower6960.Stock6971RescueData.Middle28.sources, Lower6960.Stock6971RescueData.Middle28.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved28


namespace Lower6960.Stock6971MainCases.Middle29
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank1 1128, bank8 1238, bank14 1349, bank23 1429, bank26 1570, bank32 1683, bank44 1848, bank54 2149, bank65 2772, bank84 3942, bank95 2576, bank137 3019, bank121 11999, bank150 5281, bank210 8954, bank183 20877, bank174 26788, bank169 29097] i
  head := src2926
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14350, 127759, 596422, 2340816],
    ![23965/2, 423925/4, 959689/2, 3775281/2],
    ![17372/3, 461092/9, 464056, 1819801],
    ![3599, 31193, 2261998/9, 2905157/3],
    ![60658/25, 535256/25, 157785, 616225],
    ![16211/9, 190921/12, 157785, 616225],
    ![18775/16, 649605/64, 304304/3, 379456],
    ![89110/121, 761765/121, 493162/7, 1872393/7],
    ![89110/121, 761765/121, 493162/7, 1872393/7],
    ![63754/121, 656550/121, 3618622/75, 3884841/16],
    ![63754/121, 656550/121, 3618622/75, 654626/3],
    ![63754/121, 656550/121, 3618622/75, 12275254/75],
    ![671521/1681, 656550/121, 3618622/75, 12275254/75],
    ![671521/1681, 7714004/1681, 34726708/841, 128835276/841],
    ![671521/1681, 5652325/1369, 101753666/2809, 382273122/2809],
    ![954471/2738, 5652325/1369, 101753666/2809, 382273122/2809],
    ![462882/1369, 5652325/1369, 101753666/2809, 382273122/2809],
    ![459151/1369, 5652325/1369, 101753666/2809, 382273122/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 5, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 4 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6099, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2926⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_1_1128
    · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
    · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
    · exact Checkpoint.MidJoinStockFreeRows.free_3_23_1429
    · exact Checkpoint.MidJoinStockFreeRows.free_4_26_1570
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_121_11999
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [265823308, 350568183, 350110000, 350459613, 349825079, 348928807, 348935220, 172948280, 172941348, 173109391, 172856010, 76744447, 83025944, 85530331, 108772278, 100000000, 100000000, 224193249], [1367260, 987218, 988476, 987516, 989258, 991718, 991700, 2200087, 2200171, 2198141, 2201201, 5218728, 4809671, 4660733, 3626196, 3960723, 3960723, 1662925],
  ![119006260434180, 1618569017316, 201773924100, 5543788740], 148660096007034130⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 14, 13, 13, 10, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle29

namespace Lower6960.Stock6971RescueData.Middle29
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := ⟨0,3,1,4⟩
  bank i := ![bank221 25009, bank221 26407, bank236 38316, bank245 47219, bank269 66453, bank315 92760, bank252 67645, bank347 133174, bank382 277758] i
  reserve i := ![0, 1, 6, 10, 16, 25, 20, 40, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 4

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 25009
    · exact Checkpoint.Stock6971Ranks.rank221 26407
    · exact Checkpoint.Stock6971Ranks.rank236 38316
    · exact Checkpoint.Stock6971Ranks.rank245 47219
    · exact Checkpoint.Stock6971Ranks.rank269 66453
    · exact Checkpoint.Stock6971Ranks.rank315 92760
    · exact Checkpoint.Stock6971Ranks.rank252 67645
    · exact Checkpoint.Stock6971Ranks.rank347 133174
    · exact Checkpoint.Stock6971Ranks.rank382 277758
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2338⟩
    · exact ⟨_, cover2339⟩
    · exact ⟨_, cover2340⟩
    · exact ⟨_, cover2341⟩
    · exact ⟨_, cover2342⟩
    · exact ⟨_, cover2344⟩
    · exact ⟨_, cover2343⟩
    · exact ⟨_, cover2345⟩
    · exact ⟨_, cover2346⟩

def price : EarlyPrice := ⟨3, 4, 8, 95/100, 80/100, ![432987780186, 233554099343, 4692189670, 2346111390], 2513196611889689⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle29

namespace Lower6960.Stock6971Transfer.Saved29
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle29.price Lower6960.Stock6971RescueData.Middle29.price :=
  ⟨335, 4128, 179, 2610, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle29.plan Lower6960.Stock6971RescueData.Middle29.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 4 4 :=
  ⟨Lower6960.Stock6971MainCases.Middle29.plan, Lower6960.Stock6971MainCases.Middle29.price, Lower6960.Stock6971MainCases.Middle29.valid, Lower6960.Stock6971MainCases.Middle29.priced, Lower6960.Stock6971MainCases.Middle29.sources,
   Lower6960.Stock6971RescueData.Middle29.plan, Lower6960.Stock6971RescueData.Middle29.price, Lower6960.Stock6971RescueData.Middle29.sources, Lower6960.Stock6971RescueData.Middle29.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved29


namespace Lower6960.Stock6971MainCases.Middle30
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 16, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank2 1121, bank8 1238, bank14 1349, bank23 1429, bank25 1577, bank32 1683, bank44 1848, bank54 2149, bank65 2772, bank73 3927, bank95 2576, bank137 3019, bank121 11999, bank152 5208, bank198 7884, bank183 20877, bank210 8954, bank174 26788, bank169 29097] i
  head := src2927
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14416, 127300, 597577, 2322153],
    ![23965/2, 421405/4, 954001/2, 3730713/2],
    ![17372/3, 458356/9, 464056, 1819801],
    ![3599, 31004, 2248318/9, 2870861/3],
    ![60148/25, 533278/25, 156123, 2486929/4],
    ![16211/9, 189793/12, 156123, 2486929/4],
    ![18775/16, 645645/64, 304304/3, 379456],
    ![89110/121, 757085/121, 490138/7, 264327],
    ![89110/121, 757085/121, 490138/7, 264327],
    ![77324/147, 38196/7, 754245/14, 483021/2],
    ![77324/147, 38196/7, 754245/14, 646898/3],
    ![77324/147, 654419/121, 860415/16, 12130342/75],
    ![671521/1681, 654419/121, 860415/16, 12130342/75],
    ![671521/1681, 7712124/1681, 34621356/841, 125554464/841],
    ![671521/1681, 1865876/441, 8393054/225, 3519768/25],
    ![954471/2738, 1865876/441, 8393054/225, 3519768/25],
    ![954471/2738, 5617045/1369, 101123666/2809, 377760306/2809],
    ![462882/1369, 5617045/1369, 101123666/2809, 377760306/2809],
    ![459151/1369, 5617045/1369, 101123666/2809, 377760306/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 5 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6027, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2927⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_2_1121
    · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
    · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
    · exact Checkpoint.MidJoinStockFreeRows.free_3_23_1429
    · exact Checkpoint.MidJoinStockFreeRows.free_4_25_1577
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_20_73_3927
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_121_11999
    · exact Checkpoint.MidJoinStockFreeRows.free_41_152_5208
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [265107922, 346602378, 348114845, 348581827, 348065694, 346818044, 348928888, 140537290, 138064555, 139747580, 139708923, 80704869, 82644606, 92523122, 101762123, 102142457, 127514153, 100000000, 223906767], [1370926, 998103, 993952, 992670, 994087, 997511, 991717, 2762394, 2816692, 2779735, 2780584, 4947707, 4832350, 4294680, 3886238, 3870161, 3058142, 3960723, 1665284],
  ![118854190058940, 1618879883988, 201516090300, 4711149310], 147399959187493072⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 13, 13, 12, 11, 11, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle30

namespace Lower6960.Stock6971RescueData.Middle30
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,5⟩
  bank i := ![bank220 24541, bank220 25938, bank227 28678, bank227 29999, bank227 31447, bank227 34809, bank244 46506, bank244 43602, bank252 48845, bank303 80176, bank384 231716] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 8, 10, 25, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 5

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank220 24541
    · exact Checkpoint.Stock6971Ranks.rank220 25938
    · exact Checkpoint.Stock6971Ranks.rank227 28678
    · exact Checkpoint.Stock6971Ranks.rank227 29999
    · exact Checkpoint.Stock6971Ranks.rank227 31447
    · exact Checkpoint.Stock6971Ranks.rank227 34809
    · exact Checkpoint.Stock6971Ranks.rank244 46506
    · exact Checkpoint.Stock6971Ranks.rank244 43602
    · exact Checkpoint.Stock6971Ranks.rank252 48845
    · exact Checkpoint.Stock6971Ranks.rank303 80176
    · exact Checkpoint.Stock6971Ranks.rank384 231716
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2347⟩
    · exact ⟨_, cover2348⟩
    · exact ⟨_, cover2349⟩
    · exact ⟨_, cover2350⟩
    · exact ⟨_, cover2351⟩
    · exact ⟨_, cover2352⟩
    · exact ⟨_, cover2354⟩
    · exact ⟨_, cover2353⟩
    · exact ⟨_, cover2355⟩
    · exact ⟨_, cover2356⟩
    · exact ⟨_, cover2357⟩

def price : EarlyPrice := ⟨3, 5, 10, 95/100, 80/100, ![451517858428, 201933779676, 5865234830, 2346111390], 2435718149555254⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle30

namespace Lower6960.Stock6971Transfer.Saved30
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle30.price Lower6960.Stock6971RescueData.Middle30.price :=
  ⟨335, 4103, 232, 2869, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle30.plan Lower6960.Stock6971RescueData.Middle30.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 5 5 :=
  ⟨Lower6960.Stock6971MainCases.Middle30.plan, Lower6960.Stock6971MainCases.Middle30.price, Lower6960.Stock6971MainCases.Middle30.valid, Lower6960.Stock6971MainCases.Middle30.priced, Lower6960.Stock6971MainCases.Middle30.sources,
   Lower6960.Stock6971RescueData.Middle30.plan, Lower6960.Stock6971RescueData.Middle30.price, Lower6960.Stock6971RescueData.Middle30.sources, Lower6960.Stock6971RescueData.Middle30.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved30


namespace Lower6960.Stock6971MainCases.Middle31
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank84 3942, bank85 2394, bank74 4330, bank113 3080, bank144 3940, bank150 5281, bank120 12477, bank198 7884, bank210 8954, bank183 20877, bank174 26788, bank169 29097] i
  head := src2928
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 128078, 596089, 2310501],
    ![12303, 105011, 474667, 1801085],
    ![53398/9, 456436/9, 464288, 1739761],
    ![29433/8, 247351/8, 2238964/9, 928824],
    ![16211/9, 141487/9, 1289693/8, 5010291/8],
    ![24292/27, 25256/3, 172143/2, 6415435/18],
    ![73478/121, 808056/121, 3644378/49, 17040348/49],
    ![73478/121, 808056/121, 3644378/49, 2872805/9],
    ![73478/121, 770214/121, 493354/7, 1738568/7],
    ![63754/121, 1300485/242, 770661/16, 11735334/49],
    ![63754/121, 1300485/242, 770661/16, 28507752/121],
    ![61324/121, 1300485/242, 770661/16, 28507752/121],
    ![61324/121, 624278/121, 770661/16, 7335328/45],
    ![61324/121, 624278/121, 7001090/147, 155236],
    ![61324/121, 7615984/1681, 34288808/841, 125772296/841],
    ![667406/1681, 7615984/1681, 34288808/841, 125772296/841],
    ![667406/1681, 5562296/1323, 25021628/675, 3477136/25],
    ![667406/1681, 5581275/1369, 35816, 373184812/2809],
    ![954471/2738, 5581275/1369, 35816, 373184812/2809],
    ![462882/1369, 5581275/1369, 35816, 373184812/2809],
    ![459151/1369, 5581275/1369, 35816, 373184812/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 10, 9, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 6 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5954, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2928⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [265056878, 347815214, 348197040, 348082630, 347231566, 346510877, 347483542, 346787961, 166902763, 166983885, 167637295, 167617990, 115999940, 74774265, 67242944, 77178426, 106576509, 106547194, 127364696, 100000000, 223655468], [1371187, 994774, 993726, 994040, 996376, 998354, 995685, 997594, 2289357, 2288006, 2277125, 2277447, 3380505, 5355004, 5983563, 5188710, 3702538, 3703557, 3062326, 3960723, 1667353],
  ![118720795523760, 1619152353832, 201289921200, 5290113720], 147401398672594797⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 9, 14, 16, 14, 10, 10, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle31

namespace Lower6960.Stock6971RescueData.Middle31
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,6⟩
  bank i := ![bank221 22837, bank227 26232, bank226 28183, bank226 29506, bank226 30960, bank245 43115, bank303 70476, bank315 92910, bank345 133129, bank299 103277, bank371 203970] i
  reserve i := ![0, 1, 2, 3, 4, 10, 20, 32, 50, 40, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 6

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 22837
    · exact Checkpoint.Stock6971Ranks.rank227 26232
    · exact Checkpoint.Stock6971Ranks.rank226 28183
    · exact Checkpoint.Stock6971Ranks.rank226 29506
    · exact Checkpoint.Stock6971Ranks.rank226 30960
    · exact Checkpoint.Stock6971Ranks.rank245 43115
    · exact Checkpoint.Stock6971Ranks.rank303 70476
    · exact Checkpoint.Stock6971Ranks.rank315 92910
    · exact Checkpoint.Stock6971Ranks.rank345 133129
    · exact Checkpoint.Stock6971Ranks.rank299 103277
    · exact Checkpoint.Stock6971Ranks.rank371 203970
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2358⟩
    · exact ⟨_, cover2359⟩
    · exact ⟨_, cover2360⟩
    · exact ⟨_, cover2361⟩
    · exact ⟨_, cover2362⟩
    · exact ⟨_, cover2363⟩
    · exact ⟨_, cover2364⟩
    · exact ⟨_, cover2365⟩
    · exact ⟨_, cover2367⟩
    · exact ⟨_, cover2366⟩
    · exact ⟨_, cover2368⟩

def price : EarlyPrice := ⟨3, 6, 10, 95/100, 80/100, ![476942847030, 180220942647, 5841070902, 1947038622], 2201957606685178⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle31

namespace Lower6960.Stock6971Transfer.Saved31
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle31.price Lower6960.Stock6971RescueData.Middle31.price :=
  ⟨335, 4076, 155, 2546, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle31.plan Lower6960.Stock6971RescueData.Middle31.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 6 6 :=
  ⟨Lower6960.Stock6971MainCases.Middle31.plan, Lower6960.Stock6971MainCases.Middle31.price, Lower6960.Stock6971MainCases.Middle31.valid, Lower6960.Stock6971MainCases.Middle31.priced, Lower6960.Stock6971MainCases.Middle31.sources,
   Lower6960.Stock6971RescueData.Middle31.plan, Lower6960.Stock6971RescueData.Middle31.price, Lower6960.Stock6971RescueData.Middle31.sources, Lower6960.Stock6971RescueData.Middle31.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved31

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockVariants4. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle32
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank84 3942, bank85 2394, bank74 4330, bank113 3080, bank144 3940, bank150 5281, bank120 12477, bank198 7884, bank210 8954, bank183 20877, bank174 26788, bank169 29097] i
  head := src2929
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 127865, 594953, 2301626],
    ![12303, 104372, 943583/2, 3559215/2],
    ![53398/9, 453667/9, 464288, 1739761],
    ![29433/8, 491649/16, 741730/3, 917748],
    ![16211/9, 187537/12, 2564121/16, 9901089/16],
    ![24292/27, 678149/81, 3081463/36, 4225955/12],
    ![73478/121, 804222/121, 518181/7, 16837146/49],
    ![73478/121, 804222/121, 518181/7, 1892365/6],
    ![73478/121, 765173/121, 490159/7, 1717836/7],
    ![63754/121, 647154/121, 770661/16, 11595393/49],
    ![63754/121, 647154/121, 770661/16, 28167804/121],
    ![61324/121, 647154/121, 770661/16, 28167804/121],
    ![61324/121, 620231/121, 770661/16, 2415952/15],
    ![61324/121, 620231/121, 6953875/147, 155236],
    ![61324/121, 7567988/1681, 3987155/98, 124272492/841],
    ![667406/1681, 7567988/1681, 3987155/98, 124272492/841],
    ![667406/1681, 1842644/441, 1657894/45, 3435672/25],
    ![667406/1681, 149905/37, 35816, 6957258/53],
    ![954471/2738, 149905/37, 35816, 6957258/53],
    ![462882/1369, 149905/37, 35816, 6957258/53],
    ![459151/1369, 149905/37, 35816, 6957258/53]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 10, 9, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 7 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5883, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2929⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [263702624, 344984529, 346203362, 344815872, 345166996, 344260515, 345165402, 346509342, 170172458, 170501411, 170626914, 170566878, 115552091, 74211083, 66922384, 77178426, 104957189, 105015799, 126874474, 100000000, 223572012], [1378126, 1002544, 999198, 1003007, 1002043, 1004531, 1002047, 998359, 2234910, 2229638, 2228122, 2228848, 3393043, 5399701, 6012658, 5188710, 3758837, 3756800, 3076051, 3960723, 1668040],
  ![118676495409840, 1619242957668, 201214810800, 5290113720], 146279877318102404⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 6, 6, 6, 9, 15, 16, 14, 10, 10, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle32

namespace Lower6960.Stock6971RescueData.Middle32
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := ⟨0,3,1,7⟩
  bank i := ![bank221 21766, bank227 26103, bank227 28612, bank245 41091, bank269 58113, bank303 72979, bank299 98379, bank358 161912, bank382 241767] i
  reserve i := ![0, 2, 4, 10, 16, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 7

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 21766
    · exact Checkpoint.Stock6971Ranks.rank227 26103
    · exact Checkpoint.Stock6971Ranks.rank227 28612
    · exact Checkpoint.Stock6971Ranks.rank245 41091
    · exact Checkpoint.Stock6971Ranks.rank269 58113
    · exact Checkpoint.Stock6971Ranks.rank303 72979
    · exact Checkpoint.Stock6971Ranks.rank299 98379
    · exact Checkpoint.Stock6971Ranks.rank358 161912
    · exact Checkpoint.Stock6971Ranks.rank382 241767
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2369⟩
    · exact ⟨_, cover2370⟩
    · exact ⟨_, cover2371⟩
    · exact ⟨_, cover2372⟩
    · exact ⟨_, cover2373⟩
    · exact ⟨_, cover2374⟩
    · exact ⟨_, cover2375⟩
    · exact ⟨_, cover2376⟩
    · exact ⟨_, cover2377⟩

def price : EarlyPrice := ⟨3, 7, 8, 95/100, 80/100, ![659543760738, 218295285915, 8211322140, 2346111390], 2268652475155671⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle32

namespace Lower6960.Stock6971Transfer.Saved32
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle32.price Lower6960.Stock6971RescueData.Middle32.price :=
  ⟨335, 4051, 155, 2367, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle32.plan Lower6960.Stock6971RescueData.Middle32.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 7 7 :=
  ⟨Lower6960.Stock6971MainCases.Middle32.plan, Lower6960.Stock6971MainCases.Middle32.price, Lower6960.Stock6971MainCases.Middle32.valid, Lower6960.Stock6971MainCases.Middle32.priced, Lower6960.Stock6971MainCases.Middle32.sources,
   Lower6960.Stock6971RescueData.Middle32.plan, Lower6960.Stock6971RescueData.Middle32.price, Lower6960.Stock6971RescueData.Middle32.sources, Lower6960.Stock6971RescueData.Middle32.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved32


namespace Lower6960.Stock6971MainCases.Middle33
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank84 3942, bank85 2394, bank74 4330, bank113 3080, bank140 3403, bank150 5281, bank120 12477, bank198 7884, bank210 8954, bank183 20877, bank174 26788, bank169 29097] i
  head := src2930
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 127642, 593747, 2295604],
    ![12303, 103733, 468916, 1758130],
    ![53398/9, 450898/9, 464288, 1739761],
    ![29433/8, 122149/4, 2211416/9, 906672],
    ![16211/9, 279637/18, 318607/2, 2445399/4],
    ![24292/27, 674386/81, 766088/9, 3131215/9],
    ![73478/121, 800388/121, 3610156/49, 16633944/49],
    ![73478/121, 800388/121, 3610156/49, 2804290/9],
    ![73478/121, 760132/121, 486964/7, 1697104/7],
    ![63754/121, 1288131/242, 770661/16, 11455452/49],
    ![63754/121, 1288131/242, 770661/16, 27827856/121],
    ![61324/121, 1288131/242, 770661/16, 27827856/121],
    ![61324/121, 616184/121, 770661/16, 7160384/45],
    ![61324/121, 616184/121, 770661/16, 7160384/45],
    ![61324/121, 7519992/1681, 3987155/98, 122772688/841],
    ![667406/1681, 7519992/1681, 3987155/98, 122772688/841],
    ![667406/1681, 5493568/1323, 24715192/675, 3394208/25],
    ![667406/1681, 5511695/1369, 35816, 364284536/2809],
    ![954471/2738, 5511695/1369, 35816, 364284536/2809],
    ![462882/1369, 5511695/1369, 35816, 364284536/2809],
    ![459151/1369, 5511695/1369, 35816, 364284536/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 8 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5812, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2930⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [262330450, 343543275, 343587378, 344813584, 343470304, 343956311, 343870609, 343751460, 170619178, 171284734, 171075623, 170652381, 82087383, 85661319, 66605234, 77178426, 103947573, 103747405, 126389466, 100000000, 223488557], [1385156, 1006500, 1006379, 1003013, 1006700, 1005366, 1005601, 1005928, 2228216, 2220178, 2222703, 2227815, 4865488, 4652943, 6041443, 5188710, 3793939, 3802320, 3089629, 3960723, 1668727],
  ![118632195826740, 1619333564788, 201139701300, 5290113720], 145278208563155721⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 13, 13, 16, 14, 10, 11, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle33

namespace Lower6960.Stock6971RescueData.Middle33
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,8⟩
  bank i := ![bank220 21348, bank227 23799, bank227 24838, bank227 27216, bank252 42322, bank270 53653, bank315 84277, bank266 79089, bank359 148962, bank384 200829] i
  reserve i := ![0, 1, 2, 4, 10, 16, 32, 32, 65, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 8

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank220 21348
    · exact Checkpoint.Stock6971Ranks.rank227 23799
    · exact Checkpoint.Stock6971Ranks.rank227 24838
    · exact Checkpoint.Stock6971Ranks.rank227 27216
    · exact Checkpoint.Stock6971Ranks.rank252 42322
    · exact Checkpoint.Stock6971Ranks.rank270 53653
    · exact Checkpoint.Stock6971Ranks.rank315 84277
    · exact Checkpoint.Stock6971Ranks.rank266 79089
    · exact Checkpoint.Stock6971Ranks.rank359 148962
    · exact Checkpoint.Stock6971Ranks.rank384 200829
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2378⟩
    · exact ⟨_, cover2379⟩
    · exact ⟨_, cover2380⟩
    · exact ⟨_, cover2381⟩
    · exact ⟨_, cover2382⟩
    · exact ⟨_, cover2383⟩
    · exact ⟨_, cover2385⟩
    · exact ⟨_, cover2384⟩
    · exact ⟨_, cover2386⟩
    · exact ⟨_, cover2387⟩

def price : EarlyPrice := ⟨3, 8, 9, 95/100, 80/100, ![626130598170, 190654392051, 9384367300, 2346111390], 2240100772804798⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle33

namespace Lower6960.Stock6971Transfer.Saved33
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle33.price Lower6960.Stock6971RescueData.Middle33.price :=
  ⟨335, 4026, 157, 2508, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle33.plan Lower6960.Stock6971RescueData.Middle33.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 8 8 :=
  ⟨Lower6960.Stock6971MainCases.Middle33.plan, Lower6960.Stock6971MainCases.Middle33.price, Lower6960.Stock6971MainCases.Middle33.valid, Lower6960.Stock6971MainCases.Middle33.priced, Lower6960.Stock6971MainCases.Middle33.sources,
   Lower6960.Stock6971RescueData.Middle33.plan, Lower6960.Stock6971RescueData.Middle33.price, Lower6960.Stock6971RescueData.Middle33.sources, Lower6960.Stock6971RescueData.Middle33.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved33


namespace Lower6960.Stock6971MainCases.Middle34
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank23 1429, bank26 1570, bank32 1683, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank125 11583, bank152 5208, bank198 7884, bank183 20877, bank210 8954, bank174 26788, bank169 29097] i
  head := src2931
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14917, 127002, 592580, 2221379],
    ![12303, 103094, 932081/2, 3473305/2],
    ![53398/9, 448129/9, 464288, 3473305/2],
    ![3599, 121013/4, 731326/3, 8203889/9],
    ![60658/25, 519504/25, 157785, 616225],
    ![16211/9, 555937/36, 157785, 9662103/16],
    ![18775/16, 629915/64, 304304/3, 379456],
    ![89110/121, 738495/121, 478126/7, 1762487/7],
    ![89110/121, 738495/121, 4302221/72, 1785451/8],
    ![63754/121, 640977/121, 770661/16, 1785451/8],
    ![63754/121, 640977/121, 770661/16, 200704],
    ![63754/121, 636115/121, 770661/16, 34664158/225],
    ![675632/1681, 636115/121, 770661/16, 34664158/225],
    ![675632/1681, 7514212/1681, 286068/7, 119596512/841],
    ![675632/1681, 5459204/1323, 24561974/675, 3352744/25],
    ![954471/2738, 5459204/1323, 24561974/675, 3352744/25],
    ![954471/2738, 5476905/1369, 35816, 80174116/625],
    ![462882/1369, 5476905/1369, 35816, 80174116/625],
    ![459151/1369, 5476905/1369, 35816, 80174116/625]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 0, 7, 0, 0, 0, 0, 5, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 9 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5741, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2931⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_23_1429
    · exact Checkpoint.MidJoinStockFreeRows.free_4_26_1570
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_17_98_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_125_11583
    · exact Checkpoint.MidJoinStockFreeRows.free_41_152_5208
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [262832301, 340941862, 342408099, 342410683, 343110075, 343510802, 343026186, 147118620, 147358119, 147528797, 147159164, 70116827, 74411283, 89749165, 103179208, 103067425, 125563693, 100000000, 223405102], [1382585, 1013640, 1009616, 1009609, 1007689, 1006589, 1007919, 2618798, 2614810, 2611968, 2618123, 5725601, 5383765, 4434777, 3826338, 3831063, 3112749, 3960723, 1669415],
  ![118587896243640, 1619424171908, 201064591800, 4711149310], 144741190606006880⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 15, 12, 11, 11, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle34

namespace Lower6960.Stock6971RescueData.Middle34
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,9⟩
  bank i := ![bank221 19666, bank221 20750, bank221 21963, bank227 25838, bank236 30138, bank245 37114, bank269 52702, bank315 73088, bank332 96099, bank328 132965, bank382 218381] i
  reserve i := ![0, 1, 2, 4, 6, 10, 16, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 9

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 19666
    · exact Checkpoint.Stock6971Ranks.rank221 20750
    · exact Checkpoint.Stock6971Ranks.rank221 21963
    · exact Checkpoint.Stock6971Ranks.rank227 25838
    · exact Checkpoint.Stock6971Ranks.rank236 30138
    · exact Checkpoint.Stock6971Ranks.rank245 37114
    · exact Checkpoint.Stock6971Ranks.rank269 52702
    · exact Checkpoint.Stock6971Ranks.rank315 73088
    · exact Checkpoint.Stock6971Ranks.rank332 96099
    · exact Checkpoint.Stock6971Ranks.rank328 132965
    · exact Checkpoint.Stock6971Ranks.rank382 218381
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2388⟩
    · exact ⟨_, cover2389⟩
    · exact ⟨_, cover2390⟩
    · exact ⟨_, cover2391⟩
    · exact ⟨_, cover2392⟩
    · exact ⟨_, cover2393⟩
    · exact ⟨_, cover2394⟩
    · exact ⟨_, cover2395⟩
    · exact ⟨_, cover2396⟩
    · exact ⟨_, cover2397⟩
    · exact ⟨_, cover2398⟩

def price : EarlyPrice := ⟨3, 9, 10, 95/100, 80/100, ![765959564926, 208596649837, 10557412460, 2346111390], 2178187096510737⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle34

namespace Lower6960.Stock6971Transfer.Saved34
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle34.price Lower6960.Stock6971RescueData.Middle34.price :=
  ⟨335, 4000, 145, 2211, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle34.plan Lower6960.Stock6971RescueData.Middle34.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 9 9 :=
  ⟨Lower6960.Stock6971MainCases.Middle34.plan, Lower6960.Stock6971MainCases.Middle34.price, Lower6960.Stock6971MainCases.Middle34.valid, Lower6960.Stock6971MainCases.Middle34.priced, Lower6960.Stock6971MainCases.Middle34.sources,
   Lower6960.Stock6971RescueData.Middle34.plan, Lower6960.Stock6971RescueData.Middle34.price, Lower6960.Stock6971RescueData.Middle34.sources, Lower6960.Stock6971RescueData.Middle34.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved34


namespace Lower6960.Stock6971MainCases.Middle35
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 14, 14, 21, 21, 21, 30, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank44 1848, bank53 2196, bank62 2724, bank82 2422, bank84 3942, bank116 3050, bank110 3137, bank168 3916, bank121 11999, bank150 5281, bank198 7884, bank179 23197, bank212 8810, bank170 28384] i
  head := src2932
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![14876, 127110, 592204, 2212891],
    ![12303, 102473, 463246, 1715780],
    ![53398/9, 445438/9, 463246, 1715780],
    ![29433/8, 30161, 2184256/9, 884832],
    ![16211/9, 276347/18, 629689/4, 1193247/2],
    ![18775/16, 78265/8, 304304/3, 379456],
    ![86808/121, 736328/121, 3306160/49, 12455712/49],
    ![86808/121, 736328/121, 3306160/49, 12455712/49],
    ![86808/121, 736328/121, 3306160/49, 5866084/25],
    ![63754/121, 1275951/242, 770661/16, 11179512/49],
    ![63754/121, 55793/11, 770661/16, 1383968/9],
    ![63754/121, 2412871/484, 1540267/32, 1383968/9],
    ![63754/121, 2412871/484, 1540267/32, 22211552/147],
    ![671521/1681, 2412871/484, 1540267/32, 22211552/147],
    ![671521/1681, 7425352/1681, 3987155/98, 119815328/841],
    ![671521/1681, 5425808/1323, 24413072/675, 3312448/25],
    ![470505/1369, 5425808/1323, 24413072/675, 3312448/25],
    ![470505/1369, 5469737/1369, 179724/5, 349792240/2809],
    ![920087/2738, 5469737/1369, 179724/5, 349792240/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 8, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 10 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5672, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2932⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_14_62_2724
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_21_116_3050
    · exact Checkpoint.MidJoinStockFreeRows.free_21_110_3137
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_121_11999
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_179_23197
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [261571572, 341232983, 341292954, 341652789, 342004062, 340613795, 150440488, 150377921, 150469907, 150449223, 92897403, 114081140, 74770370, 69755332, 91927760, 88957309, 107005349, 100000000, 223849887], [1389045, 1012841, 1012677, 1011689, 1010725, 1014541, 2563483, 2564525, 2562993, 2563338, 4275777, 3441620, 5355273, 5755535, 4324748, 4474769, 3687628, 3960723, 1665752],
  ![118823997017340, 1618941513828, 201464898300, 5322589160], 144263643833087483⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 7, 7, 7, 7, 12, 10, 14, 16, 12, 12, 10, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle35

namespace Lower6960.Stock6971RescueData.Middle35
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,10⟩
  bank i := ![bank220 19285, bank227 21436, bank227 22361, bank236 26556, bank245 33052, bank270 48311, bank332 83742, bank359 134098, bank342 161769, bank384 180933] i
  reserve i := ![0, 1, 2, 4, 8, 16, 32, 65, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 10

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank220 19285
    · exact Checkpoint.Stock6971Ranks.rank227 21436
    · exact Checkpoint.Stock6971Ranks.rank227 22361
    · exact Checkpoint.Stock6971Ranks.rank236 26556
    · exact Checkpoint.Stock6971Ranks.rank245 33052
    · exact Checkpoint.Stock6971Ranks.rank270 48311
    · exact Checkpoint.Stock6971Ranks.rank332 83742
    · exact Checkpoint.Stock6971Ranks.rank359 134098
    · exact Checkpoint.Stock6971Ranks.rank342 161769
    · exact Checkpoint.Stock6971Ranks.rank384 180933
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2399⟩
    · exact ⟨_, cover2400⟩
    · exact ⟨_, cover2401⟩
    · exact ⟨_, cover2402⟩
    · exact ⟨_, cover2403⟩
    · exact ⟨_, cover2404⟩
    · exact ⟨_, cover2405⟩
    · exact ⟨_, cover2406⟩
    · exact ⟨_, cover2407⟩
    · exact ⟨_, cover2408⟩

def price : EarlyPrice := ⟨3, 10, 9, 95/100, 80/100, ![705125031213, 183676766571, 11730454610, 2346111390], 2233799819660146⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle35

namespace Lower6960.Stock6971Transfer.Saved35
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle35.price Lower6960.Stock6971RescueData.Middle35.price :=
  ⟨336, 3995, 132, 2080, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle35.plan Lower6960.Stock6971RescueData.Middle35.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 10 10 :=
  ⟨Lower6960.Stock6971MainCases.Middle35.plan, Lower6960.Stock6971MainCases.Middle35.price, Lower6960.Stock6971MainCases.Middle35.valid, Lower6960.Stock6971MainCases.Middle35.priced, Lower6960.Stock6971MainCases.Middle35.sources,
   Lower6960.Stock6971RescueData.Middle35.plan, Lower6960.Stock6971RescueData.Middle35.price, Lower6960.Stock6971RescueData.Middle35.sources, Lower6960.Stock6971RescueData.Middle35.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved35


namespace Lower6960.Stock6971MainCases.Middle36
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank84 3942, bank85 2394, bank74 4330, bank113 3080, bank140 3403, bank150 5281, bank120 12477, bank198 7884, bank212 8810, bank183 20877, bank174 26788, bank169 29097] i
  head := src2933
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 127015, 590403, 2269479],
    ![12303, 101852, 920903/2, 3389815/2],
    ![53398/9, 442747/9, 920903/2, 3389815/2],
    ![29433/8, 479609/16, 2170870/9, 874068],
    ![16211/9, 549451/36, 2503921/16, 9429849/16],
    ![24292/27, 8189, 334887/4, 12074465/36],
    ![73478/121, 789102/121, 508541/7, 8191044/25],
    ![73478/121, 789102/121, 508541/7, 5406895/18],
    ![73478/121, 745293/121, 477559/7, 1636076/7],
    ![63754/121, 634974/121, 770661/16, 11043513/49],
    ![63754/121, 634974/121, 770661/16, 11043513/49],
    ![61324/121, 634974/121, 770661/16, 11043513/49],
    ![61324/121, 604271/121, 770661/16, 6902896/45],
    ![61324/121, 604271/121, 770661/16, 6902896/45],
    ![61324/121, 7378708/1681, 3987155/98, 27888961/196],
    ![667406/1681, 7378708/1681, 3987155/98, 27888961/196],
    ![667406/1681, 5392412/1323, 4852834/135, 3272152/25],
    ![667406/1681, 21740327/5476, 179724/5, 3104644/25],
    ![954471/2738, 21740327/5476, 179724/5, 3104644/25],
    ![462882/1369, 21740327/5476, 179724/5, 3104644/25],
    ![459151/1369, 21740327/5476, 179724/5, 3104644/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 11 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5603, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2933⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [258343984, 339388551, 338868966, 339352465, 337550263, 338544552, 338876011, 339208881, 169324804, 169596432, 169532204, 169607335, 80220871, 84541964, 67225139, 77178426, 102746252, 102457988, 125193031, 100000000, 223420695], [1405582, 1017904, 1019330, 1018003, 1022950, 1020220, 1019311, 1018397, 2249025, 2244502, 2245572, 2244321, 4978267, 4719512, 5985179, 5188710, 3844639, 3856824, 3123126, 3960723, 1669286],
  ![118596173319900, 1619407434360, 201078625500, 5290113720], 142572943211135883⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 14, 13, 16, 14, 11, 11, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle36

namespace Lower6960.Stock6971RescueData.Middle36
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,11⟩
  bank i := ![bank221 17633, bank221 18592, bank221 19665, bank227 23146, bank245 33255, bank270 45711, bank315 65626, bank332 86194, bank382 195671, bank342 152669, bank355 196129] i
  reserve i := ![0, 1, 2, 4, 10, 16, 25, 40, 110, 85, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 11

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 17633
    · exact Checkpoint.Stock6971Ranks.rank221 18592
    · exact Checkpoint.Stock6971Ranks.rank221 19665
    · exact Checkpoint.Stock6971Ranks.rank227 23146
    · exact Checkpoint.Stock6971Ranks.rank245 33255
    · exact Checkpoint.Stock6971Ranks.rank270 45711
    · exact Checkpoint.Stock6971Ranks.rank315 65626
    · exact Checkpoint.Stock6971Ranks.rank332 86194
    · exact Checkpoint.Stock6971Ranks.rank382 195671
    · exact Checkpoint.Stock6971Ranks.rank342 152669
    · exact Checkpoint.Stock6971Ranks.rank355 196129
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2409⟩
    · exact ⟨_, cover2410⟩
    · exact ⟨_, cover2411⟩
    · exact ⟨_, cover2412⟩
    · exact ⟨_, cover2413⟩
    · exact ⟨_, cover2414⟩
    · exact ⟨_, cover2415⟩
    · exact ⟨_, cover2416⟩
    · exact ⟨_, cover2419⟩
    · exact ⟨_, cover2417⟩
    · exact ⟨_, cover2418⟩

def price : EarlyPrice := ⟨3, 11, 10, 95/100, 80/100, ![840780899133, 199424903580, 12903499770, 2346111390], 2163571096668876⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle36

namespace Lower6960.Stock6971Transfer.Saved36
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle36.price Lower6960.Stock6971RescueData.Middle36.price :=
  ⟨335, 3970, 124, 1972, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle36.plan Lower6960.Stock6971RescueData.Middle36.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 11 11 :=
  ⟨Lower6960.Stock6971MainCases.Middle36.plan, Lower6960.Stock6971MainCases.Middle36.price, Lower6960.Stock6971MainCases.Middle36.valid, Lower6960.Stock6971MainCases.Middle36.priced, Lower6960.Stock6971MainCases.Middle36.sources,
   Lower6960.Stock6971RescueData.Middle36.plan, Lower6960.Stock6971RescueData.Middle36.price, Lower6960.Stock6971RescueData.Middle36.sources, Lower6960.Stock6971RescueData.Middle36.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved36


namespace Lower6960.Stock6971MainCases.Middle37
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank84 3942, bank85 2394, bank74 4330, bank113 3080, bank140 3403, bank150 5281, bank120 12477, bank198 7884, bank212 8810, bank183 20877, bank174 26788, bank169 29097] i
  head := src2934
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 126808, 589299, 2260854],
    ![12303, 101231, 457657, 1674035],
    ![53398/9, 440056/9, 457657, 1674035],
    ![29433/8, 238321/8, 2157484/9, 863304],
    ![16211/9, 136552/9, 1244543/8, 4656861/8],
    ![24292/27, 219884/27, 499559/6, 5962885/18],
    ![73478/121, 785376/121, 3543158/49, 8191044/25],
    ![73478/121, 785376/121, 3543158/49, 2670155/9],
    ![73478/121, 740394/121, 474454/7, 1615928/7],
    ![63754/121, 15668/3, 770661/16, 10907514/49],
    ![63754/121, 15668/3, 770661/16, 10907514/49],
    ![61324/121, 15668/3, 770661/16, 10907514/49],
    ![61324/121, 600338/121, 770661/16, 6817888/45],
    ![61324/121, 600338/121, 770661/16, 6817888/45],
    ![61324/121, 7332064/1681, 3987155/98, 27888961/196],
    ![667406/1681, 7332064/1681, 3987155/98, 27888961/196],
    ![667406/1681, 5359016/1323, 24115268/675, 3231856/25],
    ![667406/1681, 10800853/2738, 24115268/675, 3104644/25],
    ![954471/2738, 10800853/2738, 24115268/675, 3104644/25],
    ![462882/1369, 10800853/2738, 24115268/675, 3104644/25],
    ![459151/1369, 10800853/2738, 24115268/675, 3104644/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 1, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 0, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 12 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5534, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2934⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [257027878, 337203915, 336343554, 336973518, 337035968, 336473837, 336963882, 336056069, 167518851, 167678598, 167724165, 167978182, 65013774, 84196654, 65784139, 77178426, 102452891, 102308034, 125053890, 100000000, 223140933], [1412325, 1023900, 1026262, 1024533, 1024361, 1025904, 1024559, 1027051, 2279098, 2276438, 2275679, 2271449, 6192385, 4740048, 6115966, 5188710, 3857039, 3863162, 3127022, 3960723, 1671590],
  ![118447670055060, 1619710643592, 200826839700, 5290113720], 141490606667836144⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 17, 13, 16, 14, 11, 11, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle37

namespace Lower6960.Stock6971RescueData.Middle37
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,12⟩
  bank i := ![bank220 17294, bank227 19165, bank227 19978, bank227 21839, bank236 27561, bank252 34079, bank270 43170, bank316 66909, bank359 119770, bank342 143704, bank384 161803] i
  reserve i := ![0, 1, 2, 4, 8, 10, 16, 32, 65, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 12

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank220 17294
    · exact Checkpoint.Stock6971Ranks.rank227 19165
    · exact Checkpoint.Stock6971Ranks.rank227 19978
    · exact Checkpoint.Stock6971Ranks.rank227 21839
    · exact Checkpoint.Stock6971Ranks.rank236 27561
    · exact Checkpoint.Stock6971Ranks.rank252 34079
    · exact Checkpoint.Stock6971Ranks.rank270 43170
    · exact Checkpoint.Stock6971Ranks.rank316 66909
    · exact Checkpoint.Stock6971Ranks.rank359 119770
    · exact Checkpoint.Stock6971Ranks.rank342 143704
    · exact Checkpoint.Stock6971Ranks.rank384 161803
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2420⟩
    · exact ⟨_, cover2421⟩
    · exact ⟨_, cover2422⟩
    · exact ⟨_, cover2423⟩
    · exact ⟨_, cover2424⟩
    · exact ⟨_, cover2425⟩
    · exact ⟨_, cover2426⟩
    · exact ⟨_, cover2427⟩
    · exact ⟨_, cover2428⟩
    · exact ⟨_, cover2429⟩
    · exact ⟨_, cover2430⟩

def price : EarlyPrice := ⟨3, 12, 10, 90/100, 80/100, ![756686777179, 177296202309, 14076544930, 2346111390], 2032568014962523⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle37

namespace Lower6960.Stock6971Transfer.Saved37
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle37.price Lower6960.Stock6971RescueData.Middle37.price :=
  ⟨335, 3944, 132, 1910, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle37.plan Lower6960.Stock6971RescueData.Middle37.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 12 12 :=
  ⟨Lower6960.Stock6971MainCases.Middle37.plan, Lower6960.Stock6971MainCases.Middle37.price, Lower6960.Stock6971MainCases.Middle37.valid, Lower6960.Stock6971MainCases.Middle37.priced, Lower6960.Stock6971MainCases.Middle37.sources,
   Lower6960.Stock6971RescueData.Middle37.plan, Lower6960.Stock6971RescueData.Middle37.price, Lower6960.Stock6971RescueData.Middle37.sources, Lower6960.Stock6971RescueData.Middle37.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved37


namespace Lower6960.Stock6971MainCases.Middle38
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank84 3942, bank85 2394, bank74 4330, bank113 3080, bank140 3403, bank150 5281, bank120 12477, bank198 7884, bank212 8810, bank183 20877, bank174 26788, bank169 29097] i
  head := src2935
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 126607, 588227, 2252479],
    ![12303, 100628, 909887/2, 3307535/2],
    ![53398/9, 437443/9, 909887/2, 3307535/2],
    ![29433/8, 473761/16, 2144486/9, 852852],
    ![16211/9, 543059/36, 2474681/16, 9200961/16],
    ![24292/27, 656101/81, 2981207/36, 11781385/36],
    ![73478/121, 781758/121, 3527011/49, 11781385/36],
    ![73478/121, 781758/121, 3527011/49, 5275655/18],
    ![73478/121, 735637/121, 471439/7, 228052],
    ![63754/121, 763846/147, 770661/16, 1539351/7],
    ![63754/121, 763846/147, 770661/16, 1539351/7],
    ![61324/121, 763846/147, 770661/16, 1539351/7],
    ![61324/121, 54229/11, 770661/16, 6735344/45],
    ![61324/121, 54229/11, 770661/16, 6735344/45],
    ![61324/121, 7286772/1681, 3987155/98, 27888961/196],
    ![667406/1681, 7286772/1681, 3987155/98, 27888961/196],
    ![667406/1681, 5326588/1323, 23970682/675, 15539364/121],
    ![667406/1681, 21467103/5476, 23970682/675, 3104644/25],
    ![954471/2738, 21467103/5476, 23970682/675, 3104644/25],
    ![462882/1369, 21467103/5476, 23970682/675, 3104644/25],
    ![459151/1369, 21467103/5476, 23970682/675, 3104644/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 1, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 0, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 13 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5467, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2935⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [255749920, 334985949, 334873450, 335233376, 334204762, 335120347, 335028610, 334363921, 167871179, 167963321, 168198603, 168319668, 81915988, 83851345, 64285646, 88667432, 102667053, 102888670, 124914750, 100000000, 222867429], [1418873, 1029988, 1030297, 1029309, 1032132, 1029619, 1029871, 1031695, 2273231, 2271696, 2267778, 2265763, 4875681, 4760584, 6267132, 4489409, 3847987, 3838619, 3130917, 3960723, 1673842],
  ![118302488661780, 1620007332276, 200580686100, 4711149310], 140432747671997313⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 17, 12, 11, 11, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle38

namespace Lower6960.Stock6971RescueData.Middle38
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,13⟩
  bank i := ![bank221 15691, bank221 16526, bank228 18552, bank227 19657, bank236 24026, bank245 29554, bank270 44114, bank303 59521, bank332 76718, bank342 134896, bank382 173865] i
  reserve i := ![0, 1, 2, 3, 6, 10, 20, 32, 40, 85, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 13

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 15691
    · exact Checkpoint.Stock6971Ranks.rank221 16526
    · exact Checkpoint.Stock6971Ranks.rank228 18552
    · exact Checkpoint.Stock6971Ranks.rank227 19657
    · exact Checkpoint.Stock6971Ranks.rank236 24026
    · exact Checkpoint.Stock6971Ranks.rank245 29554
    · exact Checkpoint.Stock6971Ranks.rank270 44114
    · exact Checkpoint.Stock6971Ranks.rank303 59521
    · exact Checkpoint.Stock6971Ranks.rank332 76718
    · exact Checkpoint.Stock6971Ranks.rank342 134896
    · exact Checkpoint.Stock6971Ranks.rank382 173865
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2431⟩
    · exact ⟨_, cover2432⟩
    · exact ⟨_, cover2433⟩
    · exact ⟨_, cover2434⟩
    · exact ⟨_, cover2435⟩
    · exact ⟨_, cover2436⟩
    · exact ⟨_, cover2437⟩
    · exact ⟨_, cover2438⟩
    · exact ⟨_, cover2439⟩
    · exact ⟨_, cover2440⟩
    · exact ⟨_, cover2441⟩

def price : EarlyPrice := ⟨3, 13, 10, 90/100, 80/100, ![880853640420, 190957770179, 15249587080, 2346111390], 1908037064043925⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle38

namespace Lower6960.Stock6971Transfer.Saved38
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle38.price Lower6960.Stock6971RescueData.Middle38.price :=
  ⟨335, 3920, 132, 1827, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle38.plan Lower6960.Stock6971RescueData.Middle38.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 13 13 :=
  ⟨Lower6960.Stock6971MainCases.Middle38.plan, Lower6960.Stock6971MainCases.Middle38.price, Lower6960.Stock6971MainCases.Middle38.valid, Lower6960.Stock6971MainCases.Middle38.priced, Lower6960.Stock6971MainCases.Middle38.sources,
   Lower6960.Stock6971RescueData.Middle38.plan, Lower6960.Stock6971RescueData.Middle38.price, Lower6960.Stock6971RescueData.Middle38.sources, Lower6960.Stock6971RescueData.Middle38.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved38


namespace Lower6960.Stock6971MainCases.Middle39
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 13, 21, 18, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank58 2054, bank73 3927, bank74 2309, bank74 4330, bank104 2782, bank137 3019, bank150 5281, bank121 11999, bank199 7608, bank212 8810, bank183 20877, bank174 26788, bank169 29097] i
  head := src2936
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14513, 126459, 587427, 2253451],
    ![12303, 100025, 452230, 1633500],
    ![53398/9, 434830/9, 452230, 1633500],
    ![29433/8, 29430, 236832, 842400],
    ![16211/9, 29995/2, 615069/4, 1136025/2],
    ![24292/27, 652550/81, 741265/9, 323250],
    ![73478/121, 70740/11, 501552/7, 323250],
    ![73478/121, 70740/11, 501552/7, 289500],
    ![73478/121, 727180/121, 3270488/49, 11091600/49],
    ![77324/147, 767422/147, 2522922/49, 11091600/49],
    ![77324/147, 767422/147, 2522922/49, 11091600/49],
    ![61324/121, 767422/147, 807545/16, 11091600/49],
    ![61324/121, 767422/147, 807545/16, 2311200/13],
    ![61324/121, 614291/121, 807545/16, 144912],
    ![61324/121, 7241480/1681, 3987155/98, 27888961/196],
    ![671521/1681, 7241480/1681, 3987155/98, 27888961/196],
    ![671521/1681, 254320/63, 4332756/121, 121728],
    ![671521/1681, 5333125/1369, 5987765/169, 121728],
    ![954471/2738, 5333125/1369, 5987765/169, 121728],
    ![462882/1369, 5333125/1369, 5987765/169, 121728],
    ![459151/1369, 5333125/1369, 5987765/169, 121728]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 7, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 14 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5400, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2936⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_20_73_3927
    · exact Checkpoint.MidJoinStockFreeRows.free_13_74_2309
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_18_104_2782
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_41_121_11999
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [254361108, 332446591, 332653851, 333049493, 332388965, 333022292, 332623312, 332462737, 166874970, 167096211, 166965312, 166883337, 167120801, 69505862, 71417432, 89225427, 102844604, 102884774, 124777155, 100000000, 222713304], [1425988, 1036958, 1036389, 1035303, 1037116, 1035378, 1036473, 1036914, 2289819, 2286135, 2288315, 2289680, 2285726, 5778177, 5622073, 4461228, 3840481, 3838783, 3134769, 3960723, 1675111],
  ![118220676029280, 1620174796356, 200441973600, 4711149310], 139399504266277214⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 16, 15, 12, 11, 11, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle39

namespace Lower6960.Stock6971RescueData.Middle39
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,14⟩
  bank i := ![bank221 14762, bank221 15535, bank237 19992, bank237 22168, bank245 27780, bank252 32500, bank303 45754, bank252 39443, bank345 86116, bank342 126274, bank371 131625] i
  reserve i := ![0, 1, 3, 6, 10, 13, 20, 20, 50, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 14

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 14762
    · exact Checkpoint.Stock6971Ranks.rank221 15535
    · exact Checkpoint.Stock6971Ranks.rank237 19992
    · exact Checkpoint.Stock6971Ranks.rank237 22168
    · exact Checkpoint.Stock6971Ranks.rank245 27780
    · exact Checkpoint.Stock6971Ranks.rank252 32500
    · exact Checkpoint.Stock6971Ranks.rank303 45754
    · exact Checkpoint.Stock6971Ranks.rank252 39443
    · exact Checkpoint.Stock6971Ranks.rank345 86116
    · exact Checkpoint.Stock6971Ranks.rank342 126274
    · exact Checkpoint.Stock6971Ranks.rank371 131625
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2442⟩
    · exact ⟨_, cover2443⟩
    · exact ⟨_, cover2444⟩
    · exact ⟨_, cover2445⟩
    · exact ⟨_, cover2446⟩
    · exact ⟨_, cover2447⟩
    · exact ⟨_, cover2449⟩
    · exact ⟨_, cover2448⟩
    · exact ⟨_, cover2450⟩
    · exact ⟨_, cover2451⟩
    · exact ⟨_, cover2452⟩

def price : EarlyPrice := ⟨3, 14, 10, 90/100, 80/100, ![718149159000, 152150724367, 13629147952, 1947038622], 1781535647821172⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle39

namespace Lower6960.Stock6971Transfer.Saved39
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle39.price Lower6960.Stock6971RescueData.Middle39.price :=
  ⟨335, 3895, 132, 1747, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle39.plan Lower6960.Stock6971RescueData.Middle39.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 14 14 :=
  ⟨Lower6960.Stock6971MainCases.Middle39.plan, Lower6960.Stock6971MainCases.Middle39.price, Lower6960.Stock6971MainCases.Middle39.valid, Lower6960.Stock6971MainCases.Middle39.priced, Lower6960.Stock6971MainCases.Middle39.sources,
   Lower6960.Stock6971RescueData.Middle39.plan, Lower6960.Stock6971RescueData.Middle39.price, Lower6960.Stock6971RescueData.Middle39.sources, Lower6960.Stock6971RescueData.Middle39.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved39

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockVariants5. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle40
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank30 1501, bank40 1714, bank49 2130, bank58 2054, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank126 11206, bank153 5200, bank199 7608, bank184 20384, bank212 8810, bank174 26788, bank169 29097] i
  head := src2937
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15027, 126218, 586028, 2150230],
    ![12303, 99431, 449557, 1613535],
    ![53398/9, 432256/9, 449557, 1613535],
    ![29433/8, 234021/8, 706228/3, 832104],
    ![63824/25, 505868/25, 313709/2, 2253001/4],
    ![72196/49, 574082/49, 2587366/25, 9142476/25],
    ![40539/50, 338403/50, 71355, 1134225/4],
    ![95180/121, 722560/121, 3249896/49, 1565148/7],
    ![95180/121, 722560/121, 116003/2, 870489/4],
    ![63754/121, 252044/49, 770661/16, 1501902/7],
    ![63754/121, 252044/49, 770661/16, 199136],
    ![63754/121, 610067/121, 770661/16, 10735564/75],
    ![1355575/3362, 610067/121, 770661/16, 10735564/75],
    ![1355575/3362, 7248464/1681, 1999400/49, 6760000/49],
    ![1355575/3362, 1769020/441, 4332756/121, 9018016/75],
    ![958363/2738, 1769020/441, 4332756/121, 9018016/75],
    ![958363/2738, 10599953/2738, 47607595/1352, 9018016/75],
    ![462882/1369, 10599953/2738, 47607595/1352, 9018016/75],
    ![459151/1369, 10599953/2738, 47607595/1352, 9018016/75]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 15 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5334, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2937⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_30_1501
    · exact Checkpoint.MidJoinStockFreeRows.free_6_40_1714
    · exact Checkpoint.MidJoinStockFreeRows.free_9_49_2130
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_17_98_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_153_5200
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_184_20384
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [255762014, 333675728, 332228889, 333035189, 332635148, 332718572, 332883017, 146544048, 146408087, 146428099, 146383192, 73141485, 73161145, 70099261, 101257817, 101843591, 124641107, 100000000, 233550300], [1418811, 1033584, 1037556, 1035343, 1036441, 1036212, 1035760, 2630495, 2633481, 2633041, 2634027, 5484840, 5483275, 5726999, 3907555, 3882794, 3138578, 3960723, 1585875],
  ![123973170246000, 1608416470500, 210195270000, 5838922680], 141972576339404523⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 15, 15, 15, 11, 11, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle40

namespace Lower6960.Stock6971RescueData.Middle40
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,15⟩
  bank i := ![bank220 14495, bank228 15667, bank227 16647, bank227 18127, bank237 22351, bank252 28440, bank252 32940, bank303 46443, bank328 75627, bank342 117871, bank385 132019] i
  reserve i := ![0, 1, 2, 4, 8, 10, 16, 25, 50, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 15

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank220 14495
    · exact Checkpoint.Stock6971Ranks.rank228 15667
    · exact Checkpoint.Stock6971Ranks.rank227 16647
    · exact Checkpoint.Stock6971Ranks.rank227 18127
    · exact Checkpoint.Stock6971Ranks.rank237 22351
    · exact Checkpoint.Stock6971Ranks.rank252 28440
    · exact Checkpoint.Stock6971Ranks.rank252 32940
    · exact Checkpoint.Stock6971Ranks.rank303 46443
    · exact Checkpoint.Stock6971Ranks.rank328 75627
    · exact Checkpoint.Stock6971Ranks.rank342 117871
    · exact Checkpoint.Stock6971Ranks.rank385 132019
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2453⟩
    · exact ⟨_, cover2454⟩
    · exact ⟨_, cover2455⟩
    · exact ⟨_, cover2456⟩
    · exact ⟨_, cover2457⟩
    · exact ⟨_, cover2458⟩
    · exact ⟨_, cover2459⟩
    · exact ⟨_, cover2460⟩
    · exact ⟨_, cover2461⟩
    · exact ⟨_, cover2462⟩
    · exact ⟨_, cover2463⟩

def price : EarlyPrice := ⟨3, 15, 10, 90/100, 80/100, ![771748749060, 166525791501, 17946421800, 2392877730], 1848059200677299⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle40

namespace Lower6960.Stock6971Transfer.Saved40
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle40.price Lower6960.Stock6971RescueData.Middle40.price :=
  ⟨335, 3871, 132, 1669, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle40.plan Lower6960.Stock6971RescueData.Middle40.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 15 15 :=
  ⟨Lower6960.Stock6971MainCases.Middle40.plan, Lower6960.Stock6971MainCases.Middle40.price, Lower6960.Stock6971MainCases.Middle40.valid, Lower6960.Stock6971MainCases.Middle40.priced, Lower6960.Stock6971MainCases.Middle40.sources,
   Lower6960.Stock6971RescueData.Middle40.plan, Lower6960.Stock6971RescueData.Middle40.price, Lower6960.Stock6971RescueData.Middle40.sources, Lower6960.Stock6971RescueData.Middle40.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved40


namespace Lower6960.Stock6971MainCases.Middle41
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank5 1094, bank12 1187, bank18 1295, bank24 1404, bank30 1501, bank40 1714, bank49 2130, bank58 2054, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank126 11206, bank153 5200, bank199 7608, bank184 20384, bank212 8810, bank175 25973, bank169 29097] i
  head := src2938
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15228, 126081, 586421, 2121506],
    ![25247/2, 396743/4, 895509/2, 6254303/4],
    ![54680/9, 430910/9, 895509/2, 6254303/4],
    ![29433/8, 465247/16, 2106074/9, 821964],
    ![63824/25, 502813/25, 313709/2, 2253001/4],
    ![72196/49, 570637/49, 2571961/25, 9031066/25],
    ![40539/50, 672971/100, 71355, 1134225/4],
    ![95180/121, 718010/121, 3229616/49, 10822526/49],
    ![95180/121, 718010/121, 116003/2, 870489/4],
    ![63754/121, 752362/147, 770661/16, 10385199/49],
    ![63754/121, 752362/147, 770661/16, 590128/3],
    ![63754/121, 605907/121, 770661/16, 9114361/64],
    ![1355575/3362, 605907/121, 770661/16, 9114361/64],
    ![1355575/3362, 7203224/1681, 1999400/49, 6760000/49],
    ![1355575/3362, 195330/49, 4332756/121, 14470416/121],
    ![958363/2738, 195330/49, 4332756/121, 14470416/121],
    ![958363/2738, 21069321/5476, 94635065/2704, 14470416/121],
    ![929061/2738, 21069321/5476, 94635065/2704, 14470416/121],
    ![459151/1369, 21069321/5476, 94635065/2704, 14470416/121]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 16 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5269, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2938⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_5_1094
    · exact Checkpoint.MidJoinStockFreeRows.free_1_12_1187
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_30_1501
    · exact Checkpoint.MidJoinStockFreeRows.free_6_40_1714
    · exact Checkpoint.MidJoinStockFreeRows.free_9_49_2130
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_17_98_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_153_5200
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_184_20384
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_175_25973
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [255828664, 332610194, 332008756, 332562295, 332078333, 332283951, 330699034, 157628592, 157797761, 157612009, 157635269, 72844296, 72894861, 69844803, 100803763, 100978260, 100000000, 100000000, 233437100], [1418469, 1036509, 1038160, 1036641, 1037969, 1037405, 1041755, 2443788, 2440971, 2444065, 2443677, 5508496, 5504471, 5747414, 3926748, 3919372, 3960723, 3960723, 1586807],
  ![123913081422000, 1608538915120, 210093390000, 5859736800], 141714737220781808⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 15, 16, 11, 11, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle41

namespace Lower6960.Stock6971RescueData.Middle41
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := ⟨0,3,1,16⟩
  bank i := ![bank221 13011, bank221 13664, bank227 16978, bank245 24422, bank304 42450, bank299 57229, bank371 115777, bank355 140521, bank382 143548] i
  reserve i := ![0, 1, 4, 10, 25, 40, 85, 110, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 16

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 13011
    · exact Checkpoint.Stock6971Ranks.rank221 13664
    · exact Checkpoint.Stock6971Ranks.rank227 16978
    · exact Checkpoint.Stock6971Ranks.rank245 24422
    · exact Checkpoint.Stock6971Ranks.rank304 42450
    · exact Checkpoint.Stock6971Ranks.rank299 57229
    · exact Checkpoint.Stock6971Ranks.rank371 115777
    · exact Checkpoint.Stock6971Ranks.rank355 140521
    · exact Checkpoint.Stock6971Ranks.rank382 143548
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2464⟩
    · exact ⟨_, cover2465⟩
    · exact ⟨_, cover2466⟩
    · exact ⟨_, cover2467⟩
    · exact ⟨_, cover2468⟩
    · exact ⟨_, cover2469⟩
    · exact ⟨_, cover2470⟩
    · exact ⟨_, cover2471⟩
    · exact ⟨_, cover2472⟩

def price : EarlyPrice := ⟨3, 16, 8, 90/100, 70/100, ![895087237888, 180121504580, 18768722560, 2346111390], 1780553996651602⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle41

namespace Lower6960.Stock6971Transfer.Saved41
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle41.price Lower6960.Stock6971RescueData.Middle41.price :=
  ⟨335, 3847, 124, 1565, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle41.plan Lower6960.Stock6971RescueData.Middle41.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 16 16 :=
  ⟨Lower6960.Stock6971MainCases.Middle41.plan, Lower6960.Stock6971MainCases.Middle41.price, Lower6960.Stock6971MainCases.Middle41.valid, Lower6960.Stock6971MainCases.Middle41.priced, Lower6960.Stock6971MainCases.Middle41.sources,
   Lower6960.Stock6971RescueData.Middle41.plan, Lower6960.Stock6971RescueData.Middle41.price, Lower6960.Stock6971RescueData.Middle41.sources, Lower6960.Stock6971RescueData.Middle41.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved41


namespace Lower6960.Stock6971MainCases.Middle42
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 15, 21, 14, 18, 21, 30, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank9 1210, bank17 1319, bank24 1404, bank34 1629, bank44 1848, bank54 2149, bank65 2772, bank84 3942, bank85 2394, bank105 2759, bank137 3019, bank168 3916, bank126 11206, bank153 5200, bank199 7608, bank180 21819, bank212 8810, bank170 28384] i
  head := src2939
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15035, 125622, 584840, 2150550],
    ![12303, 98270, 888665/2, 3149025/2],
    ![53398/9, 427225/9, 888665/2, 3149025/2],
    ![29433/8, 462495/16, 697886/3, 811980],
    ![33449/18, 177325/12, 150168, 8478945/16],
    ![18775/16, 600435/64, 304304/3, 379456],
    ![89110/121, 703655/121, 455614/7, 1597935/7],
    ![89110/121, 703655/121, 455614/7, 1597935/7],
    ![63754/121, 35650/7, 770661/16, 10259055/49],
    ![63754/121, 35650/7, 770661/16, 10259055/49],
    ![63754/121, 35650/7, 770661/16, 28721190/169],
    ![63754/121, 601811/121, 770661/16, 9114361/64],
    ![63754/121, 601811/121, 770661/16, 6794260/49],
    ![1355575/3362, 601811/121, 770661/16, 6794260/49],
    ![1355575/3362, 7158680/1681, 1999400/49, 6760000/49],
    ![1355575/3362, 1747090/441, 4332756/121, 14470416/121],
    ![25627/74, 1747090/441, 4332756/121, 14470416/121],
    ![25627/74, 20940745/5476, 94063865/2704, 160496175/1352],
    ![920087/2738, 20940745/5476, 94063865/2704, 160496175/1352]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 17 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5205, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2939⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_5_1094
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_34_1629
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_18_105_2759
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_153_5200
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_180_21819
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [253304419, 329510753, 330177715, 330044972, 329088680, 329922430, 147280700, 147083292, 147301387, 147092033, 147361799, 109904066, 69402002, 69311542, 69594260, 100261959, 100579580, 100000000, 222245159], [1431402, 1045016, 1043186, 1043550, 1046175, 1043887, 2616100, 2619387, 2615755, 2619241, 2614749, 3586847, 5787604, 5795814, 5770154, 3949650, 3936224, 3960723, 1678966],
  ![117972175300380, 1620682657636, 200020643100, 5882920380], 137912864466163099⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 10, 16, 16, 16, 11, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle42

namespace Lower6960.Stock6971RescueData.Middle42
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,17⟩
  bank i := ![bank221 12199, bank221 12793, bank221 12793, bank227 14649, bank228 15461, bank237 18090, bank245 22857, bank270 34112, bank313 53370, bank342 101884, bank383 130391] i
  reserve i := ![0, 1, 1, 2, 4, 6, 10, 20, 40, 85, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 17

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 12199
    · exact Checkpoint.Stock6971Ranks.rank221 12793
    · exact Checkpoint.Stock6971Ranks.rank221 12793
    · exact Checkpoint.Stock6971Ranks.rank227 14649
    · exact Checkpoint.Stock6971Ranks.rank228 15461
    · exact Checkpoint.Stock6971Ranks.rank237 18090
    · exact Checkpoint.Stock6971Ranks.rank245 22857
    · exact Checkpoint.Stock6971Ranks.rank270 34112
    · exact Checkpoint.Stock6971Ranks.rank313 53370
    · exact Checkpoint.Stock6971Ranks.rank342 101884
    · exact Checkpoint.Stock6971Ranks.rank383 130391
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2473⟩
    · exact ⟨_, cover2474⟩
    · exact ⟨_, cover2474⟩
    · exact ⟨_, cover2475⟩
    · exact ⟨_, cover2476⟩
    · exact ⟨_, cover2477⟩
    · exact ⟨_, cover2478⟩
    · exact ⟨_, cover2479⟩
    · exact ⟨_, cover2480⟩
    · exact ⟨_, cover2481⟩
    · exact ⟨_, cover2482⟩

def price : EarlyPrice := ⟨3, 17, 10, 85/100, 80/100, ![863862671861, 173733566642, 20339274970, 2392877730], 1696333237257302⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle42

namespace Lower6960.Stock6971Transfer.Saved42
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle42.price Lower6960.Stock6971RescueData.Middle42.price :=
  ⟨336, 3824, 132, 1523, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle42.plan Lower6960.Stock6971RescueData.Middle42.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 17 17 :=
  ⟨Lower6960.Stock6971MainCases.Middle42.plan, Lower6960.Stock6971MainCases.Middle42.price, Lower6960.Stock6971MainCases.Middle42.valid, Lower6960.Stock6971MainCases.Middle42.priced, Lower6960.Stock6971MainCases.Middle42.sources,
   Lower6960.Stock6971RescueData.Middle42.plan, Lower6960.Stock6971RescueData.Middle42.price, Lower6960.Stock6971RescueData.Middle42.sources, Lower6960.Stock6971RescueData.Middle42.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved42


namespace Lower6960.Stock6971MainCases.Middle43
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank9 1210, bank17 1319, bank24 1404, bank30 1501, bank40 1714, bank49 2130, bank58 2054, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank126 11206, bank161 5142, bank199 7608, bank186 19684, bank176 24684, bank170 28384] i
  head := src2940
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15063, 125567, 583633, 2121369],
    ![12303, 97694, 883481/2, 3110305/2],
    ![53398/9, 424729/9, 883481/2, 3110305/2],
    ![29433/8, 459743/16, 2081242/9, 801996],
    ![63824/25, 496797/25, 313709/2, 2253001/4],
    ![72196/49, 563853/49, 101665, 8811674/25],
    ![40539/50, 665419/100, 71355, 1134225/4],
    ![95180/121, 709050/121, 3189680/49, 10559614/49],
    ![95180/121, 709050/121, 116003/2, 10559614/49],
    ![63754/121, 744938/147, 770661/16, 10132911/49],
    ![63754/121, 744938/147, 770661/16, 575792/3],
    ![63754/121, 597715/121, 770661/16, 9114361/64],
    ![1355575/3362, 597715/121, 770661/16, 9114361/64],
    ![1355575/3362, 7136388/1681, 8015591/196, 13217511/98],
    ![1355575/3362, 248030/63, 4332756/121, 14470416/121],
    ![481425/1369, 248030/63, 4332756/121, 14470416/121],
    ![466774/1369, 248030/63, 4332756/121, 14470416/121],
    ![920087/2738, 248030/63, 4332756/121, 14470416/121]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 18 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5141, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2940⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_5_1094
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_30_1501
    · exact Checkpoint.MidJoinStockFreeRows.free_6_40_1714
    · exact Checkpoint.MidJoinStockFreeRows.free_9_49_2130
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_17_98_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_176_24684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [252247827, 327198304, 327479572, 327960966, 326499211, 327792460, 328251894, 150153735, 150135747, 150150360, 150032611, 73968193, 74253286, 69485157, 100202807, 100000000, 100000000, 223534758], [1436816, 1052797, 1051356, 1049270, 1056379, 1049753, 1048472, 2568258, 2568558, 2568315, 2570275, 5419035, 5396341, 5780056, 3952150, 3960723, 3960723, 1668347],
  ![118656720241560, 1619283577272, 201181282200, 5893016340], 137499740430099117⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 4, 4, 3, 4, 4, 3, 7, 7, 7, 7, 15, 15, 16, 11, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle43

namespace Lower6960.Stock6971RescueData.Middle43
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,18⟩
  bank i := ![bank204 10172, bank228 12863, bank227 13734, bank227 14850, bank246 20773, bank316 45041, bank372 98175, bank329 71730, bank355 120560, bank372 98175] i
  reserve i := ![0, 1, 2, 4, 10, 32, 85, 65, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 18

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank204 10172
    · exact Checkpoint.Stock6971Ranks.rank228 12863
    · exact Checkpoint.Stock6971Ranks.rank227 13734
    · exact Checkpoint.Stock6971Ranks.rank227 14850
    · exact Checkpoint.Stock6971Ranks.rank246 20773
    · exact Checkpoint.Stock6971Ranks.rank316 45041
    · exact Checkpoint.Stock6971Ranks.rank372 98175
    · exact Checkpoint.Stock6971Ranks.rank329 71730
    · exact Checkpoint.Stock6971Ranks.rank355 120560
    · exact Checkpoint.Stock6971Ranks.rank372 98175
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2483⟩
    · exact ⟨_, cover2484⟩
    · exact ⟨_, cover2485⟩
    · exact ⟨_, cover2486⟩
    · exact ⟨_, cover2487⟩
    · exact ⟨_, cover2488⟩
    · exact ⟨_, cover2490⟩
    · exact ⟨_, cover2489⟩
    · exact ⟨_, cover2491⟩
    · exact ⟨_, cover2490⟩

def price : EarlyPrice := ⟨3, 18, 9, 85/100, 70/100, ![845714776720, 146924547803, 17873932076, 1986010572], 1524446894178373⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle43

namespace Lower6960.Stock6971Transfer.Saved43
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle43.price Lower6960.Stock6971RescueData.Middle43.price :=
  ⟨336, 3936, 124, 1422, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle43.plan Lower6960.Stock6971RescueData.Middle43.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 18 18 :=
  ⟨Lower6960.Stock6971MainCases.Middle43.plan, Lower6960.Stock6971MainCases.Middle43.price, Lower6960.Stock6971MainCases.Middle43.valid, Lower6960.Stock6971MainCases.Middle43.priced, Lower6960.Stock6971MainCases.Middle43.sources,
   Lower6960.Stock6971RescueData.Middle43.plan, Lower6960.Stock6971RescueData.Middle43.price, Lower6960.Stock6971RescueData.Middle43.sources, Lower6960.Stock6971RescueData.Middle43.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved43


namespace Lower6960.Stock6971MainCases.Middle44
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 14, 18, 21, 16, 21, 25, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank12 1187, bank18 1295, bank24 1404, bank34 1629, bank44 1848, bank54 2149, bank64 2688, bank86 3038, bank84 3942, bank95 2576, bank116 3050, bank140 3403, bank126 11206, bank161 5142, bank199 7608, bank212 8810, bank180 21819, bank170 28384] i
  head := src2941
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  historyValues := [![15199, 125027, 580952, 2093657],
    ![25247/2, 389713/4, 879739/2, 6028773/4],
    ![54680/9, 423310/9, 879739/2, 6028773/4],
    ![29433/8, 457077/16, 689738/3, 792324],
    ![33449/18, 175267/12, 296871/2, 8273691/16],
    ![18775/16, 593505/64, 304304/3, 9385992/25],
    ![89110/121, 695465/121, 450322/7, 1559253/7],
    ![89110/121, 695465/121, 450322/7, 1559253/7],
    ![242476/361, 1936982/361, 671812/13, 188356],
    ![63754/121, 35302/7, 770661/16, 188356],
    ![63754/121, 35302/7, 770661/16, 1658944/9],
    ![63754/121, 578736/121, 770661/16, 2325625/16],
    ![63754/121, 578736/121, 770661/16, 2325625/16],
    ![1355575/3362, 578736/121, 770661/16, 2325625/16],
    ![1355575/3362, 7092492/1681, 7966797/196, 13058109/98],
    ![1355575/3362, 1725670/441, 4332756/121, 14470416/121],
    ![1355575/3362, 20687611/5476, 92939315/2704, 156610965/1352],
    ![25627/74, 20687611/5476, 92939315/2704, 156610965/1352],
    ![920087/2738, 20687611/5476, 92939315/2704, 156610965/1352]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 6, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 21, 21, 0, 3, 25, 25, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 19 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5079, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2941⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_5_1094
    · exact Checkpoint.MidJoinStockFreeRows.free_1_12_1187
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_34_1629
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_14_64_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_18_86_3038
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_116_3050
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_180_21819
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [251223815, 326233437, 326540914, 326487526, 325578012, 326933527, 146710840, 146815846, 142461402, 141154749, 140927453, 54346243, 70653453, 70838856, 68986916, 96474719, 96275839, 100000000, 221719057], [1442063, 1057741, 1056165, 1056439, 1061099, 1054154, 2626833, 2624527, 2720144, 2748836, 2753827, 7448937, 5682886, 5668128, 5825278, 4109736, 4118143, 3960723, 1683298],
  ![117692909836740, 1621253389268, 199547151300, 5939121360], 136265516108964319⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8, 20, 15, 15, 16, 11, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle44

namespace Lower6960.Stock6971RescueData.Middle44
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,19⟩
  bank i := ![bank204 9473, bank228 12057, bank227 12882, bank227 13885, bank237 16822, bank252 25136, bank303 35776, bank299 45826, bank360 74261, bank355 111310, bank342 87312] i
  reserve i := ![0, 1, 2, 4, 8, 16, 25, 40, 65, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 19

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank204 9473
    · exact Checkpoint.Stock6971Ranks.rank228 12057
    · exact Checkpoint.Stock6971Ranks.rank227 12882
    · exact Checkpoint.Stock6971Ranks.rank227 13885
    · exact Checkpoint.Stock6971Ranks.rank237 16822
    · exact Checkpoint.Stock6971Ranks.rank252 25136
    · exact Checkpoint.Stock6971Ranks.rank303 35776
    · exact Checkpoint.Stock6971Ranks.rank299 45826
    · exact Checkpoint.Stock6971Ranks.rank360 74261
    · exact Checkpoint.Stock6971Ranks.rank355 111310
    · exact Checkpoint.Stock6971Ranks.rank342 87312
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2492⟩
    · exact ⟨_, cover2493⟩
    · exact ⟨_, cover2494⟩
    · exact ⟨_, cover2495⟩
    · exact ⟨_, cover2496⟩
    · exact ⟨_, cover2497⟩
    · exact ⟨_, cover2498⟩
    · exact ⟨_, cover2499⟩
    · exact ⟨_, cover2500⟩
    · exact ⟨_, cover2502⟩
    · exact ⟨_, cover2501⟩

def price : EarlyPrice := ⟨3, 19, 10, 85/100, 80/100, ![824206359930, 142656703137, 15682949154, 1650851802], 1338325647085006⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle44

namespace Lower6960.Stock6971Transfer.Saved44
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle44.price Lower6960.Stock6971RescueData.Middle44.price :=
  ⟨336, 3777, 124, 1358, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle44.plan Lower6960.Stock6971RescueData.Middle44.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 19 19 :=
  ⟨Lower6960.Stock6971MainCases.Middle44.plan, Lower6960.Stock6971MainCases.Middle44.price, Lower6960.Stock6971MainCases.Middle44.valid, Lower6960.Stock6971MainCases.Middle44.priced, Lower6960.Stock6971MainCases.Middle44.sources,
   Lower6960.Stock6971RescueData.Middle44.plan, Lower6960.Stock6971RescueData.Middle44.price, Lower6960.Stock6971RescueData.Middle44.sources, Lower6960.Stock6971RescueData.Middle44.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved44


namespace Lower6960.Stock6971MainCases.Middle45
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank13 1183, bank18 1295, bank24 1404, bank30 1501, bank40 1714, bank49 2130, bank58 2054, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank126 11206, bank153 5200, bank199 7608, bank212 8810, bank180 21819, bank170 28384] i
  head := src2942
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15261, 125259, 582955, 2084754],
    ![25417/2, 386739/4, 439033, 5935111/4],
    ![54680/9, 420830/9, 439033, 5935111/4],
    ![29433/8, 454411/16, 2057186/9, 782652],
    ![63824/25, 490969/25, 313709/2, 2253001/4],
    ![72196/49, 557281/49, 2512237/25, 8599138/25],
    ![40539/50, 658103/100, 71355, 1134225/4],
    ![95180/121, 63670/11, 3150992/49, 10304918/49],
    ![95180/121, 63670/11, 116003/2, 10304918/49],
    ![63754/121, 737746/147, 770661/16, 9888507/49],
    ![63754/121, 737746/147, 770661/16, 561904/3],
    ![63754/121, 589779/121, 770661/16, 9114361/64],
    ![1355575/3362, 589779/121, 770661/16, 9114361/64],
    ![1355575/3362, 7027832/1681, 1124639/28, 6522100/49],
    ![1355575/3362, 190570/49, 4332756/121, 14313501/121],
    ![1355575/3362, 20563053/5476, 92385965/2704, 19404025/169],
    ![25627/74, 20563053/5476, 92385965/2704, 19404025/169],
    ![920087/2738, 20563053/5476, 92385965/2704, 19404025/169]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 21, 22, 0, 3, 25, 25, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 20 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5017, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2942⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_5_1094
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_30_1501
    · exact Checkpoint.MidJoinStockFreeRows.free_6_40_1714
    · exact Checkpoint.MidJoinStockFreeRows.free_9_49_2130
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_17_98_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_153_5200
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_180_21819
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [251072705, 324504981, 324962073, 325053453, 324364184, 324320725, 325971420, 149887715, 149848535, 149998889, 149969457, 69032301, 63819213, 68207118, 96077909, 96049701, 135922097, 221460181], [1442837, 1066597, 1064255, 1063786, 1067318, 1067541, 1059083, 2572688, 2573340, 2570837, 2571327, 5821158, 6315014, 5896053, 4126510, 4127702, 2863737, 1685430],
  ![117555493278420, 1621534417904, 199314162900, 6011280240], 135822220831344369⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 17, 16, 11, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle45

namespace Lower6960.Stock6971RescueData.Middle45
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,20⟩
  bank i := ![bank221 10070, bank221 10502, bank221 10982, bank227 12993, bank237 15677, bank253 22630, bank271 29546, bank299 42475, bank346 63647, bank355 102643, bank382 109760] i
  reserve i := ![0, 1, 2, 4, 8, 16, 25, 40, 65, 110, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 20

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 10070
    · exact Checkpoint.Stock6971Ranks.rank221 10502
    · exact Checkpoint.Stock6971Ranks.rank221 10982
    · exact Checkpoint.Stock6971Ranks.rank227 12993
    · exact Checkpoint.Stock6971Ranks.rank237 15677
    · exact Checkpoint.Stock6971Ranks.rank253 22630
    · exact Checkpoint.Stock6971Ranks.rank271 29546
    · exact Checkpoint.Stock6971Ranks.rank299 42475
    · exact Checkpoint.Stock6971Ranks.rank346 63647
    · exact Checkpoint.Stock6971Ranks.rank355 102643
    · exact Checkpoint.Stock6971Ranks.rank382 109760
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2503⟩
    · exact ⟨_, cover2504⟩
    · exact ⟨_, cover2505⟩
    · exact ⟨_, cover2506⟩
    · exact ⟨_, cover2507⟩
    · exact ⟨_, cover2508⟩
    · exact ⟨_, cover2509⟩
    · exact ⟨_, cover2510⟩
    · exact ⟨_, cover2511⟩
    · exact ⟨_, cover2512⟩
    · exact ⟨_, cover2513⟩

def price : EarlyPrice := ⟨3, 20, 10, 85/100, 80/100, ![855504343680, 170844446514, 23460897180, 2346111390], 1554031859366962⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle45

namespace Lower6960.Stock6971Transfer.Saved45
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle45.price Lower6960.Stock6971RescueData.Middle45.price :=
  ⟨336, 3755, 124, 1298, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle45.plan Lower6960.Stock6971RescueData.Middle45.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 20 20 :=
  ⟨Lower6960.Stock6971MainCases.Middle45.plan, Lower6960.Stock6971MainCases.Middle45.price, Lower6960.Stock6971MainCases.Middle45.valid, Lower6960.Stock6971MainCases.Middle45.priced, Lower6960.Stock6971MainCases.Middle45.sources,
   Lower6960.Stock6971RescueData.Middle45.plan, Lower6960.Stock6971RescueData.Middle45.price, Lower6960.Stock6971RescueData.Middle45.sources, Lower6960.Stock6971RescueData.Middle45.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved45


namespace Lower6960.Stock6971MainCases.Middle46
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 40, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank35 1600, bank44 1848, bank54 2149, bank65 2772, bank84 3942, bank95 2576, bank137 3019, bank126 11206, bank149 5119, bank199 7608, bank212 8810, bank180 21819, bank170 28384] i
  head := src2943
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15218, 124833, 581623, 2088987],
    ![25417/2, 192241/2, 436471, 1465737],
    ![54680/9, 418390/9, 436471, 1465737],
    ![29433/8, 112947/4, 681784/3, 773136],
    ![63052/25, 485186/25, 157352, 2289169/4],
    ![5710/3, 129950/9, 294407/2, 495600],
    ![18775/16, 146685/16, 304304/3, 9158688/25],
    ![89110/121, 687470/121, 445156/7, 217356],
    ![89110/121, 687470/121, 445156/7, 217356],
    ![63754/121, 244736/49, 770661/16, 1395468/7],
    ![63754/121, 244736/49, 770661/16, 1658944/9],
    ![63754/121, 585875/121, 770661/16, 9114361/64],
    ![1355575/3362, 585875/121, 770661/16, 9114361/64],
    ![1355575/3362, 853897/200, 3844369/98, 26204161/196],
    ![1355575/3362, 1704760/441, 8638695/242, 14139468/121],
    ![1355575/3362, 5110126/1369, 22960385/676, 19404025/169],
    ![25627/74, 5110126/1369, 22960385/676, 19404025/169],
    ![920087/2738, 5110126/1369, 22960385/676, 19404025/169]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 5, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 0, 3, 25, 25, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 21 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4956, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2943⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_5_1094
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_29_1513
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_40_149_5119
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_180_21819
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [249445784, 323819061, 322550678, 322929581, 322940475, 322263040, 322342300, 146144852, 146034675, 144604037, 143594103, 68424760, 64285834, 67423903, 95685823, 95595376, 100000000, 221205481], [1454985, 1070111, 1076610, 1074668, 1074613, 1078083, 1077677, 2639261, 2641680, 2673095, 2695271, 5876300, 6267112, 5967139, 4143083, 4146906, 3960723, 1687527],
  ![117420293424420, 1621810581824, 199084932900, 6083755320], 134915244453050060⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 16, 17, 16, 11, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle46

namespace Lower6960.Stock6971RescueData.Middle46
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,21⟩
  bank i := ![bank221 9475, bank221 9858, bank221 10284, bank228 11351, bank227 12179, bank237 14641, bank271 27515, bank346 59334, bank355 94628, bank382 102836, bank367 124806] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 65, 110, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 21

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 9475
    · exact Checkpoint.Stock6971Ranks.rank221 9858
    · exact Checkpoint.Stock6971Ranks.rank221 10284
    · exact Checkpoint.Stock6971Ranks.rank228 11351
    · exact Checkpoint.Stock6971Ranks.rank227 12179
    · exact Checkpoint.Stock6971Ranks.rank237 14641
    · exact Checkpoint.Stock6971Ranks.rank271 27515
    · exact Checkpoint.Stock6971Ranks.rank346 59334
    · exact Checkpoint.Stock6971Ranks.rank355 94628
    · exact Checkpoint.Stock6971Ranks.rank382 102836
    · exact Checkpoint.Stock6971Ranks.rank367 124806
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2514⟩
    · exact ⟨_, cover2515⟩
    · exact ⟨_, cover2516⟩
    · exact ⟨_, cover2517⟩
    · exact ⟨_, cover2518⟩
    · exact ⟨_, cover2519⟩
    · exact ⟨_, cover2520⟩
    · exact ⟨_, cover2521⟩
    · exact ⟨_, cover2522⟩
    · exact ⟨_, cover2523⟩
    · exact ⟨_, cover2524⟩

def price : EarlyPrice := ⟨3, 21, 10, 80/100, 70/100, ![1021416547404, 171597876588, 24633942340, 2346111390], 1573635763796938⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle46

namespace Lower6960.Stock6971Transfer.Saved46
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle46.price Lower6960.Stock6971RescueData.Middle46.price :=
  ⟨336, 3732, 113, 1214, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle46.plan Lower6960.Stock6971RescueData.Middle46.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 21 21 :=
  ⟨Lower6960.Stock6971MainCases.Middle46.plan, Lower6960.Stock6971MainCases.Middle46.price, Lower6960.Stock6971MainCases.Middle46.valid, Lower6960.Stock6971MainCases.Middle46.priced, Lower6960.Stock6971MainCases.Middle46.sources,
   Lower6960.Stock6971RescueData.Middle46.plan, Lower6960.Stock6971RescueData.Middle46.price, Lower6960.Stock6971RescueData.Middle46.sources, Lower6960.Stock6971RescueData.Middle46.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved46


namespace Lower6960.Stock6971MainCases.Middle47
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 16, 23, 21, 41, 40, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank35 1600, bank44 1848, bank54 2149, bank65 2772, bank95 2576, bank92 3992, bank137 3019, bank126 11206, bank149 5119, bank199 7608, bank180 21819, bank212 8810, bank170 28384] i
  head := src2944
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15294, 124706, 580820, 2055864],
    ![25417/2, 382299/4, 433993, 5793151/4],
    ![54680/9, 416030/9, 433993, 5793151/4],
    ![29433/8, 449251/16, 2033906/9, 763932],
    ![63052/25, 482472/25, 157352, 2289169/4],
    ![5710/3, 258425/18, 1170961/8, 489700],
    ![18775/16, 583495/64, 304304/3, 9049656/25],
    ![89110/121, 683635/121, 442678/7, 1503379/7],
    ![89110/121, 683635/121, 442678/7, 1503379/7],
    ![89110/121, 683635/121, 558992/9, 1658944/9],
    ![21715/32, 683635/121, 15562602/289, 1658944/9],
    ![21715/32, 582099/121, 2560979/49, 9114361/64],
    ![1355575/3362, 582099/121, 2560979/49, 9114361/64],
    ![1355575/3362, 1697823/400, 3844369/98, 26204161/196],
    ![1355575/3362, 564910/147, 34353177/968, 13971141/121],
    ![25627/74, 564910/147, 34353177/968, 13971141/121],
    ![25627/74, 20321973/5476, 91314965/2704, 19404025/169],
    ![920087/2738, 20321973/5476, 91314965/2704, 19404025/169]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 7, 0, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 22 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4897, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2944⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_5_1094
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_29_1513
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_23_92_3992
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_40_149_5119
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_180_21819
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [248707130, 321350307, 321600264, 322182507, 321551057, 321074936, 321472927, 161704338, 161777745, 103682379, 78611255, 74212960, 55022347, 84235857, 97247799, 97825452, 147928297, 220959132], [1461067, 1082760, 1081479, 1078496, 1081731, 1084171, 1082132, 2375920, 2374697, 3805069, 5089603, 5399551, 7352437, 4737717, 4077058, 4052641, 2605316, 1689556],
  ![117289526448240, 1622078074668, 198863218800, 4997417920], 134137666775729105⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 11, 14, 15, 20, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle47

namespace Lower6960.Stock6971RescueData.Middle47
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,22⟩
  bank i := ![bank203 8042, bank221 9279, bank221 9655, bank228 10680, bank228 11023, bank237 13715, bank271 25698, bank346 55476, bank355 87320, bank382 96583, bank367 114528] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 65, 110, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 22

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank203 8042
    · exact Checkpoint.Stock6971Ranks.rank221 9279
    · exact Checkpoint.Stock6971Ranks.rank221 9655
    · exact Checkpoint.Stock6971Ranks.rank228 10680
    · exact Checkpoint.Stock6971Ranks.rank228 11023
    · exact Checkpoint.Stock6971Ranks.rank237 13715
    · exact Checkpoint.Stock6971Ranks.rank271 25698
    · exact Checkpoint.Stock6971Ranks.rank346 55476
    · exact Checkpoint.Stock6971Ranks.rank355 87320
    · exact Checkpoint.Stock6971Ranks.rank382 96583
    · exact Checkpoint.Stock6971Ranks.rank367 114528
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2525⟩
    · exact ⟨_, cover2526⟩
    · exact ⟨_, cover2527⟩
    · exact ⟨_, cover2528⟩
    · exact ⟨_, cover2529⟩
    · exact ⟨_, cover2530⟩
    · exact ⟨_, cover2531⟩
    · exact ⟨_, cover2532⟩
    · exact ⟨_, cover2533⟩
    · exact ⟨_, cover2534⟩
    · exact ⟨_, cover2535⟩

def price : EarlyPrice := ⟨3, 22, 10, 80/100, 80/100, ![981934440000, 169103103187, 25806987500, 2346111390], 1375193014035217⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle47

namespace Lower6960.Stock6971Transfer.Saved47
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle47.price Lower6960.Stock6971RescueData.Middle47.price :=
  ⟨336, 3711, 113, 1160, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle47.plan Lower6960.Stock6971RescueData.Middle47.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v3, speedOrdWeight_v3]
    decide +kernel

def data : Case 3 22 22 :=
  ⟨Lower6960.Stock6971MainCases.Middle47.plan, Lower6960.Stock6971MainCases.Middle47.price, Lower6960.Stock6971MainCases.Middle47.valid, Lower6960.Stock6971MainCases.Middle47.priced, Lower6960.Stock6971MainCases.Middle47.sources,
   Lower6960.Stock6971RescueData.Middle47.plan, Lower6960.Stock6971RescueData.Middle47.price, Lower6960.Stock6971RescueData.Middle47.sources, Lower6960.Stock6971RescueData.Middle47.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved47

end PackedOriginalSource
