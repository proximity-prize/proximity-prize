import ProximityPrize.SubmissionLower.CP_MidJoinStockFast
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockFreeRows0_b4ef5cc009453c8a
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockPhysical32_a582b04017a8037b
set_option Elab.async false
theorem speedCardI_v6 : Fintype.card K1.I = 2^18 := Fintype.card_fin _
theorem speedSeedWeight_v6 (d U : ℕ) : Checkpoint.MidJoinStockWords.Rates.seedWeight d U =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (U:ℚ)⌉₊ + 4 := by
  unfold Checkpoint.MidJoinStockWords.Rates.seedWeight; rw [speedCardI_v6]
theorem speedOrdWeight_v6 (d r : ℕ) : Checkpoint.MidJoinStockWords.Rates.ordWeight d r =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (r:ℚ) + ((2^18-d:ℕ):ℚ)/(179720-d:ℕ)⌉₊ + 4 := by
  unfold Checkpoint.MidJoinStockWords.Rates.ordWeight; rw [speedCardI_v6]

/- Transported from Checkpoint.MidJoinStockVariants6. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle48
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 40, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank35 1600, bank44 1848, bank54 2149, bank65 2772, bank84 3942, bank95 2576, bank137 3019, bank126 11206, bank149 5119, bank199 7608, bank180 21819, bank212 8810, bank170 28384] i
  head := src2945
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15218, 124479, 579617, 2072821],
    ![25417/2, 95029, 431515, 2861677/2],
    ![54680/9, 137890/3, 431515, 2861677/2],
    ![29433/8, 223357/8, 2022460/9, 754728],
    ![63052/25, 479758/25, 157352, 2289169/4],
    ![5710/3, 14275, 582147/4, 483800],
    ![18775/16, 290125/32, 304304/3, 8940624/25],
    ![89110/121, 61800/11, 440200/7, 1485266/7],
    ![89110/121, 61800/11, 440200/7, 1485266/7],
    ![63754/121, 727364/147, 770661/16, 9535698/49],
    ![63754/121, 727364/147, 770661/16, 1658944/9],
    ![63754/121, 578323/121, 770661/16, 9114361/64],
    ![1355575/3362, 578323/121, 770661/16, 9114361/64],
    ![1355575/3362, 421963/100, 3844369/98, 26204161/196],
    ![1355575/3362, 1684700/441, 17075787/484, 13802814/121],
    ![25627/74, 1684700/441, 17075787/484, 13802814/121],
    ![25627/74, 10101721/2738, 45394195/1352, 13802814/121],
    ![920087/2738, 10101721/2738, 45394195/1352, 13802814/121]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 5, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 23 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4838, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2945⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_76_180_21819
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [247095932, 318844981, 318799168, 319158437, 320259467, 319677881, 319549375, 147094230, 147166767, 147105875, 147389078, 67486888, 64976107, 83599718, 92217476, 97457600, 147484919, 220712782], [1474335, 1095596, 1095831, 1093990, 1088349, 1091329, 1091987, 2619205, 2617997, 2619011, 2614295, 5961422, 6196252, 4775548, 4310116, 4068190, 2612699, 1691584],
  ![117158758941240, 1622345564228, 198641503800, 5126740150], 132922812721019108⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 17, 13, 12, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle48

namespace Lower6960.Stock6971RescueData.Middle48
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,23⟩
  bank i := ![bank222 8170, bank222 8450, bank221 9094, bank228 10390, bank237 12899, bank253 20119, bank329 42722, bank329 48812, bank383 87388, bank355 80758, bank367 105277] i
  reserve i := ![0, 1, 2, 4, 8, 20, 50, 65, 110, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 23

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank222 8170
    · exact Checkpoint.Stock6971Ranks.rank222 8450
    · exact Checkpoint.Stock6971Ranks.rank221 9094
    · exact Checkpoint.Stock6971Ranks.rank228 10390
    · exact Checkpoint.Stock6971Ranks.rank237 12899
    · exact Checkpoint.Stock6971Ranks.rank253 20119
    · exact Checkpoint.Stock6971Ranks.rank329 42722
    · exact Checkpoint.Stock6971Ranks.rank329 48812
    · exact Checkpoint.Stock6971Ranks.rank383 87388
    · exact Checkpoint.Stock6971Ranks.rank355 80758
    · exact Checkpoint.Stock6971Ranks.rank367 105277
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2536⟩
    · exact ⟨_, cover2537⟩
    · exact ⟨_, cover2538⟩
    · exact ⟨_, cover2539⟩
    · exact ⟨_, cover2540⟩
    · exact ⟨_, cover2541⟩
    · exact ⟨_, cover2542⟩
    · exact ⟨_, cover2543⟩
    · exact ⟨_, cover2545⟩
    · exact ⟨_, cover2544⟩
    · exact ⟨_, cover2546⟩

def price : EarlyPrice := ⟨3, 23, 10, 75/100, 70/100, ![943646704805, 165663004927, 27517837550, 2392877730], 1476033793046071⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle48

namespace Lower6960.Stock6971Transfer.Saved48
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle48.price Lower6960.Stock6971RescueData.Middle48.price :=
  ⟨336, 3689, 113, 1114, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle48.plan Lower6960.Stock6971RescueData.Middle48.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 23 23 :=
  ⟨Lower6960.Stock6971MainCases.Middle48.plan, Lower6960.Stock6971MainCases.Middle48.price, Lower6960.Stock6971MainCases.Middle48.valid, Lower6960.Stock6971MainCases.Middle48.priced, Lower6960.Stock6971MainCases.Middle48.sources,
   Lower6960.Stock6971RescueData.Middle48.plan, Lower6960.Stock6971RescueData.Middle48.price, Lower6960.Stock6971RescueData.Middle48.sources, Lower6960.Stock6971RescueData.Middle48.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved48


namespace Lower6960.Stock6971MainCases.Middle49
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 40, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank129 10859, bank151 5065, bank212 8810, bank186 19684, bank175 25973, bank169 29097] i
  head := src2946
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15511, 124729, 578536, 2029349],
    ![25417/2, 188985/2, 429079, 1413685],
    ![54680/9, 411350/9, 429079, 1413685],
    ![29433/8, 111055/4, 2011208/9, 745680],
    ![63052/25, 95418/5, 157352, 2289169/4],
    ![17323/9, 85595/6, 144389, 1896465/4],
    ![18775/16, 144265/16, 304304/3, 1766688/5],
    ![89110/121, 676030/121, 437764/7, 1467460/7],
    ![89110/121, 676030/121, 116003/2, 1467460/7],
    ![63754/121, 724000/147, 770661/16, 9421380/49],
    ![63754/121, 724000/147, 770661/16, 535360/3],
    ![63754/121, 574611/121, 770661/16, 9114361/64],
    ![33263/82, 574611/121, 770661/16, 9114361/64],
    ![33263/82, 168321/40, 3874725/98, 25654225/196],
    ![33263/82, 5021730/1369, 22567685/676, 294782600/2601],
    ![481425/1369, 5021730/1369, 22567685/676, 294782600/2601],
    ![929061/2738, 5021730/1369, 22567685/676, 294782600/2601],
    ![459151/1369, 5021730/1369, 22567685/676, 294782600/2601]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 24 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4780, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2946⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_29_1513
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_17_98_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_129_10859
    · exact Checkpoint.MidJoinStockFreeRows.free_40_151_5065
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_175_25973
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [247580558, 319861335, 320154543, 319392088, 317845377, 319089361, 318341639, 146815879, 146915063, 146867026, 146923616, 67443733, 69805957, 78355777, 96937676, 112491699, 129986415, 230660451], [1470344, 1090389, 1088887, 1092793, 1100718, 1094344, 1098175, 2624526, 2622348, 2623403, 2622160, 5965339, 5750940, 5107274, 4090167, 3496881, 2994075, 1609671],
  ![122439180599820, 1611551760084, 207594405900, 6074933340], 135163324293822275⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 16, 16, 14, 11, 10, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle49

namespace Lower6960.Stock6971RescueData.Middle49
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,24⟩
  bank i := ![bank203 7156, bank222 8014, bank221 8600, bank228 9837, bank237 12186, bank253 18896, bank346 49097, bank356 71278, bank383 82687, bank367 97084, bank370 75105] i
  reserve i := ![0, 1, 2, 4, 8, 20, 65, 110, 110, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 24

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank203 7156
    · exact Checkpoint.Stock6971Ranks.rank222 8014
    · exact Checkpoint.Stock6971Ranks.rank221 8600
    · exact Checkpoint.Stock6971Ranks.rank228 9837
    · exact Checkpoint.Stock6971Ranks.rank237 12186
    · exact Checkpoint.Stock6971Ranks.rank253 18896
    · exact Checkpoint.Stock6971Ranks.rank346 49097
    · exact Checkpoint.Stock6971Ranks.rank356 71278
    · exact Checkpoint.Stock6971Ranks.rank383 82687
    · exact Checkpoint.Stock6971Ranks.rank367 97084
    · exact Checkpoint.Stock6971Ranks.rank370 75105
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2547⟩
    · exact ⟨_, cover2548⟩
    · exact ⟨_, cover2549⟩
    · exact ⟨_, cover2550⟩
    · exact ⟨_, cover2551⟩
    · exact ⟨_, cover2552⟩
    · exact ⟨_, cover2553⟩
    · exact ⟨_, cover2554⟩
    · exact ⟨_, cover2556⟩
    · exact ⟨_, cover2557⟩
    · exact ⟨_, cover2555⟩

def price : EarlyPrice := ⟨3, 24, 10, 75/100, 70/100, ![908044224204, 166240141416, 28714265670, 2392877730], 1318324426257559⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle49

namespace Lower6960.Stock6971Transfer.Saved49
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle49.price Lower6960.Stock6971RescueData.Middle49.price :=
  ⟨335, 3668, 113, 1075, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle49.plan Lower6960.Stock6971RescueData.Middle49.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 24 24 :=
  ⟨Lower6960.Stock6971MainCases.Middle49.plan, Lower6960.Stock6971MainCases.Middle49.price, Lower6960.Stock6971MainCases.Middle49.valid, Lower6960.Stock6971MainCases.Middle49.priced, Lower6960.Stock6971MainCases.Middle49.sources,
   Lower6960.Stock6971RescueData.Middle49.plan, Lower6960.Stock6971RescueData.Middle49.price, Lower6960.Stock6971RescueData.Middle49.sources, Lower6960.Stock6971RescueData.Middle49.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved49


namespace Lower6960.Stock6971MainCases.Middle50
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 16, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank35 1600, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank95 2576, bank137 3019, bank126 11206, bank161 5142, bank199 7608, bank180 21819, bank212 8810, bank170 28384] i
  head := src2947
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15507, 124576, 577792, 2022667],
    ![25417/2, 187949/2, 426727, 1399489],
    ![54680/9, 136370/3, 426727, 1399489],
    ![29433/8, 110453/4, 2000344/9, 736944],
    ![63052/25, 474514/25, 157352, 2289169/4],
    ![5710/3, 42350/3, 287853/2, 472400],
    ![18775/16, 143495/16, 304304/3, 8729952/25],
    ![89110/121, 672390/121, 435412/7, 1450268/7],
    ![89110/121, 672390/121, 116003/2, 1450268/7],
    ![63754/121, 720752/147, 770661/16, 191844],
    ![63754/121, 720752/147, 770661/16, 1658944/9],
    ![63754/121, 571027/121, 770661/16, 9114361/64],
    ![1355575/3362, 571027/121, 770661/16, 9114361/64],
    ![1355575/3362, 6841152/1681, 1921853/49, 6072702/49],
    ![1355575/3362, 1665320/441, 767319/22, 13477572/121],
    ![25627/74, 1665320/441, 767319/22, 13477572/121],
    ![25627/74, 4993604/1369, 5616375/169, 13477572/121],
    ![920087/2738, 4993604/1369, 5616375/169, 13477572/121]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 0, 5, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 25 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4724, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2947⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_29_1513
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_180_21819
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [246474460, 318371886, 318238834, 317398389, 318353654, 317203932, 316262926, 147268297, 147357966, 147330602, 147319545, 67129420, 71022797, 83657280, 91427336, 96794715, 147216329, 220267094], [1479452, 1098020, 1098702, 1103008, 1098114, 1104005, 1108826, 2616306, 2614813, 2615269, 2615453, 5993867, 5653486, 4772125, 4350022, 4096210, 2617171, 1695254],
  ![116922178837080, 1622828972596, 198240384600, 5174206870], 132170017574812051⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 15, 13, 12, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle50

namespace Lower6960.Stock6971RescueData.Middle50
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,25⟩
  bank i := ![bank195 6159, bank203 7085, bank221 8762, bank228 10494, bank253 17840, bank313 34683, bank356 66480, bank383 78624, bank367 89937, bank383 78624, bank343 53152] i
  reserve i := ![0, 1, 4, 8, 20, 50, 110, 110, 145, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 25

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank195 6159
    · exact Checkpoint.Stock6971Ranks.rank203 7085
    · exact Checkpoint.Stock6971Ranks.rank221 8762
    · exact Checkpoint.Stock6971Ranks.rank228 10494
    · exact Checkpoint.Stock6971Ranks.rank253 17840
    · exact Checkpoint.Stock6971Ranks.rank313 34683
    · exact Checkpoint.Stock6971Ranks.rank356 66480
    · exact Checkpoint.Stock6971Ranks.rank383 78624
    · exact Checkpoint.Stock6971Ranks.rank367 89937
    · exact Checkpoint.Stock6971Ranks.rank383 78624
    · exact Checkpoint.Stock6971Ranks.rank343 53152
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2558⟩
    · exact ⟨_, cover2559⟩
    · exact ⟨_, cover2560⟩
    · exact ⟨_, cover2561⟩
    · exact ⟨_, cover2562⟩
    · exact ⟨_, cover2563⟩
    · exact ⟨_, cover2565⟩
    · exact ⟨_, cover2566⟩
    · exact ⟨_, cover2567⟩
    · exact ⟨_, cover2566⟩
    · exact ⟨_, cover2564⟩

def price : EarlyPrice := ⟨3, 25, 10, 80/100, 80/100, ![876246927489, 167314559987, 29910693790, 2392877730], 1129148824923390⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle50

namespace Lower6960.Stock6971Transfer.Saved50
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle50.price Lower6960.Stock6971RescueData.Middle50.price :=
  ⟨336, 3647, 113, 1043, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle50.plan Lower6960.Stock6971RescueData.Middle50.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 25 25 :=
  ⟨Lower6960.Stock6971MainCases.Middle50.plan, Lower6960.Stock6971MainCases.Middle50.price, Lower6960.Stock6971MainCases.Middle50.valid, Lower6960.Stock6971MainCases.Middle50.priced, Lower6960.Stock6971MainCases.Middle50.sources,
   Lower6960.Stock6971RescueData.Middle50.plan, Lower6960.Stock6971RescueData.Middle50.price, Lower6960.Stock6971RescueData.Middle50.sources, Lower6960.Stock6971RescueData.Middle50.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved50


namespace Lower6960.Stock6971MainCases.Middle51
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank37 1587, bank44 1848, bank54 2149, bank65 2772, bank84 3942, bank95 2576, bank137 3019, bank126 11206, bank161 5142, bank199 7608, bank181 21723, bank212 8810, bank170 28384] i
  head := src2948
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15464, 124390, 576692, 2023698],
    ![25417/2, 186913/2, 424375, 1399489],
    ![54680/9, 406870/9, 424375, 1399489],
    ![29433/8, 109851/4, 663160/3, 728208],
    ![63052/25, 471938/25, 157352, 2289169/4],
    ![17323/9, 84643/6, 142800, 1852029/4],
    ![18775/16, 142725/16, 304304/3, 8626464/25],
    ![89110/121, 668750/121, 433060/7, 1433076/7],
    ![89110/121, 668750/121, 433060/7, 1433076/7],
    ![63754/121, 239168/49, 770661/16, 191844],
    ![63754/121, 239168/49, 770661/16, 1658944/9],
    ![63754/121, 567443/121, 770661/16, 9114361/64],
    ![1355575/3362, 567443/121, 770661/16, 9114361/64],
    ![1355575/3362, 6801504/1681, 1910835/49, 6000714/49],
    ![1355575/3362, 1655800/441, 8392671/242, 13317804/121],
    ![474397/1369, 1655800/441, 8392671/242, 13317804/121],
    ![474397/1369, 4965478/1369, 5616375/169, 13317804/121],
    ![920087/2738, 4965478/1369, 5616375/169, 13317804/121]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 5, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 26 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4668, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2948⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_29_1513
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [245106372, 316244349, 316798935, 316582257, 315486706, 314634250, 315693019, 146097610, 146095435, 146065265, 146007353, 70083426, 70460683, 65684064, 91005043, 95184785, 146844197, 220199624], [1490717, 1108921, 1106080, 1107190, 1112803, 1117171, 1111746, 2640298, 2640346, 2641008, 2642280, 5728259, 5698230, 6125049, 4371349, 4164262, 2623904, 1695810],
  ![116886364411680, 1622902006216, 198179661600, 6244752120], 131353318387270777⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 16, 12, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle51

namespace Lower6960.Stock6971RescueData.Middle51
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,26⟩
  bank i := ![bank196 5631, bank203 6735, bank204 6739, bank221 8042, bank221 8314, bank222 8579, bank228 9938, bank253 16937, bank329 40526, bank368 79433, bank380 84043] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 20, 65, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 26

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank196 5631
    · exact Checkpoint.Stock6971Ranks.rank203 6735
    · exact Checkpoint.Stock6971Ranks.rank204 6739
    · exact Checkpoint.Stock6971Ranks.rank221 8042
    · exact Checkpoint.Stock6971Ranks.rank221 8314
    · exact Checkpoint.Stock6971Ranks.rank222 8579
    · exact Checkpoint.Stock6971Ranks.rank228 9938
    · exact Checkpoint.Stock6971Ranks.rank253 16937
    · exact Checkpoint.Stock6971Ranks.rank329 40526
    · exact Checkpoint.Stock6971Ranks.rank368 79433
    · exact Checkpoint.Stock6971Ranks.rank380 84043
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2568⟩
    · exact ⟨_, cover2569⟩
    · exact ⟨_, cover2570⟩
    · exact ⟨_, cover2571⟩
    · exact ⟨_, cover2572⟩
    · exact ⟨_, cover2573⟩
    · exact ⟨_, cover2574⟩
    · exact ⟨_, cover2575⟩
    · exact ⟨_, cover2576⟩
    · exact ⟨_, cover2577⟩
    · exact ⟨_, cover2578⟩

def price : EarlyPrice := ⟨3, 26, 10, 75/100, 70/100, ![851575110316, 175769475661, 31107118840, 2392877730], 1113195980531725⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle51

namespace Lower6960.Stock6971Transfer.Saved51
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle51.price Lower6960.Stock6971RescueData.Middle51.price :=
  ⟨336, 3627, 114, 997, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle51.plan Lower6960.Stock6971RescueData.Middle51.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 26 26 :=
  ⟨Lower6960.Stock6971MainCases.Middle51.plan, Lower6960.Stock6971MainCases.Middle51.price, Lower6960.Stock6971MainCases.Middle51.valid, Lower6960.Stock6971MainCases.Middle51.priced, Lower6960.Stock6971MainCases.Middle51.sources,
   Lower6960.Stock6971RescueData.Middle51.plan, Lower6960.Stock6971RescueData.Middle51.price, Lower6960.Stock6971RescueData.Middle51.sources, Lower6960.Stock6971RescueData.Middle51.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved51


namespace Lower6960.Stock6971MainCases.Middle52
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank129 10859, bank161 5142, bank199 7608, bank183 20877, bank212 8810, bank174 26788, bank169 29097] i
  head := src2949
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15525, 124242, 575792, 2005145],
    ![25417/2, 92957, 422107, 1399489],
    ![54680/9, 404710/9, 422107, 1399489],
    ![29433/8, 218541/8, 659668/3, 719784],
    ![64334/25, 470328/25, 158046, 2223081/4],
    ![17323/9, 42092/3, 1136271/8, 3661209/8],
    ![18775/16, 283965/32, 304304/3, 8526672/25],
    ![89110/121, 665240/121, 430792/7, 1416498/7],
    ![89110/121, 665240/121, 116003/2, 1416498/7],
    ![63754/121, 238124/49, 770661/16, 191844],
    ![63754/121, 238124/49, 770661/16, 172256],
    ![63754/121, 563987/121, 770661/16, 6964833/49],
    ![33263/82, 563987/121, 770661/16, 6964833/49],
    ![33263/82, 6763272/1681, 3800421/98, 5931297/49],
    ![33263/82, 1646620/441, 1517553/44, 57881664/529],
    ![954471/2738, 1646620/441, 1517553/44, 57881664/529],
    ![954471/2738, 9876713/2738, 5616375/169, 94848460/867],
    ![462882/1369, 9876713/2738, 5616375/169, 94848460/867],
    ![459151/1369, 9876713/2738, 5616375/169, 94848460/867]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 0, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 27 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4614, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2949⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_17_98_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_129_10859
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [244310674, 313810136, 313831322, 313978013, 313751880, 314280867, 313808556, 146672199, 146460250, 146664988, 146587349, 72339958, 72750215, 81663118, 90574667, 93162524, 119282561, 100000000, 219788504], [1497269, 1121393, 1121285, 1120533, 1121692, 1118981, 1121401, 2627681, 2632335, 2627839, 2629544, 5548641, 5515985, 4890719, 4393085, 4262387, 3288601, 3960723, 1699195],
  ![116668133693280, 1623348183016, 197809653600, 5225429230], 130296774732364100⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle52

namespace Lower6960.Stock6971RescueData.Middle52
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,27⟩
  bank i := ![bank196 5371, bank203 6435, bank203 6686, bank221 7931, bank222 8145, bank228 9466, bank237 11760, bank266 22153, bank329 38535, bank368 74611, bank380 79951] i
  reserve i := ![0, 1, 2, 4, 6, 8, 13, 32, 65, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 27

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank196 5371
    · exact Checkpoint.Stock6971Ranks.rank203 6435
    · exact Checkpoint.Stock6971Ranks.rank203 6686
    · exact Checkpoint.Stock6971Ranks.rank221 7931
    · exact Checkpoint.Stock6971Ranks.rank222 8145
    · exact Checkpoint.Stock6971Ranks.rank228 9466
    · exact Checkpoint.Stock6971Ranks.rank237 11760
    · exact Checkpoint.Stock6971Ranks.rank266 22153
    · exact Checkpoint.Stock6971Ranks.rank329 38535
    · exact Checkpoint.Stock6971Ranks.rank368 74611
    · exact Checkpoint.Stock6971Ranks.rank380 79951
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2579⟩
    · exact ⟨_, cover2580⟩
    · exact ⟨_, cover2581⟩
    · exact ⟨_, cover2582⟩
    · exact ⟨_, cover2583⟩
    · exact ⟨_, cover2584⟩
    · exact ⟨_, cover2585⟩
    · exact ⟨_, cover2586⟩
    · exact ⟨_, cover2587⟩
    · exact ⟨_, cover2588⟩
    · exact ⟨_, cover2589⟩

def price : EarlyPrice := ⟨3, 27, 10, 75/100, 70/100, ![841270645928, 176820900785, 32303546960, 2392877730], 1083502407097539⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle52

namespace Lower6960.Stock6971Transfer.Saved52
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle52.price Lower6960.Stock6971RescueData.Middle52.price :=
  ⟨335, 3607, 114, 982, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle52.plan Lower6960.Stock6971RescueData.Middle52.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 27 27 :=
  ⟨Lower6960.Stock6971MainCases.Middle52.plan, Lower6960.Stock6971MainCases.Middle52.price, Lower6960.Stock6971MainCases.Middle52.valid, Lower6960.Stock6971MainCases.Middle52.priced, Lower6960.Stock6971MainCases.Middle52.sources,
   Lower6960.Stock6971RescueData.Middle52.plan, Lower6960.Stock6971RescueData.Middle52.price, Lower6960.Stock6971RescueData.Middle52.sources, Lower6960.Stock6971RescueData.Middle52.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved52


namespace Lower6960.Stock6971MainCases.Middle53
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 20, 25, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank109 2996, bank140 3403, bank129 10859, bank161 5142, bank212 8810, bank186 19684, bank174 26788, bank169 29097] i
  head := src2950
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15525, 123949, 573982, 1991552],
    ![25417/2, 184915/2, 419839, 1399489],
    ![54680/9, 402550/9, 419839, 1399489],
    ![29433/8, 54345/2, 656176/3, 711360],
    ![64334/25, 93558/5, 158046, 2223081/4],
    ![17323/9, 83725/6, 565071/4, 452295],
    ![18775/16, 17655/2, 304304/3, 1685376/5],
    ![89110/121, 661730/121, 428524/7, 1399920/7],
    ![89110/121, 661730/121, 116003/2, 1399920/7],
    ![63754/121, 237080/49, 770661/16, 191844],
    ![63754/121, 2012720/441, 2259976/49, 561001/4],
    ![63754/121, 2012720/441, 2259976/49, 561001/4],
    ![33263/82, 2012720/441, 2259976/49, 561001/4],
    ![33263/82, 6725040/1681, 1889586/49, 5861880/49],
    ![33263/82, 4911235/1369, 5616375/169, 93738400/867],
    ![481425/1369, 4911235/1369, 5616375/169, 93738400/867],
    ![462882/1369, 4911235/1369, 5616375/169, 93738400/867],
    ![459151/1369, 4911235/1369, 5616375/169, 93738400/867]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 7, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 28 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4560, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2950⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_20_109_2996
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_129_10859
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [242988238, 313056431, 313739106, 313423910, 312550243, 311771873, 312234714, 146566664, 146522235, 146798929, 104439358, 74576199, 75486602, 75696785, 94633016, 118850801, 125228441, 219723444], [1508159, 1125255, 1121757, 1123372, 1127848, 1131836, 1129465, 2629998, 2630974, 2624898, 3776841, 5370638, 5305732, 5291194, 4188121, 3300689, 3122135, 1699731],
  ![116633598544080, 1623419045496, 197751099600, 6293700560], 129813921031780070⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 10, 15, 14, 14, 12, 9, 9, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle53

namespace Lower6960.Stock6971RescueData.Middle53
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,28⟩
  bank i := ![bank196 5150, bank204 5961, bank203 6399, bank204 6387, bank204 6640, bank222 7779, bank228 9067, bank237 11237, bank267 20294, bank368 70582, bank380 76493] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 13, 32, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 28

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank196 5150
    · exact Checkpoint.Stock6971Ranks.rank204 5961
    · exact Checkpoint.Stock6971Ranks.rank203 6399
    · exact Checkpoint.Stock6971Ranks.rank204 6387
    · exact Checkpoint.Stock6971Ranks.rank204 6640
    · exact Checkpoint.Stock6971Ranks.rank222 7779
    · exact Checkpoint.Stock6971Ranks.rank228 9067
    · exact Checkpoint.Stock6971Ranks.rank237 11237
    · exact Checkpoint.Stock6971Ranks.rank267 20294
    · exact Checkpoint.Stock6971Ranks.rank368 70582
    · exact Checkpoint.Stock6971Ranks.rank380 76493
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2590⟩
    · exact ⟨_, cover2591⟩
    · exact ⟨_, cover2592⟩
    · exact ⟨_, cover2593⟩
    · exact ⟨_, cover2594⟩
    · exact ⟨_, cover2595⟩
    · exact ⟨_, cover2596⟩
    · exact ⟨_, cover2597⟩
    · exact ⟨_, cover2598⟩
    · exact ⟨_, cover2599⟩
    · exact ⟨_, cover2600⟩

def price : EarlyPrice := ⟨3, 28, 10, 75/100, 70/100, ![834694981692, 178366490235, 33499975080, 2392877730], 1104499053192131⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle53

namespace Lower6960.Stock6971Transfer.Saved53
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle53.price Lower6960.Stock6971RescueData.Middle53.price :=
  ⟨335, 3587, 114, 972, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle53.plan Lower6960.Stock6971RescueData.Middle53.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 28 28 :=
  ⟨Lower6960.Stock6971MainCases.Middle53.plan, Lower6960.Stock6971MainCases.Middle53.price, Lower6960.Stock6971MainCases.Middle53.valid, Lower6960.Stock6971MainCases.Middle53.priced, Lower6960.Stock6971MainCases.Middle53.sources,
   Lower6960.Stock6971RescueData.Middle53.plan, Lower6960.Stock6971RescueData.Middle53.price, Lower6960.Stock6971RescueData.Middle53.sources, Lower6960.Stock6971RescueData.Middle53.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved53


namespace Lower6960.Stock6971MainCases.Middle54
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank129 10859, bank161 5142, bank199 7608, bank181 21723, bank212 8810, bank174 26788, bank169 29097] i
  head := src2951
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15525, 123924, 573990, 1990623],
    ![25417/2, 183953/2, 417655, 1399489],
    ![54680/9, 133490/3, 417655, 1399489],
    ![29433/8, 108131/4, 1958440/9, 703248],
    ![64334/25, 465346/25, 158046, 2223081/4],
    ![17323/9, 27761/2, 140530, 1788549/4],
    ![18775/16, 140525/16, 304304/3, 8330784/25],
    ![89110/121, 59850/11, 426340/7, 197708],
    ![89110/121, 59850/11, 116003/2, 197708],
    ![63754/121, 708224/147, 770661/16, 191844],
    ![63754/121, 708224/147, 770661/16, 504896/3],
    ![63754/121, 557203/121, 770661/16, 138874],
    ![33263/82, 557203/121, 770661/16, 138874],
    ![33263/82, 6688224/1681, 1879355/49, 118266],
    ![33263/82, 1628600/441, 8255991/242, 57881664/529],
    ![474397/1369, 1628600/441, 8255991/242, 57881664/529],
    ![474397/1369, 4885118/1369, 5616375/169, 278008360/2601],
    ![462882/1369, 4885118/1369, 5616375/169, 278008360/2601],
    ![459151/1369, 4885118/1369, 5616375/169, 278008360/2601]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 0, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 29 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4508, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2951⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_17_98_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_129_10859
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [242167248, 311290955, 311650254, 312339869, 311170535, 310377337, 311187118, 146561426, 146501767, 146524901, 146663812, 68065000, 68213549, 82117313, 90408929, 95297204, 118637596, 100000000, 219660794], [1514919, 1134300, 1132460, 1128926, 1134917, 1138982, 1134832, 2630114, 2631424, 2630916, 2627865, 5908952, 5895470, 4863708, 4401456, 4159510, 3306659, 3960723, 1700247],
  ![116600342671080, 1623486675196, 197694714600, 5235385960], 129015379208447746⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 16, 16, 13, 12, 11, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle54

namespace Lower6960.Stock6971RescueData.Middle54
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,29⟩
  bank i := ![bank196 4963, bank196 5162, bank204 5938, bank204 6136, bank222 7470, bank237 11489, bank267 19484, bank343 43331, bank326 40432, bank380 73566, bank356 53622] i
  reserve i := ![0, 1, 2, 3, 6, 16, 32, 85, 85, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 29

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank196 4963
    · exact Checkpoint.Stock6971Ranks.rank196 5162
    · exact Checkpoint.Stock6971Ranks.rank204 5938
    · exact Checkpoint.Stock6971Ranks.rank204 6136
    · exact Checkpoint.Stock6971Ranks.rank222 7470
    · exact Checkpoint.Stock6971Ranks.rank237 11489
    · exact Checkpoint.Stock6971Ranks.rank267 19484
    · exact Checkpoint.Stock6971Ranks.rank343 43331
    · exact Checkpoint.Stock6971Ranks.rank326 40432
    · exact Checkpoint.Stock6971Ranks.rank380 73566
    · exact Checkpoint.Stock6971Ranks.rank356 53622
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2601⟩
    · exact ⟨_, cover2602⟩
    · exact ⟨_, cover2603⟩
    · exact ⟨_, cover2604⟩
    · exact ⟨_, cover2605⟩
    · exact ⟨_, cover2606⟩
    · exact ⟨_, cover2607⟩
    · exact ⟨_, cover2609⟩
    · exact ⟨_, cover2608⟩
    · exact ⟨_, cover2611⟩
    · exact ⟨_, cover2610⟩

def price : EarlyPrice := ⟨3, 29, 10, 70/100, 70/100, ![831425276160, 180325961794, 34696403200, 2392877730], 1043483529664341⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle54

namespace Lower6960.Stock6971Transfer.Saved54
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle54.price Lower6960.Stock6971RescueData.Middle54.price :=
  ⟨335, 3568, 112, 967, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle54.plan Lower6960.Stock6971RescueData.Middle54.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 29 29 :=
  ⟨Lower6960.Stock6971MainCases.Middle54.plan, Lower6960.Stock6971MainCases.Middle54.price, Lower6960.Stock6971MainCases.Middle54.valid, Lower6960.Stock6971MainCases.Middle54.priced, Lower6960.Stock6971MainCases.Middle54.sources,
   Lower6960.Stock6971RescueData.Middle54.plan, Lower6960.Stock6971RescueData.Middle54.price, Lower6960.Stock6971RescueData.Middle54.sources, Lower6960.Stock6971RescueData.Middle54.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved54


namespace Lower6960.Stock6971MainCases.Middle55
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 20, 30, 30, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank115 2949, bank168 3916, bank94 7943, bank152 5208, bank199 7608, bank183 20877, bank212 8810, bank170 28384] i
  head := src2952
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15525, 124008, 574311, 1986012],
    ![25417/2, 366019/4, 415513, 1399489],
    ![54680/9, 44270, 415513, 1399489],
    ![29433/8, 430331/16, 1948546/9, 695292],
    ![64334/25, 462949/25, 158046, 2223081/4],
    ![17323/9, 55233/4, 2236903/16, 7073259/16],
    ![18775/16, 559295/64, 505507/5, 8236536/25],
    ![89110/121, 655035/121, 424198/7, 1368299/7],
    ![89110/121, 655035/121, 116003/2, 1368299/7],
    ![63754/121, 705266/147, 770661/16, 191844],
    ![63754/121, 2027770/441, 751995/16, 8696601/64],
    ![63754/121, 2027770/441, 751995/16, 126736],
    ![22029/50, 2027770/441, 751995/16, 126736],
    ![22029/50, 6625684/1681, 7448009/196, 3013696/25],
    ![22029/50, 1619930/441, 32849697/968, 57881664/529],
    ![954471/2738, 1619930/441, 32849697/968, 57881664/529],
    ![954471/2738, 19438013/5476, 5616375/169, 77616100/729],
    ![920087/2738, 19438013/5476, 5616375/169, 77616100/729]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 30 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4457, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2952⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_20_115_2949
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_30_94_7943
    · exact Checkpoint.MidJoinStockFreeRows.free_41_152_5208
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [241480611, 311746435, 310587576, 310690565, 310643824, 311272026, 309873456, 146715841, 146704182, 146247937, 103671694, 94406371, 55000000, 64778784, 87140696, 93422871, 130408446, 229460952], [1520573, 1131967, 1137904, 1137377, 1137616, 1134397, 1141563, 2626723, 2626979, 2636997, 3805520, 4199567, 7355627, 6216508, 4566516, 4249238, 2984808, 1619548],
  ![121802462540640, 1612853391228, 206514856800, 6337998480], 130874649807683510⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 11, 12, 20, 17, 12, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle55

namespace Lower6960.Stock6971RescueData.Middle55
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,30⟩
  bank i := ![bank155 4378, bank195 5140, bank192 5322, bank204 6119, bank223 7111, bank229 8676, bank253 15397, bank310 30936, bank344 41078, bank377 80985, bank368 64421] i
  reserve i := ![0, 1, 2, 4, 6, 10, 25, 65, 85, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 30

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank155 4378
    · exact Checkpoint.Stock6971Ranks.rank195 5140
    · exact Checkpoint.Stock6971Ranks.rank192 5322
    · exact Checkpoint.Stock6971Ranks.rank204 6119
    · exact Checkpoint.Stock6971Ranks.rank223 7111
    · exact Checkpoint.Stock6971Ranks.rank229 8676
    · exact Checkpoint.Stock6971Ranks.rank253 15397
    · exact Checkpoint.Stock6971Ranks.rank310 30936
    · exact Checkpoint.Stock6971Ranks.rank344 41078
    · exact Checkpoint.Stock6971Ranks.rank377 80985
    · exact Checkpoint.Stock6971Ranks.rank368 64421
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2612⟩
    · exact ⟨_, cover2613⟩
    · exact ⟨_, cover2614⟩
    · exact ⟨_, cover2615⟩
    · exact ⟨_, cover2616⟩
    · exact ⟨_, cover2617⟩
    · exact ⟨_, cover2618⟩
    · exact ⟨_, cover2619⟩
    · exact ⟨_, cover2620⟩
    · exact ⟨_, cover2622⟩
    · exact ⟨_, cover2621⟩

def price : EarlyPrice := ⟨3, 30, 10, 70/100, 70/100, ![946834102875, 190326115415, 35892828250, 2392877730], 961414634011743⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle55

namespace Lower6960.Stock6971Transfer.Saved55
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle55.price Lower6960.Stock6971RescueData.Middle55.price :=
  ⟨336, 3549, 105, 906, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle55.plan Lower6960.Stock6971RescueData.Middle55.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 30 30 :=
  ⟨Lower6960.Stock6971MainCases.Middle55.plan, Lower6960.Stock6971MainCases.Middle55.price, Lower6960.Stock6971MainCases.Middle55.valid, Lower6960.Stock6971MainCases.Middle55.priced, Lower6960.Stock6971MainCases.Middle55.sources,
   Lower6960.Stock6971RescueData.Middle55.plan, Lower6960.Stock6971RescueData.Middle55.price, Lower6960.Stock6971RescueData.Middle55.sources, Lower6960.Stock6971RescueData.Middle55.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved55

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockVariants7. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle56
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 20, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank115 2949, bank168 3916, bank130 10521, bank161 5142, bank212 8810, bank186 19684, bank175 25973, bank169 29097] i
  head := src2953
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15525, 123858, 573461, 1979012],
    ![25417/2, 364169/4, 413413, 1399489],
    ![54680/9, 396430/9, 413413, 1399489],
    ![29433/8, 428181/16, 646282/3, 687492],
    ![64334/25, 460599/25, 158046, 2223081/4],
    ![17323/9, 164849/12, 2225553/16, 6993909/16],
    ![18775/16, 556545/64, 503037/5, 8144136/25],
    ![89110/121, 651785/121, 422098/7, 1352949/7],
    ![89110/121, 651785/121, 116003/2, 1352949/7],
    ![63754/121, 4778, 770661/16, 191844],
    ![63754/121, 224030/49, 751995/16, 8696601/64],
    ![63754/121, 224030/49, 751995/16, 126736],
    ![33463/82, 224030/49, 751995/16, 126736],
    ![33463/82, 6616716/1681, 7437933/196, 2937796/25],
    ![33463/82, 19337563/5476, 5616375/169, 77616100/729],
    ![481425/1369, 19337563/5476, 5616375/169, 77616100/729],
    ![929061/2738, 19337563/5476, 5616375/169, 77616100/729],
    ![459151/1369, 19337563/5476, 5616375/169, 77616100/729]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 31 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4407, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2953⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_20_115_2949
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_130_10521
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_175_25973
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [240469561, 310156179, 310344758, 309746105, 309388479, 309969212, 308245210, 133093846, 133435236, 133260852, 103399239, 55340171, 55000000, 74334961, 92600980, 110386955, 128473971, 229029350], [1528899, 1140115, 1139148, 1142216, 1144048, 1141073, 1149906, 2925841, 2918344, 2922173, 3817037, 7307074, 7355627, 5389840, 4290747, 3570058, 3031270, 1623102],
  ![121573359567000, 1613321482900, 206126415000, 6411036940], 131012570581478025⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 11, 20, 20, 15, 12, 10, 9, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle56

namespace Lower6960.Stock6971RescueData.Middle56
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,31⟩
  bank i := ![bank156 4098, bank195 4972, bank192 5133, bank193 5173, bank204 6326, bank222 7351, bank237 10645, bank249 16307, bank310 29777, bank368 62058, bank340 45806] i
  reserve i := ![0, 1, 2, 3, 6, 8, 16, 32, 65, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 31

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank156 4098
    · exact Checkpoint.Stock6971Ranks.rank195 4972
    · exact Checkpoint.Stock6971Ranks.rank192 5133
    · exact Checkpoint.Stock6971Ranks.rank193 5173
    · exact Checkpoint.Stock6971Ranks.rank204 6326
    · exact Checkpoint.Stock6971Ranks.rank222 7351
    · exact Checkpoint.Stock6971Ranks.rank237 10645
    · exact Checkpoint.Stock6971Ranks.rank249 16307
    · exact Checkpoint.Stock6971Ranks.rank310 29777
    · exact Checkpoint.Stock6971Ranks.rank368 62058
    · exact Checkpoint.Stock6971Ranks.rank340 45806
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2623⟩
    · exact ⟨_, cover2624⟩
    · exact ⟨_, cover2625⟩
    · exact ⟨_, cover2626⟩
    · exact ⟨_, cover2627⟩
    · exact ⟨_, cover2628⟩
    · exact ⟨_, cover2629⟩
    · exact ⟨_, cover2630⟩
    · exact ⟨_, cover2631⟩
    · exact ⟨_, cover2633⟩
    · exact ⟨_, cover2632⟩

def price : EarlyPrice := ⟨3, 31, 10, 70/100, 70/100, ![749734551078, 157475661383, 30782874668, 1986010572], 837727763689245⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle56

namespace Lower6960.Stock6971Transfer.Saved56
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle56.price Lower6960.Stock6971RescueData.Middle56.price :=
  ⟨335, 3531, 103, 901, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle56.plan Lower6960.Stock6971RescueData.Middle56.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 31 31 :=
  ⟨Lower6960.Stock6971MainCases.Middle56.plan, Lower6960.Stock6971MainCases.Middle56.price, Lower6960.Stock6971MainCases.Middle56.valid, Lower6960.Stock6971MainCases.Middle56.priced, Lower6960.Stock6971MainCases.Middle56.sources,
   Lower6960.Stock6971RescueData.Middle56.plan, Lower6960.Stock6971RescueData.Middle56.price, Lower6960.Stock6971RescueData.Middle56.sources, Lower6960.Stock6971RescueData.Middle56.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved56


namespace Lower6960.Stock6971MainCases.Middle57
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 20, 18, 21, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank58 2054, bank77 3883, bank82 2422, bank75 3842, bank104 2782, bank137 3019, bank144 3940, bank129 10859, bank161 5142, bank212 8810, bank183 20877, bank174 26788, bank169 29097] i
  head := src2954
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15088, 123475, 572406, 2048522],
    ![25417/2, 90589, 411355, 1399489],
    ![54680/9, 43830, 411355, 1399489],
    ![29433/8, 213037/8, 1929340/9, 679848],
    ![16211/9, 122734/9, 1118123/8, 3667257/8],
    ![24292/27, 199108/27, 452323/6, 4644025/16],
    ![73478/121, 721872/121, 3259742/49, 4644025/16],
    ![73478/121, 721872/121, 3259742/49, 2102735/9],
    ![73478/121, 654240/121, 2945384/49, 8951332/49],
    ![78398/147, 234838/49, 2331216/49, 8951332/49],
    ![78398/147, 234838/49, 2331216/49, 8951332/49],
    ![3719/7, 100178/21, 2304495/49, 8951332/49],
    ![3719/7, 100178/21, 2304495/49, 7739524/49],
    ![3719/7, 547603/121, 2304495/49, 6578401/49],
    ![3719/7, 219857/50, 5240200/121, 15523600/121],
    ![33263/82, 219857/50, 5240200/121, 15523600/121],
    ![33263/82, 6582024/1681, 3699685/98, 2937796/25],
    ![33263/82, 9619561/2738, 5616375/169, 77616100/729],
    ![954471/2738, 9619561/2738, 5616375/169, 77616100/729],
    ![462882/1369, 9619561/2738, 5616375/169, 77616100/729],
    ![459151/1369, 9619561/2738, 5616375/169, 77616100/729]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 8, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 32 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4358, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2954⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_20_77_3883
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_20_75_3842
    · exact Checkpoint.MidJoinStockFreeRows.free_18_104_2782
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_129_10859
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [237394474, 307788017, 308007106, 308049519, 308217248, 307803044, 311505554, 311291929, 155763541, 156718848, 156417023, 156572094, 156999023, 105414303, 71746476, 77178426, 91326416, 91934712, 118615190, 100000000, 219480072], [1554220, 1152248, 1151126, 1150908, 1150049, 1152171, 1133201, 1134295, 2474845, 2458937, 2463963, 2461381, 2454272, 3742945, 5595882, 5188710, 4355119, 4324397, 3307286, 3960723, 1701735],
  ![116504411819040, 1623683044308, 197532064800, 5180269920], 127673751022070675⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 7, 10, 15, 14, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle57

namespace Lower6960.Stock6971RescueData.Middle57
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,32⟩
  bank i := ![bank157 3926, bank196 4691, bank192 4971, bank193 5206, bank204 6109, bank222 7512, bank242 13133, bank310 28792, bank368 60047, bank340 44053, bank327 35169] i
  reserve i := ![0, 1, 2, 4, 6, 10, 25, 65, 145, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 32

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank157 3926
    · exact Checkpoint.Stock6971Ranks.rank196 4691
    · exact Checkpoint.Stock6971Ranks.rank192 4971
    · exact Checkpoint.Stock6971Ranks.rank193 5206
    · exact Checkpoint.Stock6971Ranks.rank204 6109
    · exact Checkpoint.Stock6971Ranks.rank222 7512
    · exact Checkpoint.Stock6971Ranks.rank242 13133
    · exact Checkpoint.Stock6971Ranks.rank310 28792
    · exact Checkpoint.Stock6971Ranks.rank368 60047
    · exact Checkpoint.Stock6971Ranks.rank340 44053
    · exact Checkpoint.Stock6971Ranks.rank327 35169
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2634⟩
    · exact ⟨_, cover2635⟩
    · exact ⟨_, cover2636⟩
    · exact ⟨_, cover2637⟩
    · exact ⟨_, cover2638⟩
    · exact ⟨_, cover2639⟩
    · exact ⟨_, cover2640⟩
    · exact ⟨_, cover2641⟩
    · exact ⟨_, cover2644⟩
    · exact ⟨_, cover2643⟩
    · exact ⟨_, cover2642⟩

def price : EarlyPrice := ⟨3, 32, 10, 70/100, 70/100, ![748840552629, 159427734750, 31775871036, 1986010572], 848008366480914⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle57

namespace Lower6960.Stock6971Transfer.Saved57
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle57.price Lower6960.Stock6971RescueData.Middle57.price :=
  ⟨335, 3513, 103, 901, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle57.plan Lower6960.Stock6971RescueData.Middle57.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 32 32 :=
  ⟨Lower6960.Stock6971MainCases.Middle57.plan, Lower6960.Stock6971MainCases.Middle57.price, Lower6960.Stock6971MainCases.Middle57.valid, Lower6960.Stock6971MainCases.Middle57.priced, Lower6960.Stock6971MainCases.Middle57.sources,
   Lower6960.Stock6971RescueData.Middle57.plan, Lower6960.Stock6971RescueData.Middle57.price, Lower6960.Stock6971RescueData.Middle57.sources, Lower6960.Stock6971RescueData.Middle57.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved57


namespace Lower6960.Stock6971MainCases.Middle58
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 20, 17, 21, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank58 2054, bank81 3885, bank82 2422, bank75 3842, bank99 2680, bank127 3031, bank144 3940, bank126 11206, bank161 5142, bank212 8810, bank183 20877, bank174 26788, bank169 29097] i
  head := src2955
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15089, 123282, 571348, 2042651],
    ![25417/2, 360617/4, 409381, 1399489],
    ![54680/9, 392590/9, 409381, 5582745/4],
    ![29433/8, 424053/16, 213358, 672516],
    ![16211/9, 54303/4, 2226141/16, 7255413/16],
    ![24292/27, 594833/81, 2702611/36, 4644025/16],
    ![73478/121, 65394/11, 3248415/49, 4644025/16],
    ![73478/121, 65394/11, 3248415/49, 931225/4],
    ![73478/121, 650950/121, 2930720/49, 8854794/49],
    ![235552/441, 702152/147, 4650333/98, 8854794/49],
    ![235552/441, 702152/147, 4650333/98, 8854794/49],
    ![3719/7, 99802/21, 4591271/98, 8854794/49],
    ![3719/7, 99802/21, 4591271/98, 160465],
    ![3719/7, 1074553/242, 4591271/98, 1866663/14],
    ![3719/7, 1312139/300, 5240200/121, 2547801/20],
    ![1355575/3362, 1312139/300, 5240200/121, 2547801/20],
    ![1355575/3362, 6548748/1681, 7362381/196, 2937796/25],
    ![1355575/3362, 19144699/5476, 86084915/2601, 26585937/250],
    ![954471/2738, 19144699/5476, 86084915/2601, 26585937/250],
    ![462882/1369, 19144699/5476, 86084915/2601, 26585937/250],
    ![459151/1369, 19144699/5476, 86084915/2601, 26585937/250]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 8, 0, 1, 10, 11, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 33 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4311, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2955⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_20_81_3885
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_20_75_3842
    · exact Checkpoint.MidJoinStockFreeRows.free_17_99_2680
    · exact Checkpoint.MidJoinStockFreeRows.free_21_127_3031
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [236393603, 305521052, 305348989, 305899360, 304640487, 306295994, 308929757, 308309384, 154553315, 155235980, 154986133, 155349518, 155188396, 107939685, 66625567, 77178426, 90929636, 91004130, 118510061, 100000000, 219300924], [1562462, 1163863, 1164745, 1161925, 1168375, 1159893, 1146398, 1149577, 2494997, 2483630, 2487790, 2481739, 2484422, 3655143, 6039597, 5188710, 4375158, 4371395, 3310229, 3960723, 1703210],
  ![116409316477680, 1623877150956, 197370831600, 5204105620], 126832790990378735⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 7, 10, 16, 14, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle58

namespace Lower6960.Stock6971RescueData.Middle58
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,33⟩
  bank i := ![bank155 3964, bank156 4034, bank193 4694, bank193 4857, bank193 5040, bank204 5924, bank222 7276, bank242 12721, bank311 27504, bank353 53719, bank377 72621] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 65, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 33

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank155 3964
    · exact Checkpoint.Stock6971Ranks.rank156 4034
    · exact Checkpoint.Stock6971Ranks.rank193 4694
    · exact Checkpoint.Stock6971Ranks.rank193 4857
    · exact Checkpoint.Stock6971Ranks.rank193 5040
    · exact Checkpoint.Stock6971Ranks.rank204 5924
    · exact Checkpoint.Stock6971Ranks.rank222 7276
    · exact Checkpoint.Stock6971Ranks.rank242 12721
    · exact Checkpoint.Stock6971Ranks.rank311 27504
    · exact Checkpoint.Stock6971Ranks.rank353 53719
    · exact Checkpoint.Stock6971Ranks.rank377 72621
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2645⟩
    · exact ⟨_, cover2646⟩
    · exact ⟨_, cover2647⟩
    · exact ⟨_, cover2648⟩
    · exact ⟨_, cover2649⟩
    · exact ⟨_, cover2650⟩
    · exact ⟨_, cover2651⟩
    · exact ⟨_, cover2652⟩
    · exact ⟨_, cover2653⟩
    · exact ⟨_, cover2654⟩
    · exact ⟨_, cover2655⟩

def price : EarlyPrice := ⟨3, 33, 10, 70/100, 70/100, ![933951230262, 196527206979, 39482109540, 2392877730], 916176056417525⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle58

namespace Lower6960.Stock6971Transfer.Saved58
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle58.price Lower6960.Stock6971RescueData.Middle58.price :=
  ⟨335, 3496, 94, 846, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle58.plan Lower6960.Stock6971RescueData.Middle58.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 33 33 :=
  ⟨Lower6960.Stock6971MainCases.Middle58.plan, Lower6960.Stock6971MainCases.Middle58.price, Lower6960.Stock6971MainCases.Middle58.valid, Lower6960.Stock6971MainCases.Middle58.priced, Lower6960.Stock6971MainCases.Middle58.sources,
   Lower6960.Stock6971RescueData.Middle58.plan, Lower6960.Stock6971RescueData.Middle58.price, Lower6960.Stock6971RescueData.Middle58.sources, Lower6960.Stock6971RescueData.Middle58.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved58


namespace Lower6960.Stock6971MainCases.Middle59
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 25, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank53 2196, bank42 2862, bank61 2044, bank69 3442, bank72 2320, bank95 2576, bank115 2949, bank92 3992, bank140 3403, bank130 10521, bank164 5088, bank212 8810, bank186 19684, bank174 26788, bank169 29097] i
  head := src2956
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15471, 123190, 567294, 1966906],
    ![25417/2, 358915/4, 407449, 1399489],
    ![54680/9, 130250/3, 407449, 5523175/4],
    ![29433/8, 422075/16, 1911298/9, 665340],
    ![5710/3, 80875/6, 1099545/8, 426500],
    ![18775/16, 548735/64, 2480111/25, 1576344/5],
    ![86808/121, 646280/121, 2906572/49, 4822416/25],
    ![73478/121, 646280/121, 2906572/49, 4822416/25],
    ![73478/121, 646280/121, 2906572/49, 1245380/7],
    ![73478/121, 1869740/361, 2478240/49, 1245380/7],
    ![73478/121, 1869740/361, 2478240/49, 1245380/7],
    ![73478/121, 1869740/361, 2478240/49, 1245380/7],
    ![73478/121, 1983610/441, 751995/16, 8696601/64],
    ![73478/121, 1983610/441, 751995/16, 8696601/64],
    ![73478/121, 1983610/441, 751995/16, 8696601/64],
    ![33463/82, 1983610/441, 751995/16, 8696601/64],
    ![33463/82, 159700/41, 1839249/49, 2876416/25],
    ![33463/82, 19052285/5476, 85674365/2601, 5260451/50],
    ![481425/1369, 19052285/5476, 85674365/2601, 5260451/50],
    ![462882/1369, 19052285/5476, 85674365/2601, 5260451/50],
    ![459151/1369, 19052285/5476, 85674365/2601, 5260451/50]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 34 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4265, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2956⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_18_69_3442
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_20_115_2949
    · exact Checkpoint.MidJoinStockFreeRows.free_23_92_3992
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_130_10521
    · exact Checkpoint.MidJoinStockFreeRows.free_41_164_5088
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [236584175, 304352756, 305081892, 305275379, 305617694, 305533518, 305018361, 304833414, 164085349, 163905416, 163881040, 164100723, 81970807, 54398749, 71911720, 79295524, 91517762, 91580920, 118406479, 100000000, 219103444], [1560893, 1169849, 1166113, 1165122, 1163368, 1163799, 1166439, 1167387, 2336272, 2339268, 2339674, 2336016, 4872421, 7441443, 5582728, 5042272, 4345455, 4342265, 3313129, 3960723, 1704836],
  ![116304490144080, 1624091739956, 197193099600, 5168774520], 126645534696652377⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 20, 15, 14, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle59

namespace Lower6960.Stock6971RescueData.Middle59
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,34⟩
  bank i := ![bank142 3427, bank156 3923, bank192 4710, bank193 4731, bank193 4897, bank204 6130, bank238 10274, bank268 17750, bank340 41306, bank377 70599, bank353 51955] i
  reserve i := ![0, 1, 2, 3, 4, 8, 20, 40, 110, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 34

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank142 3427
    · exact Checkpoint.Stock6971Ranks.rank156 3923
    · exact Checkpoint.Stock6971Ranks.rank192 4710
    · exact Checkpoint.Stock6971Ranks.rank193 4731
    · exact Checkpoint.Stock6971Ranks.rank193 4897
    · exact Checkpoint.Stock6971Ranks.rank204 6130
    · exact Checkpoint.Stock6971Ranks.rank238 10274
    · exact Checkpoint.Stock6971Ranks.rank268 17750
    · exact Checkpoint.Stock6971Ranks.rank340 41306
    · exact Checkpoint.Stock6971Ranks.rank377 70599
    · exact Checkpoint.Stock6971Ranks.rank353 51955
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2656⟩
    · exact ⟨_, cover2657⟩
    · exact ⟨_, cover2658⟩
    · exact ⟨_, cover2659⟩
    · exact ⟨_, cover2660⟩
    · exact ⟨_, cover2661⟩
    · exact ⟨_, cover2662⟩
    · exact ⟨_, cover2663⟩
    · exact ⟨_, cover2664⟩
    · exact ⟨_, cover2666⟩
    · exact ⟨_, cover2665⟩

def price : EarlyPrice := ⟨3, 34, 10, 65/100, 60/100, ![935460612462, 199191291401, 40678537660, 2392877730], 851606952724959⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle59

namespace Lower6960.Stock6971Transfer.Saved59
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle59.price Lower6960.Stock6971RescueData.Middle59.price :=
  ⟨335, 3479, 94, 849, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle59.plan Lower6960.Stock6971RescueData.Middle59.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 34 34 :=
  ⟨Lower6960.Stock6971MainCases.Middle59.plan, Lower6960.Stock6971MainCases.Middle59.price, Lower6960.Stock6971MainCases.Middle59.valid, Lower6960.Stock6971MainCases.Middle59.priced, Lower6960.Stock6971MainCases.Middle59.sources,
   Lower6960.Stock6971RescueData.Middle59.plan, Lower6960.Stock6971RescueData.Middle59.price, Lower6960.Stock6971RescueData.Middle59.sources, Lower6960.Stock6971RescueData.Middle59.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved59


namespace Lower6960.Stock6971MainCases.Middle60
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank53 2196, bank42 2862, bank61 2044, bank69 3442, bank72 2320, bank95 2576, bank112 2964, bank138 3222, bank144 3940, bank126 11206, bank164 5088, bank214 8650, bank183 20877, bank174 26788, bank169 29097] i
  head := src2957
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 123168, 566427, 1955937],
    ![25417/2, 178625/2, 405559, 1399489],
    ![54680/9, 129650/3, 405559, 1366225],
    ![29433/8, 105035/4, 1902568/9, 658320],
    ![5710/3, 40250/3, 273615/2, 422000],
    ![18775/16, 136565/16, 2468996/25, 1559712/5],
    ![86808/121, 643400/121, 2893792/49, 4822416/25],
    ![73478/121, 643400/121, 2893792/49, 4822416/25],
    ![73478/121, 643400/121, 2893792/49, 1232240/7],
    ![73478/121, 1862360/361, 2478240/49, 1232240/7],
    ![73478/121, 1862360/361, 2478240/49, 1232240/7],
    ![73478/121, 1862360/361, 2478240/49, 1232240/7],
    ![73478/121, 1961480/441, 187473/4, 549081/4],
    ![73478/121, 1961480/441, 187473/4, 549081/4],
    ![73478/121, 21643/5, 5240200/121, 124701],
    ![1355575/3362, 21643/5, 5240200/121, 124701],
    ![1355575/3362, 6515120/1681, 1830204/49, 2876416/25],
    ![1355575/3362, 4759335/1369, 85648780/2601, 511042/5],
    ![954471/2738, 4759335/1369, 85648780/2601, 511042/5],
    ![462882/1369, 4759335/1369, 85648780/2601, 511042/5],
    ![459151/1369, 4759335/1369, 85648780/2601, 511042/5]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 11, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 35 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4220, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2957⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_18_69_3442
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_20_112_2964
    · exact Checkpoint.MidJoinStockFreeRows.free_23_138_3222
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_164_5088
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [236837206, 305130587, 303980832, 303996140, 304332651, 303611047, 304023379, 304833414, 162801398, 162822377, 162678016, 162772102, 81615105, 81625947, 65406030, 78780736, 92893096, 92791505, 118258233, 100000000, 219085628], [1558809, 1165864, 1171755, 1171676, 1169952, 1173650, 1171537, 1167387, 2357652, 2357302, 2359706, 2358140, 4893575, 4892930, 6152118, 5077880, 4275994, 4281125, 3317280, 3960723, 1704983],
  ![116295033054960, 1624110731932, 197177065200, 5092256330], 126592072612399419⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 17, 14, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle60

namespace Lower6960.Stock6971RescueData.Middle60
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,35⟩
  bank i := ![bank142 3334, bank157 3783, bank157 3944, bank192 4752, bank194 4715, bank204 5957, bank228 8621, bank250 14231, bank301 23602, bank353 50444, bank366 62224] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 32, 65, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 35

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank142 3334
    · exact Checkpoint.Stock6971Ranks.rank157 3783
    · exact Checkpoint.Stock6971Ranks.rank157 3944
    · exact Checkpoint.Stock6971Ranks.rank192 4752
    · exact Checkpoint.Stock6971Ranks.rank194 4715
    · exact Checkpoint.Stock6971Ranks.rank204 5957
    · exact Checkpoint.Stock6971Ranks.rank228 8621
    · exact Checkpoint.Stock6971Ranks.rank250 14231
    · exact Checkpoint.Stock6971Ranks.rank301 23602
    · exact Checkpoint.Stock6971Ranks.rank353 50444
    · exact Checkpoint.Stock6971Ranks.rank366 62224
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2667⟩
    · exact ⟨_, cover2668⟩
    · exact ⟨_, cover2669⟩
    · exact ⟨_, cover2670⟩
    · exact ⟨_, cover2671⟩
    · exact ⟨_, cover2672⟩
    · exact ⟨_, cover2673⟩
    · exact ⟨_, cover2674⟩
    · exact ⟨_, cover2675⟩
    · exact ⟨_, cover2676⟩
    · exact ⟨_, cover2677⟩

def price : EarlyPrice := ⟨3, 35, 10, 65/100, 60/100, ![848738720096, 170741976284, 35668741210, 2038232985], 757400424397359⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle60

namespace Lower6960.Stock6971Transfer.Saved60
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle60.price Lower6960.Stock6971RescueData.Middle60.price :=
  ⟨335, 3476, 87, 804, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle60.plan Lower6960.Stock6971RescueData.Middle60.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 35 35 :=
  ⟨Lower6960.Stock6971MainCases.Middle60.plan, Lower6960.Stock6971MainCases.Middle60.price, Lower6960.Stock6971MainCases.Middle60.valid, Lower6960.Stock6971MainCases.Middle60.priced, Lower6960.Stock6971MainCases.Middle60.sources,
   Lower6960.Stock6971RescueData.Middle60.plan, Lower6960.Stock6971RescueData.Middle60.price, Lower6960.Stock6971RescueData.Middle60.sources, Lower6960.Stock6971RescueData.Middle60.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved60


namespace Lower6960.Stock6971MainCases.Middle61
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 14, 20, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank65 2772, bank88 2372, bank87 3502, bank127 3031, bank130 10521, bank166 5048, bank199 7608, bank181 21723, bank214 8650, bank170 28384] i
  head := src2958
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15875, 123153, 567583, 1928042],
    ![25417/2, 177811/2, 403711, 1399489],
    ![54680/9, 387190/9, 403711, 1351980],
    ![29433/8, 52281/2, 210448, 651456],
    ![64334/25, 449742/25, 158046, 2223081/4],
    ![17323/9, 80461/6, 543279/4, 414207],
    ![18775/16, 16995/2, 2458128/25, 7717248/25],
    ![89110/121, 636770/121, 412396/7, 4618201/25],
    ![89110/121, 636770/121, 412396/7, 4618201/25],
    ![89110/121, 636770/121, 412396/7, 4618201/25],
    ![27452/49, 220098/49, 311828/7, 29248704/169],
    ![27452/49, 1058083/242, 311828/7, 904104/7],
    ![33463/82, 1058083/242, 311828/7, 904104/7],
    ![33463/82, 6522880/1681, 1828256/49, 25482304/225],
    ![33463/82, 1572160/441, 3986190/121, 190626048/1849],
    ![474397/1369, 1572160/441, 3986190/121, 190626048/1849],
    ![474397/1369, 4736543/1369, 85243144/2601, 2528568/25],
    ![920087/2738, 4736543/1369, 85243144/2601, 2528568/25]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 0, 3, 26, 27, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 36 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4176, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2958⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_31_1491
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_14_88_2372
    · exact Checkpoint.MidJoinStockFreeRows.free_20_87_3502
    · exact Checkpoint.MidJoinStockFreeRows.free_21_127_3031
    · exact Checkpoint.MidJoinStockFreeRows.free_41_130_10521
    · exact Checkpoint.MidJoinStockFreeRows.free_41_166_5048
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [236921216, 303976140, 303857172, 302531021, 303138924, 303940900, 302715267, 162056251, 162133770, 161874340, 161614392, 75075630, 75510088, 78840451, 84108694, 91758567, 126053357, 228729603], [1558117, 1171779, 1172388, 1179183, 1176069, 1171959, 1178239, 2370060, 2368769, 2373089, 2377418, 5334159, 5304107, 5073749, 4745279, 4333293, 3099039, 1625571],
  ![121414247864460, 1613646646692, 205856642700, 5644353260], 128235146123839522⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 14, 14, 14, 13, 12, 9, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle61

namespace Lower6960.Stock6971RescueData.Middle61
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,36⟩
  bank i := ![bank142 3254, bank156 3743, bank156 3894, bank156 4067, bank193 4993, bank204 5808, bank228 8407, bank249 15460, bank324 36500, bank353 49136] i
  reserve i := ![0, 1, 2, 3, 6, 8, 16, 40, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 36

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank142 3254
    · exact Checkpoint.Stock6971Ranks.rank156 3743
    · exact Checkpoint.Stock6971Ranks.rank156 3894
    · exact Checkpoint.Stock6971Ranks.rank156 4067
    · exact Checkpoint.Stock6971Ranks.rank193 4993
    · exact Checkpoint.Stock6971Ranks.rank204 5808
    · exact Checkpoint.Stock6971Ranks.rank228 8407
    · exact Checkpoint.Stock6971Ranks.rank249 15460
    · exact Checkpoint.Stock6971Ranks.rank324 36500
    · exact Checkpoint.Stock6971Ranks.rank353 49136
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2678⟩
    · exact ⟨_, cover2679⟩
    · exact ⟨_, cover2680⟩
    · exact ⟨_, cover2681⟩
    · exact ⟨_, cover2682⟩
    · exact ⟨_, cover2683⟩
    · exact ⟨_, cover2684⟩
    · exact ⟨_, cover2685⟩
    · exact ⟨_, cover2686⟩
    · exact ⟨_, cover2687⟩

def price : EarlyPrice := ⟨3, 36, 9, 65/100, 70/100, ![689366729584, 143619990587, 29715050742, 1650851802], 679095974707771⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle61

namespace Lower6960.Stock6971Transfer.Saved61
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle61.price Lower6960.Stock6971RescueData.Middle61.price :=
  ⟨336, 3459, 86, 806, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle61.plan Lower6960.Stock6971RescueData.Middle61.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 36 36 :=
  ⟨Lower6960.Stock6971MainCases.Middle61.plan, Lower6960.Stock6971MainCases.Middle61.price, Lower6960.Stock6971MainCases.Middle61.valid, Lower6960.Stock6971MainCases.Middle61.priced, Lower6960.Stock6971MainCases.Middle61.sources,
   Lower6960.Stock6971RescueData.Middle61.plan, Lower6960.Stock6971RescueData.Middle61.price, Lower6960.Stock6971RescueData.Middle61.sources, Lower6960.Stock6971RescueData.Middle61.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved61


namespace Lower6960.Stock6971MainCases.Middle62
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 14, 20, 21, 30, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank65 2772, bank88 2372, bank87 3502, bank127 3031, bank94 7943, bank165 5082, bank190 17912, bank214 8650, bank176 24684, bank169 29097] i
  head := src2959
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15875, 122981, 566809, 1922151],
    ![25417/2, 354031/4, 401905, 1399489],
    ![54680/9, 42830, 401905, 5352235/4],
    ![29433/8, 416399/16, 1885690/9, 644748],
    ![64334/25, 447721/25, 158046, 2223081/4],
    ![17323/9, 53397/4, 2163355/16, 6559071/16],
    ![18775/16, 541475/64, 2447507/25, 7637784/25],
    ![89110/121, 633975/121, 410590/7, 4618201/25],
    ![89110/121, 633975/121, 410590/7, 4618201/25],
    ![89110/121, 633975/121, 410590/7, 4618201/25],
    ![27452/49, 219238/49, 2174239/49, 28947532/169],
    ![27452/49, 1052837/242, 2174239/49, 1789589/14],
    ![22029/50, 1052837/242, 2174239/49, 1789589/14],
    ![22029/50, 6464584/1681, 1811559/49, 2869636/25],
    ![489643/1369, 6464584/1681, 1811559/49, 2869636/25],
    ![489643/1369, 4714269/1369, 84846727/2601, 5005063/50],
    ![466774/1369, 4714269/1369, 84846727/2601, 5005063/50],
    ![459151/1369, 4714269/1369, 84846727/2601, 5005063/50]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 8, 1, 0, 0, 0, 0, 1, 14, 14, 3, 0, 0, 0, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 37 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4133, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2959⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_31_1491
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_14_88_2372
    · exact Checkpoint.MidJoinStockFreeRows.free_20_87_3502
    · exact Checkpoint.MidJoinStockFreeRows.free_21_127_3031
    · exact Checkpoint.MidJoinStockFreeRows.free_30_94_7943
    · exact Checkpoint.MidJoinStockFreeRows.free_41_165_5082
    · exact Checkpoint.MidJoinStockFreeRows.free_76_190_17912
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_176_24684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [236003467, 302486800, 300750102, 300679872, 302436629, 300771346, 301650577, 162885923, 162947141, 162938890, 162879889, 98121618, 81911160, 72947110, 90896204, 89570888, 154346688, 218699996], [1565674, 1179410, 1188308, 1188668, 1179667, 1188199, 1183694, 2356244, 2355225, 2355362, 2356345, 4040122, 4875968, 5500312, 4376846, 4443780, 2498438, 1708158],
  ![116090331876720, 1624529139124, 196829996400, 6542439120], 125751512974191384⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 11, 13, 15, 12, 12, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle62

namespace Lower6960.Stock6971RescueData.Middle62
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,37⟩
  bank i := ![bank142 3183, bank142 3342, bank156 3808, bank156 3967, bank156 4149, bank193 4872, bank204 6014, bank234 10320, bank310 28530, bank365 59997, bank375 74971] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 85, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 37

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank142 3183
    · exact Checkpoint.Stock6971Ranks.rank142 3342
    · exact Checkpoint.Stock6971Ranks.rank156 3808
    · exact Checkpoint.Stock6971Ranks.rank156 3967
    · exact Checkpoint.Stock6971Ranks.rank156 4149
    · exact Checkpoint.Stock6971Ranks.rank193 4872
    · exact Checkpoint.Stock6971Ranks.rank204 6014
    · exact Checkpoint.Stock6971Ranks.rank234 10320
    · exact Checkpoint.Stock6971Ranks.rank310 28530
    · exact Checkpoint.Stock6971Ranks.rank365 59997
    · exact Checkpoint.Stock6971Ranks.rank375 74971
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2688⟩
    · exact ⟨_, cover2689⟩
    · exact ⟨_, cover2690⟩
    · exact ⟨_, cover2691⟩
    · exact ⟨_, cover2692⟩
    · exact ⟨_, cover2693⟩
    · exact ⟨_, cover2694⟩
    · exact ⟨_, cover2695⟩
    · exact ⟨_, cover2696⟩
    · exact ⟨_, cover2697⟩
    · exact ⟨_, cover2698⟩

def price : EarlyPrice := ⟨3, 37, 10, 65/100, 70/100, ![1081043209935, 215290479099, 44267818950, 2392877730], 827871764174221⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle62

namespace Lower6960.Stock6971Transfer.Saved62
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle62.price Lower6960.Stock6971RescueData.Middle62.price :=
  ⟨335, 3443, 81, 766, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle62.plan Lower6960.Stock6971RescueData.Middle62.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 37 37 :=
  ⟨Lower6960.Stock6971MainCases.Middle62.plan, Lower6960.Stock6971MainCases.Middle62.price, Lower6960.Stock6971MainCases.Middle62.valid, Lower6960.Stock6971MainCases.Middle62.priced, Lower6960.Stock6971MainCases.Middle62.sources,
   Lower6960.Stock6971RescueData.Middle62.plan, Lower6960.Stock6971RescueData.Middle62.price, Lower6960.Stock6971RescueData.Middle62.sources, Lower6960.Stock6971RescueData.Middle62.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved62


namespace Lower6960.Stock6971MainCases.Middle63
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 14, 13, 18, 17, 21, 20, 25, 41, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank64 2688, bank72 2320, bank76 3214, bank97 2697, bank116 3050, bank86 3512, bank140 3403, bank166 5048, bank191 17509, bank214 8650, bank174 26788] i
  head := src2960
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15869, 122242, 563116, 1905429],
    ![25417/2, 176257/2, 400183, 1399489],
    ![54680/9, 383830/9, 400183, 1324785],
    ![29433/8, 103659/4, 625912/3, 638352],
    ![64334/25, 445794/25, 158046, 2223081/4],
    ![17323/9, 79747/6, 134628, 1623501/4],
    ![18775/16, 134805/16, 487476/5, 7562016/25],
    ![89110/121, 631310/121, 408868/7, 4618201/25],
    ![89110/121, 631310/121, 408868/7, 4618201/25],
    ![89110/121, 631310/121, 408868/7, 4618201/25],
    ![230520/361, 1788400/361, 2423356/49, 547987/3],
    ![230520/361, 1788400/361, 2423356/49, 306559/2],
    ![230520/361, 520503/121, 2249404/49, 6240300/49],
    ![246184/441, 520503/121, 2169940/49, 6240300/49],
    ![246184/441, 520503/121, 2169940/49, 6240300/49],
    ![246184/441, 6460720/1681, 1811078/49, 25482304/225],
    ![491589/1369, 6460720/1681, 1811078/49, 25482304/225],
    ![491589/1369, 4693031/1369, 84468748/2601, 2477706/25],
    ![462882/1369, 4693031/1369, 84468748/2601, 2477706/25]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 7, 0, 0, 0, 0, 0, 0, 1, 14, 14, 3, 0, 0, 0, 0, 3, 26, 27, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 38 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4092, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2960⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_31_1491
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_14_64_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_18_76_3214
    · exact Checkpoint.MidJoinStockFreeRows.free_17_97_2697
    · exact Checkpoint.MidJoinStockFreeRows.free_21_116_3050
    · exact Checkpoint.MidJoinStockFreeRows.free_20_86_3512
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_166_5048
    · exact Checkpoint.MidJoinStockFreeRows.free_76_191_17509
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [234255352, 300201069, 299878460, 300022359, 299959754, 299907905, 299739632, 150219189, 150146358, 150169921, 150448250, 150344926, 48388627, 62568867, 81353410, 76169559, 94190277, 82022546, 219964929], [1580069, 1191121, 1192774, 1192037, 1192357, 1192623, 1193485, 2567168, 2568381, 2567989, 2563354, 2565075, 8388987, 6443369, 4909138, 5258492, 4210481, 4869344, 1697742],
  ![116761783611780, 1623156812076, 197968436100, 6254803030], 125243792665256142⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 7, 22, 17, 13, 14, 12, 13, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle63

namespace Lower6960.Stock6971RescueData.Middle63
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,38⟩
  bank i := ![bank134 2895, bank142 3267, bank155 3983, bank156 4047, bank193 4765, bank205 5782, bank223 7305, bank243 12145, bank310 27871, bank339 42747, bank366 57601] i
  reserve i := ![0, 1, 3, 4, 6, 10, 16, 32, 85, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 38

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank134 2895
    · exact Checkpoint.Stock6971Ranks.rank142 3267
    · exact Checkpoint.Stock6971Ranks.rank155 3983
    · exact Checkpoint.Stock6971Ranks.rank156 4047
    · exact Checkpoint.Stock6971Ranks.rank193 4765
    · exact Checkpoint.Stock6971Ranks.rank205 5782
    · exact Checkpoint.Stock6971Ranks.rank223 7305
    · exact Checkpoint.Stock6971Ranks.rank243 12145
    · exact Checkpoint.Stock6971Ranks.rank310 27871
    · exact Checkpoint.Stock6971Ranks.rank339 42747
    · exact Checkpoint.Stock6971Ranks.rank366 57601
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2699⟩
    · exact ⟨_, cover2700⟩
    · exact ⟨_, cover2701⟩
    · exact ⟨_, cover2702⟩
    · exact ⟨_, cover2703⟩
    · exact ⟨_, cover2704⟩
    · exact ⟨_, cover2705⟩
    · exact ⟨_, cover2706⟩
    · exact ⟨_, cover2707⟩
    · exact ⟨_, cover2708⟩
    · exact ⟨_, cover2709⟩

def price : EarlyPrice := ⟨3, 38, 10, 65/100, 60/100, ![853024786801, 177616525201, 38726060615, 2038232985], 687017041513024⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle63

namespace Lower6960.Stock6971Transfer.Saved63
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle63.price Lower6960.Stock6971RescueData.Middle63.price :=
  ⟨338, 3428, 79, 760, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle63.plan Lower6960.Stock6971RescueData.Middle63.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 38 38 :=
  ⟨Lower6960.Stock6971MainCases.Middle63.plan, Lower6960.Stock6971MainCases.Middle63.price, Lower6960.Stock6971MainCases.Middle63.valid, Lower6960.Stock6971MainCases.Middle63.priced, Lower6960.Stock6971MainCases.Middle63.sources,
   Lower6960.Stock6971RescueData.Middle63.plan, Lower6960.Stock6971RescueData.Middle63.price, Lower6960.Stock6971RescueData.Middle63.sources, Lower6960.Stock6971RescueData.Middle63.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved63

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockVariants8. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle64
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 21, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank53 2196, bank42 2862, bank61 2044, bank69 3442, bank72 2320, bank95 2576, bank113 3080, bank138 3222, bank144 3940, bank131 10228, bank164 5088, bank214 8650, bank186 19684, bank174 26788, bank169 29097] i
  head := src2961
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 122490, 563332, 1934601],
    ![25417/2, 175517/2, 398503, 1399489],
    ![54680/9, 42470, 398503, 1311835],
    ![29433/8, 103229/4, 1869976/9, 632112],
    ![5710/3, 39550/3, 268869/2, 405200],
    ![18775/16, 134255/16, 97100, 7488096/25],
    ![86808/121, 632648/121, 2846080/49, 4822416/25],
    ![73478/121, 632648/121, 2846080/49, 4822416/25],
    ![73478/121, 632648/121, 2846080/49, 1183184/7],
    ![73478/121, 1834808/361, 2478240/49, 1183184/7],
    ![73478/121, 1834808/361, 2478240/49, 1183184/7],
    ![73478/121, 1834808/361, 2478240/49, 1183184/7],
    ![73478/121, 515864/121, 2214036/49, 891440/7],
    ![73478/121, 515864/121, 2214036/49, 891440/7],
    ![73478/121, 106129/25, 860439/20, 598683/5],
    ![688141/1681, 106129/25, 860439/20, 598683/5],
    ![688141/1681, 6393488/1681, 1796436/49, 27488768/243],
    ![688141/1681, 4672311/1369, 84099988/2601, 2453486/25],
    ![481425/1369, 4672311/1369, 84099988/2601, 2453486/25],
    ![462882/1369, 4672311/1369, 84099988/2601, 2453486/25],
    ![459151/1369, 4672311/1369, 84099988/2601, 2453486/25]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 1, 11, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 39 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4052, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2961⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_18_69_3442
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_23_138_3222
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_131_10228
    · exact Checkpoint.MidJoinStockFreeRows.free_41_164_5088
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [233259588, 298615597, 299924480, 298793822, 299785168, 298196344, 299827350, 303870521, 162037606, 162055162, 162159585, 162182314, 84853257, 84803697, 70449002, 70728502, 92038513, 92040086, 116816775, 100000000, 218340958], [1588269, 1199244, 1192538, 1198331, 1193252, 1201393, 1193036, 1172320, 2370370, 2370078, 2368339, 2367961, 4700999, 4703947, 5699160, 5676912, 4319154, 4319075, 3357636, 3960723, 1711115],
  ![115899747325560, 1624918631432, 196506862200, 5137491800], 123971665519418240⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 15, 15, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle64

namespace Lower6960.Stock6971RescueData.Middle64
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,39⟩
  bank i := ![bank135 2805, bank142 3201, bank142 3360, bank156 3802, bank156 3957, bank194 4926, bank234 9877, bank324 33865, bank376 70155, bank365 57381, bank338 42461] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 110, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 39

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank135 2805
    · exact Checkpoint.Stock6971Ranks.rank142 3201
    · exact Checkpoint.Stock6971Ranks.rank142 3360
    · exact Checkpoint.Stock6971Ranks.rank156 3802
    · exact Checkpoint.Stock6971Ranks.rank156 3957
    · exact Checkpoint.Stock6971Ranks.rank194 4926
    · exact Checkpoint.Stock6971Ranks.rank234 9877
    · exact Checkpoint.Stock6971Ranks.rank324 33865
    · exact Checkpoint.Stock6971Ranks.rank376 70155
    · exact Checkpoint.Stock6971Ranks.rank365 57381
    · exact Checkpoint.Stock6971Ranks.rank338 42461
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2710⟩
    · exact ⟨_, cover2711⟩
    · exact ⟨_, cover2712⟩
    · exact ⟨_, cover2713⟩
    · exact ⟨_, cover2714⟩
    · exact ⟨_, cover2715⟩
    · exact ⟨_, cover2716⟩
    · exact ⟨_, cover2717⟩
    · exact ⟨_, cover2720⟩
    · exact ⟨_, cover2719⟩
    · exact ⟨_, cover2718⟩

def price : EarlyPrice := ⟨3, 39, 10, 65/100, 60/100, ![1066279951980, 218799438013, 47876585400, 2455232850], 806784441593452⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle64

namespace Lower6960.Stock6971Transfer.Saved64
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle64.price Lower6960.Stock6971RescueData.Middle64.price :=
  ⟨335, 3412, 78, 758, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle64.plan Lower6960.Stock6971RescueData.Middle64.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 39 39 :=
  ⟨Lower6960.Stock6971MainCases.Middle64.plan, Lower6960.Stock6971MainCases.Middle64.price, Lower6960.Stock6971MainCases.Middle64.valid, Lower6960.Stock6971MainCases.Middle64.priced, Lower6960.Stock6971MainCases.Middle64.sources,
   Lower6960.Stock6971RescueData.Middle64.plan, Lower6960.Stock6971RescueData.Middle64.price, Lower6960.Stock6971RescueData.Middle64.sources, Lower6960.Stock6971RescueData.Middle64.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved64


namespace Lower6960.Stock6971MainCases.Middle65
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 12, 14, 18, 21, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank53 2196, bank42 2862, bank58 2054, bank69 3442, bank71 2198, bank88 2372, bank105 2759, bank137 3019, bank144 3940, bank131 10228, bank165 5082, bank214 8650, bank186 19684, bank174 26788, bank169 29097] i
  head := src2962
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 122456, 563200, 1931722],
    ![25417/2, 349591/4, 397488, 1399489],
    ![54680/9, 126890/3, 397488, 5196835/4],
    ![29433/8, 411239/16, 1862410/9, 626028],
    ![5710/3, 78775/6, 1071069/8, 401300],
    ![18775/16, 534875/64, 2417867/25, 7416024/25],
    ![86808/121, 630152/121, 2835004/49, 4822416/25],
    ![73478/121, 630152/121, 2835004/49, 4822416/25],
    ![73478/121, 630090/121, 2835004/49, 4218916/25],
    ![73478/121, 1828412/361, 2478240/49, 4218916/25],
    ![73478/121, 1828412/361, 2478240/49, 4218916/25],
    ![73478/121, 1828412/361, 2478240/49, 4218916/25],
    ![73478/121, 1796842/361, 2478240/49, 11071867/72],
    ![73478/121, 525523/121, 2309039/49, 12115247/98],
    ![73478/121, 422579/100, 685239/16, 2371683/20],
    ![688141/1681, 422579/100, 685239/16, 2371683/20],
    ![688141/1681, 6377224/1681, 1787439/49, 27192088/243],
    ![688141/1681, 4652109/1369, 83740447/2601, 4859743/50],
    ![481425/1369, 4652109/1369, 83740447/2601, 4859743/50],
    ![462882/1369, 4652109/1369, 83740447/2601, 4859743/50],
    ![459151/1369, 4652109/1369, 83740447/2601, 4859743/50]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 8, 8, 0, 1, 11, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 40 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4013, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2962⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_18_69_3442
    · exact Checkpoint.MidJoinStockFreeRows.free_12_71_2198
    · exact Checkpoint.MidJoinStockFreeRows.free_14_88_2372
    · exact Checkpoint.MidJoinStockFreeRows.free_18_105_2759
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_131_10228
    · exact Checkpoint.MidJoinStockFreeRows.free_41_165_5082
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [232603054, 297686968, 296729157, 298152266, 298738484, 297045943, 297534484, 301544676, 161410202, 161256956, 161425347, 161464292, 161493506, 94565103, 67841949, 67884706, 91459820, 91556563, 116473848, 100000000, 218168088], [1593675, 1204002, 1208910, 1201618, 1198615, 1207287, 1204784, 1184237, 2380818, 2383370, 2380566, 2379917, 2379431, 4191551, 5929197, 5925316, 4348381, 4343495, 3367237, 3960723, 1712538],
  ![115807984472160, 1625106283212, 196351279200, 5172255270], 123397961215222105⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 7, 12, 16, 16, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle65

namespace Lower6960.Stock6971RescueData.Middle65
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,40⟩
  bank i := ![bank134 2773, bank143 3101, bank143 3245, bank155 3825, bank157 3831, bank193 4885, bank204 6141, bank228 8326, bank243 12984, bank338 41488, bank352 51596] i
  reserve i := ![0, 1, 2, 3, 4, 8, 13, 20, 40, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 40

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank134 2773
    · exact Checkpoint.Stock6971Ranks.rank143 3101
    · exact Checkpoint.Stock6971Ranks.rank143 3245
    · exact Checkpoint.Stock6971Ranks.rank155 3825
    · exact Checkpoint.Stock6971Ranks.rank157 3831
    · exact Checkpoint.Stock6971Ranks.rank193 4885
    · exact Checkpoint.Stock6971Ranks.rank204 6141
    · exact Checkpoint.Stock6971Ranks.rank228 8326
    · exact Checkpoint.Stock6971Ranks.rank243 12984
    · exact Checkpoint.Stock6971Ranks.rank338 41488
    · exact Checkpoint.Stock6971Ranks.rank352 51596
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2721⟩
    · exact ⟨_, cover2722⟩
    · exact ⟨_, cover2723⟩
    · exact ⟨_, cover2724⟩
    · exact ⟨_, cover2725⟩
    · exact ⟨_, cover2726⟩
    · exact ⟨_, cover2727⟩
    · exact ⟨_, cover2728⟩
    · exact ⟨_, cover2729⟩
    · exact ⟨_, cover2730⟩
    · exact ⟨_, cover2731⟩

def price : EarlyPrice := ⟨3, 40, 10, 65/100, 60/100, ![804311056672, 156335654412, 33889685968, 1694500386], 634567814301019⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle65

namespace Lower6960.Stock6971Transfer.Saved65
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle65.price Lower6960.Stock6971RescueData.Middle65.price :=
  ⟨335, 3398, 73, 725, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle65.plan Lower6960.Stock6971RescueData.Middle65.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 3 40 40 :=
  ⟨Lower6960.Stock6971MainCases.Middle65.plan, Lower6960.Stock6971MainCases.Middle65.price, Lower6960.Stock6971MainCases.Middle65.valid, Lower6960.Stock6971MainCases.Middle65.priced, Lower6960.Stock6971MainCases.Middle65.sources,
   Lower6960.Stock6971RescueData.Middle65.plan, Lower6960.Stock6971RescueData.Middle65.price, Lower6960.Stock6971RescueData.Middle65.sources, Lower6960.Stock6971RescueData.Middle65.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved65


namespace Lower6960.Stock6971MainCases.Middle66
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 14, 18, 21, 21, 41, 30, 41, 76, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank30 1501, bank40 1714, bank54 2149, bank68 2518, bank90 2925, bank84 3942, bank127 3031, bank152 5208, bank168 3916, bank125 11583, bank188 18578, bank212 8810, bank177 24344, bank173 27639, bank169 29097] i
  head := src3042
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15672, 124380, 574343, 1977905],
    ![25417/2, 183879/2, 417487, 1399489],
    ![54680/9, 400310/9, 417487, 1399489],
    ![29433/8, 27022, 1957664/9, 702624],
    ![63824/25, 466858/25, 313709/2, 2253001/4],
    ![72196/49, 530092/49, 2390656/25, 2937796/9],
    ![89110/121, 658090/121, 426172/7, 1382728/7],
    ![89110/121, 658090/121, 426172/7, 1382728/7],
    ![254616/361, 96908/19, 2433600/49, 8555625/49],
    ![63754/121, 707992/147, 770661/16, 8555625/49],
    ![63754/121, 1098099/242, 770661/16, 975116/7],
    ![63754/121, 6658208/1681, 1871038/49, 3013696/25],
    ![63754/121, 6658208/1681, 1871038/49, 3013696/25],
    ![675632/1681, 6658208/1681, 1871038/49, 3013696/25],
    ![486507/1369, 6658208/1681, 1871038/49, 3013696/25],
    ![486507/1369, 4883109/1369, 5616375/169, 277761680/2601],
    ![935333/2738, 4883109/1369, 5616375/169, 277761680/2601],
    ![461692/1369, 4883109/1369, 5616375/169, 277761680/2601],
    ![459151/1369, 4883109/1369, 5616375/169, 277761680/2601]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 6, 0, 1, 7, 0, 0, 0, 0, 8, 0, 1, 14, 14, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 26 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4504, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3042⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_30_1501
    · exact Checkpoint.MidJoinStockFreeRows.free_6_40_1714
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_14_68_2518
    · exact Checkpoint.MidJoinStockFreeRows.free_18_90_2925
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_21_127_3031
    · exact Checkpoint.MidJoinStockFreeRows.free_41_152_5208
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_125_11583
    · exact Checkpoint.MidJoinStockFreeRows.free_76_188_18578
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_177_24344
    · exact Checkpoint.MidJoinStockFreeRows.free_76_173_27639
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [243101758, 312321291, 310582973, 311818578, 310880062, 310226033, 149404041, 149310446, 149307550, 149399334, 78104594, 93450520, 60294637, 74802382, 93468242, 89644934, 125725896, 130251388, 229106458], [1507224, 1129021, 1137928, 1131597, 1136406, 1139757, 2580742, 2582301, 2582349, 2580820, 5124648, 4247842, 6695328, 5353059, 4246947, 4440041, 3108207, 2988256, 1622467],
  ![121614290035560, 1613238165692, 206195812200, 6367286590], 131561843382199868⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 7, 7, 7, 7, 14, 12, 18, 14, 12, 12, 9, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle66

namespace Lower6960.Stock6971RescueData.Middle66
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,29⟩
  bank i := ![bank142 4174, bank156 4724, bank156 5004, bank193 6539, bank227 11271, bank267 24589, bank297 41238, bank378 83835, bank362 113990, bank378 83835, bank365 81432] i
  reserve i := ![0, 1, 2, 6, 16, 50, 85, 190, 245, 190, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 26

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank142 4174
    · exact Checkpoint.Stock6971Ranks.rank156 4724
    · exact Checkpoint.Stock6971Ranks.rank156 5004
    · exact Checkpoint.Stock6971Ranks.rank193 6539
    · exact Checkpoint.Stock6971Ranks.rank227 11271
    · exact Checkpoint.Stock6971Ranks.rank267 24589
    · exact Checkpoint.Stock6971Ranks.rank297 41238
    · exact Checkpoint.Stock6971Ranks.rank378 83835
    · exact Checkpoint.Stock6971Ranks.rank362 113990
    · exact Checkpoint.Stock6971Ranks.rank378 83835
    · exact Checkpoint.Stock6971Ranks.rank365 81432
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2837⟩
    · exact ⟨_, cover2838⟩
    · exact ⟨_, cover2839⟩
    · exact ⟨_, cover2840⟩
    · exact ⟨_, cover2841⟩
    · exact ⟨_, cover2842⟩
    · exact ⟨_, cover2843⟩
    · exact ⟨_, cover2845⟩
    · exact ⟨_, cover2846⟩
    · exact ⟨_, cover2845⟩
    · exact ⟨_, cover2844⟩

def price : EarlyPrice := ⟨4, 29, 10, 75/100, 70/100, ![1288287622400, 235292851980, 35600544000, 3682835100], 919141800671760⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle66

namespace Lower6960.Stock6971Transfer.Saved66
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle66.price Lower6960.Stock6971RescueData.Middle66.price :=
  ⟨335, 3566, 78, 763, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle66.plan Lower6960.Stock6971RescueData.Middle66.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 4 26 29 :=
  ⟨Lower6960.Stock6971MainCases.Middle66.plan, Lower6960.Stock6971MainCases.Middle66.price, Lower6960.Stock6971MainCases.Middle66.valid, Lower6960.Stock6971MainCases.Middle66.priced, Lower6960.Stock6971MainCases.Middle66.sources,
   Lower6960.Stock6971RescueData.Middle66.plan, Lower6960.Stock6971RescueData.Middle66.price, Lower6960.Stock6971RescueData.Middle66.sources, Lower6960.Stock6971RescueData.Middle66.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved66


namespace Lower6960.Stock6971MainCases.Middle67
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 25, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank53 2196, bank42 2862, bank61 2044, bank69 3442, bank72 2320, bank95 2576, bank115 2949, bank92 3992, bank140 3403, bank130 10521, bank164 5088, bank212 8810, bank186 19684, bank174 26788, bank169 29097] i
  head := src3043
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15471, 123358, 568246, 1974186],
    ![25417/2, 360987/4, 409801, 1399489],
    ![54680/9, 392990/9, 409801, 5595695/4],
    ![29433/8, 424483/16, 1922162/9, 674076],
    ![5710/3, 244025/18, 1105873/8, 432100],
    ![18775/16, 551815/64, 2493943/25, 7985208/25],
    ![86808/121, 649864/121, 2922476/49, 9488916/49],
    ![73478/121, 649864/121, 2922476/49, 9488916/49],
    ![73478/121, 649864/121, 2922476/49, 1261732/7],
    ![73478/121, 1878924/361, 2478240/49, 1261732/7],
    ![73478/121, 1878924/361, 2478240/49, 1261732/7],
    ![73478/121, 1878924/361, 2478240/49, 1261732/7],
    ![73478/121, 1996490/441, 751995/16, 8696601/64],
    ![73478/121, 1996490/441, 751995/16, 8696601/64],
    ![73478/121, 1996490/441, 751995/16, 8696601/64],
    ![33463/82, 1996490/441, 751995/16, 8696601/64],
    ![33463/82, 6588244/1681, 1850505/49, 2876416/25],
    ![33463/82, 19164789/5476, 86174165/2601, 77616100/729],
    ![481425/1369, 19164789/5476, 86174165/2601, 77616100/729],
    ![462882/1369, 19164789/5476, 86174165/2601, 77616100/729],
    ![459151/1369, 19164789/5476, 86174165/2601, 77616100/729]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 30 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4321, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3043⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_18_69_3442
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_20_115_2949
    · exact Checkpoint.MidJoinStockFreeRows.free_23_92_3992
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_130_10521
    · exact Checkpoint.MidJoinStockFreeRows.free_41_164_5088
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [237713527, 304802763, 305561139, 305664996, 304414993, 304778544, 305661345, 304833414, 163955059, 163955138, 163955797, 163822679, 58931745, 81498679, 74330152, 74251148, 91595014, 91608080, 118432761, 100000000, 219343855], [1551593, 1167544, 1163658, 1163126, 1169530, 1167668, 1163145, 1167387, 2338441, 2338440, 2338429, 2340646, 6852445, 4900499, 5390223, 5396512, 4341553, 4340893, 3312393, 3960723, 1702857],
  ![116432105111100, 1623830756900, 197409469500, 5164133520], 127240466371625647⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 18, 13, 15, 15, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle67

namespace Lower6960.Stock6971RescueData.Middle67
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,33⟩
  bank i := ![bank134 3440, bank142 3835, bank156 4547, bank192 5778, bank205 6366, bank229 9195, bank249 17320, bank324 41093, bank308 41896, bank365 69068, bank362 89518] i
  reserve i := ![0, 1, 3, 6, 8, 16, 40, 110, 110, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 30

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank134 3440
    · exact Checkpoint.Stock6971Ranks.rank142 3835
    · exact Checkpoint.Stock6971Ranks.rank156 4547
    · exact Checkpoint.Stock6971Ranks.rank192 5778
    · exact Checkpoint.Stock6971Ranks.rank205 6366
    · exact Checkpoint.Stock6971Ranks.rank229 9195
    · exact Checkpoint.Stock6971Ranks.rank249 17320
    · exact Checkpoint.Stock6971Ranks.rank324 41093
    · exact Checkpoint.Stock6971Ranks.rank308 41896
    · exact Checkpoint.Stock6971Ranks.rank365 69068
    · exact Checkpoint.Stock6971Ranks.rank362 89518
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2847⟩
    · exact ⟨_, cover2848⟩
    · exact ⟨_, cover2849⟩
    · exact ⟨_, cover2850⟩
    · exact ⟨_, cover2851⟩
    · exact ⟨_, cover2852⟩
    · exact ⟨_, cover2853⟩
    · exact ⟨_, cover2855⟩
    · exact ⟨_, cover2854⟩
    · exact ⟨_, cover2856⟩
    · exact ⟨_, cover2857⟩

def price : EarlyPrice := ⟨4, 33, 10, 70/100, 70/100, ![1151257160196, 220753162566, 32768864856, 2979004392], 800183561085197⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle67

namespace Lower6960.Stock6971Transfer.Saved67
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle67.price Lower6960.Stock6971RescueData.Middle67.price :=
  ⟨335, 3499, 78, 705, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle67.plan Lower6960.Stock6971RescueData.Middle67.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 4 30 33 :=
  ⟨Lower6960.Stock6971MainCases.Middle67.plan, Lower6960.Stock6971MainCases.Middle67.price, Lower6960.Stock6971MainCases.Middle67.valid, Lower6960.Stock6971MainCases.Middle67.priced, Lower6960.Stock6971MainCases.Middle67.sources,
   Lower6960.Stock6971RescueData.Middle67.plan, Lower6960.Stock6971RescueData.Middle67.price, Lower6960.Stock6971RescueData.Middle67.sources, Lower6960.Stock6971RescueData.Middle67.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved67


namespace Lower6960.Stock6971MainCases.Middle68
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 21
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 18, 14, 18, 21, 21, 30, 41, 41, 76, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank65 2772, bank69 3442, bank82 2422, bank104 2782, bank137 3019, bank114 3080, bank168 3916, bank131 10228, bank161 5142, bank214 8650, bank190 17912, bank179 23197, bank174 26788, bank169 29097] i
  head := src3044
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  historyValues := [![15845, 122867, 566128, 1933818],
    ![25417/2, 88702, 402787, 1399489],
    ![54680/9, 128770/3, 402787, 2689715/2],
    ![29433/8, 208651/8, 1889764/9, 648024],
    ![64334/25, 448708/25, 158046, 2223081/4],
    ![17323/9, 13379, 1084061/8, 3296199/8],
    ![18775/16, 271315/32, 2452694/25, 7676592/25],
    ![89110/121, 635340/121, 411472/7, 4618201/25],
    ![89110/121, 635340/121, 411472/7, 4618201/25],
    ![221128/361, 1851536/361, 2478240/49, 4618201/25],
    ![221128/361, 1851536/361, 2478240/49, 4618201/25],
    ![221128/361, 1809912/361, 2478240/49, 7739524/49],
    ![221128/361, 534547/121, 2349224/49, 6270463/49],
    ![221128/361, 521678/121, 2246073/49, 6270463/49],
    ![221128/361, 521678/121, 2246073/49, 6100149/50],
    ![688141/1681, 521678/121, 2246073/49, 6100149/50],
    ![688141/1681, 6437592/1681, 3619411/98, 28479824/243],
    ![688141/1681, 4725147/1369, 85040326/2601, 2515247/25],
    ![489643/1369, 4725147/1369, 85040326/2601, 2515247/25],
    ![470505/1369, 4725147/1369, 85040326/2601, 2515247/25],
    ![462882/1369, 4725147/1369, 85040326/2601, 2515247/25],
    ![459151/1369, 4725147/1369, 85040326/2601, 2515247/25]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 8, 0, 0, 0, 0, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 34 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4154, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3044⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_31_1491
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_18_69_3442
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_18_104_2782
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_21_114_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_131_10228
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_190_17912
    · exact Checkpoint.MidJoinStockFreeRows.free_76_179_23197
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [236027824, 301333188, 299406335, 300849015, 300034565, 300181871, 300437441, 129714449, 129037580, 129280863, 127934186, 127417410, 68525359, 100245077, 60256512, 55000000, 71991500, 88686852, 89126939, 116546425, 100000000, 227588011], [1565474, 1185320, 1195193, 1187801, 1191974, 1191219, 1189910, 3000047, 3015490, 3009568, 3046382, 3060850, 5867169, 3950363, 6699723, 7355627, 5576378, 4488428, 4466202, 3365205, 3960723, 1634971],
  ![120808267999020, 1614885243284, 204829209900, 6632917200], 127169169697972412⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 9, 8, 9, 9, 16, 11, 18, 20, 15, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle68

namespace Lower6960.Stock6971RescueData.Middle68
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,37⟩
  bank i := ![bank134 3034, bank141 3543, bank142 3606, bank142 3829, bank155 4365, bank193 5363, bank224 10241, bank264 21954, bank375 76599, bank363 73091, bank352 57324] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 65, 245, 245, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 34

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank134 3034
    · exact Checkpoint.Stock6971Ranks.rank141 3543
    · exact Checkpoint.Stock6971Ranks.rank142 3606
    · exact Checkpoint.Stock6971Ranks.rank142 3829
    · exact Checkpoint.Stock6971Ranks.rank155 4365
    · exact Checkpoint.Stock6971Ranks.rank193 5363
    · exact Checkpoint.Stock6971Ranks.rank224 10241
    · exact Checkpoint.Stock6971Ranks.rank264 21954
    · exact Checkpoint.Stock6971Ranks.rank375 76599
    · exact Checkpoint.Stock6971Ranks.rank363 73091
    · exact Checkpoint.Stock6971Ranks.rank352 57324
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2858⟩
    · exact ⟨_, cover2859⟩
    · exact ⟨_, cover2860⟩
    · exact ⟨_, cover2861⟩
    · exact ⟨_, cover2862⟩
    · exact ⟨_, cover2863⟩
    · exact ⟨_, cover2864⟩
    · exact ⟨_, cover2865⟩
    · exact ⟨_, cover2868⟩
    · exact ⟨_, cover2867⟩
    · exact ⟨_, cover2866⟩

def price : EarlyPrice := ⟨4, 37, 10, 70/100, 70/100, ![1104518131515, 246411185076, 44267818950, 3589302780], 834774770659542⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle68

namespace Lower6960.Stock6971Transfer.Saved68
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle68.price Lower6960.Stock6971RescueData.Middle68.price :=
  ⟨335, 3451, 78, 690, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle68.plan Lower6960.Stock6971RescueData.Middle68.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 4 34 37 :=
  ⟨Lower6960.Stock6971MainCases.Middle68.plan, Lower6960.Stock6971MainCases.Middle68.price, Lower6960.Stock6971MainCases.Middle68.valid, Lower6960.Stock6971MainCases.Middle68.priced, Lower6960.Stock6971MainCases.Middle68.sources,
   Lower6960.Stock6971RescueData.Middle68.plan, Lower6960.Stock6971RescueData.Middle68.price, Lower6960.Stock6971RescueData.Middle68.sources, Lower6960.Stock6971RescueData.Middle68.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved68


namespace Lower6960.Stock6971MainCases.Middle69
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 21, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank53 2196, bank42 2862, bank61 2044, bank69 3442, bank72 2320, bank95 2576, bank113 3080, bank138 3222, bank144 3940, bank131 10228, bank164 5088, bank214 8650, bank186 19684, bank174 26788, bank169 29097] i
  head := src3045
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 122294, 562450, 1928378],
    ![25417/2, 349221/4, 397488, 1399489],
    ![54680/9, 380270/9, 397488, 5183885/4],
    ![29433/8, 410809/16, 1860470/9, 624468],
    ![5710/3, 236075/18, 1069939/8, 400300],
    ![18775/16, 534325/64, 2415397/25, 7397544/25],
    ![86808/121, 629512/121, 2832164/49, 4822416/25],
    ![73478/121, 629512/121, 2832164/49, 4822416/25],
    ![73478/121, 629512/121, 2832164/49, 4177936/25],
    ![73478/121, 1826772/361, 2478240/49, 4177936/25],
    ![73478/121, 1826772/361, 2478240/49, 4177936/25],
    ![73478/121, 1826772/361, 2478240/49, 4177936/25],
    ![73478/121, 513071/121, 2201639/49, 880660/7],
    ![73478/121, 513071/121, 2201639/49, 880660/7],
    ![73478/121, 1266247/300, 684441/16, 2365773/20],
    ![688141/1681, 1266247/300, 684441/16, 2365773/20],
    ![688141/1681, 6358012/1681, 1786587/49, 27156352/243],
    ![688141/1681, 4646929/1369, 83648257/2601, 4847633/50],
    ![481425/1369, 4646929/1369, 83648257/2601, 4847633/50],
    ![462882/1369, 4646929/1369, 83648257/2601, 4847633/50],
    ![459151/1369, 4646929/1369, 83648257/2601, 4847633/50]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 1, 11, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 38 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4003, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3045⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_18_69_3442
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_23_138_3222
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_131_10228
    · exact Checkpoint.MidJoinStockFreeRows.free_41_164_5088
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [232220690, 297359944, 295907052, 297159107, 296532082, 296008603, 295907211, 302139850, 161061189, 160916332, 161031887, 161065120, 82059243, 82042919, 68458490, 68476484, 91654113, 91595608, 116119296, 100000000, 218123763], [1596823, 1205678, 1213122, 1206707, 1209920, 1212602, 1213121, 1181187, 2386629, 2389042, 2387117, 2386564, 4867162, 4868132, 5873238, 5871605, 4338568, 4341523, 3377163, 3960723, 1712903],
  ![115784455875660, 1625154469212, 196311386700, 5164097820], 123146126740705593⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 16, 16, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle69

namespace Lower6960.Stock6971RescueData.Middle69
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,40⟩
  bank i := ![bank101 2586, bank133 3059, bank134 3132, bank142 3652, bank155 4343, bank192 5415, bank222 7829, bank242 13192, bank265 19356, bank323 39219, bank363 64791] i
  reserve i := ![0, 1, 2, 4, 6, 10, 20, 40, 65, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 38

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank101 2586
    · exact Checkpoint.Stock6971Ranks.rank133 3059
    · exact Checkpoint.Stock6971Ranks.rank134 3132
    · exact Checkpoint.Stock6971Ranks.rank142 3652
    · exact Checkpoint.Stock6971Ranks.rank155 4343
    · exact Checkpoint.Stock6971Ranks.rank192 5415
    · exact Checkpoint.Stock6971Ranks.rank222 7829
    · exact Checkpoint.Stock6971Ranks.rank242 13192
    · exact Checkpoint.Stock6971Ranks.rank265 19356
    · exact Checkpoint.Stock6971Ranks.rank323 39219
    · exact Checkpoint.Stock6971Ranks.rank363 64791
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2869⟩
    · exact ⟨_, cover2870⟩
    · exact ⟨_, cover2871⟩
    · exact ⟨_, cover2872⟩
    · exact ⟨_, cover2873⟩
    · exact ⟨_, cover2874⟩
    · exact ⟨_, cover2875⟩
    · exact ⟨_, cover2876⟩
    · exact ⟨_, cover2877⟩
    · exact ⟨_, cover2878⟩
    · exact ⟨_, cover2879⟩

def price : EarlyPrice := ⟨4, 40, 10, 65/100, 60/100, ![1010003055912, 215424799534, 40764272680, 3057337710], 679561918734775⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle69

namespace Lower6960.Stock6971Transfer.Saved69
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle69.price Lower6960.Stock6971RescueData.Middle69.price :=
  ⟨335, 3394, 76, 682, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle69.plan Lower6960.Stock6971RescueData.Middle69.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 4 38 40 :=
  ⟨Lower6960.Stock6971MainCases.Middle69.plan, Lower6960.Stock6971MainCases.Middle69.price, Lower6960.Stock6971MainCases.Middle69.valid, Lower6960.Stock6971MainCases.Middle69.priced, Lower6960.Stock6971MainCases.Middle69.sources,
   Lower6960.Stock6971RescueData.Middle69.plan, Lower6960.Stock6971RescueData.Middle69.price, Lower6960.Stock6971RescueData.Middle69.sources, Lower6960.Stock6971RescueData.Middle69.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved69


namespace Lower6960.Stock6971MainCases.Middle70
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 9, 10, 15, 14, 20, 18, 21, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank39 1564, bank46 1778, bank55 1948, bank53 2196, bank65 2772, bank82 2422, bank87 3502, bank105 2759, bank137 3019, bank144 3940, bank131 10228, bank164 5088, bank214 8650, bank186 19684, bank175 25973, bank169 29097] i
  head := src3046
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15974, 121958, 560804, 1881722],
    ![25417/2, 345447/4, 397488, 1399489],
    ![54680/9, 376190/9, 397488, 5051795/4],
    ![29433/8, 406423/16, 1840682/9, 608556],
    ![64334/25, 436817/25, 158046, 2223081/4],
    ![11819/6, 39061/3, 2116341/16, 1525291/4],
    ![2483/2, 264259/32, 2394678/25, 6935978/25],
    ![45497/50, 592527/100, 72563, 1899787/9],
    ![86808/121, 622984/121, 2803196/49, 4822416/25],
    ![86808/121, 622984/121, 2803196/49, 4822416/25],
    ![86808/121, 622984/121, 2803196/49, 4724111/25],
    ![27452/49, 214598/49, 348449/8, 27322604/169],
    ![27452/49, 214598/49, 348449/8, 10762859/72],
    ![27452/49, 518355/121, 348449/8, 11777119/98],
    ![27452/49, 1251049/300, 3381507/80, 2305491/20],
    ![688141/1681, 1251049/300, 3381507/80, 2305491/20],
    ![688141/1681, 6284164/1681, 909056/25, 26464384/243],
    ![688141/1681, 4594093/1369, 82707919/2601, 18705625/196],
    ![481425/1369, 4594093/1369, 82707919/2601, 18705625/196],
    ![929061/2738, 4594093/1369, 82707919/2601, 18705625/196],
    ![459151/1369, 4594093/1369, 82707919/2601, 18705625/196]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 3, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 8, 0, 0, 0, 7, 0, 0, 0, 8, 0, 1, 11, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 41 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 3901, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3046⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_20_87_3502
    · exact Checkpoint.MidJoinStockFreeRows.free_18_105_2759
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_131_10228
    · exact Checkpoint.MidJoinStockFreeRows.free_41_164_5088
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_175_25973
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [231069970, 293120772, 292630037, 292615054, 292793544, 293182102, 293718789, 220000000, 147343005, 147345410, 147219505, 146920865, 147117200, 94617548, 66588137, 75779345, 86987117, 87064495, 107171395, 118337780, 226371160], [1606299, 1227398, 1229912, 1229989, 1229074, 1227084, 1224334, 1697454, 2615062, 2615022, 2617119, 2622221, 2618822, 4188902, 6042994, 5285483, 4574272, 4570364, 3681855, 3315053, 1644991],
  ![120162339151200, 1616205797720, 203734044000, 5440945370], 123450815621710619⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 5, 7, 7, 7, 8, 7, 12, 16, 14, 12, 12, 10, 9, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle70

namespace Lower6960.Stock6971RescueData.Middle70
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,44⟩
  bank i := ![bank101 2421, bank135 2757, bank135 2912, bank134 3128, bank141 3556, bank157 4276, bank201 6273, bank298 22901, bank362 61862, bank337 46814, bank322 37205] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 85, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 41

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank101 2421
    · exact Checkpoint.Stock6971Ranks.rank135 2757
    · exact Checkpoint.Stock6971Ranks.rank135 2912
    · exact Checkpoint.Stock6971Ranks.rank134 3128
    · exact Checkpoint.Stock6971Ranks.rank141 3556
    · exact Checkpoint.Stock6971Ranks.rank157 4276
    · exact Checkpoint.Stock6971Ranks.rank201 6273
    · exact Checkpoint.Stock6971Ranks.rank298 22901
    · exact Checkpoint.Stock6971Ranks.rank362 61862
    · exact Checkpoint.Stock6971Ranks.rank337 46814
    · exact Checkpoint.Stock6971Ranks.rank322 37205
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2880⟩
    · exact ⟨_, cover2881⟩
    · exact ⟨_, cover2882⟩
    · exact ⟨_, cover2883⟩
    · exact ⟨_, cover2884⟩
    · exact ⟨_, cover2885⟩
    · exact ⟨_, cover2886⟩
    · exact ⟨_, cover2887⟩
    · exact ⟨_, cover2890⟩
    · exact ⟨_, cover2889⟩
    · exact ⟨_, cover2888⟩

def price : EarlyPrice := ⟨4, 44, 10, 65/100, 60/100, ![1060778335690, 227116642113, 43691817260, 2979004392], 760890251876575⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle70

namespace Lower6960.Stock6971Transfer.Saved70
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle70.price Lower6960.Stock6971RescueData.Middle70.price :=
  ⟨335, 3355, 69, 658, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle70.plan Lower6960.Stock6971RescueData.Middle70.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 4 41 44 :=
  ⟨Lower6960.Stock6971MainCases.Middle70.plan, Lower6960.Stock6971MainCases.Middle70.price, Lower6960.Stock6971MainCases.Middle70.valid, Lower6960.Stock6971MainCases.Middle70.priced, Lower6960.Stock6971MainCases.Middle70.sources,
   Lower6960.Stock6971RescueData.Middle70.plan, Lower6960.Stock6971RescueData.Middle70.price, Lower6960.Stock6971RescueData.Middle70.sources, Lower6960.Stock6971RescueData.Middle70.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved70


namespace Lower6960.Stock6971MainCases.Middle71
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 10, 15, 14, 18, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank43 1688, bank50 1914, bank54 2149, bank61 2044, bank70 2735, bank85 2394, bank76 3214, bank113 3080, bank140 3403, bank165 5082, bank126 11206, bank199 7608, bank216 8567, bank183 20877, bank174 26788, bank169 29097] i
  head := src3047
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  historyValues := [![16028, 121178, 558951, 1853000],
    ![25417/2, 170485/2, 397488, 1399489],
    ![54680/9, 371350/9, 397488, 1223775],
    ![29433/8, 100305/4, 201912, 589680],
    ![64334/25, 86226/5, 158046, 2223081/4],
    ![73988/49, 491080/49, 823744/9, 2849344/9],
    ![81680/81, 184060/27, 207554/3, 915849/4],
    ![89110/121, 611030/121, 395764/7, 4618201/25],
    ![89110/121, 611030/121, 395524/7, 4177936/25],
    ![89110/121, 611030/121, 395524/7, 4177936/25],
    ![89110/121, 611030/121, 395524/7, 4177936/25],
    ![230520/361, 1735360/361, 2423356/49, 4177936/25],
    ![230520/361, 500360/121, 43780, 118800],
    ![230520/361, 500360/121, 43780, 118800],
    ![984976/1681, 6207600/1681, 907984/25, 948640/9],
    ![1355575/3362, 6207600/1681, 907984/25, 948640/9],
    ![1355575/3362, 1504840/441, 17331024/529, 684720/7],
    ![1355575/3362, 9092825/2738, 22993828/729, 73393489/784],
    ![954471/2738, 9092825/2738, 22993828/729, 73393489/784],
    ![462882/1369, 9092825/2738, 22993828/729, 73393489/784],
    ![459151/1369, 9092825/2738, 22993828/729, 73393489/784]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 22, 24, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 45 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 3780, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3047⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_31_1491
    · exact Checkpoint.MidJoinStockFreeRows.free_6_43_1688
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_15_70_2735
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_18_76_3214
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_165_5082
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_216_8567
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [228556666, 290116218, 289618583, 289907164, 290078075, 289463400, 290017662, 294620954, 160253510, 160263680, 160274431, 160113907, 85867206, 80045799, 55558899, 78103578, 90570474, 90835054, 114155029, 100000000, 217326049], [1626995, 1242792, 1245342, 1243863, 1242988, 1246137, 1243297, 1219712, 2400079, 2399909, 2399730, 2402403, 4640699, 4990377, 7278897, 5124718, 4393297, 4379934, 3439051, 3960723, 1719472],
  ![115361013330180, 1626020140556, 195593444100, 5225681510], 120151939533576938⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 14, 19, 14, 12, 12, 10, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle71

namespace Lower6960.Stock6971RescueData.Middle71
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,48⟩
  bank i := ![bank100 2325, bank101 2425, bank134 2758, bank134 2908, bank134 3085, bank142 3534, bank193 5094, bank224 9236, bank248 16136, bank337 43077, bank350 54702] i
  reserve i := ![0, 1, 2, 3, 4, 6, 13, 32, 65, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 45

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank100 2325
    · exact Checkpoint.Stock6971Ranks.rank101 2425
    · exact Checkpoint.Stock6971Ranks.rank134 2758
    · exact Checkpoint.Stock6971Ranks.rank134 2908
    · exact Checkpoint.Stock6971Ranks.rank134 3085
    · exact Checkpoint.Stock6971Ranks.rank142 3534
    · exact Checkpoint.Stock6971Ranks.rank193 5094
    · exact Checkpoint.Stock6971Ranks.rank224 9236
    · exact Checkpoint.Stock6971Ranks.rank248 16136
    · exact Checkpoint.Stock6971Ranks.rank337 43077
    · exact Checkpoint.Stock6971Ranks.rank350 54702
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2891⟩
    · exact ⟨_, cover2892⟩
    · exact ⟨_, cover2893⟩
    · exact ⟨_, cover2894⟩
    · exact ⟨_, cover2895⟩
    · exact ⟨_, cover2896⟩
    · exact ⟨_, cover2897⟩
    · exact ⟨_, cover2898⟩
    · exact ⟨_, cover2899⟩
    · exact ⟨_, cover2900⟩
    · exact ⟨_, cover2901⟩

def price : EarlyPrice := ⟨4, 48, 10, 65/100, 70/100, ![1023275195316, 203261310134, 40667622292, 2541740796], 670406625242469⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle71

namespace Lower6960.Stock6971Transfer.Saved71
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle71.price Lower6960.Stock6971RescueData.Middle71.price :=
  ⟨335, 3320, 65, 646, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle71.plan Lower6960.Stock6971RescueData.Middle71.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v6, speedOrdWeight_v6]
    decide +kernel

def data : Case 4 45 48 :=
  ⟨Lower6960.Stock6971MainCases.Middle71.plan, Lower6960.Stock6971MainCases.Middle71.price, Lower6960.Stock6971MainCases.Middle71.valid, Lower6960.Stock6971MainCases.Middle71.priced, Lower6960.Stock6971MainCases.Middle71.sources,
   Lower6960.Stock6971RescueData.Middle71.plan, Lower6960.Stock6971RescueData.Middle71.price, Lower6960.Stock6971RescueData.Middle71.sources, Lower6960.Stock6971RescueData.Middle71.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved71

end PackedOriginalSource
