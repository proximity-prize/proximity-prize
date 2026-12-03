import ProximityPrize.SubmissionLower.CP_MidJoinStockFast
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockFreeRows0_b4ef5cc009453c8a
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockPhysical32_a582b04017a8037b
set_option Elab.async false
theorem speedCardI_v9 : Fintype.card K1.I = 2^18 := Fintype.card_fin _
theorem speedSeedWeight_v9 (d U : ℕ) : Checkpoint.MidJoinStockWords.Rates.seedWeight d U =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (U:ℚ)⌉₊ + 4 := by
  unfold Checkpoint.MidJoinStockWords.Rates.seedWeight; rw [speedCardI_v9]
theorem speedOrdWeight_v9 (d r : ℕ) : Checkpoint.MidJoinStockWords.Rates.ordWeight d r =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (r:ℚ) + ((2^18-d:ℕ):ℚ)/(179720-d:ℕ)⌉₊ + 4 := by
  unfold Checkpoint.MidJoinStockWords.Rates.ordWeight; rw [speedCardI_v9]

/- Transported from Checkpoint.MidJoinStockVariants9. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle72
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 9, 10, 10, 16, 13, 17, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank51 2130, bank47 2413, bank56 2069, bank67 2944, bank72 2320, bank97 2697, bank116 3050, bank140 3403, bank161 5142, bank128 11074, bank206 7419, bank214 8650, bank186 19684, bank174 26788, bank169 29097] i
  head := src3048
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  historyValues := [![15952, 121033, 556715, 1859311],
    ![25417/2, 337085/4, 397488, 1399489],
    ![54680/9, 367150/9, 397488, 4759125/4],
    ![29433/8, 396705/16, 598946/3, 573300],
    ![5710/3, 227875/18, 1032875/8, 367500],
    ![18775/16, 516285/64, 2334381/25, 271656],
    ![20312/25, 23157/4, 286485/4, 434875/2],
    ![80228/121, 627035/121, 2829361/49, 434875/2],
    ![80228/121, 605305/121, 2729168/49, 4280761/25],
    ![80228/121, 605305/121, 2729168/49, 4280761/25],
    ![80228/121, 605305/121, 2729168/49, 4280761/25],
    ![80228/121, 605305/121, 615289/12, 7273809/49],
    ![80228/121, 495900/121, 2140150/49, 9302500/81],
    ![80228/121, 495900/121, 2140150/49, 9302500/81],
    ![961376/1681, 6098460/1681, 2697836/75, 8398600/81],
    ![33193/82, 6098460/1681, 2697836/75, 8398600/81],
    ![33193/82, 1499870/441, 60846858/1849, 185475/2],
    ![33193/82, 4477025/1369, 7594700/243, 648750/7],
    ![481425/1369, 4477025/1369, 7594700/243, 648750/7],
    ![462882/1369, 4477025/1369, 7594700/243, 648750/7],
    ![459151/1369, 4477025/1369, 7594700/243, 648750/7]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 3, 4, 0, 0, 4, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 23, 24, 0, 3, 26, 28, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 49 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 3675, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3048⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_9_51_2130
    · exact Checkpoint.MidJoinStockFreeRows.free_10_47_2413
    · exact Checkpoint.MidJoinStockFreeRows.free_10_56_2069
    · exact Checkpoint.MidJoinStockFreeRows.free_16_67_2944
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_17_97_2697
    · exact Checkpoint.MidJoinStockFreeRows.free_21_116_3050
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_41_128_11074
    · exact Checkpoint.MidJoinStockFreeRows.free_65_206_7419
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [226127016, 286150574, 286768028, 286178055, 286267822, 286483585, 286619874, 293437860, 159759927, 159847434, 159930529, 159511487, 57583779, 74962701, 52989236, 78268318, 90834758, 90789857, 113511057, 100000000, 216900677], [1647001, 1263111, 1259947, 1262970, 1262510, 1261404, 1260706, 1225773, 2408298, 2406841, 2405457, 2412435, 7018417, 5341970, 7642622, 5113323, 4379949, 4382217, 3461441, 3960723, 1722975],
  ![115135217365140, 1626481619728, 195210609300, 5213253660], 118652221188402599⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 19, 14, 20, 14, 12, 12, 10, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle72

namespace Lower6960.Stock6971RescueData.Middle72
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,52⟩
  bank i := ![bank78 2090, bank100 2349, bank101 2449, bank134 2900, bank142 3674, bank194 5228, bank233 10378, bank296 24503, bank350 51153, bank336 41266, bank306 31553] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 110, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 49

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank78 2090
    · exact Checkpoint.Stock6971Ranks.rank100 2349
    · exact Checkpoint.Stock6971Ranks.rank101 2449
    · exact Checkpoint.Stock6971Ranks.rank134 2900
    · exact Checkpoint.Stock6971Ranks.rank142 3674
    · exact Checkpoint.Stock6971Ranks.rank194 5228
    · exact Checkpoint.Stock6971Ranks.rank233 10378
    · exact Checkpoint.Stock6971Ranks.rank296 24503
    · exact Checkpoint.Stock6971Ranks.rank350 51153
    · exact Checkpoint.Stock6971Ranks.rank336 41266
    · exact Checkpoint.Stock6971Ranks.rank306 31553
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2902⟩
    · exact ⟨_, cover2903⟩
    · exact ⟨_, cover2904⟩
    · exact ⟨_, cover2905⟩
    · exact ⟨_, cover2906⟩
    · exact ⟨_, cover2907⟩
    · exact ⟨_, cover2908⟩
    · exact ⟨_, cover2909⟩
    · exact ⟨_, cover2912⟩
    · exact ⟨_, cover2911⟩
    · exact ⟨_, cover2910⟩

def price : EarlyPrice := ⟨4, 52, 10, 65/100, 60/100, ![1036626798660, 210720827902, 44056588280, 2541740796], 655304501485221⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle72

namespace Lower6960.Stock6971Transfer.Saved72
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle72.price Lower6960.Stock6971RescueData.Middle72.price :=
  ⟨335, 3270, 62, 648, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle72.plan Lower6960.Stock6971RescueData.Middle72.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 4 49 52 :=
  ⟨Lower6960.Stock6971MainCases.Middle72.plan, Lower6960.Stock6971MainCases.Middle72.price, Lower6960.Stock6971MainCases.Middle72.valid, Lower6960.Stock6971MainCases.Middle72.priced, Lower6960.Stock6971MainCases.Middle72.sources,
   Lower6960.Stock6971RescueData.Middle72.plan, Lower6960.Stock6971RescueData.Middle72.price, Lower6960.Stock6971RescueData.Middle72.sources, Lower6960.Stock6971RescueData.Middle72.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved72


namespace Lower6960.Stock6971MainCases.Middle73
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 10, 15, 18, 16, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank19 1276, bank24 1404, bank31 1491, bank43 1688, bank50 1914, bank54 2149, bank61 2044, bank70 2735, bank87 3031, bank95 2576, bank116 3050, bank140 3403, bank165 5082, bank129 10859, bank206 7419, bank214 8650, bank186 19684, bank174 26788, bank169 29097] i
  head := src3049
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  historyValues := [![16153, 120330, 555204, 1823124],
    ![25417/2, 333755/4, 397488, 1399489],
    ![6218, 363905/9, 397488, 1143615],
    ![29433/8, 392835/16, 593126/3, 559260],
    ![64334/25, 84393/5, 158046, 2223081/4],
    ![73988/49, 68650/7, 823744/9, 2849344/9],
    ![81680/81, 180160/27, 67733, 915849/4],
    ![89110/121, 598355/121, 387574/7, 4618201/25],
    ![89110/121, 598355/121, 386749/7, 4177936/25],
    ![89110/121, 598355/121, 386749/7, 4177936/25],
    ![243680/361, 1675840/361, 344668/7, 3622045/24],
    ![243680/361, 1675840/361, 344668/7, 3622045/24],
    ![243680/361, 490590/121, 2116570/49, 9302500/81],
    ![243680/361, 490590/121, 2116570/49, 9302500/81],
    ![984976/1681, 6065640/1681, 907984/25, 6456681/64],
    ![33263/82, 6065640/1681, 907984/25, 6456681/64],
    ![33263/82, 1483730/441, 60198318/1849, 8865705/98],
    ![33263/82, 4430405/1369, 7594700/243, 31010250/343],
    ![481425/1369, 4430405/1369, 7594700/243, 31010250/343],
    ![462882/1369, 4430405/1369, 7594700/243, 31010250/343],
    ![459151/1369, 4430405/1369, 7594700/243, 31010250/343]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 23, 24, 0, 3, 26, 28, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 53 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 3585, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3049⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_31_1491
    · exact Checkpoint.MidJoinStockFreeRows.free_6_43_1688
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_15_70_2735
    · exact Checkpoint.MidJoinStockFreeRows.free_18_87_3031
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_116_3050
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_165_5082
    · exact Checkpoint.MidJoinStockFreeRows.free_41_129_10859
    · exact Checkpoint.MidJoinStockFreeRows.free_65_206_7419
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [224731845, 283525699, 282532401, 281758090, 283684831, 282459547, 282580234, 287017247, 158603070, 158632497, 158453346, 158355639, 55719909, 73650207, 54476922, 79369888, 92402818, 92114352, 113284640, 100000000, 216788843], [1658490, 1276560, 1281649, 1285616, 1275744, 1282022, 1281404, 1258670, 2427562, 2427072, 2430055, 2431682, 7258184, 5444346, 7430285, 5037129, 4300755, 4315324, 3469313, 3960723, 1723896],
  ![115075853641260, 1626603242092, 195109958700, 5135569440], 117561643341046259⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 19, 15, 20, 14, 12, 12, 10, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle73

namespace Lower6960.Stock6971RescueData.Middle73
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,56⟩
  bank i := ![bank80 1930, bank100 2243, bank100 2387, bank102 2468, bank134 2767, bank134 3079, bank143 3423, bank193 5025, bank218 8064, bank234 11316, bank320 37604] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 16, 32, 50, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 53

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank80 1930
    · exact Checkpoint.Stock6971Ranks.rank100 2243
    · exact Checkpoint.Stock6971Ranks.rank100 2387
    · exact Checkpoint.Stock6971Ranks.rank102 2468
    · exact Checkpoint.Stock6971Ranks.rank134 2767
    · exact Checkpoint.Stock6971Ranks.rank134 3079
    · exact Checkpoint.Stock6971Ranks.rank143 3423
    · exact Checkpoint.Stock6971Ranks.rank193 5025
    · exact Checkpoint.Stock6971Ranks.rank218 8064
    · exact Checkpoint.Stock6971Ranks.rank234 11316
    · exact Checkpoint.Stock6971Ranks.rank320 37604
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2913⟩
    · exact ⟨_, cover2914⟩
    · exact ⟨_, cover2915⟩
    · exact ⟨_, cover2916⟩
    · exact ⟨_, cover2917⟩
    · exact ⟨_, cover2918⟩
    · exact ⟨_, cover2919⟩
    · exact ⟨_, cover2920⟩
    · exact ⟨_, cover2921⟩
    · exact ⟨_, cover2922⟩
    · exact ⟨_, cover2923⟩

def price : EarlyPrice := ⟨4, 56, 10, 60/100, 50/100, ![820672817132, 157013616956, 32998013496, 1767760848], 555738931644895⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle73

namespace Lower6960.Stock6971Transfer.Saved73
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle73.price Lower6960.Stock6971RescueData.Middle73.price :=
  ⟨335, 3236, 58, 640, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle73.plan Lower6960.Stock6971RescueData.Middle73.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 4 53 56 :=
  ⟨Lower6960.Stock6971MainCases.Middle73.plan, Lower6960.Stock6971MainCases.Middle73.price, Lower6960.Stock6971MainCases.Middle73.valid, Lower6960.Stock6971MainCases.Middle73.priced, Lower6960.Stock6971MainCases.Middle73.sources,
   Lower6960.Stock6971RescueData.Middle73.plan, Lower6960.Stock6971RescueData.Middle73.price, Lower6960.Stock6971RescueData.Middle73.sources, Lower6960.Stock6971RescueData.Middle73.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved73


namespace Lower6960.Stock6971MainCases.Middle74
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 14, 20, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank65 2772, bank88 2372, bank87 3502, bank127 3031, bank131 10228, bank166 5048, bank199 7608, bank189 18034, bank176 24684, bank170 28384, bank214 8650] i
  head := src2783
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15875, 122681, 565459, 1911876],
    ![25417/2, 87814, 398755, 1399489],
    ![54680/9, 127490/3, 398755, 2627555/2],
    ![29433/8, 206587/8, 1871140/9, 633048],
    ![64334/25, 444196/25, 158046, 2223081/4],
    ![17323/9, 13243, 1073165/8, 3220023/8],
    ![18775/16, 268675/32, 2428982/25, 7499184/25],
    ![89110/121, 629100/121, 407440/7, 4618201/25],
    ![89110/121, 629100/121, 407440/7, 4618201/25],
    ![89110/121, 629100/121, 407440/7, 4618201/25],
    ![27452/49, 217738/49, 2159314/49, 28422232/169],
    ![27452/49, 1043687/242, 2159314/49, 878557/7],
    ![688141/1681, 1043687/242, 2159314/49, 878557/7],
    ![688141/1681, 6435560/1681, 1804125/49, 81939136/729],
    ![688141/1681, 1552100/441, 17331024/529, 100489],
    ![977501/2738, 1552100/441, 17331024/529, 100489],
    ![466774/1369, 1552100/441, 17331024/529, 100489],
    ![920087/2738, 1552100/441, 17331024/529, 100489],
    ![920087/2738, 4675419/1369, 84155302/2601, 2457119/25]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 8, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 22, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 26, 27] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 41 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4058, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2783⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_41_131_10228
    · exact Checkpoint.MidJoinStockFreeRows.free_41_166_5048
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_189_18034
    · exact Checkpoint.MidJoinStockFreeRows.free_76_176_24684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [234402742, 300066489, 298734563, 299280615, 299881531, 299873292, 299243369, 162619094, 162977905, 163046919, 162902837, 74177829, 74214949, 61350675, 87566734, 87661113, 143479721, 100000000, 218713614], [1578856, 1191811, 1198635, 1195837, 1192758, 1192800, 1196028, 2360687, 2354713, 2353563, 2355963, 5402348, 5399393, 6573586, 4544999, 4540232, 2697783, 3960723, 1708046],
  ![116097560583480, 1624514408796, 196842252600, 6702054840], 124594162852112516⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 18, 12, 12, 8, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle74

namespace Lower6960.Stock6971RescueData.Middle74
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,50⟩
  bank i := ![bank134 2816, bank142 3181, bank143 3295, bank156 3778, bank156 3937, bank193 4971, bank222 7215, bank233 9976, bank249 14337, bank324 33692, bank376 69781] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 25, 40, 110, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 41

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank134 2816
    · exact Checkpoint.Stock6971Ranks.rank142 3181
    · exact Checkpoint.Stock6971Ranks.rank143 3295
    · exact Checkpoint.Stock6971Ranks.rank156 3778
    · exact Checkpoint.Stock6971Ranks.rank156 3937
    · exact Checkpoint.Stock6971Ranks.rank193 4971
    · exact Checkpoint.Stock6971Ranks.rank222 7215
    · exact Checkpoint.Stock6971Ranks.rank233 9976
    · exact Checkpoint.Stock6971Ranks.rank249 14337
    · exact Checkpoint.Stock6971Ranks.rank324 33692
    · exact Checkpoint.Stock6971Ranks.rank376 69781
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2295⟩
    · exact ⟨_, cover2296⟩
    · exact ⟨_, cover2297⟩
    · exact ⟨_, cover2298⟩
    · exact ⟨_, cover2299⟩
    · exact ⟨_, cover2300⟩
    · exact ⟨_, cover2301⟩
    · exact ⟨_, cover2302⟩
    · exact ⟨_, cover2303⟩
    · exact ⟨_, cover2304⟩
    · exact ⟨_, cover2305⟩

def price : EarlyPrice := ⟨2, 50, 10, 65/100, 60/100, ![1359737842209, 237602810285, 61380235350, 1227627450], 968864856207078⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle74

namespace Lower6960.Stock6971Transfer.Saved74
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle74.price Lower6960.Stock6971RescueData.Middle74.price :=
  ⟨336, 3415, 69, 923, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle74.plan Lower6960.Stock6971RescueData.Middle74.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 41 50 :=
  ⟨Lower6960.Stock6971MainCases.Middle74.plan, Lower6960.Stock6971MainCases.Middle74.price, Lower6960.Stock6971MainCases.Middle74.valid, Lower6960.Stock6971MainCases.Middle74.priced, Lower6960.Stock6971MainCases.Middle74.sources,
   Lower6960.Stock6971RescueData.Middle74.plan, Lower6960.Stock6971RescueData.Middle74.price, Lower6960.Stock6971RescueData.Middle74.sources, Lower6960.Stock6971RescueData.Middle74.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved74


namespace Lower6960.Stock6971MainCases.Middle75
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 10, 15, 14, 18, 19, 23, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank43 1688, bank50 1914, bank53 2196, bank58 2054, bank65 2772, bank82 2422, bank76 3214, bank106 2882, bank138 3222, bank161 5142, bank126 11206, bank199 7608, bank214 8650, bank183 20877, bank174 26788, bank169 29097] i
  head := src2784
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  historyValues := [![15971, 121028, 557180, 1849491],
    ![25417/2, 338565/4, 397488, 1399489],
    ![54680/9, 368750/9, 397488, 4810925/4],
    ![29433/8, 398425/16, 1804598/9, 579540],
    ![64334/25, 17123, 158046, 2223081/4],
    ![73988/49, 487570/49, 823744/9, 2849344/9],
    ![81680/81, 60920/9, 618307/9, 915849/4],
    ![86808/121, 611080/121, 2750372/49, 4822416/25],
    ![86808/121, 609230/121, 2744768/49, 4218916/25],
    ![86808/121, 609230/121, 2744768/49, 4218916/25],
    ![86808/121, 609230/121, 2744768/49, 4218916/25],
    ![230520/361, 1724310/361, 2423356/49, 5970005/36],
    ![230520/361, 177489/40, 7993918/169, 2076481/16],
    ![230520/361, 177489/40, 7993918/169, 2076481/16],
    ![961376/1681, 6126780/1681, 2697836/75, 25470040/243],
    ![1355575/3362, 6126780/1681, 2697836/75, 25470040/243],
    ![1355575/3362, 497930/147, 17331024/529, 4710620/49],
    ![1355575/3362, 4497745/1369, 7594700/243, 32134750/343],
    ![954471/2738, 4497745/1369, 7594700/243, 32134750/343],
    ![462882/1369, 4497745/1369, 7594700/243, 32134750/343],
    ![459151/1369, 4497745/1369, 7594700/243, 32134750/343]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 7, 7, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 22, 24, 0, 3, 26, 28, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 51 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 3715, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2784⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_31_1491
    · exact Checkpoint.MidJoinStockFreeRows.free_6_43_1688
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_18_76_3214
    · exact Checkpoint.MidJoinStockFreeRows.free_19_106_2882
    · exact Checkpoint.MidJoinStockFreeRows.free_23_138_3222
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [226911721, 288500443, 287625786, 287872981, 288089042, 287925285, 287671284, 288416897, 160293904, 160264392, 160331186, 160367572, 68797757, 79917065, 53836043, 77797652, 90234597, 90452611, 113805989, 100000000, 216950381], [1640540, 1251071, 1255552, 1254286, 1253179, 1254018, 1255319, 1251499, 2399406, 2399898, 2398785, 2398179, 5842446, 4999281, 7521758, 5145879, 4410260, 4399250, 3451187, 3960723, 1722566],
  ![115161601242420, 1626427742284, 195255342900, 5246445480], 119267326214696554⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 14, 20, 14, 12, 12, 10, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle75

namespace Lower6960.Stock6971RescueData.Middle75
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,56⟩
  bank i := ![bank101 2189, bank134 2544, bank133 2757, bank134 2805, bank142 3112, bank142 3406, bank156 3893, bank194 4846, bank219 7278, bank248 15535, bank336 42285] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 13, 25, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 51

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank101 2189
    · exact Checkpoint.Stock6971Ranks.rank134 2544
    · exact Checkpoint.Stock6971Ranks.rank133 2757
    · exact Checkpoint.Stock6971Ranks.rank134 2805
    · exact Checkpoint.Stock6971Ranks.rank142 3112
    · exact Checkpoint.Stock6971Ranks.rank142 3406
    · exact Checkpoint.Stock6971Ranks.rank156 3893
    · exact Checkpoint.Stock6971Ranks.rank194 4846
    · exact Checkpoint.Stock6971Ranks.rank219 7278
    · exact Checkpoint.Stock6971Ranks.rank248 15535
    · exact Checkpoint.Stock6971Ranks.rank336 42285
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2306⟩
    · exact ⟨_, cover2307⟩
    · exact ⟨_, cover2308⟩
    · exact ⟨_, cover2309⟩
    · exact ⟨_, cover2310⟩
    · exact ⟨_, cover2311⟩
    · exact ⟨_, cover2312⟩
    · exact ⟨_, cover2313⟩
    · exact ⟨_, cover2314⟩
    · exact ⟨_, cover2315⟩
    · exact ⟨_, cover2316⟩

def price : EarlyPrice := ⟨2, 56, 10, 60/100, 50/100, ![922831349655, 151745103489, 38192145250, 682015250], 583822519105874⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle75

namespace Lower6960.Stock6971Transfer.Saved75
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle75.price Lower6960.Stock6971RescueData.Middle75.price :=
  ⟨335, 3285, 50, 734, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle75.plan Lower6960.Stock6971RescueData.Middle75.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 51 56 :=
  ⟨Lower6960.Stock6971MainCases.Middle75.plan, Lower6960.Stock6971MainCases.Middle75.price, Lower6960.Stock6971MainCases.Middle75.valid, Lower6960.Stock6971MainCases.Middle75.priced, Lower6960.Stock6971MainCases.Middle75.sources,
   Lower6960.Stock6971RescueData.Middle75.plan, Lower6960.Stock6971RescueData.Middle75.price, Lower6960.Stock6971RescueData.Middle75.sources, Lower6960.Stock6971RescueData.Middle75.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved75


namespace Lower6960.Stock6971MainCases.Middle76
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank30 1501, bank40 1714, bank49 2130, bank58 2054, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank126 11206, bank153 5200, bank199 7608, bank186 19684, bank176 24684, bank170 28384, bank212 8810] i
  head := src2761
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15027, 126203, 585943, 2149545],
    ![12303, 99386, 898709/2, 3224045/2],
    ![53398/9, 432061/9, 898709/2, 3224045/2],
    ![29433/8, 467827/16, 2117714/9, 831324],
    ![63824/25, 505633/25, 313709/2, 2253001/4],
    ![72196/49, 573817/49, 2586181/25, 9133906/25],
    ![40539/50, 676511/100, 71355, 1134225/4],
    ![95180/121, 722210/121, 464048/7, 10945766/49],
    ![95180/121, 722210/121, 116003/2, 870489/4],
    ![63754/121, 755842/147, 770661/16, 10503459/49],
    ![63754/121, 755842/147, 770661/16, 596848/3],
    ![63754/121, 609747/121, 770661/16, 32176502/225],
    ![1355575/3362, 609747/121, 770661/16, 32176502/225],
    ![1355575/3362, 7244984/1681, 1999400/49, 6760000/49],
    ![1355575/3362, 589390/147, 4332756/121, 27028688/225],
    ![481425/1369, 589390/147, 4332756/121, 27028688/225],
    ![466774/1369, 589390/147, 4332756/121, 27028688/225],
    ![920087/2738, 589390/147, 4332756/121, 27028688/225],
    ![920087/2738, 21189861/5476, 95170565/2704, 27028688/225]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 25, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 19 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5329, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2761⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_176_24684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [255663399, 332700328, 331974128, 332068544, 331551260, 331747343, 331972242, 146240031, 146597514, 146789285, 146522942, 73032174, 73063202, 70079688, 101033294, 100425148, 150823316, 101057369, 233826221], [1419316, 1036262, 1038255, 1037996, 1039416, 1038877, 1038260, 2637171, 2629321, 2625110, 2630959, 5493541, 5491071, 5728557, 3917046, 3942752, 2557109, 3916028, 1583603],
  ![124119634631220, 1608116572024, 210443598900, 5840510820], 141933872779055758⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 15, 15, 15, 11, 11, 7, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle76

namespace Lower6960.Stock6971RescueData.Middle76
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,19⟩
  bank i := ![bank236 19562, bank245 22518, bank252 26836, bank252 27758, bank270 34973, bank303 43957, bank347 79307, bank373 133661, bank386 140635, bank359 136716, bank386 140635] i
  reserve i := ![0, 1, 3, 4, 8, 13, 32, 65, 65, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 19

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank236 19562
    · exact Checkpoint.Stock6971Ranks.rank245 22518
    · exact Checkpoint.Stock6971Ranks.rank252 26836
    · exact Checkpoint.Stock6971Ranks.rank252 27758
    · exact Checkpoint.Stock6971Ranks.rank270 34973
    · exact Checkpoint.Stock6971Ranks.rank303 43957
    · exact Checkpoint.Stock6971Ranks.rank347 79307
    · exact Checkpoint.Stock6971Ranks.rank373 133661
    · exact Checkpoint.Stock6971Ranks.rank386 140635
    · exact Checkpoint.Stock6971Ranks.rank359 136716
    · exact Checkpoint.Stock6971Ranks.rank386 140635
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2056⟩
    · exact ⟨_, cover2057⟩
    · exact ⟨_, cover2058⟩
    · exact ⟨_, cover2059⟩
    · exact ⟨_, cover2060⟩
    · exact ⟨_, cover2061⟩
    · exact ⟨_, cover2062⟩
    · exact ⟨_, cover2064⟩
    · exact ⟨_, cover2065⟩
    · exact ⟨_, cover2063⟩
    · exact ⟨_, cover2065⟩

def price : EarlyPrice := ⟨2, 19, 10, 85/100, 80/100, ![1041346342905, 135852073940, 22287855030, 1173066230], 3134205068215030⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle76

namespace Lower6960.Stock6971Transfer.Saved76
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle76.price Lower6960.Stock6971RescueData.Middle76.price :=
  ⟨336, 3869, 177, 2669, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle76.plan Lower6960.Stock6971RescueData.Middle76.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 19 19 :=
  ⟨Lower6960.Stock6971MainCases.Middle76.plan, Lower6960.Stock6971MainCases.Middle76.price, Lower6960.Stock6971MainCases.Middle76.valid, Lower6960.Stock6971MainCases.Middle76.priced, Lower6960.Stock6971MainCases.Middle76.sources,
   Lower6960.Stock6971RescueData.Middle76.plan, Lower6960.Stock6971RescueData.Middle76.price, Lower6960.Stock6971RescueData.Middle76.sources, Lower6960.Stock6971RescueData.Middle76.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved76


namespace Lower6960.Stock6971MainCases.Middle77
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank30 1501, bank40 1714, bank49 2130, bank58 2054, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank126 11206, bank153 5200, bank199 7608, bank186 19684, bank175 25973, bank169 29097] i
  head := src2762
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15027, 125990, 584736, 2139818],
    ![12303, 98747, 446479, 1590545],
    ![53398/9, 429292/9, 446479, 1590545],
    ![29433/8, 232387/8, 2103940/9, 820248],
    ![63824/25, 502296/25, 313709/2, 2253001/4],
    ![72196/49, 570054/49, 2569354/25, 9012212/25],
    ![40539/50, 336161/50, 71355, 1134225/4],
    ![95180/121, 717240/121, 3226184/49, 10799932/49],
    ![95180/121, 717240/121, 116003/2, 870489/4],
    ![63754/121, 751724/147, 770661/16, 10363518/49],
    ![63754/121, 751724/147, 770661/16, 588896/3],
    ![63754/121, 605203/121, 770661/16, 9114361/64],
    ![1355575/3362, 605203/121, 770661/16, 9114361/64],
    ![1355575/3362, 7195568/1681, 1999400/49, 6760000/49],
    ![1355575/3362, 1756100/441, 4332756/121, 14470416/121],
    ![481425/1369, 1756100/441, 4332756/121, 14470416/121],
    ![929061/2738, 1756100/441, 4332756/121, 14470416/121],
    ![459151/1369, 1756100/441, 4332756/121, 14470416/121]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 20 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5258, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2762⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_175_25973
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [254263066, 330421184, 330304637, 330695863, 329380663, 331260180, 329470694, 148007347, 148015753, 148548054, 148257042, 70913668, 71985065, 90016352, 104062727, 102397073, 172034813, 223336812], [1426491, 1042518, 1042837, 1041764, 1045374, 1040215, 1045126, 2604000, 2603860, 2594996, 2599842, 5662173, 5576890, 4421283, 3789936, 3859399, 2211119, 1669977],
  ![118551646545840, 1619498228388, 204721427470, 4590627300], 138917024920296887⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 15, 12, 10, 11, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle77

namespace Lower6960.Stock6971RescueData.Middle77
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,20⟩
  bank i := ![bank236 17554, bank236 18436, bank246 20387, bank245 21920, bank252 26671, bank270 33149, bank315 50049, bank361 85238, bank332 78274, bank359 118434, bank386 125771] i
  reserve i := ![0, 1, 2, 3, 6, 10, 20, 40, 40, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 20

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank236 17554
    · exact Checkpoint.Stock6971Ranks.rank236 18436
    · exact Checkpoint.Stock6971Ranks.rank246 20387
    · exact Checkpoint.Stock6971Ranks.rank245 21920
    · exact Checkpoint.Stock6971Ranks.rank252 26671
    · exact Checkpoint.Stock6971Ranks.rank270 33149
    · exact Checkpoint.Stock6971Ranks.rank315 50049
    · exact Checkpoint.Stock6971Ranks.rank361 85238
    · exact Checkpoint.Stock6971Ranks.rank332 78274
    · exact Checkpoint.Stock6971Ranks.rank359 118434
    · exact Checkpoint.Stock6971Ranks.rank386 125771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2066⟩
    · exact ⟨_, cover2067⟩
    · exact ⟨_, cover2068⟩
    · exact ⟨_, cover2069⟩
    · exact ⟨_, cover2070⟩
    · exact ⟨_, cover2071⟩
    · exact ⟨_, cover2072⟩
    · exact ⟨_, cover2074⟩
    · exact ⟨_, cover2073⟩
    · exact ⟨_, cover2075⟩
    · exact ⟨_, cover2076⟩

def price : EarlyPrice := ⟨2, 20, 10, 85/100, 80/100, ![980299169178, 134324661943, 23460897180, 1173066230], 2782657368160150⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle77

namespace Lower6960.Stock6971Transfer.Saved77
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle77.price Lower6960.Stock6971RescueData.Middle77.price :=
  ⟨335, 3982, 177, 2423, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle77.plan Lower6960.Stock6971RescueData.Middle77.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 20 20 :=
  ⟨Lower6960.Stock6971MainCases.Middle77.plan, Lower6960.Stock6971MainCases.Middle77.price, Lower6960.Stock6971MainCases.Middle77.valid, Lower6960.Stock6971MainCases.Middle77.priced, Lower6960.Stock6971MainCases.Middle77.sources,
   Lower6960.Stock6971RescueData.Middle77.plan, Lower6960.Stock6971RescueData.Middle77.price, Lower6960.Stock6971RescueData.Middle77.sources, Lower6960.Stock6971RescueData.Middle77.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved77


namespace Lower6960.Stock6971MainCases.Middle78
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank9 1210, bank17 1319, bank24 1404, bank30 1501, bank40 1714, bank49 2130, bank58 2054, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank126 11206, bank161 5142, bank199 7608, bank162 16965, bank178 23472, bank170 28384, bank213 8827] i
  head := src2763
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15063, 125705, 584415, 2127671],
    ![12303, 98108, 887207/2, 3138135/2],
    ![53398/9, 426523/9, 887207/2, 3138135/2],
    ![29433/8, 461721/16, 696722/3, 809172],
    ![63824/25, 498959/25, 313709/2, 2253001/4],
    ![72196/49, 566291/49, 2552527/25, 8890518/25],
    ![40539/50, 668133/100, 71355, 1134225/4],
    ![95180/121, 712270/121, 3204032/49, 1522014/7],
    ![95180/121, 712270/121, 116003/2, 1522014/7],
    ![63754/121, 249202/49, 770661/16, 1460511/7],
    ![63754/121, 249202/49, 770661/16, 193648],
    ![63754/121, 600659/121, 770661/16, 9114361/64],
    ![1355575/3362, 600659/121, 770661/16, 9114361/64],
    ![1355575/3362, 7168956/1681, 8051793/196, 6610041/49],
    ![1355575/3362, 1744030/441, 4332756/121, 14470416/121],
    ![483776/1323, 1744030/441, 4332756/121, 14470416/121],
    ![939225/2738, 1744030/441, 4332756/121, 14470416/121],
    ![920087/2738, 1744030/441, 4332756/121, 14470416/121],
    ![920087/2738, 5222126/1369, 1816675/52, 1896447/16]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 14, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 25, 25] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 21 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5187, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2763⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_65_162_16965
    · exact Checkpoint.MidJoinStockFreeRows.free_76_178_23472
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
    · exact Checkpoint.MidJoinStockFreeRows.free_76_213_8827
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [253156741, 327835046, 327884130, 328483225, 327566228, 328618384, 327927736, 150492029, 150340294, 150484178, 150382262, 72396804, 72493904, 87413784, 87490355, 100000000, 150617209, 101901537, 233302171], [1432159, 1049616, 1049481, 1047837, 1050912, 1047466, 1049362, 2562625, 2565152, 2562756, 2564453, 5544116, 5536387, 4552724, 4548856, 3960723, 2560541, 3880345, 1587918],
  ![123841458410220, 1608685549304, 209971953900, 4711149310], 139770380429282164⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 4, 3, 3, 7, 7, 7, 7, 15, 15, 12, 12, 11, 7, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle78

namespace Lower6960.Stock6971RescueData.Middle78
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,21⟩
  bank i := ![bank246 17151, bank245 18367, bank245 18995, bank252 22540, bank245 20453, bank271 27226, bank303 37728, bank348 61233, bank332 68286, bank359 102712, bank387 108301] i
  reserve i := ![0, 1, 2, 4, 4, 8, 16, 32, 40, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 21

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank246 17151
    · exact Checkpoint.Stock6971Ranks.rank245 18367
    · exact Checkpoint.Stock6971Ranks.rank245 18995
    · exact Checkpoint.Stock6971Ranks.rank252 22540
    · exact Checkpoint.Stock6971Ranks.rank245 20453
    · exact Checkpoint.Stock6971Ranks.rank271 27226
    · exact Checkpoint.Stock6971Ranks.rank303 37728
    · exact Checkpoint.Stock6971Ranks.rank348 61233
    · exact Checkpoint.Stock6971Ranks.rank332 68286
    · exact Checkpoint.Stock6971Ranks.rank359 102712
    · exact Checkpoint.Stock6971Ranks.rank387 108301
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2077⟩
    · exact ⟨_, cover2078⟩
    · exact ⟨_, cover2079⟩
    · exact ⟨_, cover2081⟩
    · exact ⟨_, cover2080⟩
    · exact ⟨_, cover2082⟩
    · exact ⟨_, cover2083⟩
    · exact ⟨_, cover2084⟩
    · exact ⟨_, cover2085⟩
    · exact ⟨_, cover2086⟩
    · exact ⟨_, cover2087⟩

def price : EarlyPrice := ⟨2, 21, 10, 80/100, 80/100, ![886339066234, 131290600713, 25124984380, 1196449610], 3064149726993832⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle78

namespace Lower6960.Stock6971Transfer.Saved78
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle78.price Lower6960.Stock6971RescueData.Middle78.price :=
  ⟨336, 3814, 177, 2217, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle78.plan Lower6960.Stock6971RescueData.Middle78.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 21 21 :=
  ⟨Lower6960.Stock6971MainCases.Middle78.plan, Lower6960.Stock6971MainCases.Middle78.price, Lower6960.Stock6971MainCases.Middle78.valid, Lower6960.Stock6971MainCases.Middle78.priced, Lower6960.Stock6971MainCases.Middle78.sources,
   Lower6960.Stock6971RescueData.Middle78.plan, Lower6960.Stock6971RescueData.Middle78.price, Lower6960.Stock6971RescueData.Middle78.sources, Lower6960.Stock6971RescueData.Middle78.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved78


namespace Lower6960.Stock6971MainCases.Middle79
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 65, 76, 76] i
  bank i := ![bank5 1094, bank9 1210, bank17 1319, bank24 1404, bank30 1501, bank40 1714, bank49 2130, bank58 2054, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank126 11206, bank161 5142, bank199 7608, bank160 17407, bank177 24344, bank170 28384] i
  head := src2764
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15063, 125498, 583242, 2118218],
    ![12303, 97487, 440809, 1548195],
    ![53398/9, 423832/9, 440809, 1548195],
    ![29433/8, 229377/8, 692260/3, 798408],
    ![63824/25, 495716/25, 313709/2, 2253001/4],
    ![72196/49, 562634/49, 2536174/25, 8772252/25],
    ![40539/50, 332031/50, 71355, 1134225/4],
    ![95180/121, 707440/121, 3182504/49, 10512372/49],
    ![95180/121, 707440/121, 116003/2, 10512372/49],
    ![63754/121, 247868/49, 770661/16, 10087578/49],
    ![63754/121, 247868/49, 770661/16, 191072],
    ![63754/121, 596243/121, 770661/16, 9114361/64],
    ![1355575/3362, 596243/121, 770661/16, 9114361/64],
    ![1355575/3362, 7120104/1681, 3998745/98, 6579189/49],
    ![1355575/3362, 1732300/441, 4332756/121, 14470416/121],
    ![481552/1323, 1732300/441, 4332756/121, 14470416/121],
    ![935333/2738, 1732300/441, 4332756/121, 14470416/121],
    ![920087/2738, 1732300/441, 4332756/121, 14470416/121]]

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

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 22 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5118, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2764⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_65_160_17407
    · exact Checkpoint.MidJoinStockFreeRows.free_76_177_24344
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [251793370, 327444610, 327504831, 327445160, 326869614, 326782045, 327432412, 161646755, 161882086, 162184729, 162174565, 72248836, 72565310, 69300326, 86436716, 100000000, 100000000, 223505641], [1439145, 1051535, 1051226, 1051532, 1054481, 1054930, 1051597, 2376879, 2372960, 2367920, 2368090, 5555894, 5530703, 5796832, 4606830, 3960723, 3960723, 1668587],
  ![118641264355620, 1619314823024, 201155076900, 5910119700], 137256104627638552⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 16, 13, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle79

namespace Lower6960.Stock6971RescueData.Middle79
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,22⟩
  bank i := ![bank227 12912, bank237 14275, bank237 14867, bank246 17665, bank252 21621, bank270 26844, bank316 38818, bank359 75848, bank386 102261, bank359 89672, bank374 89022] i
  reserve i := ![0, 1, 2, 4, 6, 10, 20, 50, 65, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 22

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank227 12912
    · exact Checkpoint.Stock6971Ranks.rank237 14275
    · exact Checkpoint.Stock6971Ranks.rank237 14867
    · exact Checkpoint.Stock6971Ranks.rank246 17665
    · exact Checkpoint.Stock6971Ranks.rank252 21621
    · exact Checkpoint.Stock6971Ranks.rank270 26844
    · exact Checkpoint.Stock6971Ranks.rank316 38818
    · exact Checkpoint.Stock6971Ranks.rank359 75848
    · exact Checkpoint.Stock6971Ranks.rank386 102261
    · exact Checkpoint.Stock6971Ranks.rank359 89672
    · exact Checkpoint.Stock6971Ranks.rank374 89022
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2088⟩
    · exact ⟨_, cover2089⟩
    · exact ⟨_, cover2090⟩
    · exact ⟨_, cover2091⟩
    · exact ⟨_, cover2092⟩
    · exact ⟨_, cover2093⟩
    · exact ⟨_, cover2094⟩
    · exact ⟨_, cover2095⟩
    · exact ⟨_, cover2098⟩
    · exact ⟨_, cover2096⟩
    · exact ⟨_, cover2097⟩

def price : EarlyPrice := ⟨2, 22, 10, 80/100, 80/100, ![876760248750, 133693157453, 25806987500, 1173066230], 2199838745863362⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle79

namespace Lower6960.Stock6971Transfer.Saved79
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle79.price Lower6960.Stock6971RescueData.Middle79.price :=
  ⟨336, 3928, 177, 2051, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle79.plan Lower6960.Stock6971RescueData.Middle79.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 22 22 :=
  ⟨Lower6960.Stock6971MainCases.Middle79.plan, Lower6960.Stock6971MainCases.Middle79.price, Lower6960.Stock6971MainCases.Middle79.valid, Lower6960.Stock6971MainCases.Middle79.priced, Lower6960.Stock6971MainCases.Middle79.sources,
   Lower6960.Stock6971RescueData.Middle79.plan, Lower6960.Stock6971RescueData.Middle79.price, Lower6960.Stock6971RescueData.Middle79.sources, Lower6960.Stock6971RescueData.Middle79.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved79

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockVariants10. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle80
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank13 1183, bank18 1295, bank24 1404, bank30 1501, bank40 1714, bank49 2130, bank58 2054, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank126 11206, bank153 5200, bank199 7608, bank212 8810, bank180 21819, bank170 28384] i
  head := src2765
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15261, 125358, 583516, 2089275],
    ![25417/2, 96990, 440419, 2987075/2],
    ![54680/9, 422150/9, 440419, 2987075/2],
    ![29433/8, 227915/8, 2063588/9, 787800],
    ![63824/25, 98504/5, 313709/2, 2253001/4],
    ![72196/49, 559030/49, 2520058/25, 346228],
    ![40539/50, 13201/2, 71355, 1134225/4],
    ![95180/121, 63880/11, 3161288/49, 10372700/49],
    ![95180/121, 63880/11, 116003/2, 10372700/49],
    ![63754/121, 739660/147, 770661/16, 9953550/49],
    ![63754/121, 739660/147, 770661/16, 565600/3],
    ![63754/121, 591891/121, 770661/16, 9114361/64],
    ![1355575/3362, 591891/121, 770661/16, 9114361/64],
    ![1355575/3362, 7050800/1681, 3948925/98, 6565000/49],
    ![1355575/3362, 81940/21, 4332756/121, 14407650/121],
    ![1355575/3362, 278775/74, 46340245/1352, 77858375/676],
    ![25627/74, 278775/74, 46340245/1352, 77858375/676],
    ![920087/2738, 278775/74, 46340245/1352, 77858375/676]]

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

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 23 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5050, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2765⟩⟩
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

def price : Pricing := ⟨55/100, 90/100, [251731286, 325412055, 324808844, 325036910, 326236397, 325089316, 325641040, 150704297, 150720313, 150661781, 150508697, 69211429, 65774562, 68468368, 96210179, 96202967, 100000000, 221597970], [1439463, 1061949, 1065040, 1063871, 1057725, 1063603, 1060776, 2559090, 2558824, 2559798, 2562348, 5804900, 6116836, 5872342, 4120919, 4121223, 3960723, 1684295],
  ![117628634435400, 1621384967100, 199438173000, 5987105220], 136251206725027463⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 16, 16, 11, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle80

namespace Lower6960.Stock6971RescueData.Middle80
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,23⟩
  bank i := ![bank228 11191, bank237 13012, bank245 16276, bank245 16759, bank252 19729, bank253 19778, bank271 24892, bank333 45628, bank387 89198, bank359 79188, bank371 99780] i
  reserve i := ![0, 1, 3, 4, 6, 8, 13, 32, 65, 65, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 23

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank228 11191
    · exact Checkpoint.Stock6971Ranks.rank237 13012
    · exact Checkpoint.Stock6971Ranks.rank245 16276
    · exact Checkpoint.Stock6971Ranks.rank245 16759
    · exact Checkpoint.Stock6971Ranks.rank252 19729
    · exact Checkpoint.Stock6971Ranks.rank253 19778
    · exact Checkpoint.Stock6971Ranks.rank271 24892
    · exact Checkpoint.Stock6971Ranks.rank333 45628
    · exact Checkpoint.Stock6971Ranks.rank387 89198
    · exact Checkpoint.Stock6971Ranks.rank359 79188
    · exact Checkpoint.Stock6971Ranks.rank371 99780
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2099⟩
    · exact ⟨_, cover2100⟩
    · exact ⟨_, cover2101⟩
    · exact ⟨_, cover2102⟩
    · exact ⟨_, cover2103⟩
    · exact ⟨_, cover2104⟩
    · exact ⟨_, cover2105⟩
    · exact ⟨_, cover2106⟩
    · exact ⟨_, cover2108⟩
    · exact ⟨_, cover2107⟩
    · exact ⟨_, cover2109⟩

def price : EarlyPrice := ⟨2, 23, 10, 80/100, 70/100, ![894374537700, 132329828679, 27517837550, 1196449610], 2065521081991369⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle80

namespace Lower6960.Stock6971Transfer.Saved80
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle80.price Lower6960.Stock6971RescueData.Middle80.price :=
  ⟨336, 3767, 163, 1828, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle80.plan Lower6960.Stock6971RescueData.Middle80.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 23 23 :=
  ⟨Lower6960.Stock6971MainCases.Middle80.plan, Lower6960.Stock6971MainCases.Middle80.price, Lower6960.Stock6971MainCases.Middle80.valid, Lower6960.Stock6971MainCases.Middle80.priced, Lower6960.Stock6971MainCases.Middle80.sources,
   Lower6960.Stock6971RescueData.Middle80.plan, Lower6960.Stock6971RescueData.Middle80.price, Lower6960.Stock6971RescueData.Middle80.sources, Lower6960.Stock6971RescueData.Middle80.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved80


namespace Lower6960.Stock6971MainCases.Middle81
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank35 1600, bank44 1848, bank54 2149, bank65 2772, bank84 3942, bank95 2576, bank137 3019, bank126 11206, bank153 5200, bank199 7608, bank212 8810, bank180 21819, bank170 28384] i
  head := src2766
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15218, 124914, 582082, 2092686],
    ![25417/2, 385481/4, 437605, 5894889/4],
    ![54680/9, 419470/9, 437605, 5894889/4],
    ![29433/8, 452949/16, 683530/3, 777348],
    ![63052/25, 486428/25, 157352, 2289169/4],
    ![5710/3, 260575/18, 1180679/8, 498300],
    ![18775/16, 588225/64, 304304/3, 9208584/25],
    ![89110/121, 689225/121, 446290/7, 1529781/7],
    ![89110/121, 689225/121, 446290/7, 1529781/7],
    ![63754/121, 245258/49, 770661/16, 9821493/49],
    ![63754/121, 245258/49, 770661/16, 1658944/9],
    ![63754/121, 587603/121, 770661/16, 9114361/64],
    ![1355575/3362, 587603/121, 770661/16, 9114361/64],
    ![1355575/3362, 7004168/1681, 7846327/196, 6477900/49],
    ![1355575/3362, 1709350/441, 34647039/968, 1292409/11],
    ![1355575/3362, 20494747/5476, 92082515/2704, 19404025/169],
    ![25627/74, 20494747/5476, 92082515/2704, 19404025/169],
    ![920087/2738, 20494747/5476, 92082515/2704, 19404025/169]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 5, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 0, 3, 25, 25, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 24 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4983, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2766⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_41_153_5200
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_180_21819
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [249983462, 323014400, 322282344, 323365757, 324432770, 323091553, 322588613, 147799495, 147888956, 147953756, 147937766, 68587763, 68284463, 67937951, 95794473, 95721273, 100000000, 221318217], [1450557, 1074234, 1077985, 1072434, 1066967, 1073838, 1076415, 2607461, 2605971, 2604892, 2605158, 5861505, 5889033, 5920483, 4138490, 4141585, 3960723, 1686599],
  ![117480135947940, 1621688205888, 199186395300, 6036187620], 135075046661947942⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 16, 16, 11, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle81

namespace Lower6960.Stock6971RescueData.Middle81
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,24⟩
  bank i := ![bank228 10273, bank237 12011, bank237 12372, bank246 14771, bank253 18126, bank271 22764, bank333 41770, bank359 70939, bank374 73210, bank371 88701, bank359 70939] i
  reserve i := ![0, 1, 2, 4, 8, 13, 32, 65, 65, 85, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 24

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank228 10273
    · exact Checkpoint.Stock6971Ranks.rank237 12011
    · exact Checkpoint.Stock6971Ranks.rank237 12372
    · exact Checkpoint.Stock6971Ranks.rank246 14771
    · exact Checkpoint.Stock6971Ranks.rank253 18126
    · exact Checkpoint.Stock6971Ranks.rank271 22764
    · exact Checkpoint.Stock6971Ranks.rank333 41770
    · exact Checkpoint.Stock6971Ranks.rank359 70939
    · exact Checkpoint.Stock6971Ranks.rank374 73210
    · exact Checkpoint.Stock6971Ranks.rank371 88701
    · exact Checkpoint.Stock6971Ranks.rank359 70939
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2110⟩
    · exact ⟨_, cover2111⟩
    · exact ⟨_, cover2112⟩
    · exact ⟨_, cover2113⟩
    · exact ⟨_, cover2114⟩
    · exact ⟨_, cover2115⟩
    · exact ⟨_, cover2116⟩
    · exact ⟨_, cover2117⟩
    · exact ⟨_, cover2118⟩
    · exact ⟨_, cover2119⟩
    · exact ⟨_, cover2117⟩

def price : EarlyPrice := ⟨2, 24, 10, 75/100, 70/100, ![829636507881, 119523762846, 23831905188, 993014204], 1879594714320038⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle81

namespace Lower6960.Stock6971Transfer.Saved81
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle81.price Lower6960.Stock6971RescueData.Middle81.price :=
  ⟨336, 3742, 163, 1728, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle81.plan Lower6960.Stock6971RescueData.Middle81.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 24 24 :=
  ⟨Lower6960.Stock6971MainCases.Middle81.plan, Lower6960.Stock6971MainCases.Middle81.price, Lower6960.Stock6971MainCases.Middle81.valid, Lower6960.Stock6971MainCases.Middle81.priced, Lower6960.Stock6971MainCases.Middle81.sources,
   Lower6960.Stock6971RescueData.Middle81.plan, Lower6960.Stock6971RescueData.Middle81.price, Lower6960.Stock6971RescueData.Middle81.sources, Lower6960.Stock6971RescueData.Middle81.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved81


namespace Lower6960.Stock6971MainCases.Middle82
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 40, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank35 1600, bank44 1848, bank54 2149, bank65 2772, bank84 3942, bank95 2576, bank137 3019, bank126 11206, bank149 5119, bank199 7608, bank181 21723, bank212 8810, bank170 28384] i
  head := src2767
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15218, 124719, 580977, 2083781],
    ![25417/2, 95769, 434875, 2908997/2],
    ![54680/9, 416870/9, 434875, 2908997/2],
    ![29433/8, 225077/8, 2037980/9, 767208],
    ![63052/25, 483438/25, 157352, 2289169/4],
    ![5710/3, 129475/9, 586667/4, 491800],
    ![18775/16, 292325/32, 304304/3, 9088464/25],
    ![89110/121, 685000/121, 443560/7, 1509826/7],
    ![89110/121, 685000/121, 443560/7, 1509826/7],
    ![63754/121, 104572/21, 770661/16, 9693378/49],
    ![63754/121, 104572/21, 770661/16, 1658944/9],
    ![63754/121, 583443/121, 770661/16, 9114361/64],
    ![1355575/3362, 583443/121, 770661/16, 9114361/64],
    ![1355575/3362, 425343/100, 3844369/98, 26204161/196],
    ![1355575/3362, 188700/49, 17212467/484, 14031054/121],
    ![474397/1369, 188700/49, 17212467/484, 14031054/121],
    ![474397/1369, 10182081/2738, 45751195/1352, 19404025/169],
    ![920087/2738, 10182081/2738, 45751195/1352, 19404025/169]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 5, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 25 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4918, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2767⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [248689052, 321561290, 321420303, 321368094, 321251202, 321057384, 320421087, 142222614, 140278143, 141015819, 140880920, 67964097, 65625901, 67273981, 93087887, 97011883, 148661497, 221046815], [1461216, 1081679, 1082401, 1082669, 1083268, 1084261, 1087521, 2725387, 2768085, 2751886, 2754849, 5918110, 6130328, 5980746, 4266156, 4087030, 2593107, 1688834],
  ![117336070338300, 1621982773600, 198942133500, 6097628340], 134163358899540692⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 16, 16, 16, 12, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle82

namespace Lower6960.Stock6971RescueData.Middle82
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,25⟩
  bank i := ![bank222 8526, bank228 9876, bank237 11510, bank237 11827, bank237 12176, bank246 14397, bank253 17502, bank304 26529, bank333 41651, bank371 80160, bank385 83252] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 20, 40, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 25

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank222 8526
    · exact Checkpoint.Stock6971Ranks.rank228 9876
    · exact Checkpoint.Stock6971Ranks.rank237 11510
    · exact Checkpoint.Stock6971Ranks.rank237 11827
    · exact Checkpoint.Stock6971Ranks.rank237 12176
    · exact Checkpoint.Stock6971Ranks.rank246 14397
    · exact Checkpoint.Stock6971Ranks.rank253 17502
    · exact Checkpoint.Stock6971Ranks.rank304 26529
    · exact Checkpoint.Stock6971Ranks.rank333 41651
    · exact Checkpoint.Stock6971Ranks.rank371 80160
    · exact Checkpoint.Stock6971Ranks.rank385 83252
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2120⟩
    · exact ⟨_, cover2121⟩
    · exact ⟨_, cover2122⟩
    · exact ⟨_, cover2123⟩
    · exact ⟨_, cover2124⟩
    · exact ⟨_, cover2125⟩
    · exact ⟨_, cover2126⟩
    · exact ⟨_, cover2127⟩
    · exact ⟨_, cover2128⟩
    · exact ⟨_, cover2129⟩
    · exact ⟨_, cover2130⟩

def price : EarlyPrice := ⟨2, 25, 10, 75/100, 70/100, ![811115661044, 138486910144, 29910693790, 1196449610], 1592210683448471⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle82

namespace Lower6960.Stock6971Transfer.Saved82
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle82.price Lower6960.Stock6971RescueData.Middle82.price :=
  ⟨336, 3718, 163, 1658, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle82.plan Lower6960.Stock6971RescueData.Middle82.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 25 25 :=
  ⟨Lower6960.Stock6971MainCases.Middle82.plan, Lower6960.Stock6971MainCases.Middle82.price, Lower6960.Stock6971MainCases.Middle82.valid, Lower6960.Stock6971MainCases.Middle82.priced, Lower6960.Stock6971MainCases.Middle82.sources,
   Lower6960.Stock6971RescueData.Middle82.plan, Lower6960.Stock6971RescueData.Middle82.price, Lower6960.Stock6971RescueData.Middle82.sources, Lower6960.Stock6971RescueData.Middle82.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved82


namespace Lower6960.Stock6971MainCases.Middle83
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 40, 65, 76, 76, 76] i
  bank i := ![bank5 1094, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank35 1600, bank44 1848, bank54 2149, bank65 2772, bank84 3942, bank95 2576, bank137 3019, bank126 11206, bank149 5119, bank199 7608, bank180 21819, bank212 8810, bank170 28384] i
  head := src2768
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15218, 124524, 579872, 2074876],
    ![25417/2, 380671/4, 432145, 5741099/4],
    ![54680/9, 46030, 432145, 5741099/4],
    ![29433/8, 447359/16, 2025370/9, 757068],
    ![63052/25, 480448/25, 157352, 2289169/4],
    ![5710/3, 85775/6, 1165989/8, 485300],
    ![18775/16, 581075/64, 304304/3, 8968344/25],
    ![89110/121, 680775/121, 440830/7, 1489871/7],
    ![89110/121, 680775/121, 440830/7, 1489871/7],
    ![63754/121, 728234/147, 770661/16, 9565263/49],
    ![63754/121, 728234/147, 770661/16, 1658944/9],
    ![63754/121, 579283/121, 770661/16, 9114361/64],
    ![1355575/3362, 579283/121, 770661/16, 9114361/64],
    ![1355575/3362, 1690387/400, 3844369/98, 26204161/196],
    ![1355575/3362, 1687250/441, 34202829/968, 13845609/121],
    ![25627/74, 1687250/441, 34202829/968, 13845609/121],
    ![25627/74, 20233577/5476, 90922265/2704, 13845609/121],
    ![920087/2738, 20233577/5476, 90922265/2704, 13845609/121]]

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

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 26 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4853, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2768⟩⟩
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

def price : Pricing := ⟨55/100, 90/100, [247394642, 319004062, 319029316, 319492216, 319867450, 320809909, 319569862, 147180056, 147212697, 147238641, 147494233, 67553451, 65866235, 83678254, 92233289, 97503014, 147539657, 220775414], [1471875, 1094781, 1094652, 1092280, 1090358, 1085529, 1091882, 2617775, 2617232, 2616800, 2612544, 5955381, 6108515, 4770878, 4309317, 4066270, 2611787, 1691069],
  ![117192005259480, 1622277344596, 198697872600, 5125790530], 133104176821902355⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 16, 13, 12, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle83

namespace Lower6960.Stock6971RescueData.Middle83
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,26⟩
  bank i := ![bank222 7940, bank228 9248, bank228 9538, bank222 8269, bank237 11369, bank246 14075, bank253 17304, bank333 38700, bank383 86299, bank385 77844, bank372 69838] i
  reserve i := ![0, 1, 2, 1, 4, 8, 13, 40, 110, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 26

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank222 7940
    · exact Checkpoint.Stock6971Ranks.rank228 9248
    · exact Checkpoint.Stock6971Ranks.rank228 9538
    · exact Checkpoint.Stock6971Ranks.rank222 8269
    · exact Checkpoint.Stock6971Ranks.rank237 11369
    · exact Checkpoint.Stock6971Ranks.rank246 14075
    · exact Checkpoint.Stock6971Ranks.rank253 17304
    · exact Checkpoint.Stock6971Ranks.rank333 38700
    · exact Checkpoint.Stock6971Ranks.rank383 86299
    · exact Checkpoint.Stock6971Ranks.rank385 77844
    · exact Checkpoint.Stock6971Ranks.rank372 69838
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2131⟩
    · exact ⟨_, cover2133⟩
    · exact ⟨_, cover2134⟩
    · exact ⟨_, cover2132⟩
    · exact ⟨_, cover2135⟩
    · exact ⟨_, cover2136⟩
    · exact ⟨_, cover2137⟩
    · exact ⟨_, cover2138⟩
    · exact ⟨_, cover2141⟩
    · exact ⟨_, cover2140⟩
    · exact ⟨_, cover2139⟩

def price : EarlyPrice := ⟨2, 26, 10, 70/100, 70/100, ![874434282988, 143905921573, 31107118840, 1196449610], 1564725114448818⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle83

namespace Lower6960.Stock6971Transfer.Saved83
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle83.price Lower6960.Stock6971RescueData.Middle83.price :=
  ⟨336, 3694, 153, 1496, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle83.plan Lower6960.Stock6971RescueData.Middle83.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 26 26 :=
  ⟨Lower6960.Stock6971MainCases.Middle83.plan, Lower6960.Stock6971MainCases.Middle83.price, Lower6960.Stock6971MainCases.Middle83.valid, Lower6960.Stock6971MainCases.Middle83.priced, Lower6960.Stock6971MainCases.Middle83.sources,
   Lower6960.Stock6971RescueData.Middle83.plan, Lower6960.Stock6971RescueData.Middle83.price, Lower6960.Stock6971RescueData.Middle83.sources, Lower6960.Stock6971RescueData.Middle83.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved83


namespace Lower6960.Stock6971MainCases.Middle84
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 40, 76, 76, 76, 76] i
  bank i := ![bank5 1094, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank35 1600, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank129 10859, bank151 5065, bank212 8810, bank186 19684, bank175 25973, bank169 29097] i
  head := src2769
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15265, 124338, 578741, 2056552],
    ![25417/2, 94585, 429499, 2833285/2],
    ![54680/9, 45750, 429499, 2833285/2],
    ![29433/8, 222325/8, 2013148/9, 747240],
    ![63052/25, 19102, 157352, 2289169/4],
    ![5710/3, 42625/3, 579435/4, 479000],
    ![18775/16, 288805/32, 304304/3, 1770384/5],
    ![89110/121, 676680/121, 438184/7, 1470530/7],
    ![89110/121, 676680/121, 116003/2, 1470530/7],
    ![63754/121, 724580/147, 770661/16, 9441090/49],
    ![63754/121, 724580/147, 770661/16, 536480/3],
    ![63754/121, 575251/121, 770661/16, 9114361/64],
    ![33263/82, 575251/121, 770661/16, 9114361/64],
    ![33263/82, 168493/40, 3874725/98, 25654225/196],
    ![33263/82, 10053505/2738, 45179995/1352, 295399300/2601],
    ![481425/1369, 10053505/2738, 45179995/1352, 295399300/2601],
    ![929061/2738, 10053505/2738, 45179995/1352, 295399300/2601],
    ![459151/1369, 10053505/2738, 45179995/1352, 295399300/2601]]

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

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 27 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4790, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2769⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_5_1094
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_29_1513
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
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

def price : Pricing := ⟨55/100, 90/100, [246356796, 317447216, 317072193, 318035444, 317699855, 317106076, 319020301, 146846628, 147258469, 146881953, 146986964, 67449255, 69821071, 78402292, 96967884, 112519068, 131916151, 230681328], [1480421, 1102758, 1104679, 1099744, 1101464, 1104506, 1094698, 2623851, 2616470, 2623075, 2620991, 5964838, 5749568, 5104056, 4088890, 3495930, 2951701, 1609499],
  ![122450262528960, 1611529019112, 207613195200, 6071106300], 134433655222853808⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 7, 8, 7, 16, 16, 14, 11, 10, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle84

namespace Lower6960.Stock6971RescueData.Middle84
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,27⟩
  bank i := ![bank222 7487, bank228 8756, bank228 8993, bank228 9254, bank228 9545, bank237 11257, bank246 13803, bank271 20567, bank316 30202, bank360 53188, bank383 80369] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 20, 32, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 27

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank222 7487
    · exact Checkpoint.Stock6971Ranks.rank228 8756
    · exact Checkpoint.Stock6971Ranks.rank228 8993
    · exact Checkpoint.Stock6971Ranks.rank228 9254
    · exact Checkpoint.Stock6971Ranks.rank228 9545
    · exact Checkpoint.Stock6971Ranks.rank237 11257
    · exact Checkpoint.Stock6971Ranks.rank246 13803
    · exact Checkpoint.Stock6971Ranks.rank271 20567
    · exact Checkpoint.Stock6971Ranks.rank316 30202
    · exact Checkpoint.Stock6971Ranks.rank360 53188
    · exact Checkpoint.Stock6971Ranks.rank383 80369
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2142⟩
    · exact ⟨_, cover2143⟩
    · exact ⟨_, cover2144⟩
    · exact ⟨_, cover2145⟩
    · exact ⟨_, cover2146⟩
    · exact ⟨_, cover2147⟩
    · exact ⟨_, cover2148⟩
    · exact ⟨_, cover2149⟩
    · exact ⟨_, cover2150⟩
    · exact ⟨_, cover2151⟩
    · exact ⟨_, cover2152⟩

def price : EarlyPrice := ⟨2, 27, 10, 75/100, 70/100, ![845668979032, 145836143411, 32303546960, 1196449610], 1520200726374647⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle84

namespace Lower6960.Stock6971Transfer.Saved84
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle84.price Lower6960.Stock6971RescueData.Middle84.price :=
  ⟨335, 3671, 153, 1470, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle84.plan Lower6960.Stock6971RescueData.Middle84.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 27 27 :=
  ⟨Lower6960.Stock6971MainCases.Middle84.plan, Lower6960.Stock6971MainCases.Middle84.price, Lower6960.Stock6971MainCases.Middle84.valid, Lower6960.Stock6971MainCases.Middle84.priced, Lower6960.Stock6971MainCases.Middle84.sources,
   Lower6960.Stock6971RescueData.Middle84.plan, Lower6960.Stock6971RescueData.Middle84.price, Lower6960.Stock6971RescueData.Middle84.sources, Lower6960.Stock6971RescueData.Middle84.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved84


namespace Lower6960.Stock6971MainCases.Middle85
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 16, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank35 1600, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank95 2576, bank137 3019, bank126 11206, bank161 5142, bank199 7608, bank181 21723, bank212 8810, bank170 28384] i
  head := src2770
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15507, 124591, 577877, 2023352],
    ![25417/2, 376083/4, 426937, 1399489],
    ![54680/9, 409310/9, 426937, 1399489],
    ![29433/8, 442027/16, 2001314/9, 737724],
    ![63052/25, 474744/25, 157352, 2289169/4],
    ![5710/3, 254225/18, 1151977/8, 472900],
    ![18775/16, 574255/64, 304304/3, 8739192/25],
    ![89110/121, 672715/121, 435622/7, 1451803/7],
    ![89110/121, 672715/121, 116003/2, 1451803/7],
    ![63754/121, 103006/21, 770661/16, 191844],
    ![63754/121, 103006/21, 770661/16, 1658944/9],
    ![63754/121, 571347/121, 770661/16, 9114361/64],
    ![1355575/3362, 571347/121, 770661/16, 9114361/64],
    ![1355575/3362, 6844692/1681, 7691347/196, 12158259/98],
    ![1355575/3362, 185130/49, 33779121/968, 13491837/121],
    ![474397/1369, 185130/49, 33779121/968, 13491837/121],
    ![474397/1369, 19984461/5476, 5616375/169, 13491837/121],
    ![920087/2738, 19984461/5476, 5616375/169, 13491837/121]]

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

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 28 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4729, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2770⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [246575475, 318374302, 318196270, 317927252, 317857303, 317454861, 318148201, 137930576, 137255180, 135511046, 137040362, 66615585, 72107371, 66174268, 91425754, 96020727, 129218022, 220273118], [1478620, 1098008, 1098920, 1100298, 1100657, 1102719, 1099166, 2819633, 2834464, 2872763, 2839181, 6040503, 5567155, 6080558, 4350102, 4128927, 3010948, 1695205],
  ![116925376496760, 1622822214412, 198245806200, 6199390680], 132254523936211116⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 16, 15, 16, 12, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle85

namespace Lower6960.Stock6971RescueData.Middle85
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,28⟩
  bank i := ![bank204 6309, bank222 7347, bank222 7592, bank228 8780, bank228 9018, bank237 10670, bank246 13058, bank253 16138, bank313 30632, bank346 45052, bank383 75822] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 28

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank204 6309
    · exact Checkpoint.Stock6971Ranks.rank222 7347
    · exact Checkpoint.Stock6971Ranks.rank222 7592
    · exact Checkpoint.Stock6971Ranks.rank228 8780
    · exact Checkpoint.Stock6971Ranks.rank228 9018
    · exact Checkpoint.Stock6971Ranks.rank237 10670
    · exact Checkpoint.Stock6971Ranks.rank246 13058
    · exact Checkpoint.Stock6971Ranks.rank253 16138
    · exact Checkpoint.Stock6971Ranks.rank313 30632
    · exact Checkpoint.Stock6971Ranks.rank346 45052
    · exact Checkpoint.Stock6971Ranks.rank383 75822
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2153⟩
    · exact ⟨_, cover2154⟩
    · exact ⟨_, cover2155⟩
    · exact ⟨_, cover2156⟩
    · exact ⟨_, cover2157⟩
    · exact ⟨_, cover2158⟩
    · exact ⟨_, cover2159⟩
    · exact ⟨_, cover2160⟩
    · exact ⟨_, cover2161⟩
    · exact ⟨_, cover2162⟩
    · exact ⟨_, cover2163⟩

def price : EarlyPrice := ⟨2, 28, 10, 70/100, 70/100, ![827373000168, 148305352158, 33499975080, 1196449610], 1233262505775051⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle85

namespace Lower6960.Stock6971Transfer.Saved85
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle85.price Lower6960.Stock6971RescueData.Middle85.price :=
  ⟨336, 3649, 147, 1425, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle85.plan Lower6960.Stock6971RescueData.Middle85.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 28 28 :=
  ⟨Lower6960.Stock6971MainCases.Middle85.plan, Lower6960.Stock6971MainCases.Middle85.price, Lower6960.Stock6971MainCases.Middle85.valid, Lower6960.Stock6971MainCases.Middle85.priced, Lower6960.Stock6971MainCases.Middle85.sources,
   Lower6960.Stock6971RescueData.Middle85.plan, Lower6960.Stock6971RescueData.Middle85.price, Lower6960.Stock6971RescueData.Middle85.sources, Lower6960.Stock6971RescueData.Middle85.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved85


namespace Lower6960.Stock6971MainCases.Middle86
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 16, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank29 1513, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank95 2576, bank137 3019, bank126 11206, bank161 5142, bank199 7608, bank181 21723, bank212 8810, bank170 28384] i
  head := src2771
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15511, 124423, 576784, 2014005],
    ![25417/2, 186913/2, 424375, 1399489],
    ![54680/9, 406870/9, 424375, 1399489],
    ![29433/8, 109851/4, 663160/3, 728208],
    ![63052/25, 471938/25, 157352, 2289169/4],
    ![17323/9, 84643/6, 142800, 1852029/4],
    ![18775/16, 142725/16, 304304/3, 8626464/25],
    ![89110/121, 668750/121, 433060/7, 1433076/7],
    ![89110/121, 668750/121, 116003/2, 1433076/7],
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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 0, 5, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 29 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4668, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2771⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [245361274, 316035929, 316062331, 315192424, 315013830, 313969137, 314011641, 146060921, 146085808, 146022600, 145948526, 70051731, 70416882, 82983426, 90971066, 96035997, 129783801, 220199624], [1488618, 1109989, 1109854, 1114311, 1115226, 1120578, 1120361, 2641104, 2640557, 2641945, 2643572, 5730782, 5701716, 4812200, 4373065, 4128281, 2998524, 1695810],
  ![116886364411680, 1622902006216, 198179661600, 5201616140], 131272835656492393⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 12, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle86

namespace Lower6960.Stock6971RescueData.Middle86
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,29⟩
  bank i := ![bank204 6005, bank222 7027, bank222 7232, bank222 7461, bank228 8603, bank228 9062, bank237 11116, bank271 19709, bank346 42697, bank383 72253, bank370 65010] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 65, 110, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 29

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank204 6005
    · exact Checkpoint.Stock6971Ranks.rank222 7027
    · exact Checkpoint.Stock6971Ranks.rank222 7232
    · exact Checkpoint.Stock6971Ranks.rank222 7461
    · exact Checkpoint.Stock6971Ranks.rank228 8603
    · exact Checkpoint.Stock6971Ranks.rank228 9062
    · exact Checkpoint.Stock6971Ranks.rank237 11116
    · exact Checkpoint.Stock6971Ranks.rank271 19709
    · exact Checkpoint.Stock6971Ranks.rank346 42697
    · exact Checkpoint.Stock6971Ranks.rank383 72253
    · exact Checkpoint.Stock6971Ranks.rank370 65010
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2164⟩
    · exact ⟨_, cover2165⟩
    · exact ⟨_, cover2166⟩
    · exact ⟨_, cover2167⟩
    · exact ⟨_, cover2168⟩
    · exact ⟨_, cover2169⟩
    · exact ⟨_, cover2170⟩
    · exact ⟨_, cover2171⟩
    · exact ⟨_, cover2172⟩
    · exact ⟨_, cover2174⟩
    · exact ⟨_, cover2173⟩

def price : EarlyPrice := ⟨2, 29, 10, 70/100, 70/100, ![816586065280, 151155709999, 34696403200, 1196449610], 1211372405515093⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle86

namespace Lower6960.Stock6971Transfer.Saved86
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle86.price Lower6960.Stock6971RescueData.Middle86.price :=
  ⟨336, 3627, 127, 1251, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle86.plan Lower6960.Stock6971RescueData.Middle86.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 29 29 :=
  ⟨Lower6960.Stock6971MainCases.Middle86.plan, Lower6960.Stock6971MainCases.Middle86.price, Lower6960.Stock6971MainCases.Middle86.valid, Lower6960.Stock6971MainCases.Middle86.priced, Lower6960.Stock6971MainCases.Middle86.sources,
   Lower6960.Stock6971RescueData.Middle86.plan, Lower6960.Stock6971RescueData.Middle86.price, Lower6960.Stock6971RescueData.Middle86.sources, Lower6960.Stock6971RescueData.Middle86.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved86


namespace Lower6960.Stock6971MainCases.Middle87
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank129 10859, bank161 5142, bank199 7608, bank183 20877, bank212 8810, bank174 26788, bank169 29097] i
  head := src2772
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15525, 124227, 575707, 2004460],
    ![25417/2, 371643/4, 421897, 1399489],
    ![54680/9, 404510/9, 421897, 1399489],
    ![29433/8, 436867/16, 1978034/9, 719004],
    ![64334/25, 470093/25, 158046, 2223081/4],
    ![17323/9, 168283/12, 2271407/16, 7314483/16],
    ![18775/16, 567655/64, 304304/3, 8517432/25],
    ![89110/121, 664915/121, 430582/7, 1414963/7],
    ![89110/121, 664915/121, 116003/2, 1414963/7],
    ![63754/121, 714082/147, 770661/16, 191844],
    ![63754/121, 714082/147, 770661/16, 516208/3],
    ![63754/121, 563667/121, 770661/16, 13914571/98],
    ![33263/82, 563667/121, 770661/16, 13914571/98],
    ![33263/82, 6759732/1681, 7596907/196, 11849739/98],
    ![33263/82, 78370/21, 33369081/968, 57881664/529],
    ![954471/2738, 78370/21, 33369081/968, 57881664/529],
    ![954471/2738, 19743381/5476, 5616375/169, 284237030/2601],
    ![462882/1369, 19743381/5476, 5616375/169, 284237030/2601],
    ![459151/1369, 19743381/5476, 5616375/169, 284237030/2601]]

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

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 30 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4609, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2772⟩⟩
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

def price : Pricing := ⟨55/100, 90/100, [244209569, 313781638, 314454689, 314691250, 314349735, 312846027, 313761856, 142145762, 139680948, 140586927, 140928863, 72279633, 72666645, 81574560, 90512376, 93062905, 119222349, 100000000, 219782480], [1498102, 1121539, 1118091, 1116879, 1118628, 1126333, 1121640, 2727075, 2781198, 2761304, 2753796, 5553443, 5522637, 4895986, 4396231, 4267418, 3290287, 3960723, 1699245],
  ![116664936033600, 1623354941200, 197804232000, 5229171780], 130318153973582701⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle87

namespace Lower6960.Stock6971RescueData.Middle87
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,30⟩
  bank i := ![bank196 5172, bank204 5962, bank221 7413, bank222 7353, bank228 8658, bank237 10601, bank242 13209, bank304 22932, bank357 50328, bank380 77132, bank370 61825] i
  reserve i := ![0, 1, 3, 4, 6, 10, 16, 32, 85, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 30

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank196 5172
    · exact Checkpoint.Stock6971Ranks.rank204 5962
    · exact Checkpoint.Stock6971Ranks.rank221 7413
    · exact Checkpoint.Stock6971Ranks.rank222 7353
    · exact Checkpoint.Stock6971Ranks.rank228 8658
    · exact Checkpoint.Stock6971Ranks.rank237 10601
    · exact Checkpoint.Stock6971Ranks.rank242 13209
    · exact Checkpoint.Stock6971Ranks.rank304 22932
    · exact Checkpoint.Stock6971Ranks.rank357 50328
    · exact Checkpoint.Stock6971Ranks.rank380 77132
    · exact Checkpoint.Stock6971Ranks.rank370 61825
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2175⟩
    · exact ⟨_, cover2176⟩
    · exact ⟨_, cover2177⟩
    · exact ⟨_, cover2178⟩
    · exact ⟨_, cover2179⟩
    · exact ⟨_, cover2180⟩
    · exact ⟨_, cover2181⟩
    · exact ⟨_, cover2182⟩
    · exact ⟨_, cover2183⟩
    · exact ⟨_, cover2185⟩
    · exact ⟨_, cover2184⟩

def price : EarlyPrice := ⟨2, 30, 10, 70/100, 70/100, ![901786849700, 157286745386, 35892828250, 1196449610], 1091318012836428⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle87

namespace Lower6960.Stock6971Transfer.Saved87
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle87.price Lower6960.Stock6971RescueData.Middle87.price :=
  ⟨335, 3605, 116, 1159, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle87.plan Lower6960.Stock6971RescueData.Middle87.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 30 30 :=
  ⟨Lower6960.Stock6971MainCases.Middle87.plan, Lower6960.Stock6971MainCases.Middle87.price, Lower6960.Stock6971MainCases.Middle87.valid, Lower6960.Stock6971MainCases.Middle87.priced, Lower6960.Stock6971MainCases.Middle87.sources,
   Lower6960.Stock6971RescueData.Middle87.plan, Lower6960.Stock6971RescueData.Middle87.price, Lower6960.Stock6971RescueData.Middle87.sources, Lower6960.Stock6971RescueData.Middle87.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved87

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockVariants11. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle88
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 11, 16, 17, 23, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank30 1501, bank40 1714, bank50 1914, bank57 2225, bank74 2799, bank96 2705, bank92 3992, bank137 3019, bank129 10859, bank161 5142, bank199 7608, bank183 20877, bank212 8810, bank174 26788, bank169 29097] i
  head := src2773
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15634, 124206, 574016, 1975838],
    ![25417/2, 184767/2, 419503, 1399489],
    ![54680/9, 402230/9, 419503, 1399489],
    ![29433/8, 27151, 1966976/9, 710112],
    ![63824/25, 469114/25, 313709/2, 2253001/4],
    ![72196/49, 532636/49, 2402032/25, 2937796/9],
    ![81680/81, 66500/9, 674386/9, 726044/3],
    ![81680/81, 66500/9, 674386/9, 726044/3],
    ![227956/289, 1716396/289, 116003/2, 25482096/121],
    ![227956/289, 150991/27, 1017095/18, 1539145/9],
    ![21715/32, 150991/27, 107285/2, 1539145/9],
    ![21715/32, 560019/121, 2462654/49, 6871244/49],
    ![33263/82, 560019/121, 2462654/49, 6871244/49],
    ![33263/82, 6719376/1681, 269716/7, 5851596/49],
    ![33263/82, 545360/147, 4146789/121, 57881664/529],
    ![954471/2738, 545360/147, 4146789/121, 57881664/529],
    ![954471/2738, 4907217/1369, 5616375/169, 280721840/2601],
    ![462882/1369, 4907217/1369, 5616375/169, 280721840/2601],
    ![459151/1369, 4907217/1369, 5616375/169, 280721840/2601]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 5, 6, 0, 0, 6, 6, 0, 0, 7, 0, 0, 0, 8, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 31 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4552, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2773⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_30_1501
    · exact Checkpoint.MidJoinStockFreeRows.free_6_40_1714
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_11_57_2225
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_17_96_2705
    · exact Checkpoint.MidJoinStockFreeRows.free_23_92_3992
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_129_10859
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [243520700, 313265142, 313710176, 313808975, 313388005, 313758981, 145473979, 145491475, 145452398, 103842298, 104728046, 73708983, 75679515, 80918642, 89959085, 92591054, 118757592, 100000000, 219713806], [1503774, 1124185, 1121905, 1121399, 1123556, 1121655, 2653992, 2653608, 2654466, 3798309, 3766804, 5439667, 5292388, 4934994, 4424175, 4291249, 3303299, 3960723, 1699810],
  ![116628482500920, 1623429329084, 197742425400, 5262409670], 129927136270715601⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 8, 8, 8, 11, 10, 15, 14, 13, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle88

namespace Lower6960.Stock6971RescueData.Middle88
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,31⟩
  bank i := ![bank196 4956, bank204 5736, bank204 5931, bank204 5736, bank222 7061, bank228 8331, bank228 8728, bank237 10186, bank243 12437, bank301 23244, bank380 73660] i
  reserve i := ![0, 1, 2, 1, 4, 6, 8, 10, 16, 40, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 31

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank196 4956
    · exact Checkpoint.Stock6971Ranks.rank204 5736
    · exact Checkpoint.Stock6971Ranks.rank204 5931
    · exact Checkpoint.Stock6971Ranks.rank204 5736
    · exact Checkpoint.Stock6971Ranks.rank222 7061
    · exact Checkpoint.Stock6971Ranks.rank228 8331
    · exact Checkpoint.Stock6971Ranks.rank228 8728
    · exact Checkpoint.Stock6971Ranks.rank237 10186
    · exact Checkpoint.Stock6971Ranks.rank243 12437
    · exact Checkpoint.Stock6971Ranks.rank301 23244
    · exact Checkpoint.Stock6971Ranks.rank380 73660
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2186⟩
    · exact ⟨_, cover2187⟩
    · exact ⟨_, cover2188⟩
    · exact ⟨_, cover2187⟩
    · exact ⟨_, cover2189⟩
    · exact ⟨_, cover2190⟩
    · exact ⟨_, cover2191⟩
    · exact ⟨_, cover2192⟩
    · exact ⟨_, cover2193⟩
    · exact ⟨_, cover2194⟩
    · exact ⟨_, cover2195⟩

def price : EarlyPrice := ⟨2, 31, 10, 70/100, 70/100, ![889900529060, 160174516642, 37089256370, 1196449610], 1056048891637852⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle88

namespace Lower6960.Stock6971Transfer.Saved88
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle88.price Lower6960.Stock6971RescueData.Middle88.price :=
  ⟨335, 3584, 116, 1156, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle88.plan Lower6960.Stock6971RescueData.Middle88.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 31 31 :=
  ⟨Lower6960.Stock6971MainCases.Middle88.plan, Lower6960.Stock6971MainCases.Middle88.price, Lower6960.Stock6971MainCases.Middle88.valid, Lower6960.Stock6971MainCases.Middle88.priced, Lower6960.Stock6971MainCases.Middle88.sources,
   Lower6960.Stock6971RescueData.Middle88.plan, Lower6960.Stock6971RescueData.Middle88.price, Lower6960.Stock6971RescueData.Middle88.sources, Lower6960.Stock6971RescueData.Middle88.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved88


namespace Lower6960.Stock6971MainCases.Middle89
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank130 10521, bank161 5142, bank212 8810, bank186 19684, bank175 25973, bank169 29097] i
  head := src2774
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15525, 123888, 573786, 1988979],
    ![25417/2, 183731/2, 417151, 1399489],
    ![54680/9, 133330/3, 417151, 1399489],
    ![29433/8, 54001/2, 1956112/9, 701376],
    ![64334/25, 464782/25, 158046, 2223081/4],
    ![17323/9, 27727/2, 561439/4, 445947],
    ![18775/16, 17545/2, 304304/3, 8308608/25],
    ![89110/121, 657570/121, 425836/7, 1380272/7],
    ![89110/121, 657570/121, 116003/2, 1380272/7],
    ![63754/121, 707528/147, 770661/16, 191844],
    ![63754/121, 707528/147, 770661/16, 503552/3],
    ![63754/121, 50585/11, 770661/16, 6786712/49],
    ![33463/82, 50585/11, 770661/16, 6786712/49],
    ![33463/82, 6679728/1681, 38306, 5779608/49],
    ![33463/82, 4879091/1369, 5616375/169, 277268320/2601],
    ![481425/1369, 4879091/1369, 5616375/169, 277268320/2601],
    ![929061/2738, 4879091/1369, 5616375/169, 277268320/2601],
    ![459151/1369, 4879091/1369, 5616375/169, 277268320/2601]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 0, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 32 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4496, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2774⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_41_130_10521
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_175_25973
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [241924596, 311127446, 311278003, 311354470, 310817556, 311127659, 311038658, 145624690, 145623050, 145718924, 145463360, 68960557, 68904689, 75172420, 94153661, 110580205, 121077487, 229179952], [1516917, 1135138, 1134367, 1133975, 1136726, 1135137, 1135593, 2650683, 2650719, 2648614, 2654225, 5827670, 5832741, 5327464, 4212330, 3563339, 3238349, 1621862],
  ![121653302120640, 1613158373888, 206261956800, 6336841630], 130924576410436193⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 16, 16, 14, 12, 10, 9, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle89

namespace Lower6960.Stock6971RescueData.Middle89
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,32⟩
  bank i := ![bank195 4935, bank205 5471, bank204 5720, bank204 5911, bank222 6821, bank222 7195, bank228 8814, bank253 15395, bank330 33561, bank381 69637, bank356 51685] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 65, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 32

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank195 4935
    · exact Checkpoint.Stock6971Ranks.rank205 5471
    · exact Checkpoint.Stock6971Ranks.rank204 5720
    · exact Checkpoint.Stock6971Ranks.rank204 5911
    · exact Checkpoint.Stock6971Ranks.rank222 6821
    · exact Checkpoint.Stock6971Ranks.rank222 7195
    · exact Checkpoint.Stock6971Ranks.rank228 8814
    · exact Checkpoint.Stock6971Ranks.rank253 15395
    · exact Checkpoint.Stock6971Ranks.rank330 33561
    · exact Checkpoint.Stock6971Ranks.rank381 69637
    · exact Checkpoint.Stock6971Ranks.rank356 51685
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2196⟩
    · exact ⟨_, cover2197⟩
    · exact ⟨_, cover2198⟩
    · exact ⟨_, cover2199⟩
    · exact ⟨_, cover2200⟩
    · exact ⟨_, cover2201⟩
    · exact ⟨_, cover2202⟩
    · exact ⟨_, cover2203⟩
    · exact ⟨_, cover2204⟩
    · exact ⟨_, cover2206⟩
    · exact ⟨_, cover2205⟩

def price : EarlyPrice := ⟨2, 32, 10, 70/100, 70/100, ![868436550759, 161849877965, 39283357050, 1227627450], 1038847284850485⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle89

namespace Lower6960.Stock6971Transfer.Saved89
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle89.price Lower6960.Stock6971RescueData.Middle89.price :=
  ⟨335, 3563, 105, 1076, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle89.plan Lower6960.Stock6971RescueData.Middle89.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 32 32 :=
  ⟨Lower6960.Stock6971MainCases.Middle89.plan, Lower6960.Stock6971MainCases.Middle89.price, Lower6960.Stock6971MainCases.Middle89.valid, Lower6960.Stock6971MainCases.Middle89.priced, Lower6960.Stock6971MainCases.Middle89.sources,
   Lower6960.Stock6971RescueData.Middle89.plan, Lower6960.Stock6971RescueData.Middle89.price, Lower6960.Stock6971RescueData.Middle89.sources, Lower6960.Stock6971RescueData.Middle89.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved89


namespace Lower6960.Stock6971MainCases.Middle90
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 20, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank115 2949, bank168 3916, bank129 10859, bank152 5208, bank212 8810, bank183 20877, bank174 26788, bank169 29097] i
  head := src2775
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15525, 123960, 574039, 1983772],
    ![25417/2, 365427/4, 414841, 1399489],
    ![54680/9, 397790/9, 414841, 1399489],
    ![29433/8, 429643/16, 1945442/9, 692796],
    ![64334/25, 462197/25, 158046, 2223081/4],
    ![17323/9, 165427/12, 2233271/16, 7047867/16],
    ![18775/16, 558415/64, 2523583/25, 8206968/25],
    ![89110/121, 653995/121, 423526/7, 1363387/7],
    ![89110/121, 653995/121, 116003/2, 1363387/7],
    ![63754/121, 704338/147, 770661/16, 191844],
    ![63754/121, 2024090/441, 751995/16, 8696601/64],
    ![63754/121, 2024090/441, 751995/16, 126736],
    ![33263/82, 2024090/441, 751995/16, 126736],
    ![33263/82, 161332/41, 7435705/196, 3013696/25],
    ![33263/82, 19405869/5476, 5616375/169, 77616100/729],
    ![954471/2738, 19405869/5476, 5616375/169, 77616100/729],
    ![462882/1369, 19405869/5476, 5616375/169, 77616100/729],
    ![459151/1369, 19405869/5476, 5616375/169, 77616100/729]]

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

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 33 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4441, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2775⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_41_129_10859
    · exact Checkpoint.MidJoinStockFreeRows.free_41_152_5208
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [241157075, 310971435, 310909248, 310455501, 311343595, 309494491, 309692895, 146978015, 146990435, 146969023, 103686397, 52371681, 55000000, 74337462, 93039338, 110721567, 129578210, 229087181], [1523238, 1135938, 1136256, 1138581, 1134031, 1143505, 1142488, 2621140, 2620933, 2621290, 3804899, 7734299, 7355627, 5389641, 4268608, 3558424, 3003038, 1622626],
  ![121604057418420, 1613258729584, 206178462900, 6410800130], 130535283070869975⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 11, 21, 20, 15, 12, 10, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle90

namespace Lower6960.Stock6971RescueData.Middle90
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,33⟩
  bank i := ![bank196 4633, bank196 4803, bank193 4960, bank204 5712, bank204 5900, bank222 7346, bank228 8498, bank237 10637, bank253 14845, bank329 33006, bank356 49728] i
  reserve i := ![0, 1, 2, 3, 4, 8, 10, 16, 25, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 33

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank196 4633
    · exact Checkpoint.Stock6971Ranks.rank196 4803
    · exact Checkpoint.Stock6971Ranks.rank193 4960
    · exact Checkpoint.Stock6971Ranks.rank204 5712
    · exact Checkpoint.Stock6971Ranks.rank204 5900
    · exact Checkpoint.Stock6971Ranks.rank222 7346
    · exact Checkpoint.Stock6971Ranks.rank228 8498
    · exact Checkpoint.Stock6971Ranks.rank237 10637
    · exact Checkpoint.Stock6971Ranks.rank253 14845
    · exact Checkpoint.Stock6971Ranks.rank329 33006
    · exact Checkpoint.Stock6971Ranks.rank356 49728
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2207⟩
    · exact ⟨_, cover2208⟩
    · exact ⟨_, cover2209⟩
    · exact ⟨_, cover2210⟩
    · exact ⟨_, cover2211⟩
    · exact ⟨_, cover2212⟩
    · exact ⟨_, cover2213⟩
    · exact ⟨_, cover2214⟩
    · exact ⟨_, cover2215⟩
    · exact ⟨_, cover2216⟩
    · exact ⟨_, cover2217⟩

def price : EarlyPrice := ⟨2, 33, 10, 70/100, 70/100, ![639533010816, 115937695320, 27238797396, 825433314], 864789087310777⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle90

namespace Lower6960.Stock6971Transfer.Saved90
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle90.price Lower6960.Stock6971RescueData.Middle90.price :=
  ⟨335, 3543, 105, 1077, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle90.plan Lower6960.Stock6971RescueData.Middle90.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 33 33 :=
  ⟨Lower6960.Stock6971MainCases.Middle90.plan, Lower6960.Stock6971MainCases.Middle90.price, Lower6960.Stock6971MainCases.Middle90.valid, Lower6960.Stock6971MainCases.Middle90.priced, Lower6960.Stock6971MainCases.Middle90.sources,
   Lower6960.Stock6971RescueData.Middle90.plan, Lower6960.Stock6971RescueData.Middle90.price, Lower6960.Stock6971RescueData.Middle90.sources, Lower6960.Stock6971RescueData.Middle90.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved90


namespace Lower6960.Stock6971MainCases.Middle91
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 17, 23, 21, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank96 2705, bank92 3992, bank137 3019, bank129 10859, bank161 5142, bank212 8810, bank186 19684, bank174 26788, bank169 29097] i
  head := src2776
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15602, 123614, 572180, 1958831],
    ![25417/2, 181733/2, 412615, 1399489],
    ![54680/9, 131890/3, 412615, 1399489],
    ![29433/8, 106841/4, 1935160/9, 684528],
    ![64334/25, 459706/25, 158046, 2223081/4],
    ![17323/9, 27421/2, 277655/2, 1740939/4],
    ![18775/16, 138875/16, 2510492/25, 8109024/25],
    ![89110/121, 650550/121, 421300/7, 1347116/7],
    ![89110/121, 650550/121, 116003/2, 1347116/7],
    ![89110/121, 650550/121, 499630/9, 2967385/18],
    ![21715/32, 650550/121, 107285/2, 2967385/18],
    ![21715/32, 549523/121, 2415914/49, 6623686/49],
    ![33263/82, 549523/121, 2415914/49, 6623686/49],
    ![33263/82, 6603264/1681, 1855745/49, 2937796/25],
    ![33263/82, 4824848/1369, 5616375/169, 77616100/729],
    ![481425/1369, 4824848/1369, 5616375/169, 77616100/729],
    ![462882/1369, 4824848/1369, 5616375/169, 77616100/729],
    ![459151/1369, 4824848/1369, 5616375/169, 77616100/729]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 6, 6, 0, 0, 7, 0, 0, 0, 8, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 34 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4388, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2776⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_17_96_2705
    · exact Checkpoint.MidJoinStockFreeRows.free_23_92_3992
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_129_10859
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [240147804, 309242746, 308474826, 308611122, 308654239, 307020913, 307406909, 161741740, 161661228, 94763204, 119393845, 72846580, 79965569, 74081260, 92433240, 118373229, 159866887, 219516216], [1531548, 1144795, 1148729, 1148031, 1147810, 1156179, 1154201, 2375297, 2376638, 4182082, 3285486, 5508314, 4995926, 5410034, 4299219, 3314060, 2406517, 1701437],
  ![116523597777120, 1623643556844, 197564594400, 6435057090], 127969766679261994⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 11, 9, 15, 14, 15, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle91

namespace Lower6960.Stock6971RescueData.Middle91
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,34⟩
  bank i := ![bank156 3955, bank196 4661, bank193 4799, bank204 5546, bank204 5712, bank222 6745, bank222 7095, bank237 10275, bank254 14170, bank300 23157, bank369 58807] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 16, 25, 50, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 34

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank156 3955
    · exact Checkpoint.Stock6971Ranks.rank196 4661
    · exact Checkpoint.Stock6971Ranks.rank193 4799
    · exact Checkpoint.Stock6971Ranks.rank204 5546
    · exact Checkpoint.Stock6971Ranks.rank204 5712
    · exact Checkpoint.Stock6971Ranks.rank222 6745
    · exact Checkpoint.Stock6971Ranks.rank222 7095
    · exact Checkpoint.Stock6971Ranks.rank237 10275
    · exact Checkpoint.Stock6971Ranks.rank254 14170
    · exact Checkpoint.Stock6971Ranks.rank300 23157
    · exact Checkpoint.Stock6971Ranks.rank369 58807
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2218⟩
    · exact ⟨_, cover2219⟩
    · exact ⟨_, cover2220⟩
    · exact ⟨_, cover2221⟩
    · exact ⟨_, cover2222⟩
    · exact ⟨_, cover2223⟩
    · exact ⟨_, cover2224⟩
    · exact ⟨_, cover2225⟩
    · exact ⟨_, cover2226⟩
    · exact ⟨_, cover2227⟩
    · exact ⟨_, cover2228⟩

def price : EarlyPrice := ⟨2, 34, 10, 65/100, 60/100, ![779212626766, 141694470293, 34649633870, 1019125645], 806205619945198⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle91

namespace Lower6960.Stock6971Transfer.Saved91
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle91.price Lower6960.Stock6971RescueData.Middle91.price :=
  ⟨335, 3524, 97, 1011, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle91.plan Lower6960.Stock6971RescueData.Middle91.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 34 34 :=
  ⟨Lower6960.Stock6971MainCases.Middle91.plan, Lower6960.Stock6971MainCases.Middle91.price, Lower6960.Stock6971MainCases.Middle91.valid, Lower6960.Stock6971MainCases.Middle91.priced, Lower6960.Stock6971MainCases.Middle91.sources,
   Lower6960.Stock6971RescueData.Middle91.plan, Lower6960.Stock6971RescueData.Middle91.price, Lower6960.Stock6971RescueData.Middle91.sources, Lower6960.Stock6971RescueData.Middle91.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved91


namespace Lower6960.Stock6971MainCases.Middle92
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 20, 20, 30, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank31 1491, bank37 1587, bank44 1848, bank54 2149, bank74 2799, bank81 3885, bank115 2949, bank168 3916, bank129 10859, bank161 5142, bank199 7608, bank181 21723, bank212 8810, bank170 28384] i
  head := src2777
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15596, 123588, 572757, 1967704],
    ![25417/2, 180771/2, 410431, 1399489],
    ![54680/9, 393590/9, 410431, 1399489],
    ![29433/8, 53141/2, 1925072/9, 676416],
    ![64334/25, 457262/25, 158046, 2223081/4],
    ![17323/9, 81821/6, 552359/4, 430077],
    ![18775/16, 8635, 2497648/25, 8012928/25],
    ![89110/121, 647170/121, 419116/7, 1331152/7],
    ![89110/121, 647170/121, 116003/2, 1331152/7],
    ![235552/441, 2110606/441, 2329954/49, 1331152/7],
    ![235552/441, 1999940/441, 751995/16, 8696601/64],
    ![235552/441, 1999940/441, 751995/16, 126736],
    ![33263/82, 1999940/441, 751995/16, 126736],
    ![33263/82, 6566448/1681, 1845514/49, 2937796/25],
    ![33263/82, 10880/3, 4054530/121, 197929728/1849],
    ![474397/1369, 10880/3, 4054530/121, 197929728/1849],
    ![474397/1369, 4798731/1369, 86308040/2601, 77616100/729],
    ![920087/2738, 4798731/1369, 86308040/2601, 77616100/729]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 0, 3, 26, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 35 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4336, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2777⟩⟩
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
    · exact Checkpoint.MidJoinStockFreeRows.free_20_81_3885
    · exact Checkpoint.MidJoinStockFreeRows.free_20_115_2949
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_129_10859
    · exact Checkpoint.MidJoinStockFreeRows.free_41_161_5142
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_170_28384
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [239392922, 308093404, 308829578, 307465907, 307334670, 307987090, 307013133, 155448805, 155580537, 155722118, 103778402, 65539980, 61940025, 80515894, 76675803, 93359553, 121150218, 229254929], [1537764, 1150684, 1146912, 1153899, 1154571, 1151228, 1156218, 2480086, 2477892, 2475535, 3801010, 6138367, 6507923, 4958946, 5223476, 4252436, 3236313, 1621245],
  ![121693101411780, 1613077082416, 206329436100, 6213151840], 130248746233693699⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 11, 17, 17, 13, 14, 12, 9, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle92

namespace Lower6960.Stock6971RescueData.Middle92
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,35⟩
  bank i := ![bank155 3946, bank197 4487, bank193 4664, bank193 4834, bank204 5554, bank204 5903, bank223 7144, bank238 9815, bank249 15195, bank311 27356, bank377 72425] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 32, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 35

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank155 3946
    · exact Checkpoint.Stock6971Ranks.rank197 4487
    · exact Checkpoint.Stock6971Ranks.rank193 4664
    · exact Checkpoint.Stock6971Ranks.rank193 4834
    · exact Checkpoint.Stock6971Ranks.rank204 5554
    · exact Checkpoint.Stock6971Ranks.rank204 5903
    · exact Checkpoint.Stock6971Ranks.rank223 7144
    · exact Checkpoint.Stock6971Ranks.rank238 9815
    · exact Checkpoint.Stock6971Ranks.rank249 15195
    · exact Checkpoint.Stock6971Ranks.rank311 27356
    · exact Checkpoint.Stock6971Ranks.rank377 72425
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2229⟩
    · exact ⟨_, cover2230⟩
    · exact ⟨_, cover2231⟩
    · exact ⟨_, cover2232⟩
    · exact ⟨_, cover2233⟩
    · exact ⟨_, cover2234⟩
    · exact ⟨_, cover2235⟩
    · exact ⟨_, cover2236⟩
    · exact ⟨_, cover2237⟩
    · exact ⟨_, cover2238⟩
    · exact ⟨_, cover2239⟩

def price : EarlyPrice := ⟨2, 35, 10, 65/100, 70/100, ![987880910950, 176629475795, 41874965780, 1196449610], 874753238207354⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle92

namespace Lower6960.Stock6971Transfer.Saved92
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle92.price Lower6960.Stock6971RescueData.Middle92.price :=
  ⟨336, 3505, 89, 941, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle92.plan Lower6960.Stock6971RescueData.Middle92.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 35 35 :=
  ⟨Lower6960.Stock6971MainCases.Middle92.plan, Lower6960.Stock6971MainCases.Middle92.price, Lower6960.Stock6971MainCases.Middle92.valid, Lower6960.Stock6971MainCases.Middle92.priced, Lower6960.Stock6971MainCases.Middle92.sources,
   Lower6960.Stock6971RescueData.Middle92.plan, Lower6960.Stock6971RescueData.Middle92.price, Lower6960.Stock6971RescueData.Middle92.sources, Lower6960.Stock6971RescueData.Middle92.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved92


namespace Lower6960.Stock6971MainCases.Middle93
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 25, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank53 2196, bank42 2862, bank61 2044, bank69 3442, bank72 2320, bank95 2576, bank115 2949, bank92 3992, bank140 3403, bank130 10521, bank164 5088, bank212 8810, bank186 19684, bank174 26788, bank169 29097] i
  head := src2778
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15471, 123253, 567651, 1969636],
    ![25417/2, 89923, 408331, 1399489],
    ![54680/9, 43510, 408331, 2775185/2],
    ![29433/8, 211489/8, 1915372/9, 668616],
    ![5710/3, 40525/3, 550959/4, 428600],
    ![18775/16, 274945/32, 2485298/25, 7920528/25],
    ![86808/121, 647624/121, 2912536/49, 4822416/25],
    ![73478/121, 647624/121, 2912536/49, 4822416/25],
    ![73478/121, 647624/121, 2912536/49, 1251512/7],
    ![73478/121, 1873184/361, 2478240/49, 1251512/7],
    ![73478/121, 1873184/361, 2478240/49, 1251512/7],
    ![73478/121, 1873184/361, 2478240/49, 1251512/7],
    ![73478/121, 1988440/441, 751995/16, 8696601/64],
    ![73478/121, 1988440/441, 751995/16, 8696601/64],
    ![73478/121, 1988440/441, 751995/16, 8696601/64],
    ![33463/82, 1988440/441, 751995/16, 8696601/64],
    ![33463/82, 6562904/1681, 1843470/49, 2876416/25],
    ![33463/82, 9547237/2738, 85861790/2601, 13215881/125],
    ![481425/1369, 9547237/2738, 85861790/2601, 13215881/125],
    ![462882/1369, 9547237/2738, 85861790/2601, 13215881/125],
    ![459151/1369, 9547237/2738, 85861790/2601, 13215881/125]]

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

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 36 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4286, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2778⟩⟩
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

def price : Pricing := ⟨55/100, 100/100, [237007682, 305338423, 306012196, 304705004, 306166327, 305609074, 305661345, 304833414, 164074989, 163912804, 164015985, 163927006, 68392490, 82066779, 75527604, 75238655, 92534725, 92544877, 118457497, 100000000, 219193598], [1557405, 1164799, 1161347, 1168044, 1160557, 1163412, 1163145, 1167387, 2336444, 2339145, 2337427, 2338908, 5879229, 4866713, 5302896, 5322882, 4294094, 4293581, 3311701, 3960723, 1704094],
  ![116352345690360, 1623993937252, 197274238200, 5107682300], 126980357784656487⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 13, 14, 14, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle93

namespace Lower6960.Stock6971RescueData.Middle93
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,36⟩
  bank i := ![bank156 3740, bank156 3903, bank194 4494, bank193 4702, bank193 4875, bank204 5733, bank222 7039, bank243 12100, bank268 17637, bank341 40426, bank377 70265] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 40, 110, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 36

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank156 3740
    · exact Checkpoint.Stock6971Ranks.rank156 3903
    · exact Checkpoint.Stock6971Ranks.rank194 4494
    · exact Checkpoint.Stock6971Ranks.rank193 4702
    · exact Checkpoint.Stock6971Ranks.rank193 4875
    · exact Checkpoint.Stock6971Ranks.rank204 5733
    · exact Checkpoint.Stock6971Ranks.rank222 7039
    · exact Checkpoint.Stock6971Ranks.rank243 12100
    · exact Checkpoint.Stock6971Ranks.rank268 17637
    · exact Checkpoint.Stock6971Ranks.rank341 40426
    · exact Checkpoint.Stock6971Ranks.rank377 70265
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2240⟩
    · exact ⟨_, cover2241⟩
    · exact ⟨_, cover2242⟩
    · exact ⟨_, cover2243⟩
    · exact ⟨_, cover2244⟩
    · exact ⟨_, cover2245⟩
    · exact ⟨_, cover2246⟩
    · exact ⟨_, cover2247⟩
    · exact ⟨_, cover2248⟩
    · exact ⟨_, cover2249⟩
    · exact ⟨_, cover2250⟩

def price : EarlyPrice := ⟨2, 36, 10, 65/100, 70/100, ![985801718785, 180027773315, 43071390830, 1196449610], 858045339294418⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle93

namespace Lower6960.Stock6971Transfer.Saved93
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle93.price Lower6960.Stock6971RescueData.Middle93.price :=
  ⟨335, 3486, 87, 946, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle93.plan Lower6960.Stock6971RescueData.Middle93.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 36 36 :=
  ⟨Lower6960.Stock6971MainCases.Middle93.plan, Lower6960.Stock6971MainCases.Middle93.price, Lower6960.Stock6971MainCases.Middle93.valid, Lower6960.Stock6971MainCases.Middle93.priced, Lower6960.Stock6971MainCases.Middle93.sources,
   Lower6960.Stock6971RescueData.Middle93.plan, Lower6960.Stock6971RescueData.Middle93.price, Lower6960.Stock6971RescueData.Middle93.sources, Lower6960.Stock6971RescueData.Middle93.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved93


namespace Lower6960.Stock6971MainCases.Middle94
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 25, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank53 2196, bank42 2862, bank61 2044, bank69 3442, bank72 2320, bank95 2576, bank115 2949, bank92 3992, bank140 3403, bank130 10521, bank164 5088, bank212 8810, bank186 19684, bank174 26788, bank169 29097] i
  head := src2779
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15471, 123109, 566835, 1963396],
    ![25417/2, 89479, 406315, 1399489],
    ![54680/9, 129890/3, 406315, 2744105/2],
    ![29433/8, 210457/8, 1906060/9, 661128],
    ![5710/3, 40325/3, 548247/4, 423800],
    ![18775/16, 273625/32, 2473442/25, 7831824/25],
    ![86808/121, 644552/121, 2898904/49, 4822416/25],
    ![73478/121, 644552/121, 2898904/49, 4822416/25],
    ![73478/121, 644552/121, 2898904/49, 1237496/7],
    ![73478/121, 1865312/361, 2478240/49, 1237496/7],
    ![73478/121, 1865312/361, 2478240/49, 1237496/7],
    ![73478/121, 1865312/361, 2478240/49, 1237496/7],
    ![73478/121, 1977400/441, 751995/16, 8696601/64],
    ![73478/121, 1977400/441, 751995/16, 8696601/64],
    ![73478/121, 1977400/441, 751995/16, 8696601/64],
    ![33463/82, 1977400/441, 751995/16, 8696601/64],
    ![33463/82, 6528152/1681, 1833822/49, 2876416/25],
    ![33463/82, 9499021/2738, 85433390/2601, 13067873/125],
    ![481425/1369, 9499021/2738, 85433390/2601, 13067873/125],
    ![462882/1369, 9499021/2738, 85433390/2601, 13067873/125],
    ![459151/1369, 9499021/2738, 85433390/2601, 13067873/125]]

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

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 37 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4238, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2779⟩⟩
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

def price : Pricing := ⟨55/100, 100/100, [236039666, 303117202, 304038823, 304554303, 304989750, 303820617, 304841041, 306069707, 163168031, 162975809, 163074446, 162952896, 81726301, 81725991, 76892187, 79006931, 92089240, 92075016, 118349277, 100000000, 218987532], [1565376, 1176180, 1171458, 1168817, 1166586, 1172576, 1167347, 1161052, 2351547, 2354748, 2353105, 2355129, 4886962, 4886980, 5208509, 5062234, 4316593, 4317311, 3314731, 3960723, 1705791],
  ![116242961736240, 1624217487228, 197088778800, 5135298630], 126213490307344106⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 14, 14, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle94

namespace Lower6960.Stock6971RescueData.Middle94
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,37⟩
  bank i := ![bank142 3318, bank156 3803, bank156 3974, bank192 4724, bank193 4745, bank204 5935, bank228 8586, bank250 14136, bank341 39314, bank378 67261, bank354 49346] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 32, 110, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 37

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank142 3318
    · exact Checkpoint.Stock6971Ranks.rank156 3803
    · exact Checkpoint.Stock6971Ranks.rank156 3974
    · exact Checkpoint.Stock6971Ranks.rank192 4724
    · exact Checkpoint.Stock6971Ranks.rank193 4745
    · exact Checkpoint.Stock6971Ranks.rank204 5935
    · exact Checkpoint.Stock6971Ranks.rank228 8586
    · exact Checkpoint.Stock6971Ranks.rank250 14136
    · exact Checkpoint.Stock6971Ranks.rank341 39314
    · exact Checkpoint.Stock6971Ranks.rank378 67261
    · exact Checkpoint.Stock6971Ranks.rank354 49346
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2251⟩
    · exact ⟨_, cover2252⟩
    · exact ⟨_, cover2253⟩
    · exact ⟨_, cover2254⟩
    · exact ⟨_, cover2255⟩
    · exact ⟨_, cover2256⟩
    · exact ⟨_, cover2257⟩
    · exact ⟨_, cover2258⟩
    · exact ⟨_, cover2259⟩
    · exact ⟨_, cover2261⟩
    · exact ⟨_, cover2260⟩

def price : EarlyPrice := ⟨2, 37, 10, 65/100, 60/100, ![969868980585, 181943596703, 45421377750, 1227627450], 793049399335540⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle94

namespace Lower6960.Stock6971Transfer.Saved94
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle94.price Lower6960.Stock6971RescueData.Middle94.price :=
  ⟨335, 3469, 80, 888, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle94.plan Lower6960.Stock6971RescueData.Middle94.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 37 37 :=
  ⟨Lower6960.Stock6971MainCases.Middle94.plan, Lower6960.Stock6971MainCases.Middle94.price, Lower6960.Stock6971MainCases.Middle94.valid, Lower6960.Stock6971MainCases.Middle94.priced, Lower6960.Stock6971MainCases.Middle94.sources,
   Lower6960.Stock6971RescueData.Middle94.plan, Lower6960.Stock6971RescueData.Middle94.price, Lower6960.Stock6971RescueData.Middle94.sources, Lower6960.Stock6971RescueData.Middle94.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved94


namespace Lower6960.Stock6971MainCases.Middle95
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank53 2196, bank42 2862, bank61 2044, bank69 3442, bank72 2320, bank95 2576, bank112 2964, bank138 3222, bank144 3940, bank126 11206, bank164 5088, bank214 8650, bank183 20877, bank174 26788, bank169 29097] i
  head := src2780
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 123048, 565887, 1952127],
    ![25417/2, 89035, 404299, 1399489],
    ![54680/9, 129250/3, 404299, 2713025/2],
    ![29433/8, 209425/8, 1896748/9, 653640],
    ![5710/3, 13375, 545535/4, 419000],
    ![18775/16, 272305/32, 2461586/25, 1548624/5],
    ![86808/121, 641480/121, 2885272/49, 4822416/25],
    ![73478/121, 641480/121, 2885272/49, 4822416/25],
    ![73478/121, 641480/121, 2885272/49, 1223480/7],
    ![73478/121, 97760/19, 2478240/49, 1223480/7],
    ![73478/121, 97760/19, 2478240/49, 1223480/7],
    ![73478/121, 97760/19, 2478240/49, 1223480/7],
    ![73478/121, 1954700/441, 187473/4, 549081/4],
    ![73478/121, 1954700/441, 187473/4, 549081/4],
    ![73478/121, 43137/10, 5240200/121, 247629/2],
    ![1355575/3362, 43137/10, 5240200/121, 247629/2],
    ![1355575/3362, 6493400/1681, 1824174/49, 2876416/25],
    ![1355575/3362, 4743795/1369, 85372210/2601, 507409/5],
    ![954471/2738, 4743795/1369, 85372210/2601, 507409/5],
    ![462882/1369, 4743795/1369, 85372210/2601, 507409/5],
    ![459151/1369, 4743795/1369, 85372210/2601, 507409/5]]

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

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 38 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4190, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2780⟩⟩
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

def price : Pricing := ⟨55/100, 100/100, [236201146, 303758741, 303204053, 303101789, 304151149, 302401616, 303053190, 303857789, 162340771, 162283391, 162314381, 162215736, 81623961, 81623719, 64699093, 77678603, 91198772, 91187465, 118025740, 100000000, 218952652], [1564047, 1172893, 1175735, 1176259, 1170882, 1179846, 1176508, 1172385, 2365322, 2366278, 2365761, 2367404, 4893048, 4893062, 6224689, 5154113, 4361565, 4362136, 3323789, 3960723, 1706078],
  ![116224446734640, 1624255286648, 197057386800, 5188616580], 126070970890523114⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 17, 14, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle95

namespace Lower6960.Stock6971RescueData.Middle95
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,38⟩
  bank i := ![bank142 3234, bank155 3813, bank156 3872, bank193 4489, bank192 4772, bank193 4974, bank204 5778, bank228 8362, bank243 11522, bank268 18408, bank353 48910] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 16, 25, 50, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 38

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank142 3234
    · exact Checkpoint.Stock6971Ranks.rank155 3813
    · exact Checkpoint.Stock6971Ranks.rank156 3872
    · exact Checkpoint.Stock6971Ranks.rank193 4489
    · exact Checkpoint.Stock6971Ranks.rank192 4772
    · exact Checkpoint.Stock6971Ranks.rank193 4974
    · exact Checkpoint.Stock6971Ranks.rank204 5778
    · exact Checkpoint.Stock6971Ranks.rank228 8362
    · exact Checkpoint.Stock6971Ranks.rank243 11522
    · exact Checkpoint.Stock6971Ranks.rank268 18408
    · exact Checkpoint.Stock6971Ranks.rank353 48910
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2262⟩
    · exact ⟨_, cover2263⟩
    · exact ⟨_, cover2264⟩
    · exact ⟨_, cover2265⟩
    · exact ⟨_, cover2266⟩
    · exact ⟨_, cover2267⟩
    · exact ⟨_, cover2268⟩
    · exact ⟨_, cover2269⟩
    · exact ⟨_, cover2270⟩
    · exact ⟨_, cover2271⟩
    · exact ⟨_, cover2272⟩

def price : EarlyPrice := ⟨2, 38, 10, 65/100, 60/100, ![724318020910, 130234023837, 31365887718, 825433314], 647315166464522⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle95

namespace Lower6960.Stock6971Transfer.Saved95
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle95.price Lower6960.Stock6971RescueData.Middle95.price :=
  ⟨335, 3465, 80, 886, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle95.plan Lower6960.Stock6971RescueData.Middle95.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v9, speedOrdWeight_v9]
    decide +kernel

def data : Case 2 38 38 :=
  ⟨Lower6960.Stock6971MainCases.Middle95.plan, Lower6960.Stock6971MainCases.Middle95.price, Lower6960.Stock6971MainCases.Middle95.valid, Lower6960.Stock6971MainCases.Middle95.priced, Lower6960.Stock6971MainCases.Middle95.sources,
   Lower6960.Stock6971RescueData.Middle95.plan, Lower6960.Stock6971RescueData.Middle95.price, Lower6960.Stock6971RescueData.Middle95.sources, Lower6960.Stock6971RescueData.Middle95.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved95

end PackedOriginalSource
