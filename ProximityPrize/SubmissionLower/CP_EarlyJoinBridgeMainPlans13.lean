import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical5_edc31b66ca5c0e55

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases5
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 15, 21, 30, 65, 65, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank36 2062, bank42 2497, bank52 2900, bank65 3612, bank93 2947, bank83 5597, bank139 4862, bank158 51722, bank199 9241, bank171 201573] i
  head := src1547
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15193, 168304, 779015, 3732690],
    ![24861/2, 260239/2, 593509, 2760366],
    ![29433/8, 152161/4, 2755208/9, 4220048/3],
    ![34345/18, 173735/9, 197215, 887691],
    ![36739/32, 398221/32, 1203554/9, 17199336/25],
    ![86036/121, 926944/121, 4188104/49, 2853600/7],
    ![86036/121, 926944/121, 4188104/49, 2853600/7],
    ![86036/121, 926944/121, 4188104/49, 40597872/121],
    ![254619/484, 3101492/441, 1091415/16, 40597872/121],
    ![254619/484, 451159/75, 8092904/147, 1594736/7],
    ![480716/1323, 451159/75, 8092904/147, 1594736/7],
    ![480716/1323, 6654820/1323, 29958968/675, 42434672/225],
    ![1826342/5329, 6654820/1323, 29958968/675, 42434672/225]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 7, 0, 0, 1, 10, 10, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 9 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6888, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1547⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_36_2062
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_93_2947
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_139_4862
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [338400942, 337465849, 338217296, 337844960, 337161346, 133117717, 130741945, 83927935, 115491119, 105092174, 104683599, 147255537, 238385481], [1019492, 1022056, 1019996, 1021016, 1022891, 2922099, 2974210, 4750798, 3391017, 3750015, 3764205, 2613641, 1544360],
  ![126539781024420, 1602279445404, 214546932900, 3837825480], 188456724652042062⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 8, 8, 13, 9, 10, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases5


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases6
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 11
  reserve i := ![0, 1, 2, 3, 5, 8, 12, 21, 21, 65, 65, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank37 2039, bank50 2450, bank63 2899, bank108 3859, bank83 5597, bank167 24691, bank199 9241, bank171 201573] i
  head := src1548
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8]
  historyValues := [![15589, 166130, 767227, 3566958],
    ![24861/2, 250681/2, 2286421/4, 2569609],
    ![6218, 180719/3, 2286421/4, 2569609],
    ![29433/8, 585811/16, 2652194/9, 3894722/3],
    ![17323/9, 670837/36, 3017147/16, 12961923/16],
    ![81680/81, 797920/81, 898769/9, 2595775/6],
    ![81680/81, 797920/81, 898769/9, 2595775/6],
    ![76938/121, 64184/11, 1863897/32, 14891881/64],
    ![254619/484, 64184/11, 1863897/32, 14891881/64],
    ![55840/147, 64184/11, 1863897/32, 14891881/64],
    ![55840/147, 6384010/1323, 10525499/242, 85396081/484],
    ![1826342/5329, 6384010/1323, 10525499/242, 85396081/484]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 16 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6357, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1548⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_12_63_2899
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_108_3859
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_167_24691
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [329538123, 328312998, 329167890, 329505374, 328628561, 167229663, 167341177, 155408013, 100552859, 100222282, 148662189, 236912394], [1043792, 1047151, 1044807, 1043882, 1046286, 2281401, 2279546, 2478036, 3933023, 3946981, 2590243, 1556476],
  ![125757836983080, 1603871119536, 213221154600, 4024176420], 182775000981726951⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 7, 7, 7, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases6


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases7
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 8, 12, 18, 21, 21, 40, 65, 65, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank37 2039, bank50 2450, bank63 2899, bank89 3732, bank123 3616, bank83 5597, bank147 6388, bank198 9780, bank158 51722, bank171 201573] i
  head := src1678
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15640, 168500, 779261, 3667859],
    ![24861/2, 261931/2, 1194773/2, 5596073/2],
    ![29433/8, 306343/8, 2773444/9, 12832916/9],
    ![17323/9, 175678/9, 1579511/8, 7118149/8],
    ![81680/81, 835420/81, 104516, 4276475/9],
    ![81680/81, 835420/81, 104516, 4276475/9],
    ![250508/361, 2553568/361, 884724/13, 52113648/169],
    ![250508/361, 747976/121, 60568, 50493824/225],
    ![254619/484, 747976/121, 60568, 50493824/225],
    ![254619/484, 561243/100, 2524554/49, 50493824/225],
    ![658228/1323, 957784/189, 30167476/675, 9104528/45],
    ![480716/1323, 957784/189, 30167476/675, 9104528/45],
    ![1826342/5329, 957784/189, 30167476/675, 9104528/45]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 0, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 5 1 643194 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6982, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1678⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_12_63_2899
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_89_3732
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [343109850, 342336983, 342095259, 341651499, 148981215, 148821790, 148605402, 94646905, 70763729, 94862259, 94574267, 147781331, 238786780], [1006581, 1008700, 1009363, 1010580, 2584937, 2587588, 2591188, 4182814, 5667867, 4173300, 4186478, 2604895, 1541059],
  ![126752798559600, 1601846136140, 214908102000, 4268357280], 190245267565966731⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 7, 7, 7, 12, 15, 11, 12, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases7


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases8
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 15, 21, 30, 65, 65, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank36 2062, bank42 2497, bank52 2900, bank65 3612, bank93 2947, bank83 5597, bank139 4862, bank198 9780, bank158 51722, bank171 201573] i
  head := src1679
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15193, 168376, 779423, 3736434],
    ![24861/2, 260671/2, 594499, 2769984],
    ![29433/8, 152419/4, 2759864/9, 1411584],
    ![34345/18, 174035/9, 395111/2, 890784],
    ![36739/32, 398869/32, 1203554/9, 17259264/25],
    ![86036/121, 928456/121, 4194896/49, 20044800/49],
    ![86036/121, 928456/121, 4194896/49, 20044800/49],
    ![86036/121, 928456/121, 4194896/49, 40739328/121],
    ![254619/484, 3105668/441, 1091415/16, 40739328/121],
    ![254619/484, 452011/75, 8108024/147, 11202048/49],
    ![658228/1323, 317648/63, 10005472/225, 1001472/5],
    ![480716/1323, 317648/63, 10005472/225, 1001472/5],
    ![1826342/5329, 317648/63, 10005472/225, 1001472/5]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 7, 0, 0, 1, 10, 10, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 5 2 643194 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6912, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1679⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_36_2062
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_93_2947
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_139_4862
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [338878278, 337487812, 337985126, 338058650, 336708622, 140380645, 138248320, 72503796, 106860691, 99845880, 99340597, 147407103, 238501268], [1018183, 1021996, 1020632, 1020431, 1024132, 2762792, 2809563, 5529511, 3688596, 3962874, 3984209, 2611120, 1543407],
  ![126601243079760, 1602154349272, 214651141200, 4062131640], 188642699842613190⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 8, 8, 15, 10, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases8


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases9
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 8, 12, 18, 21, 21, 40, 65, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank37 2039, bank50 2450, bank63 2899, bank89 3732, bank123 3616, bank83 5597, bank147 6388, bank158 51722, bank211 10626, bank171 201573] i
  head := src1680
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15640, 167879, 775742, 3635774],
    ![24861/2, 258205/2, 2355391/4, 10860325/4],
    ![29433/8, 603785/16, 2733286/9, 12452450/9],
    ![17323/9, 692155/36, 3112033/16, 13814225/16],
    ![81680/81, 823000/81, 102975, 8299375/18],
    ![81680/81, 823000/81, 102975, 8299375/18],
    ![250508/361, 2515480/361, 11331258/169, 50568600/169],
    ![250508/361, 735556/121, 60568, 1959872/9],
    ![254619/484, 735556/121, 60568, 1959872/9],
    ![254619/484, 221061/40, 2486259/49, 1959872/9],
    ![480716/1323, 221061/40, 2486259/49, 1959872/9],
    ![480716/1323, 26113640/5329, 117510379/2704, 251969025/1352],
    ![1826342/5329, 26113640/5329, 117510379/2704, 251969025/1352]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 5 4 643194 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6775, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1680⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_12_63_2899
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_89_3732
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_211_10626
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [338900298, 338734367, 337918107, 337290004, 148971301, 149070477, 149092363, 40779823, 70080973, 98926100, 103493640, 145606966, 237126079], [1018123, 1018578, 1020816, 1022538, 2585102, 2583452, 2583088, 9978631, 5722154, 4001710, 3808853, 2648156, 1554719],
  ![125871265254780, 1603640210336, 213413471100, 4530570380], 187583008673758527⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 7, 7, 7, 26, 15, 11, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases9


namespace Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates0
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 11
  reserve i := ![0, 1, 2, 3, 5, 8, 12, 21, 30, 65, 65, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank37 2039, bank50 2450, bank63 2899, bank108 3859, bank139 4862, bank167 24691, bank199 9241, bank171 201573] i
  head := src1765
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8]
  historyValues := [![16039, 161603, 742684, 3347560],
    ![24861/2, 229369/2, 528990, 2569609],
    ![6218, 493613/9, 528990, 2141622],
    ![29433/8, 534899/16, 2422498/9, 9507974/9],
    ![17323/9, 610453/36, 2748379/16, 10547747/16],
    ![81680/81, 726880/81, 91049, 1500625/4],
    ![81680/81, 726880/81, 91049, 29993054/81],
    ![76938/121, 642088/121, 5477707/98, 2851801/14],
    ![76938/121, 780553/150, 556920/11, 37726689/200],
    ![55840/147, 780553/150, 556920/11, 37726689/200],
    ![55840/147, 5780170/1323, 39078297/968, 286822158/1849],
    ![1826342/5329, 5780170/1323, 39078297/968, 286822158/1849]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 4, 0, 0, 8, 8, 0, 1, 10, 11, 3, 0, 0, 0, 0, 3, 22, 23, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 6 26 771833 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5173, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1765⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_12_63_2899
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_108_3859
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_139_4862
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_167_24691
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [306511033, 305437027, 305531502, 305284595, 306197049, 147285048, 147271224, 111053365, 90172940, 90096752, 143021696, 232602229], [1157517, 1163013, 1162530, 1163793, 1159123, 2613150, 2613380, 3542987, 4408520, 4412364, 2704862, 1591929],
  ![123469915197780, 1608527206016, 209342006100, 4498661040], 168040393603423074⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 7, 7, 10, 12, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates0
