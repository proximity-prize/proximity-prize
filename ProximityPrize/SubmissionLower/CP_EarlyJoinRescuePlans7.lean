import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMainPlans8_1f4c98421aa2a161
import ProximityPrize.SubmissionLower.CP_EarlyJoinSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinMainPlans1
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinCases7
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescuePlans10
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescuePlans2
set_option Elab.async false

-- merge9 module CP_EarlyJoinMainPlans13
section Merged_CP_EarlyJoinMainPlans13

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.HigherHelperCases5
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 7, 0, 0, 1, 10, 10, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 9 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6888, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1547⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_36_2062
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_15_93_2947
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_30_139_4862
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [338400942, 337465849, 338217296, 337844960, 337161346, 133117717, 130741945, 83927935, 115491119, 105092174, 104683599, 147255537, 238385481], [1019332, 1021895, 1019835, 1020856, 1022730, 2921639, 2973742, 4750051, 3390483, 3749425, 3763613, 2613230, 1544117],
  ![126539781024420, 1602279445404, 214546932900, 3837825480], 188442166172205787⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 8, 8, 13, 9, 10, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases5


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases6
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 16 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6357, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1548⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinFreeRows.free_12_63_2899
    · exact Checkpoint.EarlyJoinFreeRows.free_21_108_3859
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_65_167_24691
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [329538123, 328312998, 329167890, 329505374, 328628561, 167229663, 167341177, 155408013, 100552859, 100222282, 148662189, 236912394], [1043628, 1046986, 1044643, 1043718, 1046121, 2281042, 2279188, 2477647, 3932404, 3946360, 2589836, 1556231],
  ![125757836983080, 1603871119536, 213221154600, 4024176420], 182760988952946228⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 7, 7, 7, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases6


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases7
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 0, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 5 1 643299 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6982, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1678⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinFreeRows.free_12_63_2899
    · exact Checkpoint.EarlyJoinFreeRows.free_18_89_3732
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [343109850, 342336983, 342095259, 341651499, 148981215, 148821790, 148605402, 94646905, 70763729, 94862259, 94574267, 147781331, 238786780], [1006423, 1008542, 1009204, 1010421, 2584530, 2587181, 2590780, 4182156, 5666975, 4172643, 4185820, 2604485, 1540816],
  ![126752798559600, 1601846136140, 214908102000, 4268357280], 190230633268396009⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 7, 7, 7, 12, 15, 11, 12, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases7


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases8
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 7, 0, 0, 1, 10, 10, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 5 2 643299 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6912, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1679⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_36_2062
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_15_93_2947
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_30_139_4862
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [338878278, 337487812, 337985126, 338058650, 336708622, 140380645, 138248320, 72503796, 106860691, 99845880, 99340597, 147407103, 238501268], [1018023, 1021835, 1020472, 1020270, 1023971, 2762357, 2809121, 5528641, 3688016, 3962251, 3983582, 2610709, 1543164],
  ![126601243079760, 1602154349272, 214651141200, 4062131640], 188628120650728937⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 8, 8, 15, 10, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases8


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases9
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 5 4 643299 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6775, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1680⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinFreeRows.free_12_63_2899
    · exact Checkpoint.EarlyJoinFreeRows.free_18_89_3732
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_75_211_10626
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [338900298, 338734367, 337918107, 337290004, 148971301, 149070477, 149092363, 40779823, 70080973, 98926100, 103493640, 145606966, 237126079], [1017963, 1018418, 1020655, 1022377, 2584695, 2583046, 2582682, 9977062, 5721254, 4001081, 3808254, 2647740, 1554474],
  ![125871265254780, 1603640210336, 213413471100, 4530570380], 187568489812977939⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 7, 7, 7, 26, 15, 11, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases9


namespace Lower6960.EarlyJoinMainCases.MarkedExitCandidates0
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 4, 0, 0, 8, 8, 0, 1, 10, 11, 3, 0, 0, 0, 0, 3, 22, 23, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 6 26 771959 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5173, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1765⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinFreeRows.free_12_63_2899
    · exact Checkpoint.EarlyJoinFreeRows.free_21_108_3859
    · exact Checkpoint.EarlyJoinFreeRows.free_30_139_4862
    · exact Checkpoint.EarlyJoinFreeRows.free_65_167_24691
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [306511033, 305437027, 305531502, 305284595, 306197049, 147285048, 147271224, 111053365, 90172940, 90096752, 143021696, 232602229], [1157334, 1162830, 1162347, 1163610, 1158941, 2612739, 2612969, 3542430, 4407826, 4411669, 2704437, 1591678],
  ![123469915197780, 1608527206016, 209342006100, 4498661040], 168027040276461130⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 7, 7, 10, 12, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.MarkedExitCandidates0

end Merged_CP_EarlyJoinMainPlans13

-- merge9 module CP_EarlyJoinCases8
section Merged_CP_EarlyJoinCases8

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases4
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5178,86,2342,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases4.plan Lower6960.EarlyJoinRescueData.HigherHelperCases4.plan Lower6960.EarlyJoinRescueData.HigherHelperCases4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 4 8 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases4.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases4.price, Lower6960.EarlyJoinMainCases.HigherHelperCases4.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases4.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases4.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases4.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases4.price, Lower6960.EarlyJoinRescueData.HigherHelperCases4.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases4.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 213646634864308312 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases4

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases5
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5030,86,2070,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases5.plan Lower6960.EarlyJoinRescueData.HigherHelperCases5.plan Lower6960.EarlyJoinRescueData.HigherHelperCases5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 9 15 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases5.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases5.price, Lower6960.EarlyJoinMainCases.HigherHelperCases5.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases5.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases5.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases5.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases5.price, Lower6960.EarlyJoinRescueData.HigherHelperCases5.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases5.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 221735663014417097 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases5

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases6
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4825,78,1706,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases6.plan Lower6960.EarlyJoinRescueData.HigherHelperCases6.plan Lower6960.EarlyJoinRescueData.HigherHelperCases6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 16 25 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases6.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases6.price, Lower6960.EarlyJoinMainCases.HigherHelperCases6.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases6.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases6.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases6.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases6.price, Lower6960.EarlyJoinRescueData.HigherHelperCases6.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases6.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 231060779094576194 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases6

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases7
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5067,112,1241,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases7.plan Lower6960.EarlyJoinRescueData.HigherHelperCases7.plan Lower6960.EarlyJoinRescueData.HigherHelperCases7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 1 1 643299 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases7.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases7.price, Lower6960.EarlyJoinMainCases.HigherHelperCases7.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases7.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases7.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases7.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases7.price, Lower6960.EarlyJoinRescueData.HigherHelperCases7.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases7.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 192482549880826178 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases7

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases8
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5042,83,1220,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases8.plan Lower6960.EarlyJoinRescueData.HigherHelperCases8.plan Lower6960.EarlyJoinRescueData.HigherHelperCases8.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 2 3 643299 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases8.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases8.price, Lower6960.EarlyJoinMainCases.HigherHelperCases8.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases8.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases8.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases8.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases8.price, Lower6960.EarlyJoinRescueData.HigherHelperCases8.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases8.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 193959055382031175 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases8

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases9
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4900,75,1198,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases9.plan Lower6960.EarlyJoinRescueData.HigherHelperCases9.plan Lower6960.EarlyJoinRescueData.HigherHelperCases9.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 4 8 643299 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases9.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases9.price, Lower6960.EarlyJoinMainCases.HigherHelperCases9.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases9.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases9.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases9.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases9.price, Lower6960.EarlyJoinRescueData.HigherHelperCases9.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases9.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 200818999327835806 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases9

namespace Lower6960.EarlyJoinPrefix.NearSavedMarkedExitCandidates0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4368,57,815,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.MarkedExitCandidates0.plan Lower6960.EarlyJoinRescueData.MarkedExitCandidates0.plan Lower6960.EarlyJoinRescueData.MarkedExitCandidates0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 6 26 40 771959 :=
  ⟨Lower6960.EarlyJoinMainCases.MarkedExitCandidates0.plan, Lower6960.EarlyJoinMainCases.MarkedExitCandidates0.price, Lower6960.EarlyJoinMainCases.MarkedExitCandidates0.valid, Lower6960.EarlyJoinMainCases.MarkedExitCandidates0.priced, Lower6960.EarlyJoinMainCases.MarkedExitCandidates0.sources,
   Lower6960.EarlyJoinRescueData.MarkedExitCandidates0.plan, Lower6960.EarlyJoinRescueData.MarkedExitCandidates0.price, Lower6960.EarlyJoinRescueData.MarkedExitCandidates0.sources, Lower6960.EarlyJoinRescueData.MarkedExitCandidates0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 219826525199323186 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedMarkedExitCandidates0

end Merged_CP_EarlyJoinCases8

-- merge9 module CP_EarlyJoinMainPlans19
section Merged_CP_EarlyJoinMainPlans19

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.QuarticIntervals6
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 9, 10, 10, 16, 13, 17, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank51 2810, bank47 3362, bank56 2591, bank67 3891, bank72 2841, bank97 3273, bank116 3644, bank140 3997, bank161 6246, bank128 25826, bank206 8864, bank214 10456, bank186 46700, bank174 148759, bank169 292467] i
  head := src1555
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  historyValues := [![15952, 156008, 716854, 3123392],
    ![25417/2, 107313, 521808, 2411809],
    ![54680/9, 156050/3, 521808, 3802799/2],
    ![29433/8, 252249/8, 761780/3, 8208508/9],
    ![5710/3, 286835/18, 325051/2, 4602213/8],
    ![18775/16, 81895/8, 118514, 10758594/25],
    ![20312/25, 370597/50, 561779/6, 3137365/9],
    ![80228/121, 835034/121, 3770022/49, 3137365/9],
    ![80228/121, 748624/121, 3375780/49, 6713281/25],
    ![80228/121, 748624/121, 3375780/49, 6713281/25],
    ![80228/121, 748624/121, 3375780/49, 6713281/25],
    ![80228/121, 166424/27, 62262, 10712529/49],
    ![80228/121, 596920/121, 2576676/49, 1162436/7],
    ![80228/121, 596920/121, 2576676/49, 1162436/7],
    ![961376/1681, 7409208/1681, 1092356/25, 12397616/81],
    ![33193/82, 7409208/1681, 1092356/25, 12397616/81],
    ![33193/82, 5416468/1323, 73240044/1849, 2827616/21],
    ![33193/82, 5424048/1369, 9180368/243, 2827616/21],
    ![481425/1369, 5424048/1369, 9180368/243, 2827616/21],
    ![462882/1369, 5424048/1369, 9180368/243, 2827616/21],
    ![459151/1369, 5424048/1369, 9180368/243, 2827616/21]]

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 23, 24, 0, 3, 26, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 49 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 4466, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1555⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_9_51_2810
    · exact Checkpoint.EarlyJoinFreeRows.free_10_47_3362
    · exact Checkpoint.EarlyJoinFreeRows.free_10_56_2591
    · exact Checkpoint.EarlyJoinFreeRows.free_16_67_3891
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_17_97_3273
    · exact Checkpoint.EarlyJoinFreeRows.free_21_116_3644
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_41_128_25826
    · exact Checkpoint.EarlyJoinFreeRows.free_65_206_8864
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [287023628, 286150574, 286768028, 286178055, 286267822, 286483585, 286619874, 293437860, 159759927, 159847434, 159930529, 159511487, 57583779, 74962701, 55095706, 78268318, 90834758, 90789857, 113966299, 160541469, 225045270], [1257055, 1261523, 1258363, 1261382, 1260923, 1259819, 1259121, 1224232, 2405271, 2403815, 2402433, 2409402, 7009594, 5335255, 7332737, 5106896, 4374444, 4376709, 3441282, 2392273, 1653827],
  ![119458530221400, 1616691060900, 202540743000, 5207595720], 152993912917017395⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 19, 14, 20, 14, 12, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuarticIntervals6


namespace Lower6960.EarlyJoinMainCases.QuarticIntervals7
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 10, 15, 18, 16, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank19 1656, bank24 1838, bank31 1925, bank43 2152, bank50 2450, bank54 2755, bank61 2536, bank70 3511, bank87 3887, bank95 3103, bank116 3644, bank140 3997, bank165 6130, bank129 24535, bank206 8864, bank214 10456, bank186 46700, bank174 148759, bank169 292467] i
  head := src1556
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  historyValues := [![16153, 154560, 711786, 3025922],
    ![25417/2, 211999/2, 521808, 2411809],
    ![6218, 458804/9, 518512, 1790136],
    ![29433/8, 62299/2, 2257792/9, 7947512/9],
    ![64334/25, 530478/25, 204050, 7947512/9],
    ![73988/49, 599336/49, 1050176/9, 4631104/9],
    ![81680/81, 675940/81, 254186/3, 1500625/4],
    ![89110/121, 749410/121, 3398116/49, 303601],
    ![89110/121, 738124/121, 3319852/49, 6431296/25],
    ![89110/121, 738124/121, 3319852/49, 6431296/25],
    ![243680/361, 2099900/361, 3094052/49, 15108769/64],
    ![243680/361, 2099900/361, 3094052/49, 26834744/121],
    ![243680/361, 588542/121, 2539472/49, 13278736/81],
    ![243680/361, 588542/121, 2539472/49, 13278736/81],
    ![984976/1681, 7316272/1681, 657136/15, 9394225/64],
    ![33263/82, 7316272/1681, 657136/15, 9394225/64],
    ![33263/82, 1780024/441, 72216792/1849, 19163968/147],
    ![33263/82, 5350492/1369, 9180368/243, 19163968/147],
    ![481425/1369, 5350492/1369, 9180368/243, 19163968/147],
    ![462882/1369, 5350492/1369, 9180368/243, 19163968/147],
    ![459151/1369, 5350492/1369, 9180368/243, 19163968/147]]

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 23, 24, 0, 3, 26, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 53 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 4324, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1556⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_6_43_2152
    · exact Checkpoint.EarlyJoinFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_15_70_3511
    · exact Checkpoint.EarlyJoinFreeRows.free_18_87_3887
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_116_3644
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_165_6130
    · exact Checkpoint.EarlyJoinFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinFreeRows.free_65_206_8864
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [283894312, 283525699, 282532401, 281758090, 283684831, 282459547, 282580234, 287017247, 158603070, 158632497, 158453346, 158355639, 55719909, 73650207, 54646780, 79369888, 92402818, 92114352, 113739882, 160315052, 224868821], [1273069, 1274955, 1280038, 1284000, 1274141, 1280411, 1279793, 1257088, 2424510, 2424021, 2427000, 2428625, 7249061, 5437502, 7396732, 5030797, 4295349, 4309900, 3449144, 2396038, 1655278],
  ![119364867563220, 1616881822204, 202381938900, 5129996160], 151014761816044616⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 19, 15, 20, 14, 12, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuarticIntervals7


namespace Lower6960.EarlyJoinMainCases.RepricedHelperCases2
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 9, 10, 16, 17, 20, 23, 21, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank39 1983, bank46 2247, bank55 2427, bank53 2871, bank74 3583, bank98 3253, bank91 4262, bank138 3813, bank118 3641, bank168 4492, bank131 21237, bank153 6368, bank216 10294, bank183 54742, bank174 148759, bank169 292467] i
  head := src1684
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  historyValues := [![16116, 156573, 719601, 3080860],
    ![25417/2, 436985/4, 521808, 2411809],
    ![54680/9, 476510/9, 521808, 7961525/4],
    ![29433/8, 513485/16, 2325886/9, 8592650/9],
    ![64334/25, 21879, 204050, 3705625/4],
    ![11819/6, 290105/18, 2620151/16, 9270525/16],
    ![2483/2, 163285/16, 2959534/25, 420189],
    ![45497/50, 145163/20, 361623/4, 3782075/12],
    ![86808/121, 71570/11, 3544112/49, 3782075/12],
    ![86808/121, 71570/11, 3544112/49, 3045550/11],
    ![86808/121, 56695/9, 2288833/36, 10582009/49],
    ![258784/441, 787634/147, 892889/16, 10582009/49],
    ![258784/441, 787634/147, 892889/16, 53477325/256],
    ![258784/441, 110723/22, 753511/14, 17021675/98],
    ![258784/441, 110723/22, 753511/14, 630003/4],
    ![688141/1681, 110723/22, 753511/14, 630003/4],
    ![688141/1681, 7584040/1681, 9793984/225, 630003/4],
    ![688141/1681, 11066405/2738, 99545726/2601, 26491609/196],
    ![954471/2738, 11066405/2738, 99545726/2601, 26491609/196],
    ![462882/1369, 11066405/2738, 99545726/2601, 26491609/196],
    ![459151/1369, 11066405/2738, 99545726/2601, 26491609/196]]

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 3, 4, 0, 0, 4, 0, 0, 0, 0, 6, 0, 0, 6, 6, 0, 0, 7, 0, 0, 0, 0, 8, 0, 0, 8, 8, 0, 0, 0, 11, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 5 41 643299 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 4675, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1684⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_39_1983
    · exact Checkpoint.EarlyJoinFreeRows.free_7_46_2247
    · exact Checkpoint.EarlyJoinFreeRows.free_9_55_2427
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_20_91_4262
    · exact Checkpoint.EarlyJoinFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinFreeRows.free_21_118_3641
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinFreeRows.free_76_216_10294
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨50/100, 80/100, [291931416, 291289622, 291209183, 291384821, 291559315, 291749292, 291569748, 220000000, 187029729, 187124563, 147276174, 124283109, 90899666, 124541129, 61809081, 57531987, 85073073, 84985283, 114433491, 161463903, 225750638], [1231941, 1235225, 1235637, 1234738, 1233845, 1232873, 1233792, 1695320, 2027472, 2026328, 2612886, 3144643, 4371170, 3137429, 6513168, 7016248, 4682034, 4687248, 3425059, 2376932, 1648026],
  ![119832953663160, 1615928733412, 203175574200, 5576285260], 155935471844843568⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 5, 6, 6, 7, 9, 12, 9, 17, 19, 13, 13, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.RepricedHelperCases2

end Merged_CP_EarlyJoinMainPlans19

-- merge9 module CP_EarlyJoinRescuePlans16
section Merged_CP_EarlyJoinRescuePlans16

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.RepricedHelperCases1
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,40⟩
  bank i := ![bank101 6096, bank134 6096, bank141 7715, bank156 8679, bank204 12355, bank233 22261, bank297 50764, bank296 102908, bank352 102908, bank319 422931, bank307 164837] i
  reserve i := ![0, 1, 3, 6, 13, 32, 85, 110, 190, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643299
  seedFloor := 26

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank101 6096
    · exact Checkpoint.EarlyJoinRanks.rank134 6096
    · exact Checkpoint.EarlyJoinRanks.rank141 7715
    · exact Checkpoint.EarlyJoinRanks.rank156 8679
    · exact Checkpoint.EarlyJoinRanks.rank204 12355
    · exact Checkpoint.EarlyJoinRanks.rank233 22261
    · exact Checkpoint.EarlyJoinRanks.rank297 50764
    · exact Checkpoint.EarlyJoinRanks.rank296 102908
    · exact Checkpoint.EarlyJoinRanks.rank352 102908
    · exact Checkpoint.EarlyJoinRanks.rank319 422931
    · exact Checkpoint.EarlyJoinRanks.rank307 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1495⟩
    · exact ⟨_, cover1496⟩
    · exact ⟨_, cover1497⟩
    · exact ⟨_, cover1498⟩
    · exact ⟨_, cover1499⟩
    · exact ⟨_, cover1500⟩
    · exact ⟨_, cover1501⟩
    · exact ⟨_, cover1502⟩
    · exact ⟨_, cover1505⟩
    · exact ⟨_, cover1504⟩
    · exact ⟨_, cover1503⟩

def price : EarlyPrice := ⟨5, 40, 10, 70/100, 70/100, ![6585760573734, 739832052370, 33852906236, 3385304972], 2184850291143954⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.RepricedHelperCases1


namespace Lower6960.EarlyJoinRescueData.RepricedHelperCases2
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,56⟩
  bank i := ![bank79 3807, bank101 3807, bank134 4282, bank142 5419, bank156 6858, bank224 13899, bank247 25043, bank307 57109, bank334 334168, bank336 64247, bank307 57109] i
  reserve i := ![0, 1, 3, 6, 10, 32, 65, 145, 237, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643299
  seedFloor := 41

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank79 3807
    · exact Checkpoint.EarlyJoinRanks.rank101 3807
    · exact Checkpoint.EarlyJoinRanks.rank134 4282
    · exact Checkpoint.EarlyJoinRanks.rank142 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 6858
    · exact Checkpoint.EarlyJoinRanks.rank224 13899
    · exact Checkpoint.EarlyJoinRanks.rank247 25043
    · exact Checkpoint.EarlyJoinRanks.rank307 57109
    · exact Checkpoint.EarlyJoinRanks.rank334 334168
    · exact Checkpoint.EarlyJoinRanks.rank336 64247
    · exact Checkpoint.EarlyJoinRanks.rank307 57109
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1510⟩
    · exact ⟨_, cover1511⟩
    · exact ⟨_, cover1512⟩
    · exact ⟨_, cover1513⟩
    · exact ⟨_, cover1514⟩
    · exact ⟨_, cover1515⟩
    · exact ⟨_, cover1516⟩
    · exact ⟨_, cover1519⟩
    · exact ⟨_, cover1521⟩
    · exact ⟨_, cover1520⟩
    · exact ⟨_, cover1519⟩

def price : EarlyPrice := ⟨5, 56, 10, 60/100, 50/100, ![7284995398864, 653668491674, 38150696500, 2725061500], 1815711710774023⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.RepricedHelperCases2

end Merged_CP_EarlyJoinRescuePlans16

-- merge9 module CP_EarlyJoinCases13
section Merged_CP_EarlyJoinCases13

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals4
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4092,69,827,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuarticIntervals4.plan Lower6960.EarlyJoinRescueData.QuarticIntervals4.plan Lower6960.EarlyJoinRescueData.QuarticIntervals4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 41 44 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.QuarticIntervals4.plan, Lower6960.EarlyJoinMainCases.QuarticIntervals4.price, Lower6960.EarlyJoinMainCases.QuarticIntervals4.valid, Lower6960.EarlyJoinMainCases.QuarticIntervals4.priced, Lower6960.EarlyJoinMainCases.QuarticIntervals4.sources,
   Lower6960.EarlyJoinRescueData.QuarticIntervals4.plan, Lower6960.EarlyJoinRescueData.QuarticIntervals4.price, Lower6960.EarlyJoinRescueData.QuarticIntervals4.sources, Lower6960.EarlyJoinRescueData.QuarticIntervals4.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 210621352827144925 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals4

namespace Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals5
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4023,65,787,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuarticIntervals5.plan Lower6960.EarlyJoinRescueData.QuarticIntervals5.plan Lower6960.EarlyJoinRescueData.QuarticIntervals5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 45 48 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.QuarticIntervals5.plan, Lower6960.EarlyJoinMainCases.QuarticIntervals5.price, Lower6960.EarlyJoinMainCases.QuarticIntervals5.valid, Lower6960.EarlyJoinMainCases.QuarticIntervals5.priced, Lower6960.EarlyJoinMainCases.QuarticIntervals5.sources,
   Lower6960.EarlyJoinRescueData.QuarticIntervals5.plan, Lower6960.EarlyJoinRescueData.QuarticIntervals5.price, Lower6960.EarlyJoinRescueData.QuarticIntervals5.sources, Lower6960.EarlyJoinRescueData.QuarticIntervals5.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 212150917724386091 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals5

namespace Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals6
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,3962,62,753,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuarticIntervals6.plan Lower6960.EarlyJoinRescueData.QuarticIntervals6.plan Lower6960.EarlyJoinRescueData.QuarticIntervals6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 4 49 52 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.QuarticIntervals6.plan, Lower6960.EarlyJoinMainCases.QuarticIntervals6.price, Lower6960.EarlyJoinMainCases.QuarticIntervals6.valid, Lower6960.EarlyJoinMainCases.QuarticIntervals6.priced, Lower6960.EarlyJoinMainCases.QuarticIntervals6.sources,
   Lower6960.EarlyJoinRescueData.QuarticIntervals6.plan, Lower6960.EarlyJoinRescueData.QuarticIntervals6.price, Lower6960.EarlyJoinRescueData.QuarticIntervals6.sources, Lower6960.EarlyJoinRescueData.QuarticIntervals6.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 208860568693059821 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals6

namespace Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals7
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,3908,58,742,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuarticIntervals7.plan Lower6960.EarlyJoinRescueData.QuarticIntervals7.plan Lower6960.EarlyJoinRescueData.QuarticIntervals7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 4 53 56 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.QuarticIntervals7.plan, Lower6960.EarlyJoinMainCases.QuarticIntervals7.price, Lower6960.EarlyJoinMainCases.QuarticIntervals7.valid, Lower6960.EarlyJoinMainCases.QuarticIntervals7.priced, Lower6960.EarlyJoinMainCases.QuarticIntervals7.sources,
   Lower6960.EarlyJoinRescueData.QuarticIntervals7.plan, Lower6960.EarlyJoinRescueData.QuarticIntervals7.price, Lower6960.EarlyJoinRescueData.QuarticIntervals7.sources, Lower6960.EarlyJoinRescueData.QuarticIntervals7.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 199174066351122771 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals7

namespace Lower6960.EarlyJoinPrefix.NearSavedRepricedHelperCases0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4150,73,1063,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.RepricedHelperCases0.plan Lower6960.EarlyJoinRescueData.RepricedHelperCases0.plan Lower6960.EarlyJoinRescueData.RepricedHelperCases0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 41 56 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.RepricedHelperCases0.plan, Lower6960.EarlyJoinMainCases.RepricedHelperCases0.price, Lower6960.EarlyJoinMainCases.RepricedHelperCases0.valid, Lower6960.EarlyJoinMainCases.RepricedHelperCases0.priced, Lower6960.EarlyJoinMainCases.RepricedHelperCases0.sources,
   Lower6960.EarlyJoinRescueData.RepricedHelperCases0.plan, Lower6960.EarlyJoinRescueData.RepricedHelperCases0.price, Lower6960.EarlyJoinRescueData.RepricedHelperCases0.sources, Lower6960.EarlyJoinRescueData.RepricedHelperCases0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 231602982207139770 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedRepricedHelperCases0

namespace Lower6960.EarlyJoinPrefix.NearSavedRepricedHelperCases1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4321,65,994,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.RepricedHelperCases1.plan Lower6960.EarlyJoinRescueData.RepricedHelperCases1.plan Lower6960.EarlyJoinRescueData.RepricedHelperCases1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 26 40 643299 :=
  ⟨Lower6960.EarlyJoinMainCases.RepricedHelperCases1.plan, Lower6960.EarlyJoinMainCases.RepricedHelperCases1.price, Lower6960.EarlyJoinMainCases.RepricedHelperCases1.valid, Lower6960.EarlyJoinMainCases.RepricedHelperCases1.priced, Lower6960.EarlyJoinMainCases.RepricedHelperCases1.sources,
   Lower6960.EarlyJoinRescueData.RepricedHelperCases1.plan, Lower6960.EarlyJoinRescueData.RepricedHelperCases1.price, Lower6960.EarlyJoinRescueData.RepricedHelperCases1.sources, Lower6960.EarlyJoinRescueData.RepricedHelperCases1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 230402722902653278 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedRepricedHelperCases1

namespace Lower6960.EarlyJoinPrefix.NearSavedRepricedHelperCases2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4041,61,849,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.RepricedHelperCases2.plan Lower6960.EarlyJoinRescueData.RepricedHelperCases2.plan Lower6960.EarlyJoinRescueData.RepricedHelperCases2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 5 41 56 643299 :=
  ⟨Lower6960.EarlyJoinMainCases.RepricedHelperCases2.plan, Lower6960.EarlyJoinMainCases.RepricedHelperCases2.price, Lower6960.EarlyJoinMainCases.RepricedHelperCases2.valid, Lower6960.EarlyJoinMainCases.RepricedHelperCases2.priced, Lower6960.EarlyJoinMainCases.RepricedHelperCases2.sources,
   Lower6960.EarlyJoinRescueData.RepricedHelperCases2.plan, Lower6960.EarlyJoinRescueData.RepricedHelperCases2.price, Lower6960.EarlyJoinRescueData.RepricedHelperCases2.sources, Lower6960.EarlyJoinRescueData.RepricedHelperCases2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 217438530007563141 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedRepricedHelperCases2

end Merged_CP_EarlyJoinCases13

-- merge9 module CP_EarlyJoinChoose4
section Merged_CP_EarlyJoinChoose4

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix
theorem choose4 (j : Fin 56)
    (allowed : UniformAllowed 4 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 2=0 then threshold j else 4*128660-1) ∧
      ∃ c : NearCase 4 l u w, c.uniform := by
  fin_cases j
  · exact ⟨1,1,514639,by decide,by decide,by decide,NearSavedHigherHelperCases2.data,NearSavedHigherHelperCases2.uniform_checked⟩
  · exact ⟨2,3,514639,by decide,by decide,by decide,NearSavedHigherHelperCases3.data,NearSavedHigherHelperCases3.uniform_checked⟩
  · exact ⟨2,3,514639,by decide,by decide,by decide,NearSavedHigherHelperCases3.data,NearSavedHigherHelperCases3.uniform_checked⟩
  · exact ⟨4,8,514639,by decide,by decide,by decide,NearSavedHigherHelperCases4.data,NearSavedHigherHelperCases4.uniform_checked⟩
  · exact ⟨4,8,514639,by decide,by decide,by decide,NearSavedHigherHelperCases4.data,NearSavedHigherHelperCases4.uniform_checked⟩
  · exact ⟨4,8,514639,by decide,by decide,by decide,NearSavedHigherHelperCases4.data,NearSavedHigherHelperCases4.uniform_checked⟩
  · exact ⟨4,8,514639,by decide,by decide,by decide,NearSavedHigherHelperCases4.data,NearSavedHigherHelperCases4.uniform_checked⟩
  · exact ⟨4,8,514639,by decide,by decide,by decide,NearSavedHigherHelperCases4.data,NearSavedHigherHelperCases4.uniform_checked⟩
  · exact ⟨9,15,514639,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514639,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514639,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514639,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514639,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514639,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514639,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨16,25,514639,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514639,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514639,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514639,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514639,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514639,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514639,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514639,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514639,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514639,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨26,29,514639,by decide,by decide,by decide,NearSavedQuarticIntervals0.data,NearSavedQuarticIntervals0.uniform_checked⟩
  · exact ⟨26,29,514639,by decide,by decide,by decide,NearSavedQuarticIntervals0.data,NearSavedQuarticIntervals0.uniform_checked⟩
  · exact ⟨26,29,514639,by decide,by decide,by decide,NearSavedQuarticIntervals0.data,NearSavedQuarticIntervals0.uniform_checked⟩
  · exact ⟨26,29,514639,by decide,by decide,by decide,NearSavedQuarticIntervals0.data,NearSavedQuarticIntervals0.uniform_checked⟩
  · exact ⟨30,33,514639,by decide,by decide,by decide,NearSavedQuarticIntervals1.data,NearSavedQuarticIntervals1.uniform_checked⟩
  · exact ⟨30,33,514639,by decide,by decide,by decide,NearSavedQuarticIntervals1.data,NearSavedQuarticIntervals1.uniform_checked⟩
  · exact ⟨30,33,514639,by decide,by decide,by decide,NearSavedQuarticIntervals1.data,NearSavedQuarticIntervals1.uniform_checked⟩
  · exact ⟨30,33,514639,by decide,by decide,by decide,NearSavedQuarticIntervals1.data,NearSavedQuarticIntervals1.uniform_checked⟩
  · exact ⟨34,37,514639,by decide,by decide,by decide,NearSavedQuarticIntervals2.data,NearSavedQuarticIntervals2.uniform_checked⟩
  · exact ⟨34,37,514639,by decide,by decide,by decide,NearSavedQuarticIntervals2.data,NearSavedQuarticIntervals2.uniform_checked⟩
  · exact ⟨34,37,514639,by decide,by decide,by decide,NearSavedQuarticIntervals2.data,NearSavedQuarticIntervals2.uniform_checked⟩
  · exact ⟨34,37,514639,by decide,by decide,by decide,NearSavedQuarticIntervals2.data,NearSavedQuarticIntervals2.uniform_checked⟩
  · exact ⟨38,40,514639,by decide,by decide,by decide,NearSavedQuarticIntervals3.data,NearSavedQuarticIntervals3.uniform_checked⟩
  · exact ⟨38,40,514639,by decide,by decide,by decide,NearSavedQuarticIntervals3.data,NearSavedQuarticIntervals3.uniform_checked⟩
  · exact ⟨38,40,514639,by decide,by decide,by decide,NearSavedQuarticIntervals3.data,NearSavedQuarticIntervals3.uniform_checked⟩
  · exact ⟨41,44,514639,by decide,by decide,by decide,NearSavedQuarticIntervals4.data,NearSavedQuarticIntervals4.uniform_checked⟩
  · exact ⟨41,44,514639,by decide,by decide,by decide,NearSavedQuarticIntervals4.data,NearSavedQuarticIntervals4.uniform_checked⟩
  · exact ⟨41,44,514639,by decide,by decide,by decide,NearSavedQuarticIntervals4.data,NearSavedQuarticIntervals4.uniform_checked⟩
  · exact ⟨41,44,514639,by decide,by decide,by decide,NearSavedQuarticIntervals4.data,NearSavedQuarticIntervals4.uniform_checked⟩
  · exact ⟨45,48,514639,by decide,by decide,by decide,NearSavedQuarticIntervals5.data,NearSavedQuarticIntervals5.uniform_checked⟩
  · exact ⟨45,48,514639,by decide,by decide,by decide,NearSavedQuarticIntervals5.data,NearSavedQuarticIntervals5.uniform_checked⟩
  · exact ⟨45,48,514639,by decide,by decide,by decide,NearSavedQuarticIntervals5.data,NearSavedQuarticIntervals5.uniform_checked⟩
  · exact ⟨45,48,514639,by decide,by decide,by decide,NearSavedQuarticIntervals5.data,NearSavedQuarticIntervals5.uniform_checked⟩
  · exact ⟨49,52,514639,by decide,by decide,by decide,NearSavedQuarticIntervals6.data,NearSavedQuarticIntervals6.uniform_checked⟩
  · exact ⟨49,52,514639,by decide,by decide,by decide,NearSavedQuarticIntervals6.data,NearSavedQuarticIntervals6.uniform_checked⟩
  · exact ⟨49,52,514639,by decide,by decide,by decide,NearSavedQuarticIntervals6.data,NearSavedQuarticIntervals6.uniform_checked⟩
  · exact ⟨49,52,514639,by decide,by decide,by decide,NearSavedQuarticIntervals6.data,NearSavedQuarticIntervals6.uniform_checked⟩
  · exact ⟨53,56,514639,by decide,by decide,by decide,NearSavedQuarticIntervals7.data,NearSavedQuarticIntervals7.uniform_checked⟩
  · exact ⟨53,56,514639,by decide,by decide,by decide,NearSavedQuarticIntervals7.data,NearSavedQuarticIntervals7.uniform_checked⟩
  · exact ⟨53,56,514639,by decide,by decide,by decide,NearSavedQuarticIntervals7.data,NearSavedQuarticIntervals7.uniform_checked⟩
  · exact ⟨53,56,514639,by decide,by decide,by decide,NearSavedQuarticIntervals7.data,NearSavedQuarticIntervals7.uniform_checked⟩
end Lower6960.EarlyJoinPrefix
end Merged_CP_EarlyJoinChoose4

-- merge9 module CP_EarlyJoinRescuePlans7
section Merged_CP_EarlyJoinRescuePlans7

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.HigherHelperCases11
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,25⟩
  bank i := ![bank134 7715, bank141 8679, bank141 9763, bank155 10983, bank193 13899, bank222 19788, bank242 40111, bank262 130242, bank338 115771, bank319 677451, bank375 185441] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 85, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643299
  seedFloor := 16

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank134 7715
    · exact Checkpoint.EarlyJoinRanks.rank141 8679
    · exact Checkpoint.EarlyJoinRanks.rank141 9763
    · exact Checkpoint.EarlyJoinRanks.rank155 10983
    · exact Checkpoint.EarlyJoinRanks.rank193 13899
    · exact Checkpoint.EarlyJoinRanks.rank222 19788
    · exact Checkpoint.EarlyJoinRanks.rank242 40111
    · exact Checkpoint.EarlyJoinRanks.rank262 130242
    · exact Checkpoint.EarlyJoinRanks.rank338 115771
    · exact Checkpoint.EarlyJoinRanks.rank319 677451
    · exact Checkpoint.EarlyJoinRanks.rank375 185441
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1478⟩
    · exact ⟨_, cover1479⟩
    · exact ⟨_, cover1480⟩
    · exact ⟨_, cover1481⟩
    · exact ⟨_, cover1482⟩
    · exact ⟨_, cover1483⟩
    · exact ⟨_, cover1484⟩
    · exact ⟨_, cover1485⟩
    · exact ⟨_, cover1486⟩
    · exact ⟨_, cover1487⟩
    · exact ⟨_, cover1488⟩

def price : EarlyPrice := ⟨5, 25, 10, 80/100, 70/100, ![6593171948673, 1105695054692, 29878231610, 4780536460], 2763705901884083⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases11


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases12
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,1⟩
  bank i := ![bank101 7715, bank101 8679, bank133 9763, bank141 10983, bank156 13899, bank193 17590, bank222 22261, bank224 25043, bank242 35655, bank322 115771, bank362 185441] i
  reserve i := ![0, 1, 2, 4, 8, 13, 20, 25, 40, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771959
  seedFloor := 1

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank101 7715
    · exact Checkpoint.EarlyJoinRanks.rank101 8679
    · exact Checkpoint.EarlyJoinRanks.rank133 9763
    · exact Checkpoint.EarlyJoinRanks.rank141 10983
    · exact Checkpoint.EarlyJoinRanks.rank156 13899
    · exact Checkpoint.EarlyJoinRanks.rank193 17590
    · exact Checkpoint.EarlyJoinRanks.rank222 22261
    · exact Checkpoint.EarlyJoinRanks.rank224 25043
    · exact Checkpoint.EarlyJoinRanks.rank242 35655
    · exact Checkpoint.EarlyJoinRanks.rank322 115771
    · exact Checkpoint.EarlyJoinRanks.rank362 185441
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1557⟩
    · exact ⟨_, cover1558⟩
    · exact ⟨_, cover1559⟩
    · exact ⟨_, cover1560⟩
    · exact ⟨_, cover1561⟩
    · exact ⟨_, cover1562⟩
    · exact ⟨_, cover1563⟩
    · exact ⟨_, cover1564⟩
    · exact ⟨_, cover1565⟩
    · exact ⟨_, cover1568⟩
    · exact ⟨_, cover1569⟩

def price : EarlyPrice := ⟨6, 1, 10, 95/100, 80/100, ![72191624977, 364469712730, 991928756, 4959608108], 676970484267004⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases12


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases13
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,3⟩
  bank i := ![bank100 7715, bank101 8679, bank134 9763, bank142 12355, bank157 15636, bank200 19788, bank224 25043, bank247 57109, bank224 130242, bank321 115771, bank362 185441] i
  reserve i := ![0, 1, 3, 6, 10, 16, 25, 65, 50, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771959
  seedFloor := 2

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank100 7715
    · exact Checkpoint.EarlyJoinRanks.rank101 8679
    · exact Checkpoint.EarlyJoinRanks.rank134 9763
    · exact Checkpoint.EarlyJoinRanks.rank142 12355
    · exact Checkpoint.EarlyJoinRanks.rank157 15636
    · exact Checkpoint.EarlyJoinRanks.rank200 19788
    · exact Checkpoint.EarlyJoinRanks.rank224 25043
    · exact Checkpoint.EarlyJoinRanks.rank247 57109
    · exact Checkpoint.EarlyJoinRanks.rank224 130242
    · exact Checkpoint.EarlyJoinRanks.rank321 115771
    · exact Checkpoint.EarlyJoinRanks.rank362 185441
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1570⟩
    · exact ⟨_, cover1571⟩
    · exact ⟨_, cover1572⟩
    · exact ⟨_, cover1573⟩
    · exact ⟨_, cover1574⟩
    · exact ⟨_, cover1575⟩
    · exact ⟨_, cover1576⟩
    · exact ⟨_, cover1579⟩
    · exact ⟨_, cover1577⟩
    · exact ⟨_, cover1581⟩
    · exact ⟨_, cover1582⟩

def price : EarlyPrice := ⟨6, 3, 10, 95/100, 80/100, ![216573391403, 371498008552, 2975765884, 4959608108], 750716422679979⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases13


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases14
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,8⟩
  bank i := ![bank100 7715, bank100 8679, bank101 9763, bank134 10983, bank142 12355, bank193 13899, bank222 17590, bank233 35655, bank297 64247, bank231 208621, bank338 102908] i
  reserve i := ![0, 1, 2, 4, 6, 10, 16, 40, 85, 65, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771959
  seedFloor := 4

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank100 7715
    · exact Checkpoint.EarlyJoinRanks.rank100 8679
    · exact Checkpoint.EarlyJoinRanks.rank101 9763
    · exact Checkpoint.EarlyJoinRanks.rank134 10983
    · exact Checkpoint.EarlyJoinRanks.rank142 12355
    · exact Checkpoint.EarlyJoinRanks.rank193 13899
    · exact Checkpoint.EarlyJoinRanks.rank222 17590
    · exact Checkpoint.EarlyJoinRanks.rank233 35655
    · exact Checkpoint.EarlyJoinRanks.rank297 64247
    · exact Checkpoint.EarlyJoinRanks.rank231 208621
    · exact Checkpoint.EarlyJoinRanks.rank338 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1583⟩
    · exact ⟨_, cover1584⟩
    · exact ⟨_, cover1585⟩
    · exact ⟨_, cover1586⟩
    · exact ⟨_, cover1587⟩
    · exact ⟨_, cover1588⟩
    · exact ⟨_, cover1589⟩
    · exact ⟨_, cover1590⟩
    · exact ⟨_, cover1593⟩
    · exact ⟨_, cover1592⟩
    · exact ⟨_, cover1595⟩

def price : EarlyPrice := ⟨6, 8, 10, 90/100, 80/100, ![649717976866, 410982935787, 5450105500, 3406324250], 914465819803892⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases14


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases15
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,15⟩
  bank i := ![bank100 6858, bank100 7715, bank134 8679, bank142 10983, bank156 13899, bank221 19788, bank234 31694, bank225 102908, bank297 57109, bank339 91474, bank318 857398] i
  reserve i := ![0, 1, 3, 6, 10, 20, 40, 50, 85, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771959
  seedFloor := 9

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank100 6858
    · exact Checkpoint.EarlyJoinRanks.rank100 7715
    · exact Checkpoint.EarlyJoinRanks.rank134 8679
    · exact Checkpoint.EarlyJoinRanks.rank142 10983
    · exact Checkpoint.EarlyJoinRanks.rank156 13899
    · exact Checkpoint.EarlyJoinRanks.rank221 19788
    · exact Checkpoint.EarlyJoinRanks.rank234 31694
    · exact Checkpoint.EarlyJoinRanks.rank225 102908
    · exact Checkpoint.EarlyJoinRanks.rank297 57109
    · exact Checkpoint.EarlyJoinRanks.rank339 91474
    · exact Checkpoint.EarlyJoinRanks.rank318 857398
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1596⟩
    · exact ⟨_, cover1597⟩
    · exact ⟨_, cover1598⟩
    · exact ⟨_, cover1599⟩
    · exact ⟨_, cover1600⟩
    · exact ⟨_, cover1601⟩
    · exact ⟨_, cover1602⟩
    · exact ⟨_, cover1603⟩
    · exact ⟨_, cover1605⟩
    · exact ⟨_, cover1607⟩
    · exact ⟨_, cover1608⟩

def price : EarlyPrice := ⟨6, 15, 10, 85/100, 80/100, ![5006686451608, 1699136734946, 10487555216, 3495861916], 2318114405848705⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases15


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases16
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,25⟩
  bank i := ![bank101 5419, bank133 6858, bank142 7715, bank156 9763, bank201 17590, bank233 28173, bank261 57109, bank231 164837, bank363 130242, bank317 762132, bank349 146522] i
  reserve i := ![0, 2, 4, 8, 20, 40, 85, 65, 245, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771959
  seedFloor := 16

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank101 5419
    · exact Checkpoint.EarlyJoinRanks.rank133 6858
    · exact Checkpoint.EarlyJoinRanks.rank142 7715
    · exact Checkpoint.EarlyJoinRanks.rank156 9763
    · exact Checkpoint.EarlyJoinRanks.rank201 17590
    · exact Checkpoint.EarlyJoinRanks.rank233 28173
    · exact Checkpoint.EarlyJoinRanks.rank261 57109
    · exact Checkpoint.EarlyJoinRanks.rank231 164837
    · exact Checkpoint.EarlyJoinRanks.rank363 130242
    · exact Checkpoint.EarlyJoinRanks.rank317 762132
    · exact Checkpoint.EarlyJoinRanks.rank349 146522
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1611⟩
    · exact ⟨_, cover1612⟩
    · exact ⟨_, cover1613⟩
    · exact ⟨_, cover1614⟩
    · exact ⟨_, cover1615⟩
    · exact ⟨_, cover1616⟩
    · exact ⟨_, cover1618⟩
    · exact ⟨_, cover1617⟩
    · exact ⟨_, cover1621⟩
    · exact ⟨_, cover1619⟩
    · exact ⟨_, cover1620⟩

def price : EarlyPrice := ⟨6, 25, 10, 75/100, 70/100, ![7417314792636, 1534231632940, 25450024645, 5090021665], 2445138043990630⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases16

end Merged_CP_EarlyJoinRescuePlans7
