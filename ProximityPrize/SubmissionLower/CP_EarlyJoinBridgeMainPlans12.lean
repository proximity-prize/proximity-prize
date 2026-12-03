import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical5_edc31b66ca5c0e55
set_option Elab.async false

-- merge9 module CP_EarlyJoinBridgeMainPlans11
section Merged_CP_EarlyJoinBridgeMainPlans11

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases14
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 11
  reserve i := ![0, 1, 2, 3, 5, 8, 12, 21, 21, 65, 65, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank37 2039, bank50 2450, bank63 2899, bank108 3859, bank83 5597, bank167 24691, bank199 9241, bank171 201573] i
  head := src1762
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8]
  historyValues := [![15589, 166061, 766836, 3562933],
    ![24861/2, 250267/2, 1141313/2, 2569609],
    ![6218, 541214/9, 1141313/2, 2569609],
    ![29433/8, 292411/8, 2647732/9, 11641892/9],
    ![17323/9, 167416/9, 1505963/8, 6457513/8],
    ![81680/81, 796540/81, 99692, 3879575/9],
    ![81680/81, 796540/81, 99692, 3879575/9],
    ![76938/121, 704782/121, 1863897/32, 14891881/64],
    ![254619/484, 704782/121, 1863897/32, 14891881/64],
    ![55840/147, 704782/121, 1863897/32, 14891881/64],
    ![55840/147, 6372280/1323, 10525499/242, 85396081/484],
    ![1826342/5329, 6372280/1323, 10525499/242, 85396081/484]]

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

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 6 4 771833 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6334, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1762⟩⟩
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

def price : Pricing := ⟨55/100, 90/100, [329071568, 327494607, 327459844, 328865926, 328125342, 166871313, 166979956, 155436578, 100443186, 100127842, 148624827, 236883277], [1045071, 1050123, 1050300, 1045635, 1047666, 2287362, 2285555, 2477561, 3937654, 3950969, 2590865, 1556716],
  ![125742381097140, 1603902365288, 213194949300, 4028242140], 182508947869674780⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 4, 4, 3, 3, 7, 7, 7, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases14


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases15
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 65, 105, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank28 2005, bank37 2039, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank83 2752, bank123 3616, bank122 24063, bank159 6076, bank199 9241, bank158 51722, bank230 14067, bank172 88577, bank171 201573] i
  head := src1763
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14995, 163894, 756151, 3637741],
    ![24861/2, 245155/2, 1117883/2, 2569609],
    ![6218, 529570/9, 1117883/2, 2504700],
    ![29433/8, 286305/8, 864212/3, 11119900/9],
    ![62542/25, 24766, 411025/2, 4020025/4],
    ![17323/9, 163795/9, 1473729/8, 6167975/8],
    ![36739/32, 375595/32, 1203554/9, 604274],
    ![86036/121, 874150/121, 3950950/49, 17545000/49],
    ![86036/121, 874150/121, 3950950/49, 17545000/49],
    ![254619/484, 60320/9, 3340192/49, 17545000/49],
    ![254619/484, 60320/9, 3340192/49, 332992],
    ![254619/484, 692056/121, 60568, 204304],
    ![41249/100, 692056/121, 60568, 204304],
    ![41249/100, 209167/40, 48422, 188356],
    ![41249/100, 6227440/1323, 21037503/484, 693075/4],
    ![480716/1323, 6227440/1323, 21037503/484, 693075/4],
    ![480716/1323, 41150/9, 17867645/432, 7880125/48],
    ![1872696/5329, 41150/9, 17867645/432, 7880125/48],
    ![1826342/5329, 41150/9, 17867645/432, 7880125/48]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 6 9 771833 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6050, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1763⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_28_2005
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [317929608, 317578016, 316838168, 316974592, 316355098, 316779987, 317322018, 146948332, 147088938, 147177836, 146986348, 69950410, 69987922, 83251608, 82671942, 124211412, 100670807, 139322072, 234160786], [1099076, 1100876, 1104662, 1103964, 1107135, 1104960, 1102186, 2618751, 2616412, 2614933, 2618118, 5732535, 5729553, 4790975, 4825411, 3147143, 3928043, 2786011, 1579109],
  ![124297228424520, 1606843579724, 211159400400, 5347824300], 174339815648544332⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 13, 13, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases15


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases16
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 16
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 13, 21, 25, 40, 40, 65, 75, 105, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank33 1882, bank42 2171, bank55 2427, bank72 2841, bank108 3859, bank103 5586, bank124 22589, bank159 6076, bank199 9241, bank187 32183, bank230 14067, bank172 88577, bank171 201573] i
  head := src1764
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15703, 163063, 752596, 3392981],
    ![24861/2, 238315/2, 1086533/2, 2569609],
    ![6218, 57110, 1086533/2, 2347380],
    ![29433/8, 278135/8, 2518916/9, 1157940],
    ![65616/25, 23684, 203256, 885481],
    ![73478/49, 675250/49, 3042482/25, 4713241/9],
    ![45497/50, 39624/5, 361623/4, 5890329/16],
    ![45497/50, 39624/5, 2142741/25, 8071281/25],
    ![76938/121, 668926/121, 1863897/32, 1562895/7],
    ![76938/121, 668926/121, 1863897/32, 1562895/7],
    ![20667/50, 668926/121, 1863897/32, 1562895/7],
    ![20667/50, 202517/40, 48422, 188356],
    ![20667/50, 6033640/1323, 20388273/484, 78594705/484],
    ![1960504/5329, 6033640/1323, 20388273/484, 78594705/484],
    ![1960504/5329, 75300/17, 49206366/1225, 797598900/5041],
    ![1872696/5329, 75300/17, 49206366/1225, 797598900/5041],
    ![1826342/5329, 75300/17, 49206366/1225, 797598900/5041]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 35, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 6 16 771833 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5670, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1764⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_33_1882
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_6_42_2171
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_9_55_2427
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_108_3859
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_25_103_5586
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_124_22589
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_187_32183
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [315141256, 314531187, 314435749, 314573787, 315124664, 313078545, 160002366, 159978211, 56282923, 72574561, 72387183, 81739552, 85751918, 119925918, 99052906, 137301994, 232619152], [1113347, 1116469, 1116958, 1116251, 1113432, 1123904, 2401616, 2402018, 7177855, 5523884, 5538783, 4880800, 4642444, 3266992, 3996356, 2830320, 1591790],
  ![123478898264640, 1608508997168, 209357236800, 5551479200], 172086013116633389⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 7, 7, 19, 15, 15, 13, 13, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases16


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases17
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 65, 105, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank28 2005, bank37 2039, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank83 2752, bank123 3616, bank122 24063, bank159 6076, bank199 9241, bank158 51722, bank230 14067, bank172 88577, bank171 201573] i
  head := src1767
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14995, 164041, 756984, 3645777],
    ![24861/2, 246037/2, 2243851/4, 2569609],
    ![6218, 177193/3, 2243851/4, 2524986],
    ![29433/8, 574717/16, 2602142/9, 3736654/3],
    ![62542/25, 621404/25, 411025/2, 4020025/4],
    ![17323/9, 657679/36, 2958581/16, 12435861/16],
    ![36739/32, 188459/16, 1203554/9, 15229203/25],
    ![86036/121, 877237/121, 3964817/49, 17687100/49],
    ![86036/121, 877237/121, 3964817/49, 17687100/49],
    ![254619/484, 60494/9, 1091415/16, 17687100/49],
    ![254619/484, 60494/9, 1091415/16, 8392224/25],
    ![254619/484, 694996/121, 60568, 204304],
    ![41249/100, 694996/121, 60568, 204304],
    ![41249/100, 420049/80, 48422, 189069],
    ![41249/100, 6252430/1323, 10525499/242, 169082577/968],
    ![480716/1323, 6252430/1323, 10525499/242, 169082577/968],
    ![480716/1323, 468245/102, 11959375/288, 5295965/32],
    ![1872696/5329, 468245/102, 11959375/288, 5295965/32],
    ![1826342/5329, 468245/102, 11959375/288, 5295965/32]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 7 1 900472 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6099, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1767⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_28_2005
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [318894467, 317806646, 317701600, 318163221, 318555395, 317436444, 318846090, 146729087, 147237758, 146834290, 146774223, 70117426, 70138108, 83450312, 82768608, 124550565, 100945136, 139596401, 234370048], [1094138, 1099706, 1100243, 1097881, 1095873, 1101600, 1094386, 2623543, 2613936, 2621236, 2622553, 5719255, 5717611, 4779171, 4819668, 3137658, 3916460, 2779994, 1577388],
  ![124408308879360, 1606617254912, 211735960500, 5331708300], 174920956373157361⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 7, 8, 8, 15, 15, 13, 13, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases17


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases18
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 65, 105, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank28 2005, bank37 2039, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank83 2752, bank123 3616, bank122 24063, bank159 6076, bank199 9241, bank158 51722, bank230 14067, bank172 88577, bank171 201573] i
  head := src1768
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14995, 163891, 756134, 3637577],
    ![24861/2, 245137/2, 2235601/4, 2569609],
    ![6218, 529529/9, 2235601/4, 2504286],
    ![29433/8, 572567/16, 2592442/9, 11118062/9],
    ![62542/25, 619104/25, 411025/2, 4020025/4],
    ![17323/9, 655129/36, 2947231/16, 12333911/16],
    ![36739/32, 23473/2, 1203554/9, 15104353/25],
    ![86036/121, 874087/121, 564381/7, 17542100/49],
    ![86036/121, 874087/121, 564381/7, 17542100/49],
    ![254619/484, 2955506/441, 3339997/49, 17542100/49],
    ![254619/484, 2955506/441, 3339997/49, 8323424/25],
    ![254619/484, 691996/121, 60568, 204304],
    ![41249/100, 691996/121, 60568, 204304],
    ![41249/100, 418299/80, 48422, 188356],
    ![41249/100, 6226930/1323, 42071589/968, 167696427/968],
    ![480716/1323, 6226930/1323, 42071589/968, 167696427/968],
    ![480716/1323, 1398985/306, 35732375/864, 15757645/96],
    ![1872696/5329, 1398985/306, 35732375/864, 15757645/96],
    ![1826342/5329, 1398985/306, 35732375/864, 15757645/96]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 7 2 900472 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6049, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1768⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_28_2005
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [317909917, 317545660, 316822379, 316869119, 316271261, 317493267, 316333535, 154922504, 154901323, 154945124, 154574555, 69947002, 69984857, 83247552, 82666949, 124199456, 100665208, 139316473, 234156515], [1099177, 1101041, 1104743, 1104504, 1107564, 1101309, 1107245, 2486112, 2486465, 2485736, 2491900, 5732806, 5729796, 4791216, 4825707, 3147477, 3928279, 2786134, 1579144],
  ![124294961292300, 1606848132460, 211139075200, 5348393800], 174332036454868451⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 13, 13, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases18


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases19
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 65, 105, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank28 2005, bank37 2039, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank83 2752, bank123 3616, bank122 24063, bank159 6076, bank199 9241, bank158 51722, bank230 14067, bank171 201573] i
  head := src1769
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14995, 163597, 754468, 3621505],
    ![24861/2, 243373/2, 2219431/4, 2569609],
    ![6218, 525511/9, 2219431/4, 2463714],
    ![29433/8, 568353/16, 857810/3, 10937938/9],
    ![62542/25, 614596/25, 411025/2, 4020025/4],
    ![17323/9, 650131/36, 2924985/16, 12134089/16],
    ![36739/32, 186461/16, 1203554/9, 14859647/25],
    ![86036/121, 867913/121, 560419/7, 17257900/49],
    ![86036/121, 867913/121, 560419/7, 17257900/49],
    ![254619/484, 2938454/441, 3320887/49, 17257900/49],
    ![254619/484, 2938454/441, 3320887/49, 8188576/25],
    ![254619/484, 686116/121, 60568, 204304],
    ![41249/100, 686116/121, 60568, 204304],
    ![41249/100, 414869/80, 48422, 188356],
    ![41249/100, 6176950/1323, 41736723/968, 14998143/88],
    ![480716/1323, 6176950/1323, 41736723/968, 14998143/88],
    ![480716/1323, 1387715/306, 35446705/864, 197880489/1225],
    ![1826342/5329, 1387715/306, 35446705/864, 197880489/1225]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 7 4 900472 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5951, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1769⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_28_2005
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [315980199, 315520695, 315559081, 315472880, 315329532, 314654369, 314515481, 147162387, 147055704, 147087099, 147071052, 69753772, 69847566, 82850144, 82177641, 123027857, 141173983, 233737993], [1109053, 1111405, 1111209, 1111650, 1112383, 1115839, 1116550, 2615190, 2616965, 2616442, 2616709, 5749346, 5740842, 4814824, 4854775, 3180243, 2745390, 1582587],
  ![124072801444260, 1607300257832, 210364193700, 5404070500], 173385002035451293⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 16, 13, 13, 9, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases19

end Merged_CP_EarlyJoinBridgeMainPlans11

-- merge9 module CP_EarlyJoinBridgeMainPlans12
section Merged_CP_EarlyJoinBridgeMainPlans12

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases2
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 13, 21, 21, 65, 65, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank33 2191, bank42 2497, bank52 2900, bank65 3612, bank83 2752, bank83 5597, bank123 3616, bank198 9780, bank158 51722, bank171 201573] i
  head := src1544
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15074, 170166, 789833, 3896382],
    ![24861/2, 271795/2, 1239983/2, 6035295/2],
    ![29433/8, 318125/8, 2879756/9, 4613380/3],
    ![5468/3, 366955/18, 829483/4, 8249115/8],
    ![36739/32, 415555/32, 1203554/9, 6235009/9],
    ![86036/121, 967390/121, 4369790/49, 21837000/49],
    ![86036/121, 967390/121, 4369790/49, 21837000/49],
    ![86036/121, 967390/121, 4369790/49, 2072256/5],
    ![254619/484, 3213200/441, 1091415/16, 2072256/5],
    ![254619/484, 780856/121, 13655264/225, 3630464/15],
    ![658228/1323, 2323240/441, 696668/15, 10627600/49],
    ![480716/1323, 2323240/441, 696668/15, 10627600/49],
    ![1826342/5329, 2323240/441, 696668/15, 10627600/49]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 0, 7, 7, 3, 3, 21, 20, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 1 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 7530, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1544⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_33_2191
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [350218762, 348129386, 348903874, 349256091, 348344927, 149040181, 148902840, 133799260, 131871722, 108981331, 108615557, 150710995, 241021927], [987090, 992819, 990695, 989730, 992228, 2583956, 2586240, 2907150, 2949429, 3614948, 3627651, 2556164, 1522674],
  ![127939259290140, 1599431479748, 216919734300, 3698600580], 196349035993582170⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 7, 7, 8, 8, 10, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases2


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases20
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 75, 105, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank33 1882, bank37 2039, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank83 2752, bank123 3616, bank124 22589, bank159 6076, bank199 9241, bank187 32183, bank230 14067, bank172 88577, bank171 201573] i
  head := src1770
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15024, 162795, 750204, 3571086],
    ![24861/2, 239053/2, 2179831/4, 2569609],
    ![6218, 515671/9, 2179831/4, 2364354],
    ![29433/8, 558033/16, 842290/3, 10496818/9],
    ![65616/25, 594068/25, 203256, 885481],
    ![17323/9, 637891/36, 2870505/16, 11644729/16],
    ![36739/32, 183221/16, 660807/5, 14260367/25],
    ![86036/121, 852793/121, 3855013/49, 16561900/49],
    ![86036/121, 852793/121, 3855013/49, 16561900/49],
    ![254619/484, 2896694/441, 3274087/49, 16561900/49],
    ![254619/484, 2896694/441, 3274087/49, 7858336/25],
    ![254619/484, 671716/121, 2926324/49, 204304],
    ![20667/50, 671716/121, 2926324/49, 204304],
    ![20667/50, 406469/80, 48422, 188356],
    ![20667/50, 6054550/1323, 40916643/968, 158326053/968],
    ![1960504/5329, 6054550/1323, 40916643/968, 158326053/968],
    ![1960504/5329, 1360115/306, 34747105/864, 803366370/5041],
    ![1872696/5329, 1360115/306, 34747105/864, 803366370/5041],
    ![1826342/5329, 1360115/306, 34747105/864, 803366370/5041]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 35, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 7 9 900472 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5711, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1770⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_33_1882
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_124_22589
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_187_32183
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [311339334, 310450673, 311054673, 311326176, 311029889, 311279506, 310729566, 145484831, 145516678, 145802952, 145648733, 69979938, 69998712, 81906024, 87879174, 122892878, 99175070, 137424158, 232713039], [1132805, 1137353, 1134262, 1132873, 1134389, 1133111, 1135926, 2650835, 2650136, 2643857, 2647240, 5730187, 5728695, 4870910, 4524238, 3184018, 3991198, 2827640, 1591017],
  ![123528735361980, 1608407529036, 209441735100, 5410484600], 170303713417262353⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 12, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases20


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases21
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 13, 15, 21, 21, 30, 40, 40, 65, 75, 75, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank33 1882, bank42 2171, bank55 2427, bank72 2841, bank65 3612, bank123 3616, bank89 4866, bank168 4492, bank124 22589, bank147 6388, bank199 9241, bank211 10626, bank187 32183, bank172 88577, bank171 201573] i
  head := src1771
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15815, 161551, 743070, 3314505],
    ![24861/2, 233311/2, 531799, 2569609],
    ![6218, 502592/9, 531799, 2232288],
    ![29433/8, 136079/4, 2464984/9, 9910496/9],
    ![65616/25, 578756/25, 203256, 885481],
    ![73478/49, 660238/49, 2975484/25, 4713241/9],
    ![45497/50, 386927/50, 361623/4, 1090532/3],
    ![45497/50, 386927/50, 2096658/25, 8071281/25],
    ![13307/16, 386927/50, 9351328/121, 8071281/25],
    ![84176/121, 652576/121, 2840832/49, 9748736/49],
    ![66774/121, 652576/121, 2840832/49, 9748736/49],
    ![66774/121, 652576/121, 2840832/49, 20178064/121],
    ![20667/50, 652576/121, 2840832/49, 20178064/121],
    ![20667/50, 247629/50, 2363560/49, 20178064/121],
    ![20667/50, 5891860/1323, 9956655/242, 85396081/529],
    ![20667/50, 23364236/5329, 364168/9, 100266936/625],
    ![1960504/5329, 23364236/5329, 364168/9, 100266936/625],
    ![1872696/5329, 23364236/5329, 364168/9, 100266936/625],
    ![1826342/5329, 23364236/5329, 364168/9, 100266936/625]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 4, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 22, 22, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 7 16 900472 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5392, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1771⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_33_1882
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_6_42_2171
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_9_55_2427
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_89_4866
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_124_22589
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_211_10626
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_187_32183
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [308850082, 308003674, 307513234, 308609987, 308814805, 308803959, 147057977, 147136234, 147113516, 71548375, 102929134, 64876361, 61325510, 80461732, 93577248, 93965627, 99213676, 137462764, 232736375], [1145545, 1149877, 1152387, 1146774, 1145726, 1145781, 2616927, 2615625, 2616003, 5605478, 3832688, 6199665, 6569254, 4956709, 4236776, 4217183, 3989568, 2826793, 1590825],
  ![123541122577500, 1608382247020, 209462737500, 5053652220], 167962662606281088⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 7, 7, 7, 15, 11, 17, 18, 13, 12, 12, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases21


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases22
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 19
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 13, 15, 21, 18, 21, 25, 30, 40, 40, 65, 75, 75] i
  bank i := ![bank3 1490, bank11 1580, bank19 1656, bank24 1838, bank33 1882, bank37 2039, bank45 2316, bank61 2536, bank72 2841, bank65 3612, bank89 4866, bank103 3373, bank123 3616, bank140 3997, bank168 4492, bank122 24063, bank159 6076, bank199 9241, bank172 88577, bank171 201573] i
  head := src1772
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  historyValues := [![15751, 159363, 728213, 3270395],
    ![12581, 452601/4, 521400, 2496400],
    ![6218, 485413/9, 521400, 2058822],
    ![29433/8, 526299/16, 794566/3, 9140374/9],
    ![65616/25, 558644/25, 203256, 885481],
    ![17323/9, 600253/36, 2702979/16, 10139947/16],
    ![38747/32, 677181/64, 3051094/25, 11517468/25],
    ![96292/121, 784203/121, 3524287/49, 12611528/49],
    ![96292/121, 784203/121, 3524287/49, 12611528/49],
    ![96292/121, 784203/121, 3524287/49, 12611528/49],
    ![66774/121, 2569472/441, 5800455/98, 12611528/49],
    ![66774/121, 2569472/441, 5800455/98, 11377129/49],
    ![66774/121, 627436/121, 2728540/49, 8991184/49],
    ![66774/121, 627436/121, 2728540/49, 8991184/49],
    ![66774/121, 627436/121, 2728540/49, 20178064/121],
    ![41249/100, 627436/121, 2728540/49, 20178064/121],
    ![41249/100, 380639/80, 11432780/243, 120863792/729],
    ![41249/100, 5678170/1323, 21050998/529, 275732958/1849],
    ![1872696/5329, 5678170/1323, 21050998/529, 275732958/1849],
    ![1826342/5329, 5678170/1323, 21050998/529, 275732958/1849]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 7 26 900472 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 4973, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1772⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_11_1580
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_33_1882
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_45_2316
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_89_4866
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_103_3373
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [298062459, 296797354, 296738057, 297292253, 297416183, 297094483, 296447619, 107111453, 96432914, 89438481, 88432020, 88287915, 103734583, 103691750, 64285048, 67236324, 94030305, 109182758, 136276803, 231830466], [1200756, 1207231, 1207535, 1204698, 1204064, 1205710, 1209021, 3679887, 4106981, 4445573, 4496347, 4503617, 3798679, 3800488, 6260300, 5977582, 4213920, 3607952, 2852807, 1598277],
  ![123060247962120, 1609360789224, 208647419400, 4296335880], 161961812554208142⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 10, 11, 12, 12, 12, 11, 11, 17, 16, 12, 10, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases22


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases3
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 13, 21, 21, 65, 65, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank33 2191, bank42 2497, bank52 2900, bank65 3612, bank83 2752, bank83 5597, bank123 3616, bank198 9780, bank158 51722, bank171 201573] i
  head := src1545
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15074, 169920, 788439, 3882934],
    ![24861/2, 270319/2, 616609, 2984786],
    ![29433/8, 158181/4, 954616/3, 13689424/9],
    ![5468/3, 364987/18, 825055/4, 2039821/2],
    ![36739/32, 413341/32, 1203554/9, 6235009/9],
    ![86036/121, 962224/121, 4346584/49, 440800],
    ![86036/121, 962224/121, 4346584/49, 440800],
    ![86036/121, 962224/121, 4346584/49, 10248448/25],
    ![254619/484, 3198932/441, 1091415/16, 10248448/25],
    ![254619/484, 775936/121, 60568, 53863936/225],
    ![658228/1323, 6930032/1323, 31173104/675, 9712192/45],
    ![480716/1323, 6930032/1323, 31173104/675, 9712192/45],
    ![1826342/5329, 6930032/1323, 31173104/675, 9712192/45]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 0, 7, 7, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 2 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 7448, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1545⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_33_2191
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [348597622, 348141080, 348124473, 347963134, 348170671, 142394489, 139839785, 137715773, 135693494, 108451132, 107701110, 150272615, 240687471], [991535, 992787, 992832, 993275, 992706, 2718619, 2774655, 2821244, 2865601, 3633361, 3659409, 2563456, 1525425],
  ![127761723356220, 1599792881244, 216618723900, 3730979460], 195275447119317414⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 8, 8, 8, 8, 10, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases3


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases4
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 15, 21, 30, 65, 65, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank33 2191, bank42 2497, bank52 2900, bank65 3612, bank93 2947, bank83 5597, bank139 4862, bank158 51722, bank198 9780, bank171 201573] i
  head := src1546
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15147, 169653, 786151, 3816318],
    ![24861/2, 267385/2, 2439541/4, 11677855/4],
    ![29433/8, 625715/16, 2832226/9, 13389830/9],
    ![5468/3, 361075/18, 816253/4, 15961435/16],
    ![36739/32, 102235/8, 1203554/9, 6235009/9],
    ![86036/121, 951955/121, 4300455/49, 21126500/49],
    ![86036/121, 951955/121, 4300455/49, 21126500/49],
    ![86036/121, 951955/121, 4300455/49, 8684809/25],
    ![254619/484, 3170570/441, 1091415/16, 8684809/25],
    ![254619/484, 186101/30, 8343014/147, 5909761/25],
    ![480716/1323, 186101/30, 8343014/147, 5909761/25],
    ![480716/1323, 6851140/1323, 1232854/27, 1899928/9],
    ![1826342/5329, 6851140/1323, 1232854/27, 1899928/9]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 1, 10, 9, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 4 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 7285, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1546⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_33_2191
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_93_2947
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_139_4862
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [346122671, 345270877, 345430546, 345152583, 345873125, 149155329, 147762750, 95114114, 116412957, 107506374, 106989428, 149401200, 240022637], [998321, 1000656, 1000218, 1000980, 999005, 2582041, 2605204, 4162666, 3365236, 3666172, 3684125, 2577951, 1530893],
  ![127408816172340, 1600511028508, 216020373300, 3756178560], 193571674468420573⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 7, 7, 11, 9, 10, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases4

end Merged_CP_EarlyJoinBridgeMainPlans12
