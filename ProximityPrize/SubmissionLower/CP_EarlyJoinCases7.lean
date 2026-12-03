import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMainPlans8_1f4c98421aa2a161
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescuePlans2
import ProximityPrize.SubmissionLower.CP_EarlyJoinCases4
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescuePlans10
import ProximityPrize.SubmissionLower.CP_EarlyJoinSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinMainPlans1
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
set_option Elab.async false

-- merge9 module CP_EarlyJoinChoose3
section Merged_CP_EarlyJoinChoose3

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix
theorem choose3 (j : Fin 56)
    (allowed : UniformAllowed 3 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 1=0 then threshold j else 3*128660-1) ∧
      ∃ c : NearCase 3 l u w, c.uniform := by
  fin_cases j
  · exact ⟨1,1,385979,by decide,by decide,by decide,NearSavedHigherHelperCases0.data,NearSavedHigherHelperCases0.uniform_checked⟩
  · exact ⟨2,3,385979,by decide,by decide,by decide,NearSavedHigherHelperCases1.data,NearSavedHigherHelperCases1.uniform_checked⟩
  · exact ⟨2,3,385979,by decide,by decide,by decide,NearSavedHigherHelperCases1.data,NearSavedHigherHelperCases1.uniform_checked⟩
  · exact ⟨4,4,385979,by decide,by decide,by decide,NearSavedCubicSingletons0.data,NearSavedCubicSingletons0.uniform_checked⟩
  · exact ⟨5,5,385979,by decide,by decide,by decide,NearSavedCubicSingletons1.data,NearSavedCubicSingletons1.uniform_checked⟩
  · exact ⟨6,6,385979,by decide,by decide,by decide,NearSavedCubicSingletons2.data,NearSavedCubicSingletons2.uniform_checked⟩
  · exact ⟨7,7,385979,by decide,by decide,by decide,NearSavedCubicSingletons3.data,NearSavedCubicSingletons3.uniform_checked⟩
  · exact ⟨8,8,385979,by decide,by decide,by decide,NearSavedCubicSingletons4.data,NearSavedCubicSingletons4.uniform_checked⟩
  · exact ⟨9,9,385979,by decide,by decide,by decide,NearSavedCubicSingletons5.data,NearSavedCubicSingletons5.uniform_checked⟩
  · exact ⟨10,10,385979,by decide,by decide,by decide,NearSavedCubicSingletons6.data,NearSavedCubicSingletons6.uniform_checked⟩
  · exact ⟨11,11,385979,by decide,by decide,by decide,NearSavedCubicSingletons7.data,NearSavedCubicSingletons7.uniform_checked⟩
  · exact ⟨12,12,385979,by decide,by decide,by decide,NearSavedCubicSingletons8.data,NearSavedCubicSingletons8.uniform_checked⟩
  · exact ⟨13,13,385979,by decide,by decide,by decide,NearSavedCubicSingletons9.data,NearSavedCubicSingletons9.uniform_checked⟩
  · exact ⟨14,14,385979,by decide,by decide,by decide,NearSavedCubicSingletons10.data,NearSavedCubicSingletons10.uniform_checked⟩
  · exact ⟨15,15,385979,by decide,by decide,by decide,NearSavedCubicSingletons11.data,NearSavedCubicSingletons11.uniform_checked⟩
  · exact ⟨16,16,385979,by decide,by decide,by decide,NearSavedCubicSingletons12.data,NearSavedCubicSingletons12.uniform_checked⟩
  · exact ⟨17,17,385979,by decide,by decide,by decide,NearSavedCubicSingletons13.data,NearSavedCubicSingletons13.uniform_checked⟩
  · exact ⟨18,18,385979,by decide,by decide,by decide,NearSavedCubicSingletons14.data,NearSavedCubicSingletons14.uniform_checked⟩
  · exact ⟨19,19,385979,by decide,by decide,by decide,NearSavedCubicSingletons15.data,NearSavedCubicSingletons15.uniform_checked⟩
  · exact ⟨20,20,385979,by decide,by decide,by decide,NearSavedCubicSingletons16.data,NearSavedCubicSingletons16.uniform_checked⟩
  · exact ⟨21,21,385979,by decide,by decide,by decide,NearSavedCubicSingletons17.data,NearSavedCubicSingletons17.uniform_checked⟩
  · exact ⟨22,22,385979,by decide,by decide,by decide,NearSavedCubicSingletons18.data,NearSavedCubicSingletons18.uniform_checked⟩
  · exact ⟨23,23,385979,by decide,by decide,by decide,NearSavedCubicSingletons19.data,NearSavedCubicSingletons19.uniform_checked⟩
  · exact ⟨24,24,385979,by decide,by decide,by decide,NearSavedCubicSingletons20.data,NearSavedCubicSingletons20.uniform_checked⟩
  · exact ⟨25,25,385979,by decide,by decide,by decide,NearSavedCubicSingletons21.data,NearSavedCubicSingletons21.uniform_checked⟩
  · exact ⟨26,26,385979,by decide,by decide,by decide,NearSavedCubicSingletons22.data,NearSavedCubicSingletons22.uniform_checked⟩
  · exact ⟨27,27,385979,by decide,by decide,by decide,NearSavedCubicSingletons23.data,NearSavedCubicSingletons23.uniform_checked⟩
  · exact ⟨28,28,385979,by decide,by decide,by decide,NearSavedCubicSingletons24.data,NearSavedCubicSingletons24.uniform_checked⟩
  · exact ⟨29,29,385979,by decide,by decide,by decide,NearSavedCubicSingletons25.data,NearSavedCubicSingletons25.uniform_checked⟩
  · exact ⟨30,30,385979,by decide,by decide,by decide,NearSavedCubicSingletons26.data,NearSavedCubicSingletons26.uniform_checked⟩
  · exact ⟨31,31,385979,by decide,by decide,by decide,NearSavedCubicSingletons27.data,NearSavedCubicSingletons27.uniform_checked⟩
  · exact ⟨32,32,385979,by decide,by decide,by decide,NearSavedCubicSingletons28.data,NearSavedCubicSingletons28.uniform_checked⟩
  · exact ⟨33,33,385979,by decide,by decide,by decide,NearSavedCubicSingletons29.data,NearSavedCubicSingletons29.uniform_checked⟩
  · exact ⟨34,34,385979,by decide,by decide,by decide,NearSavedCubicSingletons30.data,NearSavedCubicSingletons30.uniform_checked⟩
  · exact ⟨35,35,385979,by decide,by decide,by decide,NearSavedCubicSingletons31.data,NearSavedCubicSingletons31.uniform_checked⟩
  · exact ⟨36,36,385979,by decide,by decide,by decide,NearSavedCubicSingletons32.data,NearSavedCubicSingletons32.uniform_checked⟩
  · exact ⟨37,37,385979,by decide,by decide,by decide,NearSavedCubicSingletons33.data,NearSavedCubicSingletons33.uniform_checked⟩
  · exact ⟨38,38,385979,by decide,by decide,by decide,NearSavedCubicSingletons34.data,NearSavedCubicSingletons34.uniform_checked⟩
  · exact ⟨39,39,385979,by decide,by decide,by decide,NearSavedCubicSingletons35.data,NearSavedCubicSingletons35.uniform_checked⟩
  · exact ⟨40,40,385979,by decide,by decide,by decide,NearSavedCubicSingletons36.data,NearSavedCubicSingletons36.uniform_checked⟩
  · exact False.elim ((by decide : ¬ UniformAllowed 3 41) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 42) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 43) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 44) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 45) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 46) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 47) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 48) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 49) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 50) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 51) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 52) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 53) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 54) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 55) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 56) allowed)
end Lower6960.EarlyJoinPrefix
end Merged_CP_EarlyJoinChoose3

-- merge9 module CP_EarlyJoinMainPlans11
section Merged_CP_EarlyJoinMainPlans11

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.HigherHelperCases14
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 6 4 771959 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6334, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1762⟩⟩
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

def price : Pricing := ⟨55/100, 90/100, [329071568, 327494607, 327459844, 328865926, 328125342, 166871313, 166979956, 155436578, 100443186, 100127842, 148624827, 236883277], [1044907, 1049957, 1050135, 1045471, 1047501, 2287002, 2285195, 2477172, 3937034, 3950347, 2590457, 1556471],
  ![125742381097140, 1603902365288, 213194949300, 4028242140], 182494949101669678⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 4, 4, 3, 3, 7, 7, 7, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases14


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases15
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 6 9 771959 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6050, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1763⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_28_2005
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [317929608, 317578016, 316838168, 316974592, 316355098, 316779987, 317322018, 146948332, 147088938, 147177836, 146986348, 69950410, 69987922, 83251608, 82671942, 124211412, 100670807, 139322072, 234160786], [1098903, 1100702, 1104488, 1103790, 1106960, 1104786, 1102012, 2618339, 2616000, 2614522, 2617706, 5731634, 5728651, 4790222, 4824652, 3146648, 3927425, 2785573, 1578861],
  ![124297228424520, 1606843579724, 211159400400, 5347824300], 174325964585110192⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 13, 13, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases15


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases16
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 35, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 6 16 771959 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5670, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1764⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_33_1882
    · exact Checkpoint.EarlyJoinFreeRows.free_6_42_2171
    · exact Checkpoint.EarlyJoinFreeRows.free_9_55_2427
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_21_108_3859
    · exact Checkpoint.EarlyJoinFreeRows.free_25_103_5586
    · exact Checkpoint.EarlyJoinFreeRows.free_40_124_22589
    · exact Checkpoint.EarlyJoinFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_75_187_32183
    · exact Checkpoint.EarlyJoinFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [315141256, 314531187, 314435749, 314573787, 315124664, 313078545, 160002366, 159978211, 56282923, 72574561, 72387183, 81739552, 85751918, 119925918, 99052906, 137301994, 232619152], [1113172, 1116294, 1116782, 1116076, 1113257, 1123727, 2401239, 2401640, 7176726, 5523015, 5537912, 4880032, 4641713, 3266478, 3995727, 2829875, 1591539],
  ![123478898264640, 1608508997168, 209357236800, 5551479200], 172072360695708383⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 7, 7, 19, 15, 15, 13, 13, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases16


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases17
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 7 1 900619 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6099, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1767⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_28_2005
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [318894467, 317806646, 317701600, 318163221, 318555395, 317436444, 318846090, 146729087, 147237758, 146834290, 146774223, 70117426, 70138108, 83450312, 82768608, 124550565, 100945136, 139596401, 234370048], [1093966, 1099533, 1100070, 1097708, 1095701, 1101427, 1094214, 2623130, 2613525, 2620823, 2622141, 5718356, 5716712, 4778420, 4818910, 3137165, 3915843, 2779556, 1577140],
  ![124408308879360, 1606617254912, 211735960500, 5331708300], 174907077065267094⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 7, 8, 8, 15, 15, 13, 13, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases17


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases18
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 7 2 900619 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6049, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1768⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_28_2005
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [317909917, 317545660, 316822379, 316869119, 316271261, 317493267, 316333535, 154922504, 154901323, 154945124, 154574555, 69947002, 69984857, 83247552, 82666949, 124199456, 100665208, 139316473, 234156515], [1099004, 1100868, 1104569, 1104330, 1107389, 1101136, 1107071, 2485721, 2486073, 2485345, 2491508, 5731904, 5728895, 4790463, 4824948, 3146982, 3927661, 2785695, 1578896],
  ![124294961292300, 1606848132460, 211139075200, 5348393800], 174318229415339654⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 13, 13, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases18


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases19
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 7 4 900619 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5951, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1769⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_28_2005
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [315980199, 315520695, 315559081, 315472880, 315329532, 314654369, 314515481, 147162387, 147055704, 147087099, 147071052, 69753772, 69847566, 82850144, 82177641, 123027857, 141173983, 233737993], [1108879, 1111230, 1111034, 1111475, 1112208, 1115663, 1116374, 2614779, 2616553, 2616031, 2616298, 5748442, 5739939, 4814067, 4854011, 3179742, 2744959, 1582338],
  ![124072801444260, 1607300257832, 210364193700, 5404070500], 173371206151757151⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 16, 13, 13, 9, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases19

end Merged_CP_EarlyJoinMainPlans11

-- merge9 module CP_EarlyJoinMainPlans12
section Merged_CP_EarlyJoinMainPlans12

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.HigherHelperCases2
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 0, 7, 7, 3, 3, 21, 20, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 1 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7530, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1544⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_33_2191
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [350218762, 348129386, 348903874, 349256091, 348344927, 149040181, 148902840, 133799260, 131871722, 108981331, 108615557, 150710995, 241021927], [986935, 992663, 990539, 989574, 992072, 2583549, 2585833, 2906692, 2948965, 3614379, 3627080, 2555762, 1522434],
  ![127939259290140, 1599431479748, 216919734300, 3698600580], 196334148720743643⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 7, 7, 8, 8, 10, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases2


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases20
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 35, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 7 9 900619 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5711, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1770⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_33_1882
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_40_124_22589
    · exact Checkpoint.EarlyJoinFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_75_187_32183
    · exact Checkpoint.EarlyJoinFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [311339334, 310450673, 311054673, 311326176, 311029889, 311279506, 310729566, 145484831, 145516678, 145802952, 145648733, 69979938, 69998712, 81906024, 87879174, 122892878, 99175070, 137424158, 232713039], [1132627, 1137175, 1134084, 1132694, 1134211, 1132933, 1135747, 2650418, 2649720, 2643441, 2646824, 5729286, 5727794, 4870144, 4523526, 3183517, 3990570, 2827195, 1590767],
  ![123528735361980, 1608407529036, 209441735100, 5410484600], 170290109454721391⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 12, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases20


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases21
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 4, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 22, 22, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 7 16 900619 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5392, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1771⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_33_1882
    · exact Checkpoint.EarlyJoinFreeRows.free_6_42_2171
    · exact Checkpoint.EarlyJoinFreeRows.free_9_55_2427
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_21_89_4866
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_40_124_22589
    · exact Checkpoint.EarlyJoinFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_75_211_10626
    · exact Checkpoint.EarlyJoinFreeRows.free_75_187_32183
    · exact Checkpoint.EarlyJoinFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [308850082, 308003674, 307513234, 308609987, 308814805, 308803959, 147057977, 147136234, 147113516, 71548375, 102929134, 64876361, 61325510, 80461732, 93577248, 93965627, 99213676, 137462764, 232736375], [1145365, 1149696, 1152206, 1146594, 1145546, 1145601, 2616515, 2615214, 2615592, 5604596, 3832085, 6198690, 6568220, 4955929, 4236110, 4216520, 3988940, 2826349, 1590575],
  ![123541122577500, 1608382247020, 209462737500, 5053652220], 167949340068397804⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 7, 7, 7, 15, 11, 17, 18, 13, 12, 12, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases21


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases22
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 7 26 900619 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 4973, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1772⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_11_1580
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_33_1882
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_45_2316
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_89_4866
    · exact Checkpoint.EarlyJoinFreeRows.free_18_103_3373
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [298062459, 296797354, 296738057, 297292253, 297416183, 297094483, 296447619, 107111453, 96432914, 89438481, 88432020, 88287915, 103734583, 103691750, 64285048, 67236324, 94030305, 109182758, 136276803, 231830466], [1200567, 1207041, 1207345, 1204509, 1203875, 1205521, 1208831, 3679308, 4106335, 4444873, 4495640, 4502909, 3798082, 3799890, 6259315, 5976642, 4213257, 3607385, 2852358, 1598025],
  ![123060247962120, 1609360789224, 208647419400, 4296335880], 161948886442426187⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 10, 11, 12, 12, 12, 11, 11, 17, 16, 12, 10, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases22


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases3
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 0, 7, 7, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 2 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7448, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1545⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_33_2191
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [348597622, 348141080, 348124473, 347963134, 348170671, 142394489, 139839785, 137715773, 135693494, 108451132, 107701110, 150272615, 240687471], [991379, 992630, 992676, 993118, 992549, 2718192, 2774219, 2820800, 2865150, 3632789, 3658833, 2563053, 1525185],
  ![127761723356220, 1599792881244, 216618723900, 3730979460], 195260608954991012⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 8, 8, 8, 8, 10, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases3


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases4
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 1, 10, 9, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 4 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7285, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1546⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_33_2191
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_15_93_2947
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_30_139_4862
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [346122671, 345270877, 345430546, 345152583, 345873125, 149155329, 147762750, 95114114, 116412957, 107506374, 106989428, 149401200, 240022637], [998164, 1000499, 1000061, 1000823, 998848, 2581634, 2604794, 4162011, 3364707, 3665595, 3683545, 2577545, 1530652],
  ![127408816172340, 1600511028508, 216020373300, 3756178560], 193556877322217198⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 7, 7, 11, 9, 10, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases4

end Merged_CP_EarlyJoinMainPlans12

-- merge9 module CP_EarlyJoinRescuePlans8
section Merged_CP_EarlyJoinRescuePlans8

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.HigherHelperCases17
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,1⟩
  bank i := ![bank101 5419, bank101 6096, bank100 6858, bank134 7715, bank156 9763, bank193 12355, bank223 15636, bank224 22261, bank240 31694, bank296 64247, bank363 130242] i
  reserve i := ![0, 1, 2, 4, 8, 13, 20, 32, 50, 110, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900619
  seedFloor := 1

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank101 5419
    · exact Checkpoint.EarlyJoinRanks.rank101 6096
    · exact Checkpoint.EarlyJoinRanks.rank100 6858
    · exact Checkpoint.EarlyJoinRanks.rank134 7715
    · exact Checkpoint.EarlyJoinRanks.rank156 9763
    · exact Checkpoint.EarlyJoinRanks.rank193 12355
    · exact Checkpoint.EarlyJoinRanks.rank223 15636
    · exact Checkpoint.EarlyJoinRanks.rank224 22261
    · exact Checkpoint.EarlyJoinRanks.rank240 31694
    · exact Checkpoint.EarlyJoinRanks.rank296 64247
    · exact Checkpoint.EarlyJoinRanks.rank363 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1685⟩
    · exact ⟨_, cover1686⟩
    · exact ⟨_, cover1687⟩
    · exact ⟨_, cover1688⟩
    · exact ⟨_, cover1689⟩
    · exact ⟨_, cover1690⟩
    · exact ⟨_, cover1691⟩
    · exact ⟨_, cover1692⟩
    · exact ⟨_, cover1693⟩
    · exact ⟨_, cover1694⟩
    · exact ⟨_, cover1695⟩

def price : EarlyPrice := ⟨7, 1, 10, 95/100, 80/100, ![50702819874, 307702676008, 1018011655, 6108022860], 430961986742921⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases17


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases18
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,7,1,3⟩
  bank i := ![bank101 5419, bank100 6096, bank100 7715, bank143 9763, bank192 12355, bank202 15636, bank240 31694, bank239 91474, bank307 81311, bank350 130242] i
  reserve i := ![0, 1, 3, 8, 13, 20, 50, 85, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900619
  seedFloor := 2

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank101 5419
    · exact Checkpoint.EarlyJoinRanks.rank100 6096
    · exact Checkpoint.EarlyJoinRanks.rank100 7715
    · exact Checkpoint.EarlyJoinRanks.rank143 9763
    · exact Checkpoint.EarlyJoinRanks.rank192 12355
    · exact Checkpoint.EarlyJoinRanks.rank202 15636
    · exact Checkpoint.EarlyJoinRanks.rank240 31694
    · exact Checkpoint.EarlyJoinRanks.rank239 91474
    · exact Checkpoint.EarlyJoinRanks.rank307 81311
    · exact Checkpoint.EarlyJoinRanks.rank350 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1696⟩
    · exact ⟨_, cover1697⟩
    · exact ⟨_, cover1698⟩
    · exact ⟨_, cover1699⟩
    · exact ⟨_, cover1700⟩
    · exact ⟨_, cover1701⟩
    · exact ⟨_, cover1702⟩
    · exact ⟨_, cover1703⟩
    · exact ⟨_, cover1704⟩
    · exact ⟨_, cover1705⟩

def price : EarlyPrice := ⟨7, 3, 9, 95/100, 80/100, ![152107417686, 312911799589, 2538977642, 5077950936], 483753260966802⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases18


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases19
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,8⟩
  bank i := ![bank79 5419, bank100 6096, bank100 6858, bank100 8679, bank142 9763, bank201 15636, bank201 31694, bank233 25043, bank306 81311, bank258 264035, bank349 130242] i
  reserve i := ![0, 1, 2, 4, 8, 20, 32, 40, 145, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900619
  seedFloor := 4

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank79 5419
    · exact Checkpoint.EarlyJoinRanks.rank100 6096
    · exact Checkpoint.EarlyJoinRanks.rank100 6858
    · exact Checkpoint.EarlyJoinRanks.rank100 8679
    · exact Checkpoint.EarlyJoinRanks.rank142 9763
    · exact Checkpoint.EarlyJoinRanks.rank201 15636
    · exact Checkpoint.EarlyJoinRanks.rank201 31694
    · exact Checkpoint.EarlyJoinRanks.rank233 25043
    · exact Checkpoint.EarlyJoinRanks.rank306 81311
    · exact Checkpoint.EarlyJoinRanks.rank258 264035
    · exact Checkpoint.EarlyJoinRanks.rank349 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1706⟩
    · exact ⟨_, cover1707⟩
    · exact ⟨_, cover1708⟩
    · exact ⟨_, cover1709⟩
    · exact ⟨_, cover1710⟩
    · exact ⟨_, cover1711⟩
    · exact ⟨_, cover1712⟩
    · exact ⟨_, cover1713⟩
    · exact ⟨_, cover1715⟩
    · exact ⟨_, cover1714⟩
    · exact ⟨_, cover1716⟩

def price : EarlyPrice := ⟨7, 8, 10, 90/100, 80/100, ![822296346110, 625521475190, 6596184828, 4947148152], 820928448387017⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases19


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases2
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,1⟩
  bank i := ![bank155 25043, bank155 28173, bank192 28173, bank192 31694, bank203 40111, bank155 45124, bank228 45124, bank237 50764, bank252 81311, bank329 164837, bank356 264035] i
  reserve i := ![0, 1, 2, 3, 6, 3, 10, 13, 25, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 1

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank155 25043
    · exact Checkpoint.EarlyJoinRanks.rank155 28173
    · exact Checkpoint.EarlyJoinRanks.rank192 28173
    · exact Checkpoint.EarlyJoinRanks.rank192 31694
    · exact Checkpoint.EarlyJoinRanks.rank203 40111
    · exact Checkpoint.EarlyJoinRanks.rank155 45124
    · exact Checkpoint.EarlyJoinRanks.rank228 45124
    · exact Checkpoint.EarlyJoinRanks.rank237 50764
    · exact Checkpoint.EarlyJoinRanks.rank252 81311
    · exact Checkpoint.EarlyJoinRanks.rank329 164837
    · exact Checkpoint.EarlyJoinRanks.rank356 264035
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1206⟩
    · exact ⟨_, cover1207⟩
    · exact ⟨_, cover1208⟩
    · exact ⟨_, cover1210⟩
    · exact ⟨_, cover1211⟩
    · exact ⟨_, cover1209⟩
    · exact ⟨_, cover1212⟩
    · exact ⟨_, cover1213⟩
    · exact ⟨_, cover1214⟩
    · exact ⟨_, cover1217⟩
    · exact ⟨_, cover1218⟩

def price : EarlyPrice := ⟨4, 1, 10, 95/100, 80/100, ![102788033395, 311285357851, 981624731, 2473580430], 2746152165308960⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases2


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases20
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,7,1,15⟩
  bank i := ![bank101 4817, bank100 5419, bank100 6858, bank143 8679, bank202 13899, bank247 35655, bank217 102908, bank336 91474, bank294 602179, bank305 2474877] i
  reserve i := ![0, 1, 3, 8, 20, 65, 50, 190, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900619
  seedFloor := 9

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank101 4817
    · exact Checkpoint.EarlyJoinRanks.rank100 5419
    · exact Checkpoint.EarlyJoinRanks.rank100 6858
    · exact Checkpoint.EarlyJoinRanks.rank143 8679
    · exact Checkpoint.EarlyJoinRanks.rank202 13899
    · exact Checkpoint.EarlyJoinRanks.rank247 35655
    · exact Checkpoint.EarlyJoinRanks.rank217 102908
    · exact Checkpoint.EarlyJoinRanks.rank336 91474
    · exact Checkpoint.EarlyJoinRanks.rank294 602179
    · exact Checkpoint.EarlyJoinRanks.rank305 2474877
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1717⟩
    · exact ⟨_, cover1718⟩
    · exact ⟨_, cover1719⟩
    · exact ⟨_, cover1720⟩
    · exact ⟨_, cover1721⟩
    · exact ⟨_, cover1723⟩
    · exact ⟨_, cover1722⟩
    · exact ⟨_, cover1725⟩
    · exact ⟨_, cover1724⟩
    · exact ⟨_, cover1726⟩

def price : EarlyPrice := ⟨7, 15, 9, 85/100, 70/100, ![14451786854292, 5805604427988, 10218943000, 4087587000], 4860174444536944⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases20


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases21
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,25⟩
  bank i := ![bank101 4282, bank100 4817, bank100 5419, bank134 6096, bank143 7715, bank193 10983, bank224 22261, bank239 72277, bank307 64247, bank294 475797, bank350 102908] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 85, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900619
  seedFloor := 16

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank101 4282
    · exact Checkpoint.EarlyJoinRanks.rank100 4817
    · exact Checkpoint.EarlyJoinRanks.rank100 5419
    · exact Checkpoint.EarlyJoinRanks.rank134 6096
    · exact Checkpoint.EarlyJoinRanks.rank143 7715
    · exact Checkpoint.EarlyJoinRanks.rank193 10983
    · exact Checkpoint.EarlyJoinRanks.rank224 22261
    · exact Checkpoint.EarlyJoinRanks.rank239 72277
    · exact Checkpoint.EarlyJoinRanks.rank307 64247
    · exact Checkpoint.EarlyJoinRanks.rank294 475797
    · exact Checkpoint.EarlyJoinRanks.rank350 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1727⟩
    · exact ⟨_, cover1728⟩
    · exact ⟨_, cover1729⟩
    · exact ⟨_, cover1730⟩
    · exact ⟨_, cover1731⟩
    · exact ⟨_, cover1732⟩
    · exact ⟨_, cover1733⟩
    · exact ⟨_, cover1734⟩
    · exact ⟨_, cover1735⟩
    · exact ⟨_, cover1736⟩
    · exact ⟨_, cover1737⟩

def price : EarlyPrice := ⟨7, 25, 10, 75/100, 70/100, ![4630610086431, 1144935750581, 21158070202, 5077950936], 1624335741891693⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases21

end Merged_CP_EarlyJoinRescuePlans8

-- merge9 module CP_EarlyJoinRescuePlans9
section Merged_CP_EarlyJoinRescuePlans9

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.HigherHelperCases22
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,40⟩
  bank i := ![bank60 4282, bank78 4282, bank101 4817, bank134 6096, bank156 8679, bank218 15636, bank260 50764, bank259 164837, bank320 72277, bank305 1738186, bank294 422931] i
  reserve i := ![0, 1, 3, 6, 13, 32, 110, 145, 190, 245, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900619
  seedFloor := 26

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank60 4282
    · exact Checkpoint.EarlyJoinRanks.rank78 4282
    · exact Checkpoint.EarlyJoinRanks.rank101 4817
    · exact Checkpoint.EarlyJoinRanks.rank134 6096
    · exact Checkpoint.EarlyJoinRanks.rank156 8679
    · exact Checkpoint.EarlyJoinRanks.rank218 15636
    · exact Checkpoint.EarlyJoinRanks.rank260 50764
    · exact Checkpoint.EarlyJoinRanks.rank259 164837
    · exact Checkpoint.EarlyJoinRanks.rank320 72277
    · exact Checkpoint.EarlyJoinRanks.rank305 1738186
    · exact Checkpoint.EarlyJoinRanks.rank294 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1738⟩
    · exact ⟨_, cover1739⟩
    · exact ⟨_, cover1740⟩
    · exact ⟨_, cover1741⟩
    · exact ⟨_, cover1742⟩
    · exact ⟨_, cover1743⟩
    · exact ⟨_, cover1744⟩
    · exact ⟨_, cover1745⟩
    · exact ⟨_, cover1747⟩
    · exact ⟨_, cover1748⟩
    · exact ⟨_, cover1746⟩

def price : EarlyPrice := ⟨7, 40, 10, 70/100, 70/100, ![27066535270804, 4126327785744, 23544431568, 3531675168], 5129065892354136⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases22


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases3
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,3⟩
  bank i := ![bank196 22261, bank195 25043, bank192 31694, bank222 40111, bank236 50764, bank242 64247, bank242 130242, bank312 130242, bank342 208621, bank379 334168] i
  reserve i := ![0, 1, 3, 8, 13, 20, 32, 50, 85, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 2

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank196 22261
    · exact Checkpoint.EarlyJoinRanks.rank195 25043
    · exact Checkpoint.EarlyJoinRanks.rank192 31694
    · exact Checkpoint.EarlyJoinRanks.rank222 40111
    · exact Checkpoint.EarlyJoinRanks.rank236 50764
    · exact Checkpoint.EarlyJoinRanks.rank242 64247
    · exact Checkpoint.EarlyJoinRanks.rank242 130242
    · exact Checkpoint.EarlyJoinRanks.rank312 130242
    · exact Checkpoint.EarlyJoinRanks.rank342 208621
    · exact Checkpoint.EarlyJoinRanks.rank379 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1219⟩
    · exact ⟨_, cover1220⟩
    · exact ⟨_, cover1221⟩
    · exact ⟨_, cover1222⟩
    · exact ⟨_, cover1223⟩
    · exact ⟨_, cover1224⟩
    · exact ⟨_, cover1225⟩
    · exact ⟨_, cover1227⟩
    · exact ⟨_, cover1229⟩
    · exact ⟨_, cover1230⟩

def price : EarlyPrice := ⟨4, 3, 9, 95/100, 80/100, ![390269126344, 403048770466, 3515327830, 3515333850], 2788863227510662⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases3


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases4
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,8⟩
  bank i := ![bank155 22261, bank156 25043, bank193 28173, bank222 45124, bank241 64247, bank249 91474, bank329 146522, bank249 375939, bank297 964572, bank377 422931] i
  reserve i := ![0, 1, 3, 10, 20, 32, 65, 50, 85, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 4

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank155 22261
    · exact Checkpoint.EarlyJoinRanks.rank156 25043
    · exact Checkpoint.EarlyJoinRanks.rank193 28173
    · exact Checkpoint.EarlyJoinRanks.rank222 45124
    · exact Checkpoint.EarlyJoinRanks.rank241 64247
    · exact Checkpoint.EarlyJoinRanks.rank249 91474
    · exact Checkpoint.EarlyJoinRanks.rank329 146522
    · exact Checkpoint.EarlyJoinRanks.rank249 375939
    · exact Checkpoint.EarlyJoinRanks.rank297 964572
    · exact Checkpoint.EarlyJoinRanks.rank377 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1231⟩
    · exact ⟨_, cover1232⟩
    · exact ⟨_, cover1233⟩
    · exact ⟨_, cover1234⟩
    · exact ⟨_, cover1235⟩
    · exact ⟨_, cover1236⟩
    · exact ⟨_, cover1240⟩
    · exact ⟨_, cover1238⟩
    · exact ⟨_, cover1241⟩
    · exact ⟨_, cover1242⟩

def price : EarlyPrice := ⟨4, 8, 9, 95/100, 80/100, ![3004010949912, 1137350208646, 9561042220, 3585406950], 5131136002250950⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases4


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases5
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,15⟩
  bank i := ![bank156 17590, bank195 19788, bank192 22261, bank203 25043, bank192 28173, bank221 31694, bank228 50764, bank253 57109, bank326 164837, bank297 762132, bank368 264035] i
  reserve i := ![0, 1, 2, 4, 4, 8, 16, 25, 85, 85, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 9

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank156 17590
    · exact Checkpoint.EarlyJoinRanks.rank195 19788
    · exact Checkpoint.EarlyJoinRanks.rank192 22261
    · exact Checkpoint.EarlyJoinRanks.rank203 25043
    · exact Checkpoint.EarlyJoinRanks.rank192 28173
    · exact Checkpoint.EarlyJoinRanks.rank221 31694
    · exact Checkpoint.EarlyJoinRanks.rank228 50764
    · exact Checkpoint.EarlyJoinRanks.rank253 57109
    · exact Checkpoint.EarlyJoinRanks.rank326 164837
    · exact Checkpoint.EarlyJoinRanks.rank297 762132
    · exact Checkpoint.EarlyJoinRanks.rank368 264035
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1243⟩
    · exact ⟨_, cover1244⟩
    · exact ⟨_, cover1245⟩
    · exact ⟨_, cover1247⟩
    · exact ⟨_, cover1246⟩
    · exact ⟨_, cover1248⟩
    · exact ⟨_, cover1249⟩
    · exact ⟨_, cover1250⟩
    · exact ⟨_, cover1254⟩
    · exact ⟨_, cover1253⟩
    · exact ⟨_, cover1255⟩

def price : EarlyPrice := ⟨4, 15, 10, 90/100, 80/100, ![4450390552272, 910409468296, 14878781008, 2975770980], 4377343012888958⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases5


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases6
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,25⟩
  bank i := ![bank196 12355, bank195 13899, bank203 17590, bank222 22261, bank237 40111, bank300 72277, bank249 208621, bank368 185441, bank351 762132, bank362 2784236] i
  reserve i := ![0, 1, 4, 8, 20, 50, 50, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 16

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank196 12355
    · exact Checkpoint.EarlyJoinRanks.rank195 13899
    · exact Checkpoint.EarlyJoinRanks.rank203 17590
    · exact Checkpoint.EarlyJoinRanks.rank222 22261
    · exact Checkpoint.EarlyJoinRanks.rank237 40111
    · exact Checkpoint.EarlyJoinRanks.rank300 72277
    · exact Checkpoint.EarlyJoinRanks.rank249 208621
    · exact Checkpoint.EarlyJoinRanks.rank368 185441
    · exact Checkpoint.EarlyJoinRanks.rank351 762132
    · exact Checkpoint.EarlyJoinRanks.rank362 2784236
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1258⟩
    · exact ⟨_, cover1259⟩
    · exact ⟨_, cover1260⟩
    · exact ⟨_, cover1261⟩
    · exact ⟨_, cover1262⟩
    · exact ⟨_, cover1264⟩
    · exact ⟨_, cover1263⟩
    · exact ⟨_, cover1265⟩
    · exact ⟨_, cover1266⟩
    · exact ⟨_, cover1267⟩

def price : EarlyPrice := ⟨4, 25, 9, 80/100, 70/100, ![27097084060228, 3339521140581, 24797959004, 2975770980], 9915466517734176⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases6


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases7
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,5,1,1⟩
  bank i := ![bank134 12355, bank141 13899, bank141 15636, bank155 17590, bank193 22261, bank221 28173, bank233 40111, bank232 57109, bank249 57109, bank364 234698] i
  reserve i := ![0, 1, 2, 4, 8, 13, 25, 32, 40, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643299
  seedFloor := 1

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank134 12355
    · exact Checkpoint.EarlyJoinRanks.rank141 13899
    · exact Checkpoint.EarlyJoinRanks.rank141 15636
    · exact Checkpoint.EarlyJoinRanks.rank155 17590
    · exact Checkpoint.EarlyJoinRanks.rank193 22261
    · exact Checkpoint.EarlyJoinRanks.rank221 28173
    · exact Checkpoint.EarlyJoinRanks.rank233 40111
    · exact Checkpoint.EarlyJoinRanks.rank232 57109
    · exact Checkpoint.EarlyJoinRanks.rank249 57109
    · exact Checkpoint.EarlyJoinRanks.rank364 234698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1427⟩
    · exact ⟨_, cover1428⟩
    · exact ⟨_, cover1429⟩
    · exact ⟨_, cover1430⟩
    · exact ⟨_, cover1431⟩
    · exact ⟨_, cover1432⟩
    · exact ⟨_, cover1433⟩
    · exact ⟨_, cover1434⟩
    · exact ⟨_, cover1435⟩
    · exact ⟨_, cover1438⟩

def price : EarlyPrice := ⟨5, 1, 9, 95/100, 80/100, ![91367227306, 369000989707, 972463906, 3889830644], 1197663577742348⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases7

end Merged_CP_EarlyJoinRescuePlans9

-- merge9 module CP_EarlyJoinCases7
section Merged_CP_EarlyJoinCases7

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases18
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4571,65,555,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases18.plan Lower6960.EarlyJoinRescueData.HigherHelperCases18.plan Lower6960.EarlyJoinRescueData.HigherHelperCases18.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 2 3 900619 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases18.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases18.price, Lower6960.EarlyJoinMainCases.HigherHelperCases18.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases18.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases18.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases18.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases18.price, Lower6960.EarlyJoinRescueData.HigherHelperCases18.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases18.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 177736774525504546 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases18

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases19
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4535,57,598,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases19.plan Lower6960.EarlyJoinRescueData.HigherHelperCases19.plan Lower6960.EarlyJoinRescueData.HigherHelperCases19.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 4 8 900619 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases19.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases19.price, Lower6960.EarlyJoinMainCases.HigherHelperCases19.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases19.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases19.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases19.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases19.price, Lower6960.EarlyJoinRescueData.HigherHelperCases19.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases19.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 183029319667294914 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases19

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5268,143,2397,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases2.plan Lower6960.EarlyJoinRescueData.HigherHelperCases2.plan Lower6960.EarlyJoinRescueData.HigherHelperCases2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 1 1 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases2.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases2.price, Lower6960.EarlyJoinMainCases.HigherHelperCases2.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases2.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases2.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases2.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases2.price, Lower6960.EarlyJoinRescueData.HigherHelperCases2.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 200521954716568406 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases2

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases20
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4444,52,616,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases20.plan Lower6960.EarlyJoinRescueData.HigherHelperCases20.plan Lower6960.EarlyJoinRescueData.HigherHelperCases20.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 9 15 900619 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases20.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases20.price, Lower6960.EarlyJoinMainCases.HigherHelperCases20.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases20.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases20.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases20.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases20.price, Lower6960.EarlyJoinRescueData.HigherHelperCases20.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases20.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 189409725996364975 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases20

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases21
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4384,55,639,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases21.plan Lower6960.EarlyJoinRescueData.HigherHelperCases21.plan Lower6960.EarlyJoinRescueData.HigherHelperCases21.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 16 25 900619 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases21.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases21.price, Lower6960.EarlyJoinMainCases.HigherHelperCases21.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases21.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases21.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases21.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases21.price, Lower6960.EarlyJoinRescueData.HigherHelperCases21.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases21.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 202867816637697053 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases21

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases22
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4291,52,695,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases22.plan Lower6960.EarlyJoinRescueData.HigherHelperCases22.plan Lower6960.EarlyJoinRescueData.HigherHelperCases22.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 26 40 900619 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases22.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases22.price, Lower6960.EarlyJoinMainCases.HigherHelperCases22.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases22.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases22.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases22.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases22.price, Lower6960.EarlyJoinRescueData.HigherHelperCases22.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases22.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 226003325338551767 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases22

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases3
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5238,122,2350,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases3.plan Lower6960.EarlyJoinRescueData.HigherHelperCases3.plan Lower6960.EarlyJoinRescueData.HigherHelperCases3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 2 3 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases3.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases3.price, Lower6960.EarlyJoinMainCases.HigherHelperCases3.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases3.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases3.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases3.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases3.price, Lower6960.EarlyJoinRescueData.HigherHelperCases3.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases3.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 203635308700187656 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases3

end Merged_CP_EarlyJoinCases7
