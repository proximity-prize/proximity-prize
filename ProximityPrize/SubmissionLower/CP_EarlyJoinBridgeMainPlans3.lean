import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeMainCases.CubicSingletons21
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 16, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank35 2061, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank95 3103, bank137 3540, bank126 26574, bank161 6246, bank199 9241, bank180 62680, bank212 10770, bank170 227095] i
  head := src1410
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15507, 161831, 749310, 3435044],
    ![25417/2, 121928, 553661, 2411809],
    ![54680/9, 531350/9, 553661, 2411809],
    ![29433/8, 286219/8, 2591860/9, 11112548/9],
    ![63052/25, 614036/25, 205504, 976144],
    ![5710/3, 326335/18, 184843, 6230403/8],
    ![18775/16, 185515/16, 396682/3, 14564814/25],
    ![89110/121, 861340/121, 3904384/49, 16656730/49],
    ![89110/121, 861340/121, 1336459/18, 16656730/49],
    ![63754/121, 2943764/441, 67953, 16656730/49],
    ![63754/121, 2943764/441, 67953, 9628609/36],
    ![63754/121, 702004/121, 3089550/49, 783225/4],
    ![1355575/3362, 702004/121, 3089550/49, 783225/4],
    ![1355575/3362, 8527848/1681, 4790057/98, 9440829/49],
    ![1355575/3362, 6225400/1323, 1911879/44, 83806629/484],
    ![25627/74, 6225400/1323, 1911879/44, 83806629/484],
    ![25627/74, 12481357/2738, 56080815/1352, 28998225/169],
    ![920087/2738, 12481357/2738, 56080815/1352, 28998225/169]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 5, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 3 25 385916 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6046, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1410⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [318560284, 318371886, 318238834, 317398389, 318353654, 317203932, 316262926, 147268297, 147357966, 147330602, 147319545, 70847491, 71022797, 83657280, 96809574, 96794715, 147216329, 230680829], [1095848, 1096813, 1097494, 1101795, 1096906, 1102790, 1107606, 2613428, 2611937, 2612392, 2612576, 5661207, 5647268, 4766876, 4091077, 4091705, 2614293, 1607733],
  ![122449997649780, 1610602691956, 207612746100, 4867019080], 171740048915242314⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.CubicSingletons21


namespace Lower6960.EarlyJoinBridgeMainCases.CubicSingletons22
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank37 2039, bank44 2409, bank54 2755, bank65 3612, bank84 5564, bank95 3103, bank137 3540, bank126 26574, bank161 6246, bank199 9241, bank181 61748, bank212 10770, bank170 227095] i
  head := src1411
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15464, 161703, 748370, 3450540],
    ![25417/2, 484863/4, 550427, 2411809],
    ![54680/9, 176090/3, 550427, 2411809],
    ![29433/8, 569127/16, 858974/3, 10971022/9],
    ![63052/25, 610494/25, 205504, 976144],
    ![17323/9, 651049/36, 2929071/16, 12170791/16],
    ![18775/16, 737825/64, 396682/3, 14379321/25],
    ![89110/121, 856335/121, 3881746/49, 16444595/49],
    ![89110/121, 856335/121, 3881746/49, 16444595/49],
    ![63754/121, 2930366/441, 947041/14, 16444595/49],
    ![63754/121, 2930366/441, 947041/14, 9628609/36],
    ![63754/121, 697076/121, 3067605/49, 783225/4],
    ![1355575/3362, 697076/121, 3067605/49, 783225/4],
    ![1355575/3362, 8473332/1681, 9519515/196, 18641187/98],
    ![1355575/3362, 6186130/1323, 3799839/88, 165478587/968],
    ![474397/1369, 6186130/1323, 3799839/88, 165478587/968],
    ![474397/1369, 24808021/5476, 111474405/2704, 165478587/968],
    ![920087/2738, 24808021/5476, 111474405/2704, 165478587/968]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 5, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 3 26 385916 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5969, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1411⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [316872722, 316244349, 316798935, 316582257, 315486706, 314634250, 315693019, 146097610, 146095435, 146065265, 146007353, 70444877, 70460683, 82187542, 95985255, 95184785, 146844197, 230359323], [1104485, 1107701, 1104863, 1105972, 1111579, 1115942, 1110523, 2637394, 2637442, 2638104, 2639374, 5693219, 5691963, 4854187, 4125883, 4159682, 2621018, 1610378],
  ![122279335834860, 1610950354332, 207323390700, 4949124660], 170813089838203394⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 11, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.CubicSingletons22


namespace Lower6960.EarlyJoinBridgeMainCases.CubicSingletons23
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank129 24535, bank161 6246, bank199 9241, bank183 54742, bank212 10770, bank174 148759, bank169 292467] i
  head := src1412
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15525, 161359, 746424, 3403536],
    ![25417/2, 482051/4, 547235, 2411809],
    ![54680/9, 525230/9, 547235, 2411809],
    ![29433/8, 565859/16, 2562178/9, 10831334/9],
    ![64334/25, 604221/25, 204050, 3705625/4],
    ![17323/9, 647173/36, 2911819/16, 12015827/16],
    ![18775/16, 733645/64, 396682/3, 14196237/25],
    ![89110/121, 851395/121, 3859402/49, 16235215/49],
    ![89110/121, 851395/121, 1336459/18, 16235215/49],
    ![63754/121, 2917142/441, 6599571/98, 16235215/49],
    ![63754/121, 2917142/441, 6599571/98, 19169929/72],
    ![63754/121, 692212/121, 435135/7, 783225/4],
    ![33263/82, 692212/121, 435135/7, 783225/4],
    ![33263/82, 8419524/1681, 9459703/196, 18403839/98],
    ![33263/82, 6147370/1323, 41538537/968, 163371639/968],
    ![954471/2738, 6147370/1323, 41538537/968, 163371639/968],
    ![954471/2738, 24655337/5476, 110796105/2704, 163371639/968],
    ![462882/1369, 24655337/5476, 110796105/2704, 163371639/968],
    ![459151/1369, 24655337/5476, 110796105/2704, 163371639/968]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 3 27 385916 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5893, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1412⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [315519023, 313810136, 313831322, 313978013, 313751880, 314280867, 313808556, 146672199, 146460250, 146664988, 146587349, 72339958, 72750215, 81663118, 92851341, 93162524, 119591000, 166621412, 229695931], [1111414, 1120160, 1120051, 1119300, 1120458, 1117750, 1120168, 2624791, 2629440, 2624949, 2626652, 5542538, 5509918, 4885340, 4273398, 4257699, 3276359, 2291518, 1615834],
  ![121927194093420, 1611666867284, 206726337900, 5083139740], 169660280955302407⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.CubicSingletons23


namespace Lower6960.EarlyJoinBridgeMainCases.CubicSingletons24
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 20, 25, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank109 3631, bank140 3997, bank129 24535, bank161 6246, bank212 10770, bank186 46700, bank174 148759, bank169 292467] i
  head := src1413
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15525, 161217, 745228, 3387567],
    ![25417/2, 119819, 544085, 2411809],
    ![54680/9, 522230/9, 544085, 2411809],
    ![29433/8, 281317/8, 2547628/9, 10693484/9],
    ![64334/25, 600696/25, 204050, 3705625/4],
    ![17323/9, 160837/9, 1447397/8, 5931451/8],
    ![18775/16, 45595/4, 3296794/25, 14015562/25],
    ![89110/121, 846520/121, 3837352/49, 16028590/49],
    ![89110/121, 846520/121, 1336459/18, 16028590/49],
    ![63754/121, 2904092/441, 3285123/49, 16028590/49],
    ![63754/121, 39728/7, 2809522/49, 10562579/49],
    ![63754/121, 39728/7, 2809522/49, 11627273/54],
    ![33263/82, 39728/7, 2809522/49, 11627273/54],
    ![33263/82, 8366424/1681, 671477/14, 9084807/49],
    ![33263/82, 12252331/2738, 55063365/1352, 146206340/867],
    ![481425/1369, 12252331/2738, 55063365/1352, 146206340/867],
    ![462882/1369, 12252331/2738, 55063365/1352, 146206340/867],
    ![459151/1369, 12252331/2738, 55063365/1352, 146206340/867]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 7, 7, 0, 0, 0, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 3 28 385916 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5818, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1413⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_20_109_3631
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [314065844, 313056431, 313739106, 313423910, 312550243, 311771873, 312234714, 146566664, 146522235, 146798929, 104439358, 74576199, 75486602, 94569194, 94633016, 119635706, 166210877, 229382775], [1118851, 1124017, 1120523, 1122136, 1126608, 1130592, 1128223, 2627106, 2628080, 2622011, 3772687, 5364731, 5299896, 4186734, 4183514, 3275108, 2298347, 1618410],
  ![121760964625500, 1612005324480, 206444497500, 4980054800], 169033075610678136⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 10, 15, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.CubicSingletons24


namespace Lower6960.EarlyJoinBridgeMainCases.CubicSingletons25
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank129 24535, bank161 6246, bank199 9241, bank181 61748, bank212 10770, bank174 148759, bank169 292467] i
  head := src1414
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15525, 160912, 743891, 3379696],
    ![25417/2, 238269/2, 540977, 2411809],
    ![54680/9, 173090/3, 540977, 2411809],
    ![29433/8, 139863/4, 844424/3, 10557472/9],
    ![64334/25, 597218/25, 204050, 3705625/4],
    ![17323/9, 319787/18, 719499/4, 732001],
    ![18775/16, 362725/32, 3278516/25, 13837296/25],
    ![89110/121, 841710/121, 3815596/49, 15824720/49],
    ![89110/121, 841710/121, 1336459/18, 15824720/49],
    ![63754/121, 2891216/441, 3270656/49, 15824720/49],
    ![63754/121, 2891216/441, 3270656/49, 2335654/9],
    ![63754/121, 682676/121, 3003480/49, 783225/4],
    ![33263/82, 682676/121, 3003480/49, 783225/4],
    ![33263/82, 8314032/1681, 2335610/49, 8969256/49],
    ![33263/82, 867340/189, 10257351/242, 19905114/121],
    ![474397/1369, 867340/189, 10257351/242, 19905114/121],
    ![474397/1369, 6088999/1369, 6865875/169, 19905114/121],
    ![462882/1369, 6088999/1369, 6865875/169, 19905114/121],
    ![459151/1369, 6088999/1369, 6865875/169, 19905114/121]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 3 29 385916 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5744, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1414⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [312506094, 311290955, 311650254, 312339869, 311170535, 310377337, 311187118, 146561426, 146501767, 146524901, 146663812, 68194073, 68213549, 82117313, 94825360, 95297204, 118637596, 165976447, 229202843], [1126834, 1133053, 1131214, 1127685, 1133669, 1137729, 1133584, 2627221, 2628529, 2628022, 2624975, 5890751, 5888985, 4858359, 4174858, 4154935, 3303022, 2302246, 1619890],
  ![121665453121260, 1612199510572, 206282558700, 4965928310], 167924755629813512⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 16, 16, 13, 11, 11, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.CubicSingletons25


namespace Lower6960.EarlyJoinBridgeMainCases.CubicSingletons26
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 20, 30, 30, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank115 3521, bank168 4492, bank94 16634, bank152 6378, bank199 9241, bank183 54742, bank212 10770, bank170 227095] i
  head := src1415
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15525, 161275, 745562, 3371054],
    ![25417/2, 473837/4, 537911, 2411809],
    ![54680/9, 516350/9, 537911, 2411809],
    ![29433/8, 556313/16, 2519110/9, 10423298/9],
    ![64334/25, 593787/25, 204050, 3705625/4],
    ![17323/9, 635851/36, 2861425/16, 11563169/16],
    ![18775/16, 721435/64, 652097/5, 13661439/25],
    ![89110/121, 836965/121, 3794134/49, 15623605/49],
    ![89110/121, 836965/121, 1336459/18, 15623605/49],
    ![63754/121, 2878514/441, 6512769/98, 15623605/49],
    ![63754/121, 2501470/441, 2805211/49, 2852513/14],
    ![63754/121, 2501470/441, 2805211/49, 25474132/147],
    ![22029/50, 2501470/441, 2805211/49, 25474132/147],
    ![22029/50, 8261372/1681, 9284815/196, 25474132/147],
    ![22029/50, 6034150/1323, 40779963/968, 157217133/968],
    ![954471/2738, 6034150/1323, 40779963/968, 157217133/968],
    ![954471/2738, 24209339/5476, 6865875/169, 157217133/968],
    ![920087/2738, 24209339/5476, 6865875/169, 157217133/968]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 3 30 385916 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5671, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1415⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_20_115_3521
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_94_16634
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_152_6378
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [311875365, 311746435, 310587576, 310690565, 310643824, 311272026, 309873456, 146715841, 146704182, 146247937, 103671694, 94406371, 62582396, 81061494, 93470509, 93422871, 146141226, 229460952], [1130062, 1130722, 1136653, 1136126, 1136365, 1133150, 1140308, 2623834, 2624089, 2634097, 3801335, 4194948, 6434894, 4921080, 4242161, 4244565, 2636437, 1617767],
  ![121802462540640, 1611920740488, 206514856800, 5048842750], 168114105180081394⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 11, 12, 17, 13, 12, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.CubicSingletons26
