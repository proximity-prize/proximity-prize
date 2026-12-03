import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical5_edc31b66ca5c0e55
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical20_d8b136623f84d282

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals6
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 23, 24, 0, 3, 26, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 49 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 4466, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1555⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_9_51_2810
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_47_3362
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_56_2591
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_67_3891
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_17_97_3273
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_116_3644
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_128_25826
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_206_8864
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [287023628, 286150574, 286768028, 286178055, 286267822, 286483585, 286619874, 293437860, 159759927, 159847434, 159930529, 159511487, 57583779, 74962701, 55095706, 78268318, 90834758, 90789857, 113966299, 160541469, 225045270], [1257253, 1261721, 1258561, 1261581, 1261121, 1260017, 1259320, 1224425, 2405649, 2404193, 2402811, 2409781, 7010697, 5336094, 7333891, 5107699, 4375132, 4377397, 3441823, 2392649, 1654088],
  ![119458530221400, 1616691060900, 202540743000, 5207595720], 153006385187420410⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 19, 14, 20, 14, 12, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals6


namespace Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals7
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 23, 24, 0, 3, 26, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 53 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 4324, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1556⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_6_43_2152
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_70_3511
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_87_3887
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_116_3644
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_165_6130
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_206_8864
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [283894312, 283525699, 282532401, 281758090, 283684831, 282459547, 282580234, 287017247, 158603070, 158632497, 158453346, 158355639, 55719909, 73650207, 54646780, 79369888, 92402818, 92114352, 113739882, 160315052, 224868821], [1273269, 1275156, 1280239, 1284202, 1274341, 1280612, 1279994, 1257286, 2424892, 2424402, 2427382, 2429007, 7250201, 5438358, 7397896, 5031588, 4296025, 4310578, 3449686, 2396415, 1655539],
  ![119364867563220, 1616881822204, 202381938900, 5129996160], 151027029212062133⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 19, 15, 20, 14, 12, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals7


namespace Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases2
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 3, 4, 0, 0, 4, 0, 0, 0, 0, 6, 0, 0, 6, 6, 0, 0, 7, 0, 0, 0, 0, 8, 0, 0, 8, 8, 0, 0, 0, 11, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 5 41 643194 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 4675, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1684⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_39_1983
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_46_2247
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_9_55_2427
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_20_91_4262
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_118_3641
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_216_10294
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨50/100, 80/100, [291931416, 291289622, 291209183, 291384821, 291559315, 291749292, 291569748, 220000000, 187029729, 187124563, 147276174, 124283109, 90899666, 124541129, 61809081, 57531987, 85073073, 84985283, 114433491, 161463903, 225750638], [1232135, 1235420, 1235831, 1234933, 1234039, 1233067, 1233986, 1695587, 2027791, 2026646, 2613297, 3145138, 4371857, 3137922, 6514192, 7017352, 4682771, 4687986, 3425598, 2377306, 1648286],
  ![119832953663160, 1615928733412, 203175574200, 5576285260], 155947799568584797⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 5, 6, 6, 7, 9, 12, 9, 17, 19, 13, 13, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases2
