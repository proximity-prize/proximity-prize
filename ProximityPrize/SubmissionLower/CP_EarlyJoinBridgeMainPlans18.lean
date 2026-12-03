import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical5_edc31b66ca5c0e55

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals0
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 14, 18, 21, 21, 41, 30, 41, 76, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank30 1953, bank40 2218, bank54 2755, bank68 3168, bank90 3666, bank84 5564, bank127 3592, bank152 6378, bank168 4492, bank125 29117, bank188 40375, bank212 10770, bank177 92547, bank173 184768, bank169 292467] i
  head := src1549
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15672, 161380, 743838, 3330327],
    ![25417/2, 236789/2, 537617, 2411809],
    ![54680/9, 516070/9, 537617, 2411448],
    ![29433/8, 139003/4, 2517752/9, 3470144/3],
    ![63824/25, 598218/25, 408177/2, 3814209/4],
    ![72196/49, 677252/49, 3054664/25, 4919524/9],
    ![89110/121, 836510/121, 3792076/49, 15604320/49],
    ![89110/121, 836510/121, 3792076/49, 15604320/49],
    ![254616/361, 2311272/361, 3050112/49, 13439556/49],
    ![63754/121, 2311272/361, 3050112/49, 13439556/49],
    ![63754/121, 670580/121, 2921456/49, 201601],
    ![63754/121, 8256528/1681, 2319858/49, 9031248/49],
    ![63754/121, 8256528/1681, 2319858/49, 8480896/49],
    ![675632/1681, 8256528/1681, 2319858/49, 8480896/49],
    ![486507/1369, 8256528/1681, 2319858/49, 8480896/49],
    ![486507/1369, 6048819/1369, 6865875/169, 47445440/289],
    ![935333/2738, 6048819/1369, 6865875/169, 47445440/289],
    ![461692/1369, 6048819/1369, 6865875/169, 47445440/289],
    ![459151/1369, 6048819/1369, 6865875/169, 47445440/289]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 8, 7, 0, 1, 14, 14, 0, 0, 0, 10, 1, 0, 0, 0, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 26 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5664, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1549⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_14_68_3168
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_90_3666
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_127_3592
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_152_6378
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_125_29117
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_188_40375
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_177_92547
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_173_184768
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [312369428, 312321291, 310582973, 311818578, 310880062, 310226033, 149404041, 149310446, 149307550, 149399334, 78104594, 93450520, 60294637, 93264841, 93468242, 99853536, 130083661, 165598540, 229106458], [1127533, 1127780, 1136676, 1130352, 1135156, 1138503, 2577904, 2579460, 2579509, 2577982, 5119011, 4243170, 6687964, 4252537, 4242276, 3962551, 2988649, 2308532, 1620683],
  ![121614290035560, 1612303922492, 206195812200, 5058325860], 167947930387535378⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 14, 12, 18, 12, 12, 11, 8, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals0


namespace Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals1
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 25, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank115 3521, bank92 5432, bank140 3997, bank130 22726, bank164 6138, bank212 10770, bank186 46700, bank174 148759, bank169 292467] i
  head := src1550
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15471, 160609, 738157, 3373585],
    ![25417/2, 232127/2, 527033, 2411809],
    ![54680/9, 505990/9, 527033, 2304159],
    ![29433/8, 68147/2, 2468864/9, 3315752/3],
    ![5710/3, 103495/6, 703551/4, 2788533/4],
    ![18775/16, 353595/32, 3196512/25, 13037508/25],
    ![86808/121, 75858/11, 3753420/49, 8242641/25],
    ![73478/121, 75858/11, 3753420/49, 8242641/25],
    ![73478/121, 815372/121, 3662572/49, 13724832/49],
    ![73478/121, 815372/121, 3446640/49, 13724832/49],
    ![73478/121, 815372/121, 3446640/49, 13724832/49],
    ![73478/121, 815372/121, 3446640/49, 9628609/36],
    ![73478/121, 2441900/441, 897855/16, 1361118/7],
    ![73478/121, 2441900/441, 897855/16, 1361118/7],
    ![73478/121, 2441900/441, 897855/16, 1361118/7],
    ![33463/82, 2441900/441, 897855/16, 1361118/7],
    ![33463/82, 8092128/1681, 2272446/49, 8304714/49],
    ![33463/82, 5922252/1369, 6865875/169, 12888100/81],
    ![481425/1369, 5922252/1369, 6865875/169, 12888100/81],
    ![462882/1369, 5922252/1369, 6865875/169, 12888100/81],
    ![459151/1369, 5922252/1369, 6865875/169, 12888100/81]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 30 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5412, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1550⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_20_115_3521
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_23_92_5432
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_130_22726
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [305902360, 304802763, 305561139, 305664996, 304414993, 304778544, 305661345, 304833414, 163955059, 163955138, 163955797, 163822679, 58931745, 81498679, 74330152, 74251148, 91595014, 91608080, 118888003, 165463173, 228802845], [1160632, 1166259, 1162378, 1161847, 1168244, 1166383, 1161865, 1166103, 2335869, 2335868, 2335857, 2338071, 6844908, 4895109, 5384294, 5390576, 4336778, 4336119, 3296019, 2310784, 1623180],
  ![121453126182900, 1612631784120, 205922560500, 5158529810], 164682472043070476⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 18, 13, 15, 15, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals1


namespace Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals2
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 21
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 18, 14, 18, 21, 21, 30, 41, 41, 76, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank65 3612, bank69 4787, bank82 2965, bank104 3359, bank137 3540, bank114 3710, bank168 4492, bank131 21237, bank161 6246, bank214 10456, bank190 37026, bank179 76613, bank174 148759, bank169 292467] i
  head := src1551
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  historyValues := [![15845, 158523, 730701, 3268911],
    ![25417/2, 455559/4, 521808, 2411809],
    ![54680/9, 165530/3, 521808, 8816431/4],
    ![29433/8, 535071/16, 807758/3, 9515326/9],
    ![64334/25, 570569/25, 204050, 3705625/4],
    ![17323/9, 610657/36, 2749287/16, 10555903/16],
    ![18775/16, 694265/64, 3138467/25, 12471393/25],
    ![89110/121, 804855/121, 3648898/49, 303601],
    ![89110/121, 804855/121, 3648898/49, 303601],
    ![221128/361, 804855/121, 3446640/49, 303601],
    ![221128/361, 804855/121, 3446640/49, 303601],
    ![221128/361, 2218876/361, 3090280/49, 11282881/49],
    ![221128/361, 646388/121, 2841885/49, 9163290/49],
    ![221128/361, 58024/11, 5499213/98, 9163290/49],
    ![221128/361, 58024/11, 5499213/98, 20178064/121],
    ![688141/1681, 58024/11, 5499213/98, 20178064/121],
    ![688141/1681, 7912596/1681, 8896211/196, 20178064/121],
    ![688141/1681, 5792346/1369, 104230987/2601, 109327936/729],
    ![489643/1369, 5792346/1369, 104230987/2601, 109327936/729],
    ![470505/1369, 5792346/1369, 104230987/2601, 109327936/729],
    ![462882/1369, 5792346/1369, 104230987/2601, 109327936/729],
    ![459151/1369, 5792346/1369, 104230987/2601, 109327936/729]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 8, 8, 0, 0, 8, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 34 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5177, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1551⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_104_3359
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_114_3710
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_190_37026
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_179_76613
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [301679581, 301333188, 299406335, 300849015, 300034565, 300181871, 300437441, 129714449, 129037580, 129280863, 127934186, 127417410, 68525359, 100245077, 63868360, 59336897, 88683276, 88686852, 92918911, 116643406, 164405171, 227993477], [1182244, 1184017, 1193878, 1186495, 1190663, 1189909, 1188601, 2996747, 3012173, 3006257, 3043031, 3057484, 5860716, 3946018, 6303028, 6798252, 4483672, 4483491, 4269989, 3358792, 2328382, 1629837],
  ![121023497461140, 1613505895888, 205194129300, 5333257510], 161384115304873156⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 9, 8, 9, 9, 16, 11, 17, 18, 12, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals2


namespace Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals3
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 21, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank113 3716, bank138 3813, bank144 4704, bank131 21237, bank164 6138, bank214 10456, bank186 46700, bank174 148759, bank169 292467] i
  head := src1552
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 158609, 729394, 3291536],
    ![25417/2, 447567/4, 521808, 2411809],
    ![54680/9, 162650/3, 521808, 8448583/4],
    ![29433/8, 525783/16, 793790/3, 9118318/9],
    ![5710/3, 149605/9, 1356139/8, 10224621/16],
    ![18775/16, 682385/64, 617023/5, 11951049/25],
    ![86808/121, 73234/11, 3625336/49, 8242641/25],
    ![73478/121, 73234/11, 3625336/49, 8242641/25],
    ![73478/121, 783351/121, 3520507/49, 6431296/25],
    ![73478/121, 783351/121, 3446640/49, 6431296/25],
    ![73478/121, 783351/121, 3446640/49, 6431296/25],
    ![73478/121, 783351/121, 3446640/49, 254446],
    ![73478/121, 626507/121, 2689509/49, 9217538/49],
    ![73478/121, 626507/121, 2689509/49, 9217538/49],
    ![73478/121, 1538869/300, 6256320/121, 4375602/25],
    ![688141/1681, 1538869/300, 6256320/121, 4375602/25],
    ![688141/1681, 7765604/1681, 311685/7, 13533608/81],
    ![688141/1681, 5680458/1369, 6014099/153, 90776378/625],
    ![481425/1369, 5680458/1369, 6014099/153, 90776378/625],
    ![462882/1369, 5680458/1369, 6014099/153, 90776378/625],
    ![459151/1369, 5680458/1369, 6014099/153, 90776378/625]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 0, 1, 10, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 38 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 4961, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1552⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [297535972, 297359944, 295907052, 297159107, 296532082, 296008603, 295907211, 302139850, 161061189, 160916332, 161031887, 161065120, 82059243, 82042919, 68458490, 68476484, 91654113, 91595608, 116574538, 163149708, 227036044], [1203451, 1204352, 1211788, 1205380, 1208589, 1211268, 1211787, 1179888, 2384004, 2386414, 2384492, 2383939, 4861808, 4862778, 5866778, 5865147, 4333796, 4336748, 3360718, 2349265, 1637713],
  ![120515272876080, 1614540300956, 204332439600, 5158494110], 159477105212890270⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 16, 16, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals3


namespace Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals4
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 9, 10, 15, 14, 20, 18, 21, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank39 1983, bank46 2247, bank55 2427, bank53 2871, bank65 3612, bank82 2965, bank87 4698, bank105 3304, bank137 3540, bank144 4704, bank131 21237, bank164 6138, bank214 10456, bank186 46700, bank175 125592, bank169 292467] i
  head := src1553
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15974, 156708, 720671, 3129300],
    ![25417/2, 442017/4, 521808, 2411809],
    ![54680/9, 53550, 521808, 8193133/4],
    ![29433/8, 519333/16, 784090/3, 8842618/9],
    ![64334/25, 553367/25, 204050, 3705625/4],
    ![11819/6, 293641/18, 2651839/16, 9540213/16],
    ![2483/2, 165257/16, 2995166/25, 10810317/25],
    ![45497/50, 734927/100, 361623/4, 3892099/12],
    ![86808/121, 795974/121, 3582736/49, 3892099/12],
    ![86808/121, 795974/121, 3582736/49, 3892099/12],
    ![86808/121, 795974/121, 3582736/49, 2852923/10],
    ![27452/49, 279442/49, 467451/8, 272484],
    ![27452/49, 279442/49, 467451/8, 1986943/9],
    ![27452/49, 622964/121, 2737575/49, 8515470/49],
    ![27452/49, 1516519/300, 20492409/400, 4243302/25],
    ![688141/1681, 1516519/300, 20492409/400, 4243302/25],
    ![688141/1681, 7657004/1681, 2151645/49, 13124408/81],
    ![688141/1681, 5602758/1369, 100856833/2601, 88031678/625],
    ![481425/1369, 5602758/1369, 100856833/2601, 88031678/625],
    ![929061/2738, 5602758/1369, 100856833/2601, 88031678/625],
    ![459151/1369, 5602758/1369, 100856833/2601, 88031678/625]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 3, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 8, 0, 0, 0, 7, 0, 0, 8, 8, 0, 1, 11, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 41 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 4811, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1553⟩⟩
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
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_20_87_4698
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_105_3304
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_175_125592
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [293703200, 293120772, 292630037, 292615054, 292793544, 293182102, 293718789, 220000000, 147343005, 147345410, 147219505, 146920865, 147117200, 94617548, 66588137, 75779345, 86987117, 87064495, 107555739, 162630037, 226371160], [1223067, 1226048, 1228559, 1228636, 1227723, 1225734, 1222987, 1695587, 2612186, 2612146, 2614240, 2619337, 2615942, 4184295, 6036348, 5279670, 4569241, 4565337, 3664457, 2357909, 1643182],
  ![120162339151200, 1615258814840, 203734044000, 5435040590], 156592998804349459⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 5, 7, 7, 7, 8, 7, 12, 16, 14, 12, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals4


namespace Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals5
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 10, 15, 14, 18, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank43 2152, bank50 2450, bank54 2755, bank61 2536, bank70 3511, bank85 2903, bank76 4276, bank113 3716, bank140 3997, bank165 6130, bank126 26574, bank199 9241, bank216 10294, bank183 54742, bank174 148759, bank169 292467] i
  head := src1554
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  historyValues := [![16028, 155910, 718633, 3089451],
    ![25417/2, 217623/2, 521808, 2411809],
    ![54680/9, 158210/3, 521808, 1970371],
    ![29433/8, 63933/2, 772256/3, 8506264/9],
    ![64334/25, 544766/25, 204050, 3705625/4],
    ![73988/49, 615752/49, 1050176/9, 4631104/9],
    ![81680/81, 694180/81, 782926/9, 1500625/4],
    ![89110/121, 769170/121, 3487492/49, 303601],
    ![89110/121, 759708/121, 3415612/49, 6431296/25],
    ![89110/121, 759708/121, 3415612/49, 6431296/25],
    ![89110/121, 759708/121, 3415612/49, 6431296/25],
    ![230520/361, 2240600/361, 3224104/49, 6431296/25],
    ![230520/361, 607526/121, 372180/7, 8598824/49],
    ![230520/361, 607526/121, 372180/7, 8598824/49],
    ![984976/1681, 7537584/1681, 657136/15, 113478560/729],
    ![1355575/3362, 7537584/1681, 657136/15, 113478560/729],
    ![1355575/3362, 5502220/1323, 21050998/529, 21383674/147],
    ![1355575/3362, 5508363/1369, 33034736/867, 26491609/196],
    ![954471/2738, 5508363/1369, 33034736/867, 26491609/196],
    ![462882/1369, 5508363/1369, 33034736/867, 26491609/196],
    ![459151/1369, 5508363/1369, 33034736/867, 26491609/196]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 22, 24, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 4 45 514555 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 4628, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1554⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_6_43_2152
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_70_3511
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_76_4276
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_165_6130
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_216_10294
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [290203014, 290116218, 289618583, 289907164, 290078075, 289463400, 290017662, 294620954, 160253510, 160263680, 160274431, 160113907, 85867206, 80045799, 56158550, 78103578, 90570474, 90835054, 114155029, 161185441, 225538278], [1240981, 1241425, 1243972, 1242495, 1241620, 1244766, 1241930, 1218370, 2397439, 2397270, 2397091, 2399761, 4635595, 4984888, 7193837, 5119082, 4388465, 4375117, 3435269, 2381938, 1650032],
  ![119720228727960, 1616158154892, 202984450200, 5220009970], 154487654477735663⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 14, 19, 14, 12, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals5
