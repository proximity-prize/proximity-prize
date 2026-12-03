import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescuePlans2

/- Transported from Checkpoint.EarlyJoinBridgeMainPlans15. -/
section PackedOriginalSource











set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons12
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 11, 16, 17, 23, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank30 1953, bank40 2218, bank50 2450, bank57 2831, bank74 3583, bank96 3290, bank92 5432, bank137 3540, bank129 24535, bank161 6246, bank199 9241, bank183 54742, bank212 10770, bank174 148759, bank169 292467] i
  head := src1175
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15634, 160996, 742907, 3320164],
    ![25417/2, 478721/4, 543455, 2411809],
    ![54680/9, 521630/9, 543455, 2411809],
    ![29433/8, 561989/16, 2544718/9, 10665914/9],
    ![63824/25, 604751/25, 408177/2, 3814209/4],
    ![72196/49, 684619/49, 3087607/25, 4919524/9],
    ![81680/81, 764680/81, 95739, 7108675/18],
    ![81680/81, 764680/81, 95739, 7108675/18],
    ![227956/289, 2193124/289, 1336459/18, 41584298/121],
    ![227956/289, 187999/27, 5064185/72, 9545935/36],
    ![21715/32, 187999/27, 5064185/72, 9545935/36],
    ![21715/32, 686452/121, 3020295/49, 783225/4],
    ![33263/82, 686452/121, 3020295/49, 783225/4],
    ![33263/82, 8355804/1681, 9388873/196, 2588967/14],
    ![33263/82, 6101470/1323, 41231007/968, 160876569/968],
    ![954471/2738, 6101470/1323, 41231007/968, 160876569/968],
    ![954471/2738, 24474527/5476, 109992855/2704, 160876569/968],
    ![462882/1369, 24474527/5476, 109992855/2704, 160876569/968],
    ![459151/1369, 24474527/5476, 109992855/2704, 160876569/968]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 5, 6, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 31 305534 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5803, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1175⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_11_57_2831
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_17_96_3290
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_23_92_5432
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [313937884, 313265142, 313710176, 313808975, 313388005, 313758981, 145473979, 145491475, 145452398, 103842298, 104728046, 73708983, 75679515, 80938548, 92327083, 92591054, 119098358, 166128770, 229320144], [1119506, 1122949, 1120671, 1120166, 1122320, 1120421, 2651073, 2650689, 2651546, 3794131, 3762661, 5433684, 5286567, 4928384, 4299846, 4286529, 3290136, 2299713, 1618925],
  ![121727718838080, 1612073016576, 206388129600, 5114599770], 168674672353564813⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 8, 8, 8, 11, 10, 15, 14, 13, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons12


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons13
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank130 22726, bank161 6246, bank212 10770, bank186 46700, bank175 125592, bank169 292467] i
  head := src1174
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15525, 160855, 743568, 3376656],
    ![25417/2, 475835/4, 540179, 2411809],
    ![54680/9, 518510/9, 540179, 2411809],
    ![29433/8, 558635/16, 2529586/9, 10522550/9],
    ![64334/25, 23853, 204050, 3705625/4],
    ![17323/9, 638605/36, 2873683/16, 11673275/16],
    ![18775/16, 724405/64, 3273823/25, 551661],
    ![89110/121, 840475/121, 3810010/49, 15772375/49],
    ![89110/121, 840475/121, 1336459/18, 15772375/49],
    ![63754/121, 2887910/441, 6533883/98, 15772375/49],
    ![63754/121, 2887910/441, 6533883/98, 18623425/72],
    ![63754/121, 681460/121, 61185, 783225/4],
    ![33463/82, 681460/121, 61185, 783225/4],
    ![33463/82, 8300580/1681, 9327487/196, 17879175/98],
    ![33463/82, 24317825/5476, 6865875/169, 143869250/867],
    ![481425/1369, 24317825/5476, 6865875/169, 143869250/867],
    ![929061/2738, 24317825/5476, 6865875/169, 143869250/867],
    ![459151/1369, 24317825/5476, 6865875/169, 143869250/867]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 32 305348 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5725, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1174⟩⟩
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
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_130_22726
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_175_125592
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [312121895, 311127446, 311278003, 311354470, 310817556, 311127659, 311038658, 145624690, 145623050, 145718924, 145463360, 68960557, 68904689, 93793428, 94153661, 111224954, 166299251, 229179952], [1128800, 1133890, 1133119, 1132728, 1135476, 1133889, 1134344, 2647767, 2647803, 2645700, 2651306, 5821260, 5826325, 4225870, 4207697, 3537028, 2296877, 1620078],
  ![121653302120640, 1612224130688, 206261956800, 5026606410], 167862827807295409⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 16, 16, 12, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons13


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons14
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 20, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank115 3521, bank168 4492, bank129 24535, bank152 6378, bank212 10770, bank183 54742, bank174 148759, bank169 292467] i
  head := src1173
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15525, 161206, 745171, 3367213],
    ![25417/2, 236493/2, 536945, 2411809],
    ![54680/9, 57270, 536945, 2404636],
    ![29433/8, 138831/4, 838216/3, 10381024/9],
    ![64334/25, 592706/25, 204050, 3705625/4],
    ![17323/9, 317339/18, 714051/4, 719767],
    ![18775/16, 360085/32, 3254804/25, 13606032/25],
    ![89110/121, 835470/121, 3787372/49, 15560240/49],
    ![89110/121, 835470/121, 1336459/18, 15560240/49],
    ![63754/121, 2874512/441, 3251888/49, 15560240/49],
    ![63754/121, 832060/147, 2799346/49, 1420472/7],
    ![63754/121, 832060/147, 2799346/49, 25370816/147],
    ![33263/82, 832060/147, 2799346/49, 25370816/147],
    ![33263/82, 8245456/1681, 2316782/49, 25370816/147],
    ![33263/82, 6040783/1369, 6865875/169, 141934240/867],
    ![954471/2738, 6040783/1369, 6865875/169, 141934240/867],
    ![462882/1369, 6040783/1369, 6865875/169, 141934240/867],
    ![459151/1369, 6040783/1369, 6865875/169, 141934240/867]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 33 305155 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5648, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1173⟩⟩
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
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_152_6378
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [311410282, 310971435, 310909248, 310455501, 311343595, 309494491, 309692895, 146978015, 146990435, 146969023, 103686397, 65405312, 61642365, 92972389, 93039338, 118797618, 165828031, 229087181], [1132442, 1134688, 1135006, 1137329, 1132783, 1142247, 1141232, 2618257, 2618050, 2618406, 3800714, 6145425, 6532766, 4267291, 4263913, 3298546, 2304715, 1620841],
  ![121604057418420, 1612324486384, 206178462900, 5075875980], 167676357064448714⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 11, 17, 18, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons14


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons15
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 17, 23, 21, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank96 3290, bank92 5432, bank137 3540, bank129 24535, bank161 6246, bank212 10770, bank186 46700, bank174 148759, bank169 292467] i
  head := src1172
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15602, 160267, 740516, 3293964],
    ![25417/2, 470211/4, 533795, 2411809],
    ![54680/9, 170810/3, 533795, 9490819/4],
    ![29433/8, 552099/16, 833366/3, 10243174/9],
    ![64334/25, 589181/25, 204050, 3705625/4],
    ![17323/9, 630853/36, 2839179/16, 11363347/16],
    ![18775/16, 716045/64, 3236279/25, 13425357/25],
    ![89110/121, 830595/121, 3765322/49, 15353615/49],
    ![89110/121, 830595/121, 1336459/18, 15353615/49],
    ![89110/121, 552727/81, 4964135/72, 9167585/36],
    ![21715/32, 552727/81, 4964135/72, 9167585/36],
    ![21715/32, 671732/121, 2954745/49, 783225/4],
    ![33263/82, 671732/121, 2954745/49, 783225/4],
    ![33263/82, 8192964/1681, 1315409/28, 17404479/98],
    ![33263/82, 24012457/5476, 6865875/169, 140049490/867],
    ![481425/1369, 24012457/5476, 6865875/169, 140049490/867],
    ![462882/1369, 24012457/5476, 6865875/169, 140049490/867],
    ![459151/1369, 24012457/5476, 6865875/169, 140049490/867]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 34 304957 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5573, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1172⟩⟩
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
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_17_96_3290
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_23_92_5432
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [309318400, 309242746, 308474826, 308611122, 308654239, 307020913, 307406909, 161741740, 161661228, 94763204, 119393845, 72846580, 79965569, 92268012, 92433240, 119136910, 165712080, 228996820], [1143148, 1143536, 1147466, 1146768, 1146548, 1154907, 1152931, 2372684, 2374024, 4177482, 3281872, 5502256, 4990431, 4302826, 4294490, 3289058, 2306644, 1621585],
  ![121556091992400, 1612422140120, 206097138000, 5118143590], 166368846660015057⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 11, 9, 15, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons15


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons16
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 20, 20, 30, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank81 5502, bank115 3521, bank168 4492, bank129 24535, bank161 6246, bank199 9241, bank181 61748, bank212 10770, bank170 227095] i
  head := src1171
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15596, 160706, 742775, 3340165],
    ![25417/2, 233755/2, 530729, 2411809],
    ![54680/9, 509510/9, 530729, 2341625],
    ![29433/8, 34310, 2485936/9, 10109000/9],
    ![64334/25, 23430, 204050, 3705625/4],
    ![17323/9, 313565/18, 176413, 2803625/4],
    ![18775/16, 356015/32, 3218248/25, 529980],
    ![89110/121, 825850/121, 3743860/49, 15152500/49],
    ![89110/121, 825850/121, 1336459/18, 15152500/49],
    ![235552/441, 2882716/441, 1053633/16, 15152500/49],
    ![235552/441, 2462140/441, 2761606/49, 1383250/7],
    ![235552/441, 2462140/441, 2761606/49, 24706000/147],
    ![33263/82, 2462140/441, 2761606/49, 24706000/147],
    ![33263/82, 8141280/1681, 2287603/49, 24706000/147],
    ![33263/82, 5946940/1323, 5024457/121, 85396081/529],
    ![474397/1369, 5946940/1323, 5024457/121, 85396081/529],
    ![474397/1369, 5966450/1369, 6865875/169, 138215000/867],
    ![920087/2738, 5966450/1369, 6865875/169, 138215000/867]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 35 304753 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5500, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1171⟩⟩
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
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_20_81_5502
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_20_115_3521
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [308794762, 308093404, 308829578, 307465907, 307334670, 307987090, 307013133, 155448805, 155580537, 155722118, 103778402, 65539980, 61940025, 80515894, 93404037, 93359553, 145405998, 229254929], [1145828, 1149418, 1145650, 1152629, 1153301, 1149962, 1154947, 2477358, 2475167, 2472812, 3796829, 6131616, 6500765, 4953491, 4245515, 4247759, 2652564, 1619462],
  ![121693101411780, 1612143370036, 206329436100, 5052642420], 166238829559795419⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 11, 17, 17, 13, 12, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons16


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons17
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 25, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank115 3521, bank92 5432, bank140 3997, bank130 22726, bank164 6138, bank212 10770, bank186 46700, bank174 148759, bank169 292467] i
  head := src1170
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15471, 160609, 738157, 3373585],
    ![25417/2, 232423/2, 527705, 2411809],
    ![54680/9, 506630/9, 527705, 2310971],
    ![29433/8, 68233/2, 2471968/9, 9976664/9],
    ![5710/3, 310885/18, 704455/4, 2796777/4],
    ![18775/16, 354035/32, 3200464/25, 13076052/25],
    ![86808/121, 835462/121, 536852/7, 8242641/25],
    ![73478/121, 835462/121, 536852/7, 8242641/25],
    ![73478/121, 6748, 3667612/49, 13765408/49],
    ![73478/121, 6748, 3446640/49, 13765408/49],
    ![73478/121, 6748, 3446640/49, 13765408/49],
    ![73478/121, 6748, 3446640/49, 9628609/36],
    ![73478/121, 2445580/441, 897855/16, 1365142/7],
    ![73478/121, 2445580/441, 897855/16, 1365142/7],
    ![73478/121, 2445580/441, 897855/16, 1365142/7],
    ![33463/82, 2445580/441, 897855/16, 1365142/7],
    ![33463/82, 8103712/1681, 2275662/49, 8329266/49],
    ![33463/82, 5930288/1369, 6865875/169, 12888100/81],
    ![481425/1369, 5930288/1369, 6865875/169, 12888100/81],
    ![462882/1369, 5930288/1369, 6865875/169, 12888100/81],
    ![459151/1369, 5930288/1369, 6865875/169, 12888100/81]]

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

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 36 304543 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5428, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1170⟩⟩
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

def price : Pricing := ⟨55/100, 100/100, [306149896, 305338423, 306012196, 304705004, 306166327, 305609074, 305661345, 304833414, 164074989, 163912804, 164015985, 163927006, 68392490, 82066779, 75527604, 75238655, 92534725, 92544877, 118912739, 165487909, 228822122], [1159365, 1163518, 1160070, 1166760, 1159281, 1162133, 1161865, 1166103, 2333874, 2336572, 2334856, 2336336, 5872762, 4861361, 5297063, 5317028, 4289371, 4288858, 3295327, 2310373, 1623022],
  ![121463358800040, 1612610689408, 205939909800, 5102139280], 164795380820926057⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 13, 14, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons17

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeMainPlans16. -/
section PackedOriginalSource











set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons18
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 25, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank115 3521, bank92 5432, bank140 3997, bank130 22726, bank164 6138, bank212 10770, bank186 46700, bank174 148759, bank169 292467] i
  head := src1169
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15471, 160609, 738157, 3373585],
    ![25417/2, 115564, 524765, 2411809],
    ![54680/9, 503830/9, 524765, 4562337/2],
    ![29433/8, 271427/8, 2458388/9, 3282668/3],
    ![5710/3, 103045/6, 175125, 5521419/8],
    ![18775/16, 176055/16, 3183174/25, 12907422/25],
    ![86808/121, 830982/121, 534012/7, 8242641/25],
    ![73478/121, 830982/121, 534012/7, 8242641/25],
    ![73478/121, 811538/121, 3645562/49, 13587888/49],
    ![73478/121, 811538/121, 3446640/49, 13587888/49],
    ![73478/121, 811538/121, 3446640/49, 13587888/49],
    ![73478/121, 811538/121, 3446640/49, 9628609/36],
    ![73478/121, 2429480/441, 897855/16, 12397441/64],
    ![73478/121, 2429480/441, 897855/16, 12397441/64],
    ![73478/121, 2429480/441, 897855/16, 12397441/64],
    ![33463/82, 2429480/441, 897855/16, 12397441/64],
    ![33463/82, 8053032/1681, 2261592/49, 8221851/49],
    ![33463/82, 11790261/2738, 6865875/169, 12888100/81],
    ![481425/1369, 11790261/2738, 6865875/169, 12888100/81],
    ![462882/1369, 11790261/2738, 6865875/169, 12888100/81],
    ![459151/1369, 11790261/2738, 6865875/169, 12888100/81]]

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

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 37 304326 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5358, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1169⟩⟩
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

def price : Pricing := ⟨55/100, 100/100, [305066926, 303117202, 304038823, 304554303, 304989750, 303820617, 304841041, 306069707, 163168031, 162975809, 163074446, 162952896, 81726301, 81725991, 76892187, 79006931, 92089240, 92075016, 118804519, 165379689, 228737785], [1164907, 1174886, 1170169, 1167531, 1165302, 1171286, 1166064, 1159775, 2348960, 2352158, 2350517, 2352539, 4881587, 4881605, 5202780, 5056666, 4311845, 4312562, 3298353, 2312173, 1623715],
  ![121418591033700, 1612702115780, 205864006500, 5129725860], 164303664488735230⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 14, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons18


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons19
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank112 3547, bank138 3813, bank144 4704, bank126 26574, bank164 6138, bank214 10456, bank183 54742, bank174 148759, bank169 292467] i
  head := src1168
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 159907, 735298, 3341064],
    ![25417/2, 459703/4, 521867, 2411809],
    ![54680/9, 501070/9, 521867, 9007167/4],
    ![29433/8, 539887/16, 2445002/9, 3240394/3],
    ![5710/3, 51235/3, 1393203/8, 10900629/16],
    ![18775/16, 700425/64, 3166131/25, 12741201/25],
    ![86808/121, 826566/121, 3718488/49, 8242641/25],
    ![73478/121, 826566/121, 3718488/49, 8242641/25],
    ![73478/121, 806639/121, 3623827/49, 13412904/49],
    ![73478/121, 806639/121, 3446640/49, 13412904/49],
    ![73478/121, 806639/121, 3446640/49, 13412904/49],
    ![73478/121, 806639/121, 3446640/49, 9628609/36],
    ![73478/121, 49006/9, 897391/16, 12581209/64],
    ![73478/121, 49006/9, 897391/16, 12581209/64],
    ![73478/121, 529247/100, 6256320/121, 22127616/121],
    ![1355575/3362, 529247/100, 6256320/121, 22127616/121],
    ![1355575/3362, 8003076/1681, 2247723/49, 4186116/25],
    ![1355575/3362, 5850362/1369, 105263515/2601, 109327936/729],
    ![954471/2738, 5850362/1369, 105263515/2601, 109327936/729],
    ![462882/1369, 5850362/1369, 105263515/2601, 109327936/729],
    ![459151/1369, 5850362/1369, 105263515/2601, 109327936/729]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 38 304104 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5289, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1168⟩⟩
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
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_20_112_3547
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [304481800, 303758741, 303204053, 303101789, 304151149, 302401616, 303053190, 303857789, 162340771, 162283391, 162314381, 162215736, 81623961, 81623719, 64699093, 77678603, 91198772, 91187465, 118025740, 165056152, 228489924], [1167902, 1171603, 1174442, 1174965, 1169594, 1178549, 1175214, 1171096, 2362720, 2363675, 2363159, 2364800, 4887666, 4887681, 6217842, 5148444, 4356768, 4357338, 3320133, 2317554, 1625754],
  ![121287021457680, 1612969951416, 205640931600, 5182985500], 163545215469591807⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 17, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons19


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons2
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank9 1624, bank17 1760, bank24 1838, bank30 1953, bank40 2218, bank49 2815, bank58 2557, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank126 26574, bank161 6246, bank199 9241, bank162 40650, bank178 80371, bank170 227095, bank213 10766] i
  head := src1185
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15063, 164917, 765184, 3670041],
    ![12303, 128942, 583081, 2703148],
    ![53398/9, 558862/9, 583081, 2703148],
    ![29433/8, 299377/8, 2710588/9, 12237404/9],
    ![63824/25, 644936/25, 408177/2, 3814209/4],
    ![72196/49, 729934/49, 3290242/25, 14767444/25],
    ![40539/50, 217843/25, 188605/2, 7924225/16],
    ![95180/121, 900750/121, 4051300/49, 17024506/49],
    ![95180/121, 900750/121, 1336459/18, 17024506/49],
    ![63754/121, 3050252/441, 543881/8, 17024506/49],
    ![63754/121, 3050252/441, 543881/8, 10582009/36],
    ![63754/121, 741172/121, 252225/4, 3142576/15],
    ![1355575/3362, 741172/121, 252225/4, 3142576/15],
    ![1355575/3362, 8961144/1681, 2457801/49, 9753129/49],
    ![1355575/3362, 6537520/1323, 9811676/225, 123053156/675],
    ![483776/1323, 6537520/1323, 9811676/225, 123053156/675],
    ![939225/2738, 6537520/1323, 9811676/225, 123053156/675],
    ![920087/2738, 6537520/1323, 9811676/225, 123053156/675],
    ![920087/2738, 6535214/1369, 9811676/225, 123053156/675]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 21 307074 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6658, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1185⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_162_40650
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_178_80371
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_170_227095
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_213_10766
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [329650768, 327835046, 327884130, 328483225, 327566228, 328618384, 327927736, 150492029, 150340294, 150484178, 150382262, 72396804, 72493904, 87413784, 87490355, 102105011, 150617209, 101901537, 233302171], [1043483, 1048462, 1048327, 1046684, 1049756, 1046314, 1048207, 2559807, 2562330, 2559937, 2561632, 5538018, 5530298, 4547716, 4543853, 3867486, 2557724, 3876077, 1586172],
  ![123841458410220, 1607770946444, 209971953900, 4636660920], 179368235429695901⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 4, 3, 3, 7, 7, 7, 7, 15, 15, 12, 12, 11, 7, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons2


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons20
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank112 3547, bank138 3813, bank144 4704, bank126 26574, bank165 6130, bank214 10456, bank183 54742, bank174 148759, bank169 292467] i
  head := src1167
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 159639, 734092, 3330947],
    ![25417/2, 114306, 521808, 2411809],
    ![54680/9, 166130/3, 521808, 4446533/2],
    ![29433/8, 268503/8, 810668/3, 9598036/9],
    ![5710/3, 305735/18, 173204, 5381271/8],
    ![18775/16, 174185/16, 3149582/25, 12579798/25],
    ![86808/121, 822278/121, 3699460/49, 8242641/25],
    ![73478/121, 822278/121, 3699460/49, 8242641/25],
    ![73478/121, 801882/121, 3602722/49, 1891856/7],
    ![73478/121, 801882/121, 3446640/49, 1891856/7],
    ![73478/121, 801882/121, 3446640/49, 1891856/7],
    ![73478/121, 801882/121, 3446640/49, 9628609/36],
    ![73478/121, 265128/49, 897391/16, 12581209/64],
    ![73478/121, 265128/49, 897391/16, 12581209/64],
    ![73478/121, 788879/150, 6256320/121, 22127616/121],
    ![1355575/3362, 788879/150, 6256320/121, 22127616/121],
    ![1355575/3362, 7970016/1681, 2232712/49, 1503076/9],
    ![1355575/3362, 5815656/1369, 104645842/2601, 109327936/729],
    ![954471/2738, 5815656/1369, 104645842/2601, 109327936/729],
    ![462882/1369, 5815656/1369, 104645842/2601, 109327936/729],
    ![459151/1369, 5815656/1369, 104645842/2601, 109327936/729]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 39 303876 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5222, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1167⟩⟩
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
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_20_112_3547
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_165_6130
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [303061266, 302213394, 301778032, 301687162, 303032913, 303021817, 302850678, 303316099, 164106333, 163824266, 164154650, 163965209, 82853478, 82815457, 64618140, 78338597, 92139058, 92139228, 117636314, 164666726, 228192942], [1175172, 1179512, 1181740, 1182205, 1175318, 1175374, 1176250, 1173868, 2333353, 2338045, 2332549, 2335700, 4814626, 4816885, 6226144, 5102843, 4309332, 4309323, 3331024, 2324032, 1628197],
  ![121129377472440, 1613290394148, 205373647800, 5125882160], 162718629156424538⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 17, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons20


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons21
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank112 3547, bank138 3813, bank144 4704, bank131 21237, bank164 6138, bank214 10456, bank186 46700, bank174 148759, bank169 292467] i
  head := src1166
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 159379, 732922, 3321132],
    ![25417/2, 454819/4, 521808, 2411809],
    ![54680/9, 495790/9, 521808, 8782371/4],
    ![29433/8, 534211/16, 2419394/9, 1053174],
    ![5710/3, 16895, 1378287/8, 10628577/16],
    ![18775/16, 693165/64, 3133527/25, 12423213/25],
    ![86808/121, 818118/121, 3681000/49, 8242641/25],
    ![73478/121, 818118/121, 3681000/49, 8242641/25],
    ![73478/121, 797267/121, 3582247/49, 13078152/49],
    ![73478/121, 797267/121, 3446640/49, 13078152/49],
    ![73478/121, 797267/121, 3446640/49, 13078152/49],
    ![73478/121, 797267/121, 3446640/49, 32004342/121],
    ![73478/121, 2371462/441, 897391/16, 12581209/64],
    ![73478/121, 2371462/441, 897391/16, 12581209/64],
    ![73478/121, 522691/100, 6256320/121, 4548474/25],
    ![688141/1681, 522691/100, 6256320/121, 4548474/25],
    ![688141/1681, 7907508/1681, 317313/7, 4186116/25],
    ![688141/1681, 5781986/1369, 104046607/2601, 109327936/729],
    ![481425/1369, 5781986/1369, 104046607/2601, 109327936/729],
    ![462882/1369, 5781986/1369, 104046607/2601, 109327936/729],
    ![459151/1369, 5781986/1369, 104046607/2601, 109327936/729]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 11, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 40 303642 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5157, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1166⟩⟩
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
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_20_112_3547
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [301683136, 300489820, 300942965, 300261180, 300261602, 299745169, 299600734, 303654353, 163068495, 163004800, 162716422, 163030870, 82910620, 82917016, 70700813, 70711883, 91245417, 91205570, 117713754, 164288925, 227904826], [1182226, 1188333, 1186014, 1189503, 1189501, 1192144, 1192883, 1172137, 2350616, 2351675, 2356472, 2351242, 4811232, 4810852, 5672869, 5671989, 4354415, 4356425, 3328858, 2330316, 1630567],
  ![120976439737320, 1613601733784, 205114343400, 5181899030], 161904754847527084⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 15, 15, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons21


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons3
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 65, 76, 76] i
  bank i := ![bank5 1462, bank9 1624, bank17 1760, bank24 1838, bank30 1953, bank40 2218, bank49 2815, bank58 2557, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank126 26574, bank161 6246, bank199 9241, bank160 43523, bank177 92547, bank170 227095] i
  head := src1184
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15063, 164644, 763637, 3655481],
    ![12303, 128123, 1158791/2, 2666202],
    ![53398/9, 555313/9, 1158791/2, 2666202],
    ![29433/8, 594841/16, 2692934/9, 4023382/3],
    ![63824/25, 640659/25, 408177/2, 3814209/4],
    ![72196/49, 725111/49, 130747, 14565606/25],
    ![40539/50, 866003/100, 188605/2, 7924225/16],
    ![95180/121, 894380/121, 4022908/49, 16791819/49],
    ![95180/121, 894380/121, 1336459/18, 16791819/49],
    ![63754/121, 3034418/441, 543881/8, 16791819/49],
    ![63754/121, 3034418/441, 543881/8, 10582009/36],
    ![63754/121, 735348/121, 252225/4, 1033208/5],
    ![1355575/3362, 735348/121, 252225/4, 1033208/5],
    ![1355575/3362, 8896716/1681, 2457801/49, 9753129/49],
    ![1355575/3362, 6491110/1323, 10525499/242, 40457098/225],
    ![481552/1323, 6491110/1323, 10525499/242, 40457098/225],
    ![935333/2738, 6491110/1323, 10525499/242, 40457098/225],
    ![920087/2738, 6491110/1323, 10525499/242, 40457098/225]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 22 306947 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6567, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1184⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_160_43523
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_177_92547
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [327852699, 327444610, 327504831, 327445160, 326869614, 326782045, 327432412, 161646755, 161882086, 162184729, 162174565, 72248836, 72565310, 86166030, 86436716, 106118716, 150011330, 233635485], [1048413, 1050378, 1050070, 1050376, 1053321, 1053769, 1050441, 2374264, 2370350, 2365316, 2365485, 5549783, 5524620, 4617843, 4601763, 3714364, 2567802, 1583430],
  ![124018388147700, 1607411102820, 210271936500, 4708158840], 178496868101648056⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 13, 13, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons3

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeMainPlans17. -/
section PackedOriginalSource











set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons4
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank13 1553, bank18 1703, bank24 1838, bank30 1953, bank40 2218, bank49 2815, bank58 2557, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank126 26574, bank153 6368, bank199 9241, bank212 10770, bank180 62680, bank170 227095] i
  head := src1183
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15261, 163735, 760652, 3574084],
    ![25417/2, 503659/4, 571763, 10058781/4],
    ![54680/9, 548590/9, 571763, 10058781/4],
    ![29433/8, 590971/16, 2675474/9, 3968242/3],
    ![63824/25, 636429/25, 408177/2, 3814209/4],
    ![72196/49, 720341/49, 649469/5, 14365986/25],
    ![40539/50, 860693/100, 188605/2, 7924225/16],
    ![95180/121, 888080/121, 3994828/49, 16561689/49],
    ![95180/121, 888080/121, 1336459/18, 16561689/49],
    ![63754/121, 3018758/441, 543881/8, 16561689/49],
    ![63754/121, 3018758/441, 543881/8, 7023227/24],
    ![63754/121, 729588/121, 252225/4, 1019048/5],
    ![1355575/3362, 729588/121, 252225/4, 1019048/5],
    ![1355575/3362, 8838232/1681, 2448496/49, 1019048/5],
    ![1355575/3362, 6445210/1323, 10525499/242, 39902638/225],
    ![1355575/3362, 25828593/5476, 116008305/2704, 39902638/225],
    ![25627/74, 25828593/5476, 116008305/2704, 39902638/225],
    ![920087/2738, 25828593/5476, 116008305/2704, 39902638/225]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 23 306813 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6477, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1183⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [326724807, 325412055, 324808844, 325036910, 326236397, 325089316, 325641040, 150704297, 150720313, 150661781, 150508697, 71399298, 67843888, 85628938, 96210179, 96202967, 149575535, 232480432], [1054062, 1060781, 1063868, 1062701, 1056562, 1062433, 1059609, 2556276, 2556009, 2556983, 2559529, 5617332, 5922499, 4649749, 4116386, 4116690, 2575051, 1592931],
  ![123405262914240, 1608658575488, 209232388800, 4896739330], 177212684623539789⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons4


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons5
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank35 2061, bank44 2409, bank54 2755, bank65 3612, bank84 5564, bank95 3103, bank137 3540, bank126 26574, bank153 6368, bank199 9241, bank212 10770, bank180 62680, bank170 227095] i
  head := src1182
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15218, 163172, 759031, 3594908],
    ![25417/2, 500403/4, 568067, 9922117/4],
    ![54680/9, 181690/3, 568067, 9922117/4],
    ![29433/8, 587187/16, 295378, 11742982/9],
    ![63052/25, 629814/25, 205504, 976144],
    ![5710/3, 167455/9, 1517503/8, 13167729/16],
    ![18775/16, 760925/64, 396682/3, 15391101/25],
    ![89110/121, 883635/121, 4005226/49, 17601695/49],
    ![89110/121, 883635/121, 4005226/49, 17601695/49],
    ![63754/121, 3003446/441, 543881/8, 17601695/49],
    ![63754/121, 3003446/441, 543881/8, 19825067/72],
    ![63754/121, 723956/121, 252225/4, 3015608/15],
    ![1355575/3362, 723956/121, 252225/4, 3015608/15],
    ![1355575/3362, 8776984/1681, 2448496/49, 3015608/15],
    ![1355575/3362, 6400330/1323, 10525499/242, 85396081/484],
    ![1355575/3362, 25651801/5476, 115222905/2704, 85396081/484],
    ![25627/74, 25651801/5476, 115222905/2704, 85396081/484],
    ![920087/2738, 25651801/5476, 115222905/2704, 85396081/484]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 24 306674 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6389, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1182⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [324492616, 323014400, 322282344, 323365757, 324432770, 323091553, 322588613, 147799495, 147888956, 147953756, 147937766, 71287216, 68284463, 85284441, 95794473, 95721273, 149093841, 232112996], [1065487, 1073052, 1076799, 1071254, 1065793, 1072657, 1075231, 2604593, 2603105, 2602027, 2602293, 5626243, 5882556, 4670214, 4133939, 4137029, 2583063, 1595953],
  ![123210220536720, 1609055522884, 208901696400, 4920932030], 175881614809276436⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons5


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons6
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 40, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank35 2061, bank44 2409, bank54 2755, bank65 3612, bank84 5564, bank95 3103, bank137 3540, bank126 26574, bank149 6281, bank199 9241, bank181 61748, bank212 10770, bank170 227095] i
  head := src1181
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15218, 162908, 757535, 3580828],
    ![25417/2, 497147/4, 564371, 9785453/4],
    ![54680/9, 541550/9, 564371, 9785453/4],
    ![29433/8, 583403/16, 2641330/9, 11581238/9],
    ![63052/25, 625766/25, 205504, 976144],
    ![5710/3, 166355/9, 1507559/8, 12986361/16],
    ![18775/16, 756085/64, 396682/3, 15179109/25],
    ![89110/121, 877915/121, 3979354/49, 17359255/49],
    ![89110/121, 877915/121, 3979354/49, 17359255/49],
    ![63754/121, 2988134/441, 543881/8, 17359255/49],
    ![63754/121, 2988134/441, 543881/8, 19552003/72],
    ![63754/121, 718324/121, 252225/4, 2974072/15],
    ![1355575/3362, 718324/121, 252225/4, 2974072/15],
    ![1355575/3362, 2132639/400, 9580983/196, 2974072/15],
    ![1355575/3362, 6355450/1323, 10525499/242, 85396081/484],
    ![474397/1369, 6355450/1323, 10525499/242, 85396081/484],
    ![474397/1369, 25475009/5476, 677145/16, 237516195/1352],
    ![920087/2738, 25475009/5476, 677145/16, 237516195/1352]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 25 306529 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6301, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1181⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_149_6281
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [322740184, 321561290, 321420303, 321368094, 321251202, 321057384, 320421087, 142222614, 140278143, 141015819, 140880920, 71175135, 67335869, 84361514, 96898003, 97011883, 148661497, 231745559], [1074456, 1080489, 1081211, 1081478, 1082076, 1083068, 1086325, 2722389, 2765040, 2748860, 2751819, 5635155, 5968557, 4725041, 4087344, 4082535, 2590255, 1598975],
  ![123015177628380, 1609452466996, 208571003100, 4861830680], 174820425432388469⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons6


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons7
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 40, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank35 2061, bank44 2409, bank54 2755, bank65 3612, bank84 5564, bank95 3103, bank137 3540, bank126 26574, bank149 6281, bank199 9241, bank180 62680, bank212 10770, bank170 227095] i
  head := src1180
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15218, 162647, 756056, 3566908],
    ![25417/2, 123482, 560717, 4825171/2],
    ![54680/9, 538070/9, 560717, 4825171/2],
    ![29433/8, 289831/8, 2624452/9, 11421332/9],
    ![63052/25, 621764/25, 205504, 976144],
    ![5710/3, 330535/18, 187216, 6403527/8],
    ![18775/16, 187825/16, 396682/3, 14969526/25],
    ![89110/121, 872260/121, 3953776/49, 17119570/49],
    ![89110/121, 872260/121, 3953776/49, 17119570/49],
    ![63754/121, 2972996/441, 543881/8, 17119570/49],
    ![63754/121, 2972996/441, 543881/8, 9641021/36],
    ![63754/121, 64796/11, 252225/4, 783225/4],
    ![1355575/3362, 64796/11, 252225/4, 783225/4],
    ![1355575/3362, 132371/25, 679689/14, 783225/4],
    ![1355575/3362, 6311080/1323, 10525499/242, 85396081/484],
    ![25627/74, 6311080/1323, 10525499/242, 85396081/484],
    ![25627/74, 12650113/2738, 56830515/1352, 9009105/52],
    ![920087/2738, 12650113/2738, 56830515/1352, 9009105/52]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 26 306378 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6214, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1180⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_149_6281
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [321007666, 319004062, 319029316, 319492216, 319867450, 320809909, 319569862, 147180056, 147212697, 147238641, 147494233, 71064327, 67084746, 83678254, 97132464, 97503014, 148135927, 231382299], [1083323, 1093577, 1093448, 1091079, 1089158, 1084335, 1090681, 2614896, 2614353, 2613922, 2609670, 5643966, 5991324, 4765630, 4077444, 4061798, 2598997, 1601963],
  ![122822351955180, 1609845080496, 208244069100, 4858836300], 173757173425387442⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons7


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons8
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 40, 76, 76, 76, 76] i
  bank i := ![bank5 1462, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank35 2061, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank129 24535, bank151 6174, bank212 10770, bank186 46700, bank175 125592, bank169 292467] i
  head := src1179
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15265, 162303, 754094, 3522868],
    ![25417/2, 490783/4, 557147, 2411809],
    ![54680/9, 534670/9, 557147, 2411809],
    ![29433/8, 576007/16, 2607962/9, 1251678],
    ![63052/25, 617854/25, 205504, 976144],
    ![5710/3, 18245, 1488123/8, 12631869/16],
    ![18775/16, 746625/64, 396682/3, 14764761/25],
    ![89110/121, 866735/121, 3928786/49, 16885395/49],
    ![89110/121, 866735/121, 1336459/18, 16885395/49],
    ![63754/121, 2958206/441, 543881/8, 16885395/49],
    ![63754/121, 2958206/441, 543881/8, 2215293/8],
    ![63754/121, 707316/121, 252225/4, 783225/4],
    ![33263/82, 707316/121, 252225/4, 783225/4],
    ![33263/82, 262971/50, 9455013/196, 194481],
    ![33263/82, 25129461/5476, 112902405/2704, 28998225/169],
    ![481425/1369, 25129461/5476, 112902405/2704, 28998225/169],
    ![929061/2738, 25129461/5476, 112902405/2704, 28998225/169],
    ![459151/1369, 25129461/5476, 112902405/2704, 28998225/169]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 25, 25, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 27 306221 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6129, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1179⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_151_6174
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_175_125592
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [319461571, 317447216, 317072193, 318035444, 317699855, 317106076, 319020301, 146846628, 147258469, 146881953, 146986964, 69881732, 69821071, 96972077, 96967884, 113191109, 168265406, 230681328], [1091236, 1101545, 1103464, 1098535, 1100252, 1103291, 1093494, 2620965, 2613592, 2620190, 2618108, 5737996, 5743245, 4084216, 4084393, 3468745, 2264173, 1607729],
  ![122450262528960, 1610602207392, 207613195200, 4858321370], 172680515953866715⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 7, 8, 7, 15, 16, 11, 11, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons8


namespace Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons9
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 16, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank35 2061, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank95 3103, bank137 3540, bank126 26574, bank161 6246, bank199 9241, bank181 61748, bank212 10770, bank170 227095] i
  head := src1178
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15507, 161828, 749293, 3434884],
    ![25417/2, 487675/4, 553619, 2411809],
    ![54680/9, 531310/9, 553619, 2411809],
    ![29433/8, 572395/16, 2591666/9, 3703570/3],
    ![63052/25, 122798/5, 205504, 976144],
    ![5710/3, 54385/3, 1478631/8, 12458745/16],
    ![18775/16, 742005/64, 396682/3, 2912481/5],
    ![89110/121, 861275/121, 3904090/49, 16653975/49],
    ![89110/121, 861275/121, 1336459/18, 16653975/49],
    ![63754/121, 2943590/441, 6659003/98, 16653975/49],
    ![63754/121, 2943590/441, 6659003/98, 9628609/36],
    ![63754/121, 701940/121, 3089265/49, 783225/4],
    ![1355575/3362, 701940/121, 3089265/49, 783225/4],
    ![1355575/3362, 8527140/1681, 9579327/196, 18878535/98],
    ![1355575/3362, 889270/189, 42057921/968, 167585535/968],
    ![474397/1369, 889270/189, 42057921/968, 167585535/968],
    ![474397/1369, 24960705/5476, 112152705/2704, 28998225/169],
    ![920087/2738, 24960705/5476, 112152705/2704, 28998225/169]]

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

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 2 28 306058 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6045, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1178⟩⟩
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
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [318540081, 318374302, 318196270, 317927252, 317857303, 317454861, 318148201, 137930576, 137255180, 135511046, 137040362, 70842262, 72107371, 82798288, 96427962, 96020727, 147260205, 230676654], [1095952, 1096800, 1097711, 1099088, 1099446, 1101506, 1097957, 2816532, 2831347, 2869603, 2836058, 5661623, 5561031, 4817905, 4107190, 4124385, 2613563, 1607767],
  ![122447781476280, 1610607559956, 207608988600, 4912133340], 171739746896808143⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons9

end PackedOriginalSource
