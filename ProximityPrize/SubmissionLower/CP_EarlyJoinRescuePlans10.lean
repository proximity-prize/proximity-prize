import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMainPlans8_1f4c98421aa2a161
import ProximityPrize.SubmissionLower.CP_EarlyJoinSmall
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBooks_b634d5ddd86726d9
import ProximityPrize.SubmissionLower.CP_EarlyJoinNormal
import ProximityPrize.SubmissionLower.CP_EarlyJoinNormalCatalogue
import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
set_option Elab.async false

-- merge9 module CP_EarlyJoinMainPlans14
section Merged_CP_EarlyJoinMainPlans14

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.MarkedExitCandidates1
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 9, 13, 15, 21, 30, 40, 40, 65, 65, 105, 75, 75] i
  bank i := ![bank3 1490, bank11 1580, bank19 1656, bank24 1838, bank33 1882, bank37 2039, bank45 2316, bank55 2427, bank72 2841, bank65 3612, bank123 3616, bank168 4492, bank136 13749, bank159 6076, bank199 9241, bank167 24691, bank230 14067, bank172 88577, bank171 201573] i
  head := src1766
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15979, 158278, 724552, 3157380],
    ![12581, 218549/2, 521400, 2496400],
    ![6218, 52026, 521400, 1885356],
    ![29433/8, 254141/8, 2302412/9, 930028],
    ![65616/25, 538532/25, 203256, 885481],
    ![17323/9, 144721/9, 1303933/8, 4642803/8],
    ![38747/32, 326649/32, 2944668/25, 10547064/25],
    ![45497/50, 179427/25, 269228/3, 614031/2],
    ![45497/50, 179427/25, 2096658/25, 614031/2],
    ![13307/16, 179427/25, 8764728/121, 614031/2],
    ![84176/121, 602296/121, 2616248/49, 8233632/49],
    ![84176/121, 602296/121, 2616248/49, 7671213/50],
    ![86337/200, 602296/121, 2616248/49, 7671213/50],
    ![86337/200, 182987/40, 32989384/729, 7671213/50],
    ![86337/200, 111520/27, 21050998/529, 7013919/49],
    ![55840/147, 111520/27, 21050998/529, 7013919/49],
    ![55840/147, 4010, 303743/8, 197880489/1444],
    ![1872696/5329, 4010, 303743/8, 197880489/1444],
    ![1826342/5329, 4010, 303743/8, 197880489/1444]]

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 8, 8, 0, 0, 0, 11, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 24, 3, 0, 0, 0, 0, 4, 35, 37, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 6 41 771959 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 4554, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1766⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_11_1580
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_33_1882
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_45_2316
    · exact Checkpoint.EarlyJoinFreeRows.free_9_55_2427
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_40_136_13749
    · exact Checkpoint.EarlyJoinFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_65_167_24691
    · exact Checkpoint.EarlyJoinFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [291225562, 291013950, 289408217, 289263478, 289818284, 290342834, 290880095, 115201093, 115398663, 114337204, 96818562, 60965618, 56156878, 74477073, 72880497, 118347785, 95727120, 132915894, 229261275], [1235553, 1236636, 1244853, 1245594, 1242755, 1240070, 1237321, 3398593, 3393069, 3428403, 4090054, 6609657, 7192920, 5371767, 5498694, 3310606, 4136132, 2926065, 1619155],
  ![121696469995500, 1612136607660, 206335147500, 5626476400], 157737404621466310⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 9, 9, 10, 11, 18, 19, 15, 15, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.MarkedExitCandidates1


namespace Lower6960.EarlyJoinMainCases.MarkedExitCandidates2
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 11
  reserve i := ![0, 1, 2, 3, 5, 8, 12, 18, 21, 65, 75, 75] i
  bank i := ![bank3 1490, bank11 1580, bank19 1656, bank24 1838, bank37 2039, bank50 2450, bank63 2899, bank89 3732, bank123 3616, bank167 24691, bank215 10166, bank171 201573] i
  head := src1773
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8]
  historyValues := [![15999, 158674, 725391, 3198007],
    ![12581, 433065/4, 521400, 2496400],
    ![6218, 463765/9, 521400, 1840230],
    ![29433/8, 503595/16, 253474, 8169910/9],
    ![17323/9, 573325/36, 2583123/16, 9063355/16],
    ![81680/81, 683200/81, 770665/9, 1500625/4],
    ![81680/81, 683200/81, 770665/9, 8404201/25],
    ![250508/361, 2086760/361, 3067704/49, 1382395/6],
    ![250508/361, 595756/121, 2587036/49, 1148080/7],
    ![55840/147, 595756/121, 2587036/49, 1148080/7],
    ![55840/147, 21400925/5329, 96537819/2500, 25836889/196],
    ![1826342/5329, 21400925/5329, 96537819/2500, 25836889/196]]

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 4, 0, 0, 6, 7, 0, 0, 8, 8, 3, 0, 0, 0, 0, 3, 26, 27, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 7 41 900619 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 4445, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1773⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_11_1580
    · exact Checkpoint.EarlyJoinFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinFreeRows.free_12_63_2899
    · exact Checkpoint.EarlyJoinFreeRows.free_18_89_3732
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_65_167_24691
    · exact Checkpoint.EarlyJoinFreeRows.free_75_215_10166
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [289953773, 288787889, 288382082, 288585773, 288405855, 152048894, 152076826, 152011655, 90143701, 95395549, 139445473, 229863298], [1242061, 1248027, 1250104, 1249062, 1249982, 2533512, 2533047, 2534131, 4409301, 4150130, 2782866, 1614204],
  ![122016035844360, 1611486092192, 206876968200, 4937290960], 159108145443236544⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 7, 7, 7, 12, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.MarkedExitCandidates2


namespace Lower6960.EarlyJoinMainCases.NormalSeedOne0
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 20, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank23 1898, bank26 2102, bank32 2243, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank112 3547, bank108 8100, bank120 36262, bank150 6517, bank210 11036, bank181 61748, bank174 148759, bank169 292467] i
  head := src1205
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14801, 171537, 801201, 4074442],
    ![12303, 147095, 1329539/2, 3522050],
    ![53398/9, 637525/9, 619520, 3097600],
    ![3599, 343505/8, 3113506/9, 16465150/9],
    ![60658/25, 147808/5, 211251, 9117425/8],
    ![16211/9, 789035/36, 211251, 9117425/8],
    ![18775/16, 886655/64, 396682/3, 644809],
    ![89110/121, 1032225/121, 4677310/49, 7590025/16],
    ![89110/121, 1032225/121, 2000617/24, 31082525/72],
    ![63754/121, 1859179/242, 15374666/225, 31082525/72],
    ![63754/121, 1055510/147, 15374666/225, 2461618/9],
    ![24521/50, 1055510/147, 15374666/225, 2461618/9],
    ![667406/1681, 1055510/147, 15374666/225, 2461618/9],
    ![667406/1681, 10295860/1681, 46322996/841, 42471289/169],
    ![667406/1681, 7533960/1369, 1724375/36, 167540275/729],
    ![474397/1369, 7533960/1369, 1724375/36, 167540275/729],
    ![462882/1369, 7533960/1369, 1724375/36, 167540275/729],
    ![459151/1369, 7533960/1369, 1724375/36, 167540275/729]]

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 3, 0, 0, 5, 5, 0, 0, 7, 0, 0, 0, 0, 6, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 13, 12, 0, 3, 23, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 1 308377 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 8675, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1205⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_23_1898
    · exact Checkpoint.EarlyJoinFreeRows.free_4_26_2102
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_20_112_3547
    · exact Checkpoint.EarlyJoinFreeRows.free_30_108_8100
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨50/100, 60/100, [367868119, 366604032, 367389972, 366835848, 366362383, 367250716, 367115638, 156881649, 157144991, 157199284, 115270357, 87300349, 86969492, 115465894, 115567675, 131740080, 179078930, 239214604], [938552, 942017, 939862, 941381, 942679, 940244, 940614, 2453139, 2448759, 2447856, 3396656, 4552723, 4569411, 3391189, 3388343, 2951852, 2123374, 1537298],
  ![126979896095280, 1601383685396, 215293143600, 4034399880], 205792100933229676⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 9, 12, 12, 9, 9, 8, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.NormalSeedOne0


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons1
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank30 1953, bank40 2218, bank49 2815, bank58 2557, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank126 26574, bank153 6368, bank199 9241, bank186 46700, bank175 125592, bank169 292467] i
  head := src1186
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15027, 165484, 766437, 3697913],
    ![12303, 129779, 1173695/2, 2740906],
    ![53398/9, 562489/9, 1173695/2, 2740906],
    ![29433/8, 602753/16, 2728630/9, 12408338/9],
    ![63824/25, 649307/25, 408177/2, 3814209/4],
    ![72196/49, 734863/49, 3312283/25, 14973718/25],
    ![40539/50, 876859/100, 188605/2, 7924225/16],
    ![95180/121, 907260/121, 4080316/49, 17262307/49],
    ![95180/121, 907260/121, 1336459/18, 17262307/49],
    ![63754/121, 438062/63, 543881/8, 17262307/49],
    ![63754/121, 438062/63, 543881/8, 10582009/36],
    ![63754/121, 747124/121, 252225/4, 3186472/15],
    ![1355575/3362, 747124/121, 252225/4, 3186472/15],
    ![1355575/3362, 9028936/1681, 2448496/49, 10137856/49],
    ![1355575/3362, 6584950/1323, 3294098/75, 124771982/675],
    ![481425/1369, 6584950/1323, 3294098/75, 124771982/675],
    ![929061/2738, 6584950/1323, 3294098/75, 124771982/675],
    ![459151/1369, 6584950/1323, 3294098/75, 124771982/675]]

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 20 307237 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6751, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1186⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_175_125592
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [331362935, 330421184, 330304637, 330695863, 329380663, 331260180, 329470694, 148007347, 148015753, 148548054, 148257042, 71974842, 71985065, 90016352, 104062727, 117406549, 172480846, 233907115], [1038625, 1041207, 1041527, 1040454, 1044059, 1038907, 1043813, 2600726, 2600587, 2591734, 2596574, 5570693, 5569880, 4415725, 3785172, 3336924, 2202960, 1580947],
  ![124162574784300, 1607117814680, 210516403500, 4503111130], 180593596470451716⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 15, 12, 10, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons1


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons10
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 16, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank95 3103, bank137 3540, bank126 26574, bank161 6246, bank199 9241, bank181 61748, bank212 10770, bank170 227095] i
  head := src1177
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15511, 161596, 747783, 3419140],
    ![25417/2, 484641/4, 550175, 2411809],
    ![54680/9, 58670, 550175, 2411809],
    ![29433/8, 568869/16, 858586/3, 10959994/9],
    ![63052/25, 610218/25, 205504, 976144],
    ![17323/9, 650743/36, 2927709/16, 12158557/16],
    ![18775/16, 737495/64, 396682/3, 14364867/25],
    ![89110/121, 855945/121, 3879982/49, 16428065/49],
    ![89110/121, 855945/121, 1336459/18, 16428065/49],
    ![63754/121, 2929322/441, 6626941/98, 16428065/49],
    ![63754/121, 2929322/441, 6626941/98, 9628609/36],
    ![63754/121, 696692/121, 437985/7, 783225/4],
    ![1355575/3362, 696692/121, 437985/7, 783225/4],
    ![1355575/3362, 8469084/1681, 9514793/196, 18622449/98],
    ![1355575/3362, 6183070/1323, 41777727/968, 165312249/968],
    ![474397/1369, 6183070/1323, 41777727/968, 165312249/968],
    ![474397/1369, 24795967/5476, 659295/16, 165312249/968],
    ![920087/2738, 24795967/5476, 659295/16, 165312249/968]]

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 5, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 29 305932 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5963, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1177⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [316895995, 316035929, 316062331, 315192424, 315013830, 313969137, 314011641, 146060921, 146085808, 146022600, 145948526, 70413504, 70416882, 82983426, 95950305, 96035997, 146811354, 230334270], [1104193, 1108594, 1108459, 1112910, 1113824, 1119170, 1118952, 2637784, 2637238, 2638624, 2640249, 5694818, 5694549, 4806151, 4126710, 4123092, 2621326, 1610330],
  ![122266037201400, 1610977429200, 207300843000, 4909428300], 170720445153294486⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 11, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons10


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons11
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank129 24535, bank161 6246, bank199 9241, bank183 54742, bank212 10770, bank174 148759, bank169 292467] i
  head := src1176
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15525, 161326, 746237, 3401776],
    ![25417/2, 120411, 546773, 2411809],
    ![54680/9, 58310, 546773, 2411809],
    ![29433/8, 282693/8, 853348/3, 10811116/9],
    ![64334/25, 603704/25, 204050, 3705625/4],
    ![17323/9, 161653/9, 1454661/8, 5996699/8],
    ![18775/16, 45815/4, 396682/3, 14169738/25],
    ![89110/121, 850680/121, 3856168/49, 16204910/49],
    ![89110/121, 850680/121, 1336459/18, 16204910/49],
    ![63754/121, 2915228/441, 3297635/49, 16204910/49],
    ![63754/121, 2915228/441, 3297635/49, 9567073/36],
    ![63754/121, 691508/121, 3042810/49, 783225/4],
    ![33263/82, 691508/121, 3042810/49, 783225/4],
    ![33263/82, 8411736/1681, 4725523/98, 9184743/49],
    ![33263/82, 6141760/1323, 20750475/484, 81533343/484],
    ![954471/2738, 6141760/1323, 20750475/484, 81533343/484],
    ![954471/2738, 12316619/2738, 55348965/1352, 81533343/484],
    ![462882/1369, 12316619/2738, 55348965/1352, 81533343/484],
    ![459151/1369, 12316619/2738, 55348965/1352, 81533343/484]]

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 30 305757 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5882, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1176⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [315296592, 313781638, 314454689, 314691250, 314349735, 312846027, 313761856, 142145762, 139680948, 140586927, 140928863, 72279633, 72666645, 81574560, 92787265, 93062905, 119530788, 166561200, 229650001], [1112377, 1120129, 1116685, 1115475, 1117222, 1124917, 1120231, 2723647, 2777702, 2757833, 2750334, 5546462, 5515695, 4889832, 4275958, 4262054, 3277527, 2292159, 1615958],
  ![121902813530820, 1611716683124, 206685000900, 5086984630], 169519630650749976⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons11

end Merged_CP_EarlyJoinMainPlans14

-- merge9 module CP_EarlyJoinNormalPlans0
section Merged_CP_EarlyJoinNormalPlans0

set_option Elab.async false

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Research6969.EarlyJoinNormalData.Seed1
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,1⟩
  bank i := ![bank245 164470, bank245 182926, bank245 206037, bank251 220122, bank252 234092, bank252 292397, bank270 364135, bank303 321892, bank315 365477, bank315 421074, bank302 410737] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 10, 13, 16, 13] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308377
  seedFloor := 1

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank245 164470
    · exact Checkpoint.EarlyJoinRanks.rank245 182926
    · exact Checkpoint.EarlyJoinRanks.rank245 206037
    · exact Checkpoint.EarlyJoinRanks.rank251 220122
    · exact Checkpoint.EarlyJoinRanks.rank252 234092
    · exact Checkpoint.EarlyJoinRanks.rank252 292397
    · exact Checkpoint.EarlyJoinRanks.rank270 364135
    · exact Checkpoint.EarlyJoinRanks.rank303 321892
    · exact Checkpoint.EarlyJoinRanks.rank315 365477
    · exact Checkpoint.EarlyJoinRanks.rank315 421074
    · exact Checkpoint.EarlyJoinRanks.rank302 410737
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover629⟩
    · exact ⟨_, cover630⟩
    · exact ⟨_, cover631⟩
    · exact ⟨_, cover632⟩
    · exact ⟨_, cover633⟩
    · exact ⟨_, cover634⟩
    · exact ⟨_, cover635⟩
    · exact ⟨_, cover636⟩
    · exact ⟨_, cover638⟩
    · exact ⟨_, cover639⟩
    · exact ⟨_, cover637⟩

def price : NormalPrice := ⟨1, 100/100, 80/100, ![206646633540, 207926677348, 462874133, 462877700], 34858363295669538⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.NormalSeedOne0 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.NormalSeedOne0.plan Lower6960.EarlyJoinMainCases.NormalSeedOne0.price
    plan price EarlyJoinBooks.primary1 EarlyJoinBooks.rescue1 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 386
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 1))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 1 ≤ seedDegree G)
    (floor : 308377 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary1 EarlyJoinBooks.rescue1) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.NormalSeedOne0.valid Lower6960.EarlyJoinMainCases.NormalSeedOne0.priced Lower6960.EarlyJoinMainCases.NormalSeedOne0.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 1))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 1 ≤ seedDegree G)
    (floor : 308377 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary1 EarlyJoinBooks.rescue1,
      P.mainGrade=335 ∧ P.rescueGrade=386 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.NormalSeedOne0.valid Lower6960.EarlyJoinMainCases.NormalSeedOne0.priced Lower6960.EarlyJoinMainCases.NormalSeedOne0.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed1

namespace Research6969.EarlyJoinNormalData.Seed2
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,2⟩
  bank i := ![bank245 157294, bank245 174944, bank245 197050, bank252 223889, bank270 247902, bank252 279658, bank270 348262, bank303 307875, bank315 349563, bank315 402741, bank332 456506] i
  reserve i := ![0, 1, 2, 4, 6, 6, 10, 10, 13, 16, 20] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308369
  seedFloor := 2

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank245 157294
    · exact Checkpoint.EarlyJoinRanks.rank245 174944
    · exact Checkpoint.EarlyJoinRanks.rank245 197050
    · exact Checkpoint.EarlyJoinRanks.rank252 223889
    · exact Checkpoint.EarlyJoinRanks.rank270 247902
    · exact Checkpoint.EarlyJoinRanks.rank252 279658
    · exact Checkpoint.EarlyJoinRanks.rank270 348262
    · exact Checkpoint.EarlyJoinRanks.rank303 307875
    · exact Checkpoint.EarlyJoinRanks.rank315 349563
    · exact Checkpoint.EarlyJoinRanks.rank315 402741
    · exact Checkpoint.EarlyJoinRanks.rank332 456506
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover618⟩
    · exact ⟨_, cover619⟩
    · exact ⟨_, cover620⟩
    · exact ⟨_, cover621⟩
    · exact ⟨_, cover623⟩
    · exact ⟨_, cover622⟩
    · exact ⟨_, cover624⟩
    · exact ⟨_, cover625⟩
    · exact ⟨_, cover626⟩
    · exact ⟨_, cover627⟩
    · exact ⟨_, cover628⟩

def price : NormalPrice := ⟨2, 95/100, 80/100, ![413291143800, 209205115560, 6164731029, 562538500], 33045285028094073⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal0 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal0.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal0.price
    plan price EarlyJoinBooks.primary2 EarlyJoinBooks.rescue2 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 387
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 2))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 2 ≤ seedDegree G)
    (floor : 308369 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary2 EarlyJoinBooks.rescue2) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal0.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal0.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal0.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 2))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 2 ≤ seedDegree G)
    (floor : 308369 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary2 EarlyJoinBooks.rescue2,
      P.mainGrade=335 ∧ P.rescueGrade=387 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal0.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal0.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal0.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed2

namespace Research6969.EarlyJoinNormalData.Seed3
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,3⟩
  bank i := ![bank245 150149, bank245 166999, bank245 188104, bank252 213734, bank270 236649, bank252 266984, bank270 332472, bank303 293921, bank315 333719, bank315 384491, bank332 435816] i
  reserve i := ![0, 1, 2, 4, 6, 6, 10, 10, 13, 16, 20] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308357
  seedFloor := 3

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank245 150149
    · exact Checkpoint.EarlyJoinRanks.rank245 166999
    · exact Checkpoint.EarlyJoinRanks.rank245 188104
    · exact Checkpoint.EarlyJoinRanks.rank252 213734
    · exact Checkpoint.EarlyJoinRanks.rank270 236649
    · exact Checkpoint.EarlyJoinRanks.rank252 266984
    · exact Checkpoint.EarlyJoinRanks.rank270 332472
    · exact Checkpoint.EarlyJoinRanks.rank303 293921
    · exact Checkpoint.EarlyJoinRanks.rank315 333719
    · exact Checkpoint.EarlyJoinRanks.rank315 384491
    · exact Checkpoint.EarlyJoinRanks.rank332 435816
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover607⟩
    · exact ⟨_, cover608⟩
    · exact ⟨_, cover609⟩
    · exact ⟨_, cover610⟩
    · exact ⟨_, cover612⟩
    · exact ⟨_, cover611⟩
    · exact ⟨_, cover613⟩
    · exact ⟨_, cover614⟩
    · exact ⟨_, cover615⟩
    · exact ⟨_, cover616⟩
    · exact ⟨_, cover617⟩

def price : NormalPrice := ⟨3, 95/100, 80/100, ![619935654060, 210483553772, 5907085248, 562538500], 31082529096431371⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal1 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal1.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal1.price
    plan price EarlyJoinBooks.primary3 EarlyJoinBooks.rescue3 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 387
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 3))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 3 ≤ seedDegree G)
    (floor : 308357 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary3 EarlyJoinBooks.rescue3) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal1.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal1.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal1.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 3))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 3 ≤ seedDegree G)
    (floor : 308357 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary3 EarlyJoinBooks.rescue3,
      P.mainGrade=335 ∧ P.rescueGrade=387 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal1.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal1.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal1.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed3

namespace Research6969.EarlyJoinNormalData.Seed4
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,4⟩
  bank i := ![bank245 143030, bank245 159083, bank245 179190, bank252 203615, bank270 225437, bank252 254356, bank303 280016, bank315 317933, bank315 366307, bank270 454999, bank332 415200] i
  reserve i := ![0, 1, 2, 4, 6, 6, 10, 13, 16, 13, 20] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308339
  seedFloor := 4

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank245 143030
    · exact Checkpoint.EarlyJoinRanks.rank245 159083
    · exact Checkpoint.EarlyJoinRanks.rank245 179190
    · exact Checkpoint.EarlyJoinRanks.rank252 203615
    · exact Checkpoint.EarlyJoinRanks.rank270 225437
    · exact Checkpoint.EarlyJoinRanks.rank252 254356
    · exact Checkpoint.EarlyJoinRanks.rank303 280016
    · exact Checkpoint.EarlyJoinRanks.rank315 317933
    · exact Checkpoint.EarlyJoinRanks.rank315 366307
    · exact Checkpoint.EarlyJoinRanks.rank270 454999
    · exact Checkpoint.EarlyJoinRanks.rank332 415200
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover596⟩
    · exact ⟨_, cover597⟩
    · exact ⟨_, cover598⟩
    · exact ⟨_, cover599⟩
    · exact ⟨_, cover601⟩
    · exact ⟨_, cover600⟩
    · exact ⟨_, cover602⟩
    · exact ⟨_, cover604⟩
    · exact ⟨_, cover605⟩
    · exact ⟨_, cover603⟩
    · exact ⟨_, cover606⟩

def price : NormalPrice := ⟨4, 95/100, 80/100, ![826579633500, 211761988700, 5650451680, 562538500], 29205198826865347⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal2 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal2.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal2.price
    plan price EarlyJoinBooks.primary4 EarlyJoinBooks.rescue4 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 315
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 4))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 4 ≤ seedDegree G)
    (floor : 308339 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary4 EarlyJoinBooks.rescue4) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal2.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal2.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal2.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 4))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 4 ≤ seedDegree G)
    (floor : 308339 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary4 EarlyJoinBooks.rescue4,
      P.mainGrade=335 ∧ P.rescueGrade=315 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal2.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal2.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal2.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed4

end Merged_CP_EarlyJoinNormalPlans0

-- merge9 module CP_EarlyJoinNormalPlans1
section Merged_CP_EarlyJoinNormalPlans1

set_option Elab.async false

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Research6969.EarlyJoinNormalData.Seed5
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,5⟩
  bank i := ![bank245 135936, bank245 151194, bank245 170307, bank245 194947, bank245 227933, bank252 241770, bank270 250353, bank302 278889, bank303 323516, bank315 436835, bank347 457591] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308316
  seedFloor := 5

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank245 135936
    · exact Checkpoint.EarlyJoinRanks.rank245 151194
    · exact Checkpoint.EarlyJoinRanks.rank245 170307
    · exact Checkpoint.EarlyJoinRanks.rank245 194947
    · exact Checkpoint.EarlyJoinRanks.rank245 227933
    · exact Checkpoint.EarlyJoinRanks.rank252 241770
    · exact Checkpoint.EarlyJoinRanks.rank270 250353
    · exact Checkpoint.EarlyJoinRanks.rank302 278889
    · exact Checkpoint.EarlyJoinRanks.rank303 323516
    · exact Checkpoint.EarlyJoinRanks.rank315 436835
    · exact Checkpoint.EarlyJoinRanks.rank347 457591
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover585⟩
    · exact ⟨_, cover586⟩
    · exact ⟨_, cover587⟩
    · exact ⟨_, cover588⟩
    · exact ⟨_, cover589⟩
    · exact ⟨_, cover590⟩
    · exact ⟨_, cover591⟩
    · exact ⟨_, cover592⟩
    · exact ⟨_, cover593⟩
    · exact ⟨_, cover594⟩
    · exact ⟨_, cover595⟩

def price : NormalPrice := ⟨5, 95/100, 80/100, ![1033224143760, 213040426912, 5394791393, 668038800], 27508803149983533⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal3 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal3.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal3.price
    plan price EarlyJoinBooks.primary5 EarlyJoinBooks.rescue5 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 319
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 5))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 5 ≤ seedDegree G)
    (floor : 308316 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary5 EarlyJoinBooks.rescue5) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal3.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal3.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal3.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 5))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 5 ≤ seedDegree G)
    (floor : 308316 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary5 EarlyJoinBooks.rescue5,
      P.mainGrade=335 ∧ P.rescueGrade=319 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal3.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal3.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal3.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed5

namespace Research6969.EarlyJoinNormalData.Seed6
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,6⟩
  bank i := ![bank245 128868, bank245 143332, bank245 161452, bank245 184812, bank245 216095, bank252 229220, bank270 237343, bank302 264942, bank303 306734, bank315 414185, bank347 433858] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308288
  seedFloor := 6

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank245 128868
    · exact Checkpoint.EarlyJoinRanks.rank245 143332
    · exact Checkpoint.EarlyJoinRanks.rank245 161452
    · exact Checkpoint.EarlyJoinRanks.rank245 184812
    · exact Checkpoint.EarlyJoinRanks.rank245 216095
    · exact Checkpoint.EarlyJoinRanks.rank252 229220
    · exact Checkpoint.EarlyJoinRanks.rank270 237343
    · exact Checkpoint.EarlyJoinRanks.rank302 264942
    · exact Checkpoint.EarlyJoinRanks.rank303 306734
    · exact Checkpoint.EarlyJoinRanks.rank315 414185
    · exact Checkpoint.EarlyJoinRanks.rank347 433858
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover574⟩
    · exact ⟨_, cover575⟩
    · exact ⟨_, cover576⟩
    · exact ⟨_, cover577⟩
    · exact ⟨_, cover578⟩
    · exact ⟨_, cover579⟩
    · exact ⟨_, cover580⟩
    · exact ⟨_, cover581⟩
    · exact ⟨_, cover582⟩
    · exact ⟨_, cover583⟩
    · exact ⟨_, cover584⟩

def price : NormalPrice := ⟨6, 95/100, 80/100, ![1239868654020, 214318865124, 5140143320, 668038800], 25710478099304480⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal4 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal4.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal4.price
    plan price EarlyJoinBooks.primary6 EarlyJoinBooks.rescue6 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 319
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 6))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 6 ≤ seedDegree G)
    (floor : 308288 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary6 EarlyJoinBooks.rescue6) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal4.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal4.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal4.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 6))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 6 ≤ seedDegree G)
    (floor : 308288 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary6 EarlyJoinBooks.rescue6,
      P.mainGrade=335 ∧ P.rescueGrade=319 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal4.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal4.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal4.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed6

namespace Research6969.EarlyJoinNormalData.Seed7
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,7⟩
  bank i := ![bank236 130242, bank244 146522, bank252 146522, bank251 164837, bank251 185441, bank245 208621, bank270 234698, bank302 264035, bank303 297039, bank331 375939, bank347 422931] i
  reserve i := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 20, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308251
  seedFloor := 7

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank236 130242
    · exact Checkpoint.EarlyJoinRanks.rank244 146522
    · exact Checkpoint.EarlyJoinRanks.rank252 146522
    · exact Checkpoint.EarlyJoinRanks.rank251 164837
    · exact Checkpoint.EarlyJoinRanks.rank251 185441
    · exact Checkpoint.EarlyJoinRanks.rank245 208621
    · exact Checkpoint.EarlyJoinRanks.rank270 234698
    · exact Checkpoint.EarlyJoinRanks.rank302 264035
    · exact Checkpoint.EarlyJoinRanks.rank303 297039
    · exact Checkpoint.EarlyJoinRanks.rank331 375939
    · exact Checkpoint.EarlyJoinRanks.rank347 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover563⟩
    · exact ⟨_, cover564⟩
    · exact ⟨_, cover565⟩
    · exact ⟨_, cover566⟩
    · exact ⟨_, cover568⟩
    · exact ⟨_, cover567⟩
    · exact ⟨_, cover569⟩
    · exact ⟨_, cover570⟩
    · exact ⟨_, cover571⟩
    · exact ⟨_, cover572⟩
    · exact ⟨_, cover573⟩

def price : NormalPrice := ⟨7, 95/100, 80/100, ![1446513164280, 215597303336, 5189352179, 668038800], 26082851265147712⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal5 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal5.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal5.price
    plan price EarlyJoinBooks.primary7 EarlyJoinBooks.rescue7 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 371
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 7))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 7 ≤ seedDegree G)
    (floor : 308251 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary7 EarlyJoinBooks.rescue7) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal5.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal5.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal5.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 7))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 7 ≤ seedDegree G)
    (floor : 308251 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary7 EarlyJoinBooks.rescue7,
      P.mainGrade=335 ∧ P.rescueGrade=371 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal5.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal5.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal5.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed7

namespace Research6969.EarlyJoinNormalData.Seed8
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,8⟩
  bank i := ![bank245 115771, bank245 130242, bank245 146522, bank252 164837, bank270 185441, bank252 208621, bank270 264035, bank303 234698, bank315 264035, bank315 297039, bank332 334168] i
  reserve i := ![0, 1, 2, 4, 6, 6, 10, 10, 13, 16, 20] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308209
  seedFloor := 8

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank245 115771
    · exact Checkpoint.EarlyJoinRanks.rank245 130242
    · exact Checkpoint.EarlyJoinRanks.rank245 146522
    · exact Checkpoint.EarlyJoinRanks.rank252 164837
    · exact Checkpoint.EarlyJoinRanks.rank270 185441
    · exact Checkpoint.EarlyJoinRanks.rank252 208621
    · exact Checkpoint.EarlyJoinRanks.rank270 264035
    · exact Checkpoint.EarlyJoinRanks.rank303 234698
    · exact Checkpoint.EarlyJoinRanks.rank315 264035
    · exact Checkpoint.EarlyJoinRanks.rank315 297039
    · exact Checkpoint.EarlyJoinRanks.rank332 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover552⟩
    · exact ⟨_, cover553⟩
    · exact ⟨_, cover554⟩
    · exact ⟨_, cover555⟩
    · exact ⟨_, cover557⟩
    · exact ⟨_, cover556⟩
    · exact ⟨_, cover558⟩
    · exact ⟨_, cover559⟩
    · exact ⟨_, cover560⟩
    · exact ⟨_, cover561⟩
    · exact ⟨_, cover562⟩

def price : NormalPrice := ⟨8, 95/100, 80/100, ![1653157143720, 216875738264, 4671296768, 562538500], 22563324816754954⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal6 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal6.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal6.price
    plan price EarlyJoinBooks.primary8 EarlyJoinBooks.rescue8 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 387
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 8))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 8 ≤ seedDegree G)
    (floor : 308209 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary8 EarlyJoinBooks.rescue8) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal6.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal6.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal6.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 8))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 8 ≤ seedDegree G)
    (floor : 308209 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary8 EarlyJoinBooks.rescue8,
      P.mainGrade=335 ∧ P.rescueGrade=387 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal6.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal6.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal6.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed8

end Merged_CP_EarlyJoinNormalPlans1

-- merge9 module CP_EarlyJoinNormalPlans2
section Merged_CP_EarlyJoinNormalPlans2

set_option Elab.async false

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Research6969.EarlyJoinNormalData.Seed9
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,9⟩
  bank i := ![bank236 115771, bank244 130242, bank252 130242, bank252 146522, bank251 164837, bank245 185441, bank270 208621, bank302 234698, bank303 264035, bank331 334168, bank303 334168] i
  reserve i := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 20, 16] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308161
  seedFloor := 9

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank236 115771
    · exact Checkpoint.EarlyJoinRanks.rank244 130242
    · exact Checkpoint.EarlyJoinRanks.rank252 130242
    · exact Checkpoint.EarlyJoinRanks.rank252 146522
    · exact Checkpoint.EarlyJoinRanks.rank251 164837
    · exact Checkpoint.EarlyJoinRanks.rank245 185441
    · exact Checkpoint.EarlyJoinRanks.rank270 208621
    · exact Checkpoint.EarlyJoinRanks.rank302 234698
    · exact Checkpoint.EarlyJoinRanks.rank303 264035
    · exact Checkpoint.EarlyJoinRanks.rank331 334168
    · exact Checkpoint.EarlyJoinRanks.rank303 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover541⟩
    · exact ⟨_, cover542⟩
    · exact ⟨_, cover543⟩
    · exact ⟨_, cover544⟩
    · exact ⟨_, cover546⟩
    · exact ⟨_, cover545⟩
    · exact ⟨_, cover547⟩
    · exact ⟨_, cover548⟩
    · exact ⟨_, cover549⟩
    · exact ⟨_, cover551⟩
    · exact ⟨_, cover550⟩

def price : NormalPrice := ⟨9, 95/100, 80/100, ![1859801653980, 218154176476, 4978671019, 553195300], 22437885407125848⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal7 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal7.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal7.price
    plan price EarlyJoinBooks.primary9 EarlyJoinBooks.rescue9 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 319
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 9))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 9 ≤ seedDegree G)
    (floor : 308161 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary9 EarlyJoinBooks.rescue9) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal7.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal7.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal7.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 9))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 9 ≤ seedDegree G)
    (floor : 308161 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary9 EarlyJoinBooks.rescue9,
      P.mainGrade=335 ∧ P.rescueGrade=319 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal7.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal7.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal7.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed9

namespace Research6969.EarlyJoinNormalData.Seed10
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,10⟩
  bank i := ![bank245 102908, bank245 115771, bank245 130242, bank252 146522, bank270 164837, bank252 185441, bank303 208621, bank315 234698, bank315 264035, bank270 334168, bank332 297039] i
  reserve i := ![0, 1, 2, 4, 6, 6, 10, 13, 16, 13, 20] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308107
  seedFloor := 10

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank245 102908
    · exact Checkpoint.EarlyJoinRanks.rank245 115771
    · exact Checkpoint.EarlyJoinRanks.rank245 130242
    · exact Checkpoint.EarlyJoinRanks.rank252 146522
    · exact Checkpoint.EarlyJoinRanks.rank270 164837
    · exact Checkpoint.EarlyJoinRanks.rank252 185441
    · exact Checkpoint.EarlyJoinRanks.rank303 208621
    · exact Checkpoint.EarlyJoinRanks.rank315 234698
    · exact Checkpoint.EarlyJoinRanks.rank315 264035
    · exact Checkpoint.EarlyJoinRanks.rank270 334168
    · exact Checkpoint.EarlyJoinRanks.rank332 297039
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover530⟩
    · exact ⟨_, cover531⟩
    · exact ⟨_, cover532⟩
    · exact ⟨_, cover533⟩
    · exact ⟨_, cover535⟩
    · exact ⟨_, cover534⟩
    · exact ⟨_, cover536⟩
    · exact ⟨_, cover538⟩
    · exact ⟨_, cover539⟩
    · exact ⟨_, cover537⟩
    · exact ⟨_, cover540⟩

def price : NormalPrice := ⟨10, 95/100, 80/100, ![2066446164240, 219432614688, 5625286740, 562538500], 19763117122812491⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal8 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal8.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal8.price
    plan price EarlyJoinBooks.primary10 EarlyJoinBooks.rescue10 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 315
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 10))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 10 ≤ seedDegree G)
    (floor : 308107 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary10 EarlyJoinBooks.rescue10) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal8.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal8.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal8.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 10))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 10 ≤ seedDegree G)
    (floor : 308107 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary10 EarlyJoinBooks.rescue10,
      P.mainGrade=335 ∧ P.rescueGrade=315 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal8.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal8.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal8.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed10

namespace Research6969.EarlyJoinNormalData.Seed11
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,11⟩
  bank i := ![bank236 102908, bank244 115771, bank251 130242, bank244 146522, bank245 164837, bank270 208621, bank303 185441, bank314 264035, bank331 297039, bank303 297039, bank347 334168] i
  reserve i := ![0, 1, 3, 3, 4, 10, 10, 16, 20, 16, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308048
  seedFloor := 11

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank236 102908
    · exact Checkpoint.EarlyJoinRanks.rank244 115771
    · exact Checkpoint.EarlyJoinRanks.rank251 130242
    · exact Checkpoint.EarlyJoinRanks.rank244 146522
    · exact Checkpoint.EarlyJoinRanks.rank245 164837
    · exact Checkpoint.EarlyJoinRanks.rank270 208621
    · exact Checkpoint.EarlyJoinRanks.rank303 185441
    · exact Checkpoint.EarlyJoinRanks.rank314 264035
    · exact Checkpoint.EarlyJoinRanks.rank331 297039
    · exact Checkpoint.EarlyJoinRanks.rank303 297039
    · exact Checkpoint.EarlyJoinRanks.rank347 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover519⟩
    · exact ⟨_, cover520⟩
    · exact ⟨_, cover522⟩
    · exact ⟨_, cover521⟩
    · exact ⟨_, cover523⟩
    · exact ⟨_, cover524⟩
    · exact ⟨_, cover525⟩
    · exact ⟨_, cover527⟩
    · exact ⟨_, cover528⟩
    · exact ⟨_, cover526⟩
    · exact ⟨_, cover529⟩

def price : NormalPrice := ⟨11, 95/100, 80/100, ![2273090674500, 220711052900, 7348298100, 668038800], 19514376573581704⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal9 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal9.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal9.price
    plan price EarlyJoinBooks.primary11 EarlyJoinBooks.rescue11 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 319
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 11))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 11 ≤ seedDegree G)
    (floor : 308048 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary11 EarlyJoinBooks.rescue11) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal9.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal9.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal9.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 11))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 11 ≤ seedDegree G)
    (floor : 308048 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary11 EarlyJoinBooks.rescue11,
      P.mainGrade=335 ∧ P.rescueGrade=319 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal9.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal9.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal9.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed11

namespace Research6969.EarlyJoinNormalData.Seed12
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,12⟩
  bank i := ![bank245 91474, bank245 102908, bank245 115771, bank245 130242, bank245 146522, bank252 164837, bank270 164837, bank302 185441, bank303 208621, bank315 297039, bank347 297039] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307983
  seedFloor := 12

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank245 91474
    · exact Checkpoint.EarlyJoinRanks.rank245 102908
    · exact Checkpoint.EarlyJoinRanks.rank245 115771
    · exact Checkpoint.EarlyJoinRanks.rank245 130242
    · exact Checkpoint.EarlyJoinRanks.rank245 146522
    · exact Checkpoint.EarlyJoinRanks.rank252 164837
    · exact Checkpoint.EarlyJoinRanks.rank270 164837
    · exact Checkpoint.EarlyJoinRanks.rank302 185441
    · exact Checkpoint.EarlyJoinRanks.rank303 208621
    · exact Checkpoint.EarlyJoinRanks.rank315 297039
    · exact Checkpoint.EarlyJoinRanks.rank347 297039
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover508⟩
    · exact ⟨_, cover509⟩
    · exact ⟨_, cover510⟩
    · exact ⟨_, cover511⟩
    · exact ⟨_, cover512⟩
    · exact ⟨_, cover513⟩
    · exact ⟨_, cover514⟩
    · exact ⟨_, cover515⟩
    · exact ⟨_, cover516⟩
    · exact ⟨_, cover517⟩
    · exact ⟨_, cover518⟩

def price : NormalPrice := ⟨12, 95/100, 80/100, ![2479734653940, 221989487828, 8016323172, 668038800], 17511994797371537⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal10 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal10.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal10.price
    plan price EarlyJoinBooks.primary12 EarlyJoinBooks.rescue12 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 319
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 12))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 12 ≤ seedDegree G)
    (floor : 307983 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary12 EarlyJoinBooks.rescue12) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal10.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal10.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal10.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 12))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 12 ≤ seedDegree G)
    (floor : 307983 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary12 EarlyJoinBooks.rescue12,
      P.mainGrade=335 ∧ P.rescueGrade=319 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal10.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal10.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal10.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed12

end Merged_CP_EarlyJoinNormalPlans2

-- merge9 module CP_EarlyJoinNormalPlans3
section Merged_CP_EarlyJoinNormalPlans3

set_option Elab.async false

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Research6969.EarlyJoinNormalData.Seed13
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,2,1,13⟩
  bank i := ![bank245 81311, bank245 91474, bank245 102908, bank252 115771, bank252 146522, bank303 164837, bank315 208621, bank270 264035, bank332 234698, bank314 422931] i
  reserve i := ![0, 1, 2, 4, 6, 10, 16, 13, 20, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307912
  seedFloor := 13

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank245 81311
    · exact Checkpoint.EarlyJoinRanks.rank245 91474
    · exact Checkpoint.EarlyJoinRanks.rank245 102908
    · exact Checkpoint.EarlyJoinRanks.rank252 115771
    · exact Checkpoint.EarlyJoinRanks.rank252 146522
    · exact Checkpoint.EarlyJoinRanks.rank303 164837
    · exact Checkpoint.EarlyJoinRanks.rank315 208621
    · exact Checkpoint.EarlyJoinRanks.rank270 264035
    · exact Checkpoint.EarlyJoinRanks.rank332 234698
    · exact Checkpoint.EarlyJoinRanks.rank314 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover498⟩
    · exact ⟨_, cover499⟩
    · exact ⟨_, cover500⟩
    · exact ⟨_, cover501⟩
    · exact ⟨_, cover502⟩
    · exact ⟨_, cover503⟩
    · exact ⟨_, cover505⟩
    · exact ⟨_, cover504⟩
    · exact ⟨_, cover506⟩
    · exact ⟨_, cover507⟩

def price : NormalPrice := ⟨13, 90/100, 80/100, ![2686379164200, 223267926040, 7312870450, 562538500], 15290450705656735⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal11 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal11.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal11.price
    plan price EarlyJoinBooks.primary13 EarlyJoinBooks.rescue13 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 256
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 13))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 13 ≤ seedDegree G)
    (floor : 307912 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary13 EarlyJoinBooks.rescue13) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal11.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal11.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal11.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 13))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 13 ≤ seedDegree G)
    (floor : 307912 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary13 EarlyJoinBooks.rescue13,
      P.mainGrade=335 ∧ P.rescueGrade=256 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal11.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal11.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal11.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed13

namespace Research6969.EarlyJoinNormalData.Seed14
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,14⟩
  bank i := ![bank236 81311, bank255 81311, bank252 91474, bank251 102908, bank244 115771, bank269 130242, bank303 146522, bank270 164837, bank315 164837, bank347 264035, bank347 334168] i
  reserve i := ![0, 1, 2, 3, 3, 6, 10, 10, 13, 25, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307836
  seedFloor := 14

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank236 81311
    · exact Checkpoint.EarlyJoinRanks.rank255 81311
    · exact Checkpoint.EarlyJoinRanks.rank252 91474
    · exact Checkpoint.EarlyJoinRanks.rank251 102908
    · exact Checkpoint.EarlyJoinRanks.rank244 115771
    · exact Checkpoint.EarlyJoinRanks.rank269 130242
    · exact Checkpoint.EarlyJoinRanks.rank303 146522
    · exact Checkpoint.EarlyJoinRanks.rank270 164837
    · exact Checkpoint.EarlyJoinRanks.rank315 164837
    · exact Checkpoint.EarlyJoinRanks.rank347 264035
    · exact Checkpoint.EarlyJoinRanks.rank347 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover487⟩
    · exact ⟨_, cover488⟩
    · exact ⟨_, cover489⟩
    · exact ⟨_, cover491⟩
    · exact ⟨_, cover490⟩
    · exact ⟨_, cover492⟩
    · exact ⟨_, cover494⟩
    · exact ⟨_, cover493⟩
    · exact ⟨_, cover495⟩
    · exact ⟨_, cover496⟩
    · exact ⟨_, cover497⟩

def price : NormalPrice := ⟨14, 90/100, 80/100, ![2893023674460, 224546364252, 9352376748, 668038800], 14871942877938751⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal12 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal12.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal12.price
    plan price EarlyJoinBooks.primary14 EarlyJoinBooks.rescue14 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 293
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 14))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 14 ≤ seedDegree G)
    (floor : 307836 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary14 EarlyJoinBooks.rescue14) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal12.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal12.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal12.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 14))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 14 ≤ seedDegree G)
    (floor : 307836 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary14 EarlyJoinBooks.rescue14,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal12.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal12.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal12.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed14

namespace Research6969.EarlyJoinNormalData.Seed15
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,15⟩
  bank i := ![bank236 72277, bank244 81311, bank252 91474, bank245 102908, bank251 102908, bank245 115771, bank270 130242, bank302 146522, bank303 164837, bank332 208621, bank347 297039] i
  reserve i := ![0, 1, 3, 3, 4, 4, 8, 10, 13, 20, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307754
  seedFloor := 15

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank236 72277
    · exact Checkpoint.EarlyJoinRanks.rank244 81311
    · exact Checkpoint.EarlyJoinRanks.rank252 91474
    · exact Checkpoint.EarlyJoinRanks.rank245 102908
    · exact Checkpoint.EarlyJoinRanks.rank251 102908
    · exact Checkpoint.EarlyJoinRanks.rank245 115771
    · exact Checkpoint.EarlyJoinRanks.rank270 130242
    · exact Checkpoint.EarlyJoinRanks.rank302 146522
    · exact Checkpoint.EarlyJoinRanks.rank303 164837
    · exact Checkpoint.EarlyJoinRanks.rank332 208621
    · exact Checkpoint.EarlyJoinRanks.rank347 297039
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover476⟩
    · exact ⟨_, cover477⟩
    · exact ⟨_, cover479⟩
    · exact ⟨_, cover478⟩
    · exact ⟨_, cover481⟩
    · exact ⟨_, cover480⟩
    · exact ⟨_, cover482⟩
    · exact ⟨_, cover483⟩
    · exact ⟨_, cover484⟩
    · exact ⟨_, cover485⟩
    · exact ⟨_, cover486⟩

def price : NormalPrice := ⟨15, 90/100, 80/100, ![3099668184720, 225824802464, 10020403536, 668038800], 13115601185388899⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal13 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal13.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal13.price
    plan price EarlyJoinBooks.primary15 EarlyJoinBooks.rescue15 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 293
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 15))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 15 ≤ seedDegree G)
    (floor : 307754 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary15 EarlyJoinBooks.rescue15) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal13.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal13.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal13.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 15))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 15 ≤ seedDegree G)
    (floor : 307754 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary15 EarlyJoinBooks.rescue15,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal13.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal13.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal13.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed15

namespace Research6969.EarlyJoinNormalData.Seed16
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,16⟩
  bank i := ![bank236 64247, bank245 72277, bank252 72277, bank252 81311, bank252 91474, bank245 102908, bank270 115771, bank302 130242, bank303 146522, bank332 185441, bank347 264035] i
  reserve i := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 20, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307664
  seedFloor := 16

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank236 64247
    · exact Checkpoint.EarlyJoinRanks.rank245 72277
    · exact Checkpoint.EarlyJoinRanks.rank252 72277
    · exact Checkpoint.EarlyJoinRanks.rank252 81311
    · exact Checkpoint.EarlyJoinRanks.rank252 91474
    · exact Checkpoint.EarlyJoinRanks.rank245 102908
    · exact Checkpoint.EarlyJoinRanks.rank270 115771
    · exact Checkpoint.EarlyJoinRanks.rank302 130242
    · exact Checkpoint.EarlyJoinRanks.rank303 146522
    · exact Checkpoint.EarlyJoinRanks.rank332 185441
    · exact Checkpoint.EarlyJoinRanks.rank347 264035
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover465⟩
    · exact ⟨_, cover466⟩
    · exact ⟨_, cover467⟩
    · exact ⟨_, cover468⟩
    · exact ⟨_, cover470⟩
    · exact ⟨_, cover469⟩
    · exact ⟨_, cover471⟩
    · exact ⟨_, cover472⟩
    · exact ⟨_, cover473⟩
    · exact ⟨_, cover474⟩
    · exact ⟨_, cover475⟩

def price : NormalPrice := ⟨16, 90/100, 80/100, ![3306312164160, 227103237392, 10688428608, 668038800], 11571447412654021⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal14 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal14.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal14.price
    plan price EarlyJoinBooks.primary16 EarlyJoinBooks.rescue16 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 293
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 16))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 16 ≤ seedDegree G)
    (floor : 307664 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary16 EarlyJoinBooks.rescue16) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal14.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal14.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal14.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 16))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 16 ≤ seedDegree G)
    (floor : 307664 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary16 EarlyJoinBooks.rescue16,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal14.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal14.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal14.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed16

end Merged_CP_EarlyJoinNormalPlans3

-- merge9 module CP_EarlyJoinNormalPlans4
section Merged_CP_EarlyJoinNormalPlans4

set_option Elab.async false

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Research6969.EarlyJoinNormalData.Seed17
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,17⟩
  bank i := ![bank245 57109, bank245 64247, bank245 72277, bank245 81311, bank245 91474, bank252 102908, bank270 102908, bank303 115771, bank303 130242, bank332 164837, bank347 234698] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307566
  seedFloor := 17

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank245 57109
    · exact Checkpoint.EarlyJoinRanks.rank245 64247
    · exact Checkpoint.EarlyJoinRanks.rank245 72277
    · exact Checkpoint.EarlyJoinRanks.rank245 81311
    · exact Checkpoint.EarlyJoinRanks.rank245 91474
    · exact Checkpoint.EarlyJoinRanks.rank252 102908
    · exact Checkpoint.EarlyJoinRanks.rank270 102908
    · exact Checkpoint.EarlyJoinRanks.rank303 115771
    · exact Checkpoint.EarlyJoinRanks.rank303 130242
    · exact Checkpoint.EarlyJoinRanks.rank332 164837
    · exact Checkpoint.EarlyJoinRanks.rank347 234698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover454⟩
    · exact ⟨_, cover455⟩
    · exact ⟨_, cover456⟩
    · exact ⟨_, cover457⟩
    · exact ⟨_, cover458⟩
    · exact ⟨_, cover459⟩
    · exact ⟨_, cover460⟩
    · exact ⟨_, cover461⟩
    · exact ⟨_, cover462⟩
    · exact ⟨_, cover463⟩
    · exact ⟨_, cover464⟩

def price : NormalPrice := ⟨17, 90/100, 80/100, ![3512956674420, 228381675604, 11356455396, 668038800], 10979289108306533⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal15 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal15.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal15.price
    plan price EarlyJoinBooks.primary17 EarlyJoinBooks.rescue17 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 293
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 17))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 17 ≤ seedDegree G)
    (floor : 307566 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary17 EarlyJoinBooks.rescue17) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal15.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal15.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal15.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 17))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 17 ≤ seedDegree G)
    (floor : 307566 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary17 EarlyJoinBooks.rescue17,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal15.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal15.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal15.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed17

namespace Research6969.EarlyJoinNormalData.Seed18
open Lower6960
open EarlyJoinRescue
open EarlyJoinNormalPacket
open Checkpoint.EarlyJoinPhysical TransitionBanks

def plan : EarlyJoinRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,18⟩
  bank i := ![bank236 50764, bank245 57109, bank245 64247, bank252 64247, bank252 72277, bank245 81311, bank270 91474, bank303 102908, bank303 115771, bank347 208621, bank332 264035] i
  reserve i := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 32, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307462
  seedFloor := 18

theorem sources : plan.Sources 2334 2411 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank236 50764
    · exact Checkpoint.EarlyJoinRanks.rank245 57109
    · exact Checkpoint.EarlyJoinRanks.rank245 64247
    · exact Checkpoint.EarlyJoinRanks.rank252 64247
    · exact Checkpoint.EarlyJoinRanks.rank252 72277
    · exact Checkpoint.EarlyJoinRanks.rank245 81311
    · exact Checkpoint.EarlyJoinRanks.rank270 91474
    · exact Checkpoint.EarlyJoinRanks.rank303 102908
    · exact Checkpoint.EarlyJoinRanks.rank303 115771
    · exact Checkpoint.EarlyJoinRanks.rank347 208621
    · exact Checkpoint.EarlyJoinRanks.rank332 264035
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover443⟩
    · exact ⟨_, cover444⟩
    · exact ⟨_, cover445⟩
    · exact ⟨_, cover446⟩
    · exact ⟨_, cover448⟩
    · exact ⟨_, cover447⟩
    · exact ⟨_, cover449⟩
    · exact ⟨_, cover450⟩
    · exact ⟨_, cover451⟩
    · exact ⟨_, cover453⟩
    · exact ⟨_, cover452⟩

def price : NormalPrice := ⟨18, 85/100, 80/100, ![3719601184680, 229660113816, 12024482184, 668038800], 9264527707849183⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinMainCases.HighQuadraticFinal16 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinMainCases.HighQuadraticFinal16.plan Lower6960.EarlyJoinMainCases.HighQuadraticFinal16.price
    plan price EarlyJoinBooks.primary18 EarlyJoinBooks.rescue18 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 246
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 18))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 18 ≤ seedDegree G)
    (floor : 307462 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary18 EarlyJoinBooks.rescue18) :=
  EarlyJoinNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal16.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal16.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal16.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 18))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 18 ≤ seedDegree G)
    (floor : 307462 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinNormalPacket.Pair F Crt G EarlyJoinBooks.primary18 EarlyJoinBooks.rescue18,
      P.mainGrade=335 ∧ P.rescueGrade=246 :=
  EarlyJoinNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinMainCases.HighQuadraticFinal16.valid Lower6960.EarlyJoinMainCases.HighQuadraticFinal16.priced Lower6960.EarlyJoinMainCases.HighQuadraticFinal16.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinNormalData.Seed18

end Merged_CP_EarlyJoinNormalPlans4

-- merge9 module CP_EarlyJoinNormalSelect
section Merged_CP_EarlyJoinNormalSelect

set_option Elab.async false

section Z6969Source0829
set_option autoImplicit true
namespace Research6969.EarlyJoinNormalPacket.NormalCatalogue
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14 (Equation)
open K1_14_3 (ProjectedProduct SeedField)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960 Research6966
open Mid6971RescueGeometry (Model Family word)
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (i : Fin 18)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (EarlyJoinRescue.graphShape 2 (seed i)))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed_lower : seed i ≤ seedDegree G)
    (physical : floor i ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G (mainBook i) (rescueBook i),
      P.mainGrade=savedMainGrade i ∧ P.rescueGrade=savedRescueGrade i := by
  fin_cases i
  · exact EarlyJoinNormalData.Seed1.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed2.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed3.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed4.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed5.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed6.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed7.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed8.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed9.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed10.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed11.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed12.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed13.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed14.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed15.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed16.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed17.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinNormalData.Seed18.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical


end
end Research6969.EarlyJoinNormalPacket.NormalCatalogue
end Z6969Source0829

end Merged_CP_EarlyJoinNormalSelect

-- merge9 module CP_EarlyJoinMainPlans10
section Merged_CP_EarlyJoinMainPlans10

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.HigherHelperCases0
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 15, 21, 15, 25, 21, 30, 40, 40, 65, 65, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank16 1778, bank24 1838, bank33 2191, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank93 2947, bank89 8176, bank123 3616, bank168 4492, bank122 24063, bank147 6388, bank199 9241, bank158 51722, bank211 10626, bank171 201573] i
  head := src1387
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14755, 170982, 794759, 4098931],
    ![24861/2, 283387/2, 1293113/2, 6551461/2],
    ![53228/9, 621046/9, 622300, 3161284],
    ![29433/8, 331971/8, 1001564/3, 15023812/9],
    ![5468/3, 382411/18, 864259/4, 8954617/8],
    ![36739/32, 432943/32, 1203554/9, 6235009/9],
    ![86036/121, 1007962/121, 4552042/49, 23704600/49],
    ![86036/121, 1007962/121, 4552042/49, 23704600/49],
    ![254619/484, 3644285/484, 1091415/16, 22874939/49],
    ![254619/484, 3644285/484, 1091415/16, 8684809/25],
    ![254619/484, 3644285/484, 1091415/16, 8684809/25],
    ![254619/484, 819496/121, 14345632/225, 59114368/225],
    ![254619/484, 819496/121, 14345632/225, 27538206/121],
    ![41249/100, 819496/121, 14345632/225, 27538206/121],
    ![41249/100, 610711/100, 9454240/169, 27538206/121],
    ![41249/100, 7310680/1323, 21050998/441, 85396081/400],
    ![480716/1323, 7310680/1323, 21050998/441, 85396081/400],
    ![480716/1323, 28894852/5329, 2243857/48, 213444],
    ![1826342/5329, 28894852/5329, 2243857/48, 213444]]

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 12, 0, 0, 3, 20, 19, 3, 0, 0, 0, 0, 3, 23, 22, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 1 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 8174, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1387⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_2_16_1778
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_33_2191
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_15_93_2947
    · exact Checkpoint.EarlyJoinFreeRows.free_25_89_8176
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_75_211_10626
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 80/100, [358647564, 356396580, 357398106, 357571189, 357751774, 358365782, 188859074, 188866086, 188900511, 125852357, 87998777, 125917758, 76864796, 73151109, 99350135, 94048835, 109203280, 151720217, 241800140], [963828, 969999, 967254, 966779, 966284, 964601, 2005406, 2005321, 2004906, 3100764, 4517493, 3098936, 5203854, 5477180, 3983179, 4212323, 3606672, 2538978, 1516034],
  ![128352350314800, 1598590944880, 217620126000, 4295383200], 201888364958908828⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 6, 6, 6, 9, 12, 9, 14, 15, 11, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases0


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases1
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 65, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank16 1778, bank24 1838, bank28 2005, bank33 2191, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank83 2752, bank123 3616, bank122 24063, bank147 6388, bank199 9241, bank158 51722, bank211 10626, bank171 201573] i
  head := src1388
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14880, 170369, 791781, 4020327],
    ![24861/2, 281641/2, 2570221/4, 12947431/4],
    ![53228/9, 617263/9, 622300, 3161284],
    ![29433/8, 659771/16, 2985874/9, 14845526/9],
    ![62542/25, 712392/25, 411025/2, 16194385/16],
    ![5468/3, 380083/18, 411025/2, 16194385/16],
    ![36739/32, 107581/8, 1203554/9, 6235009/9],
    ![86036/121, 1001851/121, 4524591/49, 23423300/49],
    ![86036/121, 1001851/121, 4524591/49, 23423300/49],
    ![254619/484, 3627407/484, 1091415/16, 45206969/98],
    ![254619/484, 3627407/484, 1091415/16, 11113952/25],
    ![254619/484, 813676/121, 4747216/75, 58412864/225],
    ![41249/100, 813676/121, 4747216/75, 58412864/225],
    ![41249/100, 1213371/200, 2727129/49, 206383504/841],
    ![41249/100, 7261210/1323, 21050998/441, 223918671/1058],
    ![480716/1323, 7261210/1323, 21050998/441, 223918671/1058],
    ![480716/1323, 28702016/5329, 2243857/48, 223918671/1058],
    ![1826342/5329, 28702016/5329, 2243857/48, 223918671/1058]]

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 12, 0, 3, 20, 20, 3, 0, 0, 0, 0, 3, 23, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 2 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 8077, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1388⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinFreeRows.free_2_16_1778
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_28_2005
    · exact Checkpoint.EarlyJoinFreeRows.free_5_33_2191
    · exact Checkpoint.EarlyJoinFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_75_211_10626
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 80/100, [357350668, 357282902, 357279163, 357133150, 355390221, 356594952, 356888435, 162501166, 162477607, 162381925, 162428242, 78776582, 78759359, 98672379, 89848447, 103831948, 151567728, 241681304], [967384, 967570, 967580, 967980, 972758, 969455, 968651, 2359681, 2360073, 2361664, 2360894, 5071784, 5072974, 4011792, 4424194, 3793971, 2541514, 1517012],
  ![128289269789280, 1598719298596, 217513173600, 4513579560], 200605466807544141⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 14, 14, 11, 12, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases1


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases10
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 8, 12, 18, 21, 21, 40, 65, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank37 2039, bank50 2450, bank63 2899, bank89 3732, bank123 3616, bank83 5597, bank147 6388, bank158 51722, bank211 10626, bank171 201573] i
  head := src1681
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15640, 166868, 770013, 3583539],
    ![24861/2, 252139/2, 1149893/2, 5160057/2],
    ![29433/8, 294647/8, 2667908/9, 3944348/3],
    ![17323/9, 168742/9, 1517767/8, 6563541/8],
    ![81680/81, 802780/81, 904196/9, 1314425/3],
    ![81680/81, 802780/81, 904196/9, 1314425/3],
    ![250508/361, 2453472/361, 11054244/169, 48053232/169],
    ![250508/361, 715336/121, 60568, 15519872/75],
    ![254619/484, 715336/121, 60568, 15519872/75],
    ![254619/484, 538667/100, 2423914/49, 15519872/75],
    ![480716/1323, 538667/100, 2423914/49, 15519872/75],
    ![480716/1323, 25443684/5329, 26926284/625, 112911876/625],
    ![1826342/5329, 25443684/5329, 26926284/625, 112911876/625]]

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

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 5 9 643299 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6438, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1681⟩⟩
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

def price : Pricing := ⟨55/100, 90/100, [332047066, 331517077, 330499655, 330435805, 148383232, 148366630, 148490619, 36646026, 68969432, 97123150, 103853873, 144629835, 236374885], [1036750, 1038203, 1040992, 1041167, 2594475, 2594751, 2592689, 11125214, 5819540, 4077196, 3793046, 2669169, 1560652],
  ![125472516455700, 1604451633560, 212737396500, 4512478810], 183422267435150258⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 7, 7, 7, 29, 16, 11, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases10


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases11
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 75, 105, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank28 2005, bank37 2039, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank83 2752, bank123 3616, bank122 24063, bank159 6076, bank199 9241, bank187 32183, bank230 14067, bank172 88577, bank171 201573] i
  head := src1682
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14995, 163708, 755097, 3627573],
    ![24861/2, 244039/2, 556384, 2569609],
    ![6218, 175676/3, 556384, 2479032],
    ![29433/8, 71243/2, 2580608/9, 3668648/3],
    ![62542/25, 616298/25, 411025/2, 4020025/4],
    ![17323/9, 326009/18, 366673/2, 3052383/4],
    ![36739/32, 373921/32, 1203554/9, 14952036/25],
    ![86036/121, 870244/121, 3933404/49, 17365200/49],
    ![86036/121, 870244/121, 3933404/49, 17365200/49],
    ![254619/484, 2944892/441, 3328102/49, 17365200/49],
    ![254619/484, 2944892/441, 3328102/49, 8239488/25],
    ![254619/484, 62576/11, 60568, 204304],
    ![41249/100, 62576/11, 60568, 204304],
    ![41249/100, 104041/20, 48422, 188356],
    ![41249/100, 6195820/1323, 5232894/121, 41501331/242],
    ![1960504/5329, 6195820/1323, 5232894/121, 41501331/242],
    ![1960504/5329, 231995/51, 370360/9, 1299895/8],
    ![1872696/5329, 231995/51, 370360/9, 1299895/8],
    ![1826342/5329, 231995/51, 370360/9, 1299895/8]]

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

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 5 16 643299 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5988, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1682⟩⟩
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
    · exact Checkpoint.EarlyJoinFreeRows.free_75_187_32183
    · exact Checkpoint.EarlyJoinFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [316708766, 316345251, 315656929, 315717926, 315387921, 314963438, 316103421, 147449300, 147453511, 147289335, 147337548, 71621464, 71628157, 83000186, 88488764, 123742077, 100725873, 138974961, 233896006], [1105151, 1107011, 1110533, 1110221, 1111910, 1114082, 1108248, 2610007, 2609937, 2612667, 2611866, 5598786, 5598254, 4805155, 4492778, 3159772, 3925100, 2793185, 1581038],
  ![124156677904920, 1607129637344, 210506405400, 5370128300], 173571092829129377⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 13, 12, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases11


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases12
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 8, 12, 18, 21, 21, 40, 65, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank37 2039, bank50 2450, bank63 2899, bank89 3732, bank123 3616, bank83 5597, bank147 6388, bank158 51722, bank211 10626, bank171 201573] i
  head := src1760
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15640, 167084, 771237, 3594699],
    ![24861/2, 253435/2, 1155833/2, 5217765/2],
    ![29433/8, 296195/8, 2681876/9, 3988460/3],
    ![17323/9, 169660/9, 1525939/8, 6636945/8],
    ![81680/81, 807100/81, 909020/9, 1329125/3],
    ![81680/81, 807100/81, 909020/9, 1329125/3],
    ![250508/361, 2466720/361, 11113428/169, 48590640/169],
    ![250508/361, 719656/121, 60568, 3138688/15],
    ![254619/484, 719656/121, 60568, 3138688/15],
    ![254619/484, 108331/20, 2437234/49, 3138688/15],
    ![480716/1323, 108331/20, 2437234/49, 3138688/15],
    ![480716/1323, 25586820/5329, 26926284/625, 112911876/625],
    ![1826342/5329, 25586820/5329, 26926284/625, 112911876/625]]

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

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 6 1 771959 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6510, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1760⟩⟩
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

def price : Pricing := ⟨55/100, 90/100, [333511258, 333448103, 332721037, 331689630, 148946676, 148798054, 148733031, 36788937, 69206913, 97508350, 104018099, 144743022, 236463093], [1032736, 1032909, 1034902, 1037730, 2585104, 2587576, 2588658, 11082041, 5798013, 4060934, 3786721, 2666687, 1559926],
  ![125519339026260, 1604356464132, 212816783700, 4504954440], 184277667942511841⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 7, 7, 7, 29, 16, 11, 10, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases12


namespace Lower6960.EarlyJoinMainCases.HigherHelperCases13
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 15, 21, 30, 65, 65, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank36 2062, bank42 2497, bank52 2900, bank65 3612, bank93 2947, bank83 5597, bank139 4862, bank199 9241, bank158 51722, bank171 201573] i
  head := src1761
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15193, 166993, 771586, 3664518],
    ![24861/2, 252373/2, 2301931/4, 10340953/4],
    ![29433/8, 589853/16, 2670430/9, 11856938/9],
    ![34345/18, 336545/18, 3056241/16, 6650981/8],
    ![36739/32, 193211/16, 1203554/9, 16108147/25],
    ![86036/121, 899413/121, 4064433/49, 18707900/49],
    ![86036/121, 899413/121, 4064433/49, 18707900/49],
    ![86036/121, 899413/121, 4064433/49, 38022194/121],
    ![254619/484, 3025454/441, 1091415/16, 38022194/121],
    ![254619/484, 871291/150, 7817594/147, 31364762/147],
    ![694280/1323, 918850/189, 10525499/242, 119227382/675],
    ![480716/1323, 918850/189, 10525499/242, 119227382/675],
    ![1826342/5329, 918850/189, 10525499/242, 119227382/675]]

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

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 6 2 771959 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6451, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1761⟩⟩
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
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [329709449, 329157230, 329090072, 328302980, 329492083, 115460038, 113571836, 58791969, 86878009, 95587373, 94443752, 145486723, 237031392], [1043158, 1044672, 1044856, 1047014, 1043754, 3391352, 3454979, 6859924, 4574828, 4142031, 4192403, 2650377, 1555253],
  ![125821003501440, 1603742236188, 213328252800, 4275069900], 182965096823176093⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 9, 10, 18, 13, 11, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HigherHelperCases13

end Merged_CP_EarlyJoinMainPlans10

-- merge9 module CP_Batch_EarlyJoinPhysical24_75663dcc90a9706a
section Merged_CP_Batch_EarlyJoinPhysical24_75663dcc90a9706a

/- Transported from Checkpoint.EarlyJoinPhysical24. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1084 : Request := ⟨⟨⟨400,558,123,4817⟩,1971918995456,2734096379⟩,0,3,1,385979,38⟩

theorem cover1084 : Cover (Triangular src1084) 2411 2334 [2345, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1085 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,1,3,1,385979,38⟩

theorem cover1085 : Cover (Triangular src1085) 2411 2334 [2343, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1086 : Request := ⟨⟨⟨560,781,169,6096⟩,5316921262080,10299257375⟩,3,3,1,385979,38⟩

theorem cover1086 : Cover (Triangular src1086) 2411 2334 [2345, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1087 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,4,3,1,385979,38⟩

theorem cover1087 : Cover (Triangular src1087) 2411 2334 [2350, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1088 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,6,3,1,385979,38⟩

theorem cover1088 : Cover (Triangular src1088) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1089 : Request := ⟨⟨⟨825,1151,260,8679⟩,17518948515840,50057971890⟩,10,3,1,385979,38⟩

theorem cover1089 : Cover (Triangular src1089) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1090 : Request := ⟨⟨⟨1000,1395,315,12355⟩,31157463285760,107844841957⟩,16,3,1,385979,38⟩

theorem cover1090 : Cover (Triangular src1090) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1091 : Request := ⟨⟨⟨1750,2441,551,17590⟩,166595992223744,1008217465165⟩,32,3,1,385979,38⟩

theorem cover1091 : Cover (Triangular src1091) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1094 : Request := ⟨⟨⟨3950,5510,1213,40111⟩,1877062482395136,25622281045803⟩,85,3,1,385979,38⟩

theorem cover1094 : Cover (Triangular src1094) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1095 : Request := ⟨⟨⟨5700,7950,1796,91474⟩,5749327563587584,113242283843565⟩,145,3,1,385979,38⟩

theorem cover1095 : Cover (Triangular src1095) 2411 2334 [2335, 2340, 2354, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1096 : Request := ⟨⟨⟨8300,11577,2615,81311⟩,17745461310914560,509018341309343⟩,190,3,1,385979,38⟩

theorem cover1096 : Cover (Triangular src1096) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1097 : Request := ⟨⟨⟨400,558,126,4282⟩,2007957766144,2785382344⟩,0,3,1,385979,39⟩

theorem cover1097 : Cover (Triangular src1097) 2411 2334 [2344, 2381, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1098 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,1,3,1,385979,39⟩

theorem cover1098 : Cover (Triangular src1098) 2411 2334 [2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1099 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,2,3,1,385979,39⟩

theorem cover1099 : Cover (Triangular src1099) 2411 2334 [2349, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1100 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,3,3,1,385979,39⟩

theorem cover1100 : Cover (Triangular src1100) 2411 2334 [2349, 2400, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1101 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,4,3,1,385979,39⟩

theorem cover1101 : Cover (Triangular src1101) 2411 2334 [2349, 2399, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1102 : Request := ⟨⟨⟨690,962,217,7715⟩,10244384358400,24434817260⟩,8,3,1,385979,39⟩

theorem cover1102 : Cover (Triangular src1102) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1103 : Request := ⟨⟨⟨1450,2022,457,13899⟩,94890063298560,475487789910⟩,25,3,1,385979,39⟩

theorem cover1103 : Cover (Triangular src1103) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1106 : Request := ⟨⟨⟨4800,6695,1474,50764⟩,3367547627110400,55837558620681⟩,110,3,1,385979,39⟩

theorem cover1106 : Cover (Triangular src1106) 2411 2334 [2348, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1107 : Request := ⟨⟨⟨5700,7950,1750,72277⟩,5637370734182400,110980791054694⟩,145,3,1,385979,39⟩

theorem cover1107 : Cover (Triangular src1107) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1108 : Request := ⟨⟨⟨8300,11577,2548,81311⟩,17399709518790656,498847383098023⟩,190,3,1,385979,39⟩

theorem cover1108 : Cover (Triangular src1108) 2411 2334 [2343, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1109 : Request := ⟨⟨⟨10000,13948,3150,102908⟩,31027650042265600,1072221490229155⟩,245,3,1,385979,39⟩

theorem cover1109 : Cover (Triangular src1109) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1110 : Request := ⟨⟨⟨400,558,123,4282⟩,1971918995456,2734096379⟩,0,3,1,385979,40⟩

theorem cover1110 : Cover (Triangular src1110) 2411 2334 [2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1111 : Request := ⟨⟨⟨470,655,148,4282⟩,3250957582336,5279398867⟩,1,3,1,385979,40⟩

theorem cover1111 : Cover (Triangular src1111) 2411 2334 [2348, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1112 : Request := ⟨⟨⟨470,655,148,4817⟩,3250957582336,5279398867⟩,2,3,1,385979,40⟩

theorem cover1112 : Cover (Triangular src1112) 2411 2334 [2348, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1113 : Request := ⟨⟨⟨560,781,169,5419⟩,5316921262080,10299257375⟩,3,3,1,385979,40⟩

theorem cover1113 : Cover (Triangular src1113) 2411 2334 [2348, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1114 : Request := ⟨⟨⟨560,781,176,5419⟩,5482316038144,10627925923⟩,4,3,1,385979,40⟩

theorem cover1114 : Cover (Triangular src1114) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1115 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,8,3,1,385979,40⟩

theorem cover1115 : Cover (Triangular src1115) 2411 2334 [2355, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1116 : Request := ⟨⟨⟨825,1151,253,10983⟩,17161575202816,49010625289⟩,13,3,1,385979,40⟩

theorem cover1116 : Cover (Triangular src1116) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1117 : Request := ⟨⟨⟨1200,1674,368,12355⟩,52718727069696,218807905514⟩,20,3,1,385979,40⟩

theorem cover1117 : Cover (Triangular src1117) 2411 2334 [2355, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1118 : Request := ⟨⟨⟨1750,2441,551,22261⟩,166595992223744,1008217465165⟩,40,3,1,385979,40⟩

theorem cover1118 : Cover (Triangular src1118) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1121 : Request := ⟨⟨⟨5700,7950,1750,64247⟩,5637370734182400,110980791054694⟩,145,3,1,385979,40⟩

theorem cover1121 : Cover (Triangular src1121) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1122 : Request := ⟨⟨⟨6900,9623,2174,91474⟩,10196763128627200,243058712908678⟩,190,3,1,385979,40⟩

theorem cover1122 : Cover (Triangular src1122) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1123 : Request := ⟨⟨⟨400,558,126,3807⟩,2007957766144,2785382344⟩,0,3,1,385979,41⟩

theorem cover1123 : Cover (Triangular src1123) 2411 2334 [2347, 2394, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1124 : Request := ⟨⟨⟨470,655,144,4282⟩,3184589537280,5168862572⟩,1,3,1,385979,41⟩

theorem cover1124 : Cover (Triangular src1124) 2411 2334 [2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical0. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src128 : Request := ⟨⟨⟨325,453,100,3008⟩,1061047500800,1193036697⟩,0,2,1,292947,51⟩

theorem cover128 : Cover (Triangular src128) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src129 : Request := ⟨⟨⟨400,558,123,3384⟩,1971918995456,2734096379⟩,1,2,1,292947,51⟩

theorem cover129 : Cover (Triangular src129) 2411 2334 [2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src130 : Request := ⟨⟨⟨400,558,120,3807⟩,1935519252480,2682384904⟩,2,2,1,292947,51⟩

theorem cover130 : Cover (Triangular src130) 2411 2334 [2348, 2399, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src131 : Request := ⟨⟨⟨400,558,123,4282⟩,1971918995456,2734096379⟩,3,2,1,292947,51⟩

theorem cover131 : Cover (Triangular src131) 2411 2334 [2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src132 : Request := ⟨⟨⟨470,655,144,4282⟩,3184589537280,5168862572⟩,4,2,1,292947,51⟩

theorem cover132 : Cover (Triangular src132) 2411 2334 [2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src133 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,6,2,1,292947,51⟩

theorem cover133 : Cover (Triangular src133) 2411 2334 [2351, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src134 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,8,2,1,292947,51⟩

theorem cover134 : Cover (Triangular src134) 2411 2334 [2346, 2387, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src135 : Request := ⟨⟨⟨690,962,217,6858⟩,10244384358400,24434817260⟩,13,2,1,292947,51⟩

theorem cover135 : Cover (Triangular src135) 2411 2334 [2344, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src136 : Request := ⟨⟨⟨1000,1394,315,10983⟩,31157463285760,107596110457⟩,25,2,1,292947,51⟩

theorem cover136 : Cover (Triangular src136) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src137 : Request := ⟨⟨⟨2100,2928,662,25043⟩,288013660979200,2088662039796⟩,65,2,1,292947,51⟩

theorem cover137 : Cover (Triangular src137) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src138 : Request := ⟨⟨⟨5700,7948,1750,64247⟩,5637370734182400,110890906752819⟩,190,2,1,292947,51⟩

theorem cover138 : Cover (Triangular src138) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src145 : Request := ⟨⟨⟨400,558,123,4817⟩,1971918995456,2734096379⟩,0,2,1,296085,41⟩

theorem cover145 : Cover (Triangular src145) 2411 2334 [2353, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src146 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,1,2,1,296085,41⟩

theorem cover146 : Cover (Triangular src146) 2411 2334 [2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src147 : Request := ⟨⟨⟨470,655,148,5419⟩,3250957582336,5279398867⟩,2,2,1,296085,41⟩

theorem cover147 : Cover (Triangular src147) 2411 2334 [2345, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src148 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,3,2,1,296085,41⟩

theorem cover148 : Cover (Triangular src148) 2411 2334 [2351, 2408, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src149 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,4,2,1,296085,41⟩

theorem cover149 : Cover (Triangular src149) 2411 2334 [2344, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src150 : Request := ⟨⟨⟨690,962,212,8679⟩,10065769922560,23997864317⟩,8,2,1,296085,41⟩

theorem cover150 : Cover (Triangular src150) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src151 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,16,2,1,296085,41⟩

theorem cover151 : Cover (Triangular src151) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src152 : Request := ⟨⟨⟨1450,2022,445,13899⟩,92998964346880,465769321795⟩,25,2,1,296085,41⟩

theorem cover152 : Cover (Triangular src152) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src153 : Request := ⟨⟨⟨2100,2929,645,19788⟩,282396798484480,2049139102608⟩,40,2,1,296085,41⟩

theorem cover153 : Cover (Triangular src153) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src154 : Request := ⟨⟨⟨4800,6695,1474,50764⟩,3367547627110400,55837558620681⟩,110,2,1,296085,41⟩

theorem cover154 : Cover (Triangular src154) 2411 2334 [2346, 2382, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src155 : Request := ⟨⟨⟨10000,13948,3150,102908⟩,31027650042265600,1072221490229155⟩,245,2,1,296085,41⟩

theorem cover155 : Cover (Triangular src155) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src176 : Request := ⟨⟨⟨470,655,144,4282⟩,3184589537280,5168862572⟩,0,2,1,303684,40⟩

theorem cover176 : Cover (Triangular src176) 2411 2334 [2350, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src177 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,1,2,1,303684,40⟩

theorem cover177 : Cover (Triangular src177) 2411 2334 [2345, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src178 : Request := ⟨⟨⟨560,781,169,5419⟩,5316921262080,10299257375⟩,2,2,1,303684,40⟩

theorem cover178 : Cover (Triangular src178) 2411 2334 [2350, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src179 : Request := ⟨⟨⟨560,781,176,5419⟩,5482316038144,10627925923⟩,3,2,1,303684,40⟩

theorem cover179 : Cover (Triangular src179) 2411 2334 [2341, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src180 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,4,2,1,303684,40⟩

theorem cover180 : Cover (Triangular src180) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src181 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,6,2,1,303684,40⟩

theorem cover181 : Cover (Triangular src181) 2411 2334 [2346, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src182 : Request := ⟨⟨⟨825,1151,260,8679⟩,17518948515840,50057971890⟩,10,2,1,303684,40⟩

theorem cover182 : Cover (Triangular src182) 2411 2334 [2344, 2377, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src183 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,20,2,1,303684,40⟩

theorem cover183 : Cover (Triangular src183) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src184 : Request := ⟨⟨⟨2600,3627,798,25043⟩,535425056505856,4812227595495⟩,50,2,1,303684,40⟩

theorem cover184 : Cover (Triangular src184) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src185 : Request := ⟨⟨⟨4800,6695,1512,50764⟩,3433136573644800,56953438854149⟩,110,2,1,303684,40⟩

theorem cover185 : Cover (Triangular src185) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src186 : Request := ⟨⟨⟨10000,13948,3070,115771⟩,30428373265940480,1050983571587703⟩,245,2,1,303684,40⟩

theorem cover186 : Cover (Triangular src186) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src193 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,0,2,1,303918,39⟩

theorem cover193 : Cover (Triangular src193) 2411 2334 [2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src194 : Request := ⟨⟨⟨560,781,176,4817⟩,5482316038144,10627925923⟩,1,2,1,303918,39⟩

theorem cover194 : Cover (Triangular src194) 2411 2334 [2346, 2387, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical32. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1444 : Request := ⟨⟨⟨690,962,208,22261⟩,9921631092736,23645774460⟩,8,5,1,643299,2⟩

theorem cover1444 : Cover (Triangular src1444) 2411 2334 [2347, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1445 : Request := ⟨⟨⟨1000,1395,307,22261⟩,30557599170560,105715278267⟩,10,5,1,643299,2⟩

theorem cover1445 : Cover (Triangular src1445) 2411 2334 [2338, 2352, 2394, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1446 : Request := ⟨⟨⟨1450,2022,445,40111⟩,92998964346880,465769321795⟩,25,5,1,643299,2⟩

theorem cover1446 : Cover (Triangular src1446) 2411 2334 [2348, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1447 : Request := ⟨⟨⟨2100,2929,645,57109⟩,282396798484480,2049139102608⟩,40,5,1,643299,2⟩

theorem cover1447 : Cover (Triangular src1447) 2411 2334 [2349, 2395, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1449 : Request := ⟨⟨⟨2100,2928,645,146522⟩,282396798484480,2046887686018⟩,65,5,1,643299,2⟩

theorem cover1449 : Cover (Triangular src1449) 2411 2334 [2348, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1451 : Request := ⟨⟨⟨5700,7951,1750,130242⟩,5637370734182400,111025751789870⟩,110,5,1,643299,2⟩

theorem cover1451 : Cover (Triangular src1451) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1452 : Request := ⟨⟨⟨470,655,144,10983⟩,3184589537280,5168862572⟩,0,5,1,643299,4⟩

theorem cover1452 : Cover (Triangular src1452) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1453 : Request := ⟨⟨⟨470,655,144,12355⟩,3184589537280,5168862572⟩,1,5,1,643299,4⟩

theorem cover1453 : Cover (Triangular src1453) 2411 2334 [2356, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1454 : Request := ⟨⟨⟨470,655,144,13899⟩,3184589537280,5168862572⟩,2,5,1,643299,4⟩

theorem cover1454 : Cover (Triangular src1454) 2411 2334 [2356, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1455 : Request := ⟨⟨⟨470,655,144,15636⟩,3184589537280,5168862572⟩,3,5,1,643299,4⟩

theorem cover1455 : Cover (Triangular src1455) 2411 2334 [2351, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1456 : Request := ⟨⟨⟨470,655,144,17590⟩,3184589537280,5168862572⟩,4,5,1,643299,4⟩

theorem cover1456 : Cover (Triangular src1456) 2411 2334 [2342, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1457 : Request := ⟨⟨⟨690,962,212,19788⟩,10065769922560,23997864317⟩,8,5,1,643299,4⟩

theorem cover1457 : Cover (Triangular src1457) 2411 2334 [2339, 2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1458 : Request := ⟨⟨⟨1200,1674,368,28173⟩,52718727069696,218807905514⟩,16,5,1,643299,4⟩

theorem cover1458 : Cover (Triangular src1458) 2411 2334 [2351, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1459 : Request := ⟨⟨⟨1750,2441,537,45124⟩,163381988556800,988269431527⟩,32,5,1,643299,4⟩

theorem cover1459 : Cover (Triangular src1459) 2411 2334 [2345, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1462 : Request := ⟨⟨⟨3950,5510,1189,102908⟩,1848744952463360,25226292539926⟩,85,5,1,643299,4⟩

theorem cover1462 : Cover (Triangular src1462) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1463 : Request := ⟨⟨⟨3200,4462,982,264035⟩,997767489781760,11020095796464⟩,110,5,1,643299,4⟩

theorem cover1463 : Cover (Triangular src1463) 2411 2334 [2344, 2374, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1464 : Request := ⟨⟨⟨8300,11577,2548,208621⟩,17399709518790656,498847383098023⟩,190,5,1,643299,4⟩

theorem cover1464 : Cover (Triangular src1464) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1465 : Request := ⟨⟨⟨400,558,123,9763⟩,1971918995456,2734096379⟩,0,5,1,643299,9⟩

theorem cover1465 : Cover (Triangular src1465) 2411 2334 [2349, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1466 : Request := ⟨⟨⟨470,655,141,10983⟩,3134317133824,5085275599⟩,1,5,1,643299,9⟩

theorem cover1466 : Cover (Triangular src1466) 2411 2334 [2349, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1467 : Request := ⟨⟨⟨470,655,141,13899⟩,3134317133824,5085275599⟩,3,5,1,643299,9⟩

theorem cover1467 : Cover (Triangular src1467) 2411 2334 [2342, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1468 : Request := ⟨⟨⟨690,962,212,17590⟩,10065769922560,23997864317⟩,8,5,1,643299,9⟩

theorem cover1468 : Cover (Triangular src1468) 2411 2334 [2348, 2394, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1469 : Request := ⟨⟨⟨1200,1673,368,35655⟩,52718727069696,218387554859⟩,25,5,1,643299,9⟩

theorem cover1469 : Cover (Triangular src1469) 2411 2334 [2339, 2356, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1470 : Request := ⟨⟨⟨2100,2929,645,45124⟩,282396798484480,2049139102608⟩,40,5,1,643299,9⟩

theorem cover1470 : Cover (Triangular src1470) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1473 : Request := ⟨⟨⟨2600,3625,798,164837⟩,535425056505856,4803689494279⟩,85,5,1,643299,9⟩

theorem cover1473 : Cover (Triangular src1473) 2411 2334 [2347, 2387, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1474 : Request := ⟨⟨⟨4800,6692,1474,857398⟩,3367547627110400,55757027345056⟩,190,5,1,643299,9⟩

theorem cover1474 : Cover (Triangular src1474) 2411 2334 [2335, 2341, 2358, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1475 : Request := ⟨⟨⟨10000,13948,3070,234698⟩,30428373265940480,1050983571587703⟩,245,5,1,643299,9⟩

theorem cover1475 : Cover (Triangular src1475) 2411 2334 [2339, 2355, 2399, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1478 : Request := ⟨⟨⟨400,558,123,7715⟩,1971918995456,2734096379⟩,0,5,1,643299,16⟩

theorem cover1478 : Cover (Triangular src1478) 2411 2334 [2348, 2399, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1479 : Request := ⟨⟨⟨470,655,141,8679⟩,3134317133824,5085275599⟩,1,5,1,643299,16⟩

theorem cover1479 : Cover (Triangular src1479) 2411 2334 [2346, 2389, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1480 : Request := ⟨⟨⟨470,655,141,9763⟩,3134317133824,5085275599⟩,2,5,1,643299,16⟩

theorem cover1480 : Cover (Triangular src1480) 2411 2334 [2346, 2389, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1481 : Request := ⟨⟨⟨560,781,169,10983⟩,5316921262080,10299257375⟩,4,5,1,643299,16⟩

theorem cover1481 : Cover (Triangular src1481) 2411 2334 [2344, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1482 : Request := ⟨⟨⟨690,962,212,13899⟩,10065769922560,23997864317⟩,8,5,1,643299,16⟩

theorem cover1482 : Cover (Triangular src1482) 2411 2334 [2348, 2394, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1483 : Request := ⟨⟨⟨1000,1395,307,19788⟩,30557599170560,105715278267⟩,16,5,1,643299,16⟩

theorem cover1483 : Cover (Triangular src1483) 2411 2334 [2345, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1484 : Request := ⟨⟨⟨1750,2441,537,40111⟩,163381988556800,988269431527⟩,40,5,1,643299,16⟩

theorem cover1484 : Cover (Triangular src1484) 2411 2334 [2344, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1485 : Request := ⟨⟨⟨2600,3625,798,130242⟩,535425056505856,4803689494279⟩,85,5,1,643299,16⟩

theorem cover1485 : Cover (Triangular src1485) 2411 2334 [2349, 2394, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1486 : Request := ⟨⟨⟨5700,7950,1750,115771⟩,5637370734182400,110980791054694⟩,145,5,1,643299,16⟩

theorem cover1486 : Cover (Triangular src1486) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical35. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1597 : Request := ⟨⟨⟨325,453,98,7715⟩,1045036793856,1174588250⟩,1,6,1,771959,9⟩

theorem cover1597 : Cover (Triangular src1597) 2411 2334 [2351, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1598 : Request := ⟨⟨⟨400,558,123,8679⟩,1971918995456,2734096379⟩,3,6,1,771959,9⟩

theorem cover1598 : Cover (Triangular src1598) 2411 2334 [2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1599 : Request := ⟨⟨⟨470,655,144,10983⟩,3184589537280,5168862572⟩,6,6,1,771959,9⟩

theorem cover1599 : Cover (Triangular src1599) 2411 2334 [2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1600 : Request := ⟨⟨⟨560,781,172,13899⟩,5388141854720,10440670587⟩,10,6,1,771959,9⟩

theorem cover1600 : Cover (Triangular src1600) 2411 2334 [2351, 2408, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1601 : Request := ⟨⟨⟨1000,1395,301,19788⟩,30103476895744,104105680031⟩,20,6,1,771959,9⟩

theorem cover1601 : Cover (Triangular src1601) 2411 2334 [2351, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1602 : Request := ⟨⟨⟨1450,2022,457,31694⟩,94890063298560,475487789910⟩,40,6,1,771959,9⟩

theorem cover1602 : Cover (Triangular src1602) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1603 : Request := ⟨⟨⟨1200,1673,378,102908⟩,53798525730816,222977190790⟩,50,6,1,771959,9⟩

theorem cover1603 : Cover (Triangular src1603) 2411 2334 [2337, 2349, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1605 : Request := ⟨⟨⟨3200,4463,982,57109⟩,997767489781760,11028049925768⟩,85,6,1,771959,9⟩

theorem cover1605 : Cover (Triangular src1605) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1607 : Request := ⟨⟨⟨5700,7950,1796,91474⟩,5749327563587584,113242283843565⟩,145,6,1,771959,9⟩

theorem cover1607 : Cover (Triangular src1607) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1608 : Request := ⟨⟨⟨4800,6690,1512,857398⟩,3433136573644800,56816483122989⟩,245,6,1,771959,9⟩

theorem cover1608 : Cover (Triangular src1608) 2411 2334 [2335, 2341, 2358, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1611 : Request := ⟨⟨⟨325,453,100,5419⟩,1061047500800,1193036697⟩,0,6,1,771959,16⟩

theorem cover1611 : Cover (Triangular src1611) 2411 2334 [2348, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1612 : Request := ⟨⟨⟨400,558,120,6858⟩,1935519252480,2682384904⟩,2,6,1,771959,16⟩

theorem cover1612 : Cover (Triangular src1612) 2411 2334 [2351, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1613 : Request := ⟨⟨⟨470,655,144,7715⟩,3184589537280,5168862572⟩,4,6,1,771959,16⟩

theorem cover1613 : Cover (Triangular src1613) 2411 2334 [2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1614 : Request := ⟨⟨⟨560,781,172,9763⟩,5388141854720,10440670587⟩,8,6,1,771959,16⟩

theorem cover1614 : Cover (Triangular src1614) 2411 2334 [2345, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1615 : Request := ⟨⟨⟨825,1150,253,17590⟩,17161575202816,48873782027⟩,20,6,1,771959,16⟩

theorem cover1615 : Cover (Triangular src1615) 2411 2334 [2346, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1616 : Request := ⟨⟨⟨1450,2022,445,28173⟩,92998964346880,465769321795⟩,40,6,1,771959,16⟩

theorem cover1616 : Cover (Triangular src1616) 2411 2334 [2349, 2395, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1617 : Request := ⟨⟨⟨1450,2021,445,164837⟩,92998964346880,465028319332⟩,65,6,1,771959,16⟩

theorem cover1617 : Cover (Triangular src1617) 2411 2334 [2339, 2357, 2408, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1618 : Request := ⟨⟨⟨2600,3625,783,57109⟩,527755772952576,4733203574232⟩,85,6,1,771959,16⟩

theorem cover1618 : Cover (Triangular src1618) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1619 : Request := ⟨⟨⟨4800,6690,1474,762132⟩,3367547627110400,55703383755931⟩,245,6,1,771959,16⟩

theorem cover1619 : Cover (Triangular src1619) 2411 2334 [2334, 2337, 2345, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1620 : Request := ⟨⟨⟨6900,9621,2118,146522⟩,9997036108906496,238016971510476⟩,245,6,1,771959,16⟩

theorem cover1620 : Cover (Triangular src1620) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1621 : Request := ⟨⟨⟨8300,11575,2615,130242⟩,17745461310914560,508734991702659⟩,245,6,1,771959,16⟩

theorem cover1621 : Cover (Triangular src1621) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1628 : Request := ⟨⟨⟨275,383,83,4817⟩,635228389376,603020643⟩,0,6,1,771959,26⟩

theorem cover1628 : Cover (Triangular src1628) 2411 2334 [2351, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1629 : Request := ⟨⟨⟨325,453,100,4817⟩,1061047500800,1193036697⟩,1,6,1,771959,26⟩

theorem cover1629 : Cover (Triangular src1629) 2411 2334 [2351, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1630 : Request := ⟨⟨⟨400,558,120,6858⟩,1935519252480,2682384904⟩,4,6,1,771959,26⟩

theorem cover1630 : Cover (Triangular src1630) 2411 2334 [2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1631 : Request := ⟨⟨⟨470,655,144,8679⟩,3184589537280,5168862572⟩,8,6,1,771959,26⟩

theorem cover1631 : Cover (Triangular src1631) 2411 2334 [2348, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1632 : Request := ⟨⟨⟨690,962,212,12355⟩,10065769922560,23997864317⟩,16,6,1,771959,26⟩

theorem cover1632 : Cover (Triangular src1632) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1633 : Request := ⟨⟨⟨1000,1394,307,22261⟩,30557599170560,105471636407⟩,32,6,1,771959,26⟩

theorem cover1633 : Cover (Triangular src1633) 2411 2334 [2338, 2353, 2398, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1634 : Request := ⟨⟨⟨1750,2440,537,25043⟩,163381988556800,986966790957⟩,50,6,1,771959,26⟩

theorem cover1634 : Cover (Triangular src1634) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1635 : Request := ⟨⟨⟨1450,2021,445,115771⟩,92998964346880,465028319332⟩,65,6,1,771959,26⟩

theorem cover1635 : Cover (Triangular src1635) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1636 : Request := ⟨⟨⟨2600,3625,819,40111⟩,546063062138880,4901614794409⟩,85,6,1,771959,26⟩

theorem cover1636 : Cover (Triangular src1636) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1637 : Request := ⟨⟨⟨4800,6690,1512,535271⟩,3433136573644800,56816483122989⟩,245,6,1,771959,26⟩

theorem cover1637 : Cover (Triangular src1637) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1638 : Request := ⟨⟨⟨6900,9621,2118,115771⟩,9997036108906496,238016971510476⟩,245,6,1,771959,26⟩

theorem cover1638 : Cover (Triangular src1638) 2411 2334 [2350, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1643 : Request := ⟨⟨⟨275,383,83,3384⟩,635228389376,603020643⟩,0,6,1,771959,41⟩

theorem cover1643 : Cover (Triangular src1643) 2411 2334 [2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1644 : Request := ⟨⟨⟨325,453,98,3384⟩,1045036793856,1174588250⟩,1,6,1,771959,41⟩

theorem cover1644 : Cover (Triangular src1644) 2411 2334 [2350, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1645 : Request := ⟨⟨⟨325,453,98,3807⟩,1045036793856,1174588250⟩,2,6,1,771959,41⟩

theorem cover1645 : Cover (Triangular src1645) 2411 2334 [2347, 2398, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical2. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src236 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,4,2,1,304585,36⟩

theorem cover236 : Cover (Triangular src236) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src237 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,6,2,1,304585,36⟩

theorem cover237 : Cover (Triangular src237) 2411 2334 [2345, 2381, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src238 : Request := ⟨⟨⟨1000,1395,307,10983⟩,30557599170560,105715278267⟩,10,2,1,304585,36⟩

theorem cover238 : Cover (Triangular src238) 2411 2334 [2344, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src239 : Request := ⟨⟨⟨1750,2441,551,17590⟩,166595992223744,1008217465165⟩,25,2,1,304585,36⟩

theorem cover239 : Cover (Triangular src239) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src240 : Request := ⟨⟨⟨2600,3627,819,25043⟩,546063062138880,4910333421859⟩,40,2,1,304585,36⟩

theorem cover240 : Cover (Triangular src240) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src241 : Request := ⟨⟨⟨5700,7951,1796,64247⟩,5749327563587584,113288194826317⟩,110,2,1,304585,36⟩

theorem cover241 : Cover (Triangular src241) 2411 2334 [2339, 2355, 2399, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src242 : Request := ⟨⟨⟨10000,13950,3070,102908⟩,30428373265940480,1051468979452278⟩,190,2,1,304585,36⟩

theorem cover242 : Cover (Triangular src242) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src243 : Request := ⟨⟨⟨560,781,169,6096⟩,5316921262080,10299257375⟩,0,2,1,304795,35⟩

theorem cover243 : Cover (Triangular src243) 2411 2334 [2341, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src244 : Request := ⟨⟨⟨690,963,217,6096⟩,10244384358400,24516657294⟩,1,2,1,304795,35⟩

theorem cover244 : Cover (Triangular src244) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src245 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,2,2,1,304795,35⟩

theorem cover245 : Cover (Triangular src245) 2411 2334 [2350, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src246 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,3,2,1,304795,35⟩

theorem cover246 : Cover (Triangular src246) 2411 2334 [2346, 2386, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src247 : Request := ⟨⟨⟨825,1151,253,7715⟩,17161575202816,49010625289⟩,4,2,1,304795,35⟩

theorem cover247 : Cover (Triangular src247) 2411 2334 [2338, 2353, 2398, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src248 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,6,2,1,304795,35⟩

theorem cover248 : Cover (Triangular src248) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src249 : Request := ⟨⟨⟨1000,1395,315,12355⟩,31157463285760,107844841957⟩,10,2,1,304795,35⟩

theorem cover249 : Cover (Triangular src249) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src250 : Request := ⟨⟨⟨1450,2023,457,13899⟩,94890063298560,476245648464⟩,16,2,1,304795,35⟩

theorem cover250 : Cover (Triangular src250) 2411 2334 [2338, 2353, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src251 : Request := ⟨⟨⟨2100,2929,645,25043⟩,282396798484480,2049139102608⟩,32,2,1,304795,35⟩

theorem cover251 : Cover (Triangular src251) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src252 : Request := ⟨⟨⟨3950,5510,1244,40111⟩,1913299978158080,26129827888718⟩,65,2,1,304795,35⟩

theorem cover252 : Cover (Triangular src252) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src253 : Request := ⟨⟨⟨10000,13950,3070,115771⟩,30428373265940480,1051468979452278⟩,190,2,1,304795,35⟩

theorem cover253 : Cover (Triangular src253) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src254 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,0,2,1,304999,34⟩

theorem cover254 : Cover (Triangular src254) 2411 2334 [2351, 2408, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src255 : Request := ⟨⟨⟨690,963,212,6858⟩,10065769922560,24078187611⟩,1,2,1,304999,34⟩

theorem cover255 : Cover (Triangular src255) 2411 2334 [2351, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src256 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,2,2,1,304999,34⟩

theorem cover256 : Cover (Triangular src256) 2411 2334 [2351, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src257 : Request := ⟨⟨⟨825,1151,253,7715⟩,17161575202816,49010625289⟩,3,2,1,304999,34⟩

theorem cover257 : Cover (Triangular src257) 2411 2334 [2338, 2353, 2398, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src258 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,4,2,1,304999,34⟩

theorem cover258 : Cover (Triangular src258) 2411 2334 [2346, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src259 : Request := ⟨⟨⟨1000,1395,307,9763⟩,30557599170560,105715278267⟩,6,2,1,304999,34⟩

theorem cover259 : Cover (Triangular src259) 2411 2334 [2348, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src260 : Request := ⟨⟨⟨1000,1395,307,10983⟩,30557599170560,105715278267⟩,8,2,1,304999,34⟩

theorem cover260 : Cover (Triangular src260) 2411 2334 [2337, 2349, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src261 : Request := ⟨⟨⟨1450,2023,445,15636⟩,92998964346880,466511127281⟩,16,2,1,304999,34⟩

theorem cover261 : Cover (Triangular src261) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src262 : Request := ⟨⟨⟨2100,2930,662,19788⟩,288013660979200,2093261903519⟩,25,2,1,304999,34⟩

theorem cover262 : Cover (Triangular src262) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src263 : Request := ⟨⟨⟨3200,4464,982,40111⟩,997767489781760,11036007960531⟩,50,2,1,304999,34⟩

theorem cover263 : Cover (Triangular src263) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src264 : Request := ⟨⟨⟨8300,11579,2615,91474⟩,17745461310914560,509301798386539⟩,145,2,1,304999,34⟩

theorem cover264 : Cover (Triangular src264) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src265 : Request := ⟨⟨⟨690,963,212,6858⟩,10065769922560,24078187611⟩,0,2,1,305197,33⟩

theorem cover265 : Cover (Triangular src265) 2411 2334 [2355, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src266 : Request := ⟨⟨⟨690,963,212,7715⟩,10065769922560,24078187611⟩,1,2,1,305197,33⟩

theorem cover266 : Cover (Triangular src266) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src267 : Request := ⟨⟨⟨690,962,212,8679⟩,10065769922560,23997864317⟩,2,2,1,305197,33⟩

theorem cover267 : Cover (Triangular src267) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src268 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,3,2,1,305197,33⟩

theorem cover268 : Cover (Triangular src268) 2411 2334 [2346, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src269 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,4,2,1,305197,33⟩

theorem cover269 : Cover (Triangular src269) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src270 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,8,2,1,305197,33⟩

theorem cover270 : Cover (Triangular src270) 2411 2334 [2338, 2352, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical3. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src271 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,10,2,1,305197,33⟩

theorem cover271 : Cover (Triangular src271) 2411 2334 [2347, 2388, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src272 : Request := ⟨⟨⟨1450,2023,445,19788⟩,92998964346880,466511127281⟩,16,2,1,305197,33⟩

theorem cover272 : Cover (Triangular src272) 2411 2334 [2339, 2357, 2408, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src273 : Request := ⟨⟨⟨2100,2930,645,22261⟩,282396798484480,2051392203643⟩,25,2,1,305197,33⟩

theorem cover273 : Cover (Triangular src273) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src274 : Request := ⟨⟨⟨4800,6697,1474,50764⟩,3367547627110400,55891290082931⟩,65,2,1,305197,33⟩

theorem cover274 : Cover (Triangular src274) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src275 : Request := ⟨⟨⟨6900,9626,2118,81311⟩,9997036108906496,238415548481346⟩,110,2,1,305197,33⟩

theorem cover275 : Cover (Triangular src275) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src278 : Request := ⟨⟨⟨690,963,208,7715⟩,9921631092736,23724874690⟩,0,2,1,305390,32⟩

theorem cover278 : Cover (Triangular src278) 2411 2334 [2339, 2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src279 : Request := ⟨⟨⟨825,1151,260,7715⟩,17518948515840,50057971890⟩,1,2,1,305390,32⟩

theorem cover279 : Cover (Triangular src279) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src280 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,2,2,1,305390,32⟩

theorem cover280 : Cover (Triangular src280) 2411 2334 [2345, 2381, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src281 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,3,2,1,305390,32⟩

theorem cover281 : Cover (Triangular src281) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src282 : Request := ⟨⟨⟨1000,1395,307,9763⟩,30557599170560,105715278267⟩,4,2,1,305390,32⟩

theorem cover282 : Cover (Triangular src282) 2411 2334 [2339, 2357, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src283 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,6,2,1,305390,32⟩

theorem cover283 : Cover (Triangular src283) 2411 2334 [2344, 2377, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src284 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,10,2,1,305390,32⟩

theorem cover284 : Cover (Triangular src284) 2411 2334 [2337, 2349, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src285 : Request := ⟨⟨⟨2100,2930,645,28173⟩,282396798484480,2051392203643⟩,25,2,1,305390,32⟩

theorem cover285 : Cover (Triangular src285) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src286 : Request := ⟨⟨⟨4800,6697,1512,50764⟩,3433136573644800,57008284046562⟩,65,2,1,305390,32⟩

theorem cover286 : Cover (Triangular src286) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src287 : Request := ⟨⟨⟨6900,9626,2118,102908⟩,9997036108906496,238415548481346⟩,110,2,1,305390,32⟩

theorem cover287 : Cover (Triangular src287) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src288 : Request := ⟨⟨⟨10000,13952,3150,102908⟩,31027650042265600,1073212809809009⟩,145,2,1,305390,32⟩

theorem cover288 : Cover (Triangular src288) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src289 : Request := ⟨⟨⟨690,963,212,8679⟩,10065769922560,24078187611⟩,0,2,1,305576,31⟩

theorem cover289 : Cover (Triangular src289) 2411 2334 [2348, 2394, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src290 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,1,2,1,305576,31⟩

theorem cover290 : Cover (Triangular src290) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src291 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,2,2,1,305576,31⟩

theorem cover291 : Cover (Triangular src291) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src292 : Request := ⟨⟨⟨1000,1395,307,10983⟩,30557599170560,105715278267⟩,4,2,1,305576,31⟩

theorem cover292 : Cover (Triangular src292) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src293 : Request := ⟨⟨⟨1200,1674,368,12355⟩,52718727069696,218807905514⟩,6,2,1,305576,31⟩

theorem cover293 : Cover (Triangular src293) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src294 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,8,2,1,305576,31⟩

theorem cover294 : Cover (Triangular src294) 2411 2334 [2346, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src295 : Request := ⟨⟨⟨1450,2023,445,15636⟩,92998964346880,466511127281⟩,10,2,1,305576,31⟩

theorem cover295 : Cover (Triangular src295) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src296 : Request := ⟨⟨⟨1750,2441,551,19788⟩,166595992223744,1008217465165⟩,16,2,1,305576,31⟩

theorem cover296 : Cover (Triangular src296) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src297 : Request := ⟨⟨⟨3200,4464,1008,40111⟩,1017717693874176,11262426748352⟩,40,2,1,305576,31⟩

theorem cover297 : Cover (Triangular src297) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src298 : Request := ⟨⟨⟨10000,13952,3070,130242⟩,30428373265940480,1051954539834997⟩,145,2,1,305576,31⟩

theorem cover298 : Cover (Triangular src298) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src301 : Request := ⟨⟨⟨690,963,212,10983⟩,10065769922560,24078187611⟩,0,2,1,305757,30⟩

theorem cover301 : Cover (Triangular src301) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src302 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,1,2,1,305757,30⟩

theorem cover302 : Cover (Triangular src302) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src303 : Request := ⟨⟨⟨1000,1395,301,12355⟩,30103476895744,104105680031⟩,3,2,1,305757,30⟩

theorem cover303 : Cover (Triangular src303) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src304 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,4,2,1,305757,30⟩

theorem cover304 : Cover (Triangular src304) 2411 2334 [2347, 2388, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src305 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,6,2,1,305757,30⟩

theorem cover305 : Cover (Triangular src305) 2411 2334 [2339, 2357, 2409, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src306 : Request := ⟨⟨⟨1450,2023,445,17590⟩,92998964346880,466511127281⟩,10,2,1,305757,30⟩

theorem cover306 : Cover (Triangular src306) 2411 2334 [2338, 2353, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src307 : Request := ⟨⟨⟨1750,2441,537,25043⟩,163381988556800,988269431527⟩,16,2,1,305757,30⟩

theorem cover307 : Cover (Triangular src307) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src308 : Request := ⟨⟨⟨3200,4465,982,35655⟩,997767489781760,11043969901736⟩,32,2,1,305757,30⟩

theorem cover308 : Cover (Triangular src308) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src309 : Request := ⟨⟨⟨6900,9627,2118,81311⟩,9997036108906496,238495318333820⟩,85,2,1,305757,30⟩

theorem cover309 : Cover (Triangular src309) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical4. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src310 : Request := ⟨⟨⟨8300,11580,2548,115771⟩,17399709518790656,499263802703202⟩,110,2,1,305757,30⟩

theorem cover310 : Cover (Triangular src310) 2411 2334 [2343, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src311 : Request := ⟨⟨⟨10000,13952,3070,185441⟩,30428373265940480,1051954539834997⟩,145,2,1,305757,30⟩

theorem cover311 : Cover (Triangular src311) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src314 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,0,2,1,305932,29⟩

theorem cover314 : Cover (Triangular src314) 2411 2334 [2338, 2353, 2398, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src315 : Request := ⟨⟨⟨1000,1395,307,10983⟩,30557599170560,105715278267⟩,1,2,1,305932,29⟩

theorem cover315 : Cover (Triangular src315) 2411 2334 [2348, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src316 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,2,2,1,305932,29⟩

theorem cover316 : Cover (Triangular src316) 2411 2334 [2349, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src317 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,3,2,1,305932,29⟩

theorem cover317 : Cover (Triangular src317) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src318 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,4,2,1,305932,29⟩

theorem cover318 : Cover (Triangular src318) 2411 2334 [2345, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src319 : Request := ⟨⟨⟨1200,1674,368,17590⟩,52718727069696,218807905514⟩,6,2,1,305932,29⟩

theorem cover319 : Cover (Triangular src319) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src320 : Request := ⟨⟨⟨1450,2023,445,22261⟩,92998964346880,466511127281⟩,10,2,1,305932,29⟩

theorem cover320 : Cover (Triangular src320) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src321 : Request := ⟨⟨⟨2600,3628,798,35655⟩,535425056505856,4816500515660⟩,25,2,1,305932,29⟩

theorem cover321 : Cover (Triangular src321) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src322 : Request := ⟨⟨⟨5700,7953,1750,72277⟩,5637370734182400,111115710437454⟩,65,2,1,305932,29⟩

theorem cover322 : Cover (Triangular src322) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src323 : Request := ⟨⟨⟨8300,11580,2548,146522⟩,17399709518790656,499263802703202⟩,110,2,1,305932,29⟩

theorem cover323 : Cover (Triangular src323) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src324 : Request := ⟨⟨⟨10000,13953,3070,115771⟩,30428373265940480,1052197377228338⟩,110,2,1,305932,29⟩

theorem cover324 : Cover (Triangular src324) 2411 2334 [2343, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src325 : Request := ⟨⟨⟨825,1151,253,12355⟩,17161575202816,49010625289⟩,0,2,1,306100,28⟩

theorem cover325 : Cover (Triangular src325) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src326 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,1,2,1,306100,28⟩

theorem cover326 : Cover (Triangular src326) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src327 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,2,2,1,306100,28⟩

theorem cover327 : Cover (Triangular src327) 2411 2334 [2339, 2357, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src328 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,3,2,1,306100,28⟩

theorem cover328 : Cover (Triangular src328) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src329 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,4,2,1,306100,28⟩

theorem cover329 : Cover (Triangular src329) 2411 2334 [2339, 2356, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src330 : Request := ⟨⟨⟨1450,2023,445,17590⟩,92998964346880,466511127281⟩,6,2,1,306100,28⟩

theorem cover330 : Cover (Triangular src330) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src331 : Request := ⟨⟨⟨1750,2442,537,22261⟩,163381988556800,989573241440⟩,10,2,1,306100,28⟩

theorem cover331 : Cover (Triangular src331) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src332 : Request := ⟨⟨⟨2100,2930,645,31694⟩,282396798484480,2051392203643⟩,16,2,1,306100,28⟩

theorem cover332 : Cover (Triangular src332) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src333 : Request := ⟨⟨⟨3950,5511,1213,57109⟩,1877062482395136,25637257621145⟩,40,2,1,306100,28⟩

theorem cover333 : Cover (Triangular src333) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src334 : Request := ⟨⟨⟨5700,7953,1750,102908⟩,5637370734182400,111115710437454⟩,65,2,1,306100,28⟩

theorem cover334 : Cover (Triangular src334) 2411 2334 [2339, 2355, 2399, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src335 : Request := ⟨⟨⟨10000,13953,3070,130242⟩,30428373265940480,1052197377228338⟩,110,2,1,306100,28⟩

theorem cover335 : Cover (Triangular src335) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src336 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,0,2,1,306263,27⟩

theorem cover336 : Cover (Triangular src336) 2411 2334 [2338, 2352, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src337 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,1,2,1,306263,27⟩

theorem cover337 : Cover (Triangular src337) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src338 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,2,2,1,306263,27⟩

theorem cover338 : Cover (Triangular src338) 2411 2334 [2346, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src339 : Request := ⟨⟨⟨1200,1674,368,17590⟩,52718727069696,218807905514⟩,3,2,1,306263,27⟩

theorem cover339 : Cover (Triangular src339) 2411 2334 [2344, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src340 : Request := ⟨⟨⟨1200,1674,368,19788⟩,52718727069696,218807905514⟩,4,2,1,306263,27⟩

theorem cover340 : Cover (Triangular src340) 2411 2334 [2338, 2353, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src341 : Request := ⟨⟨⟨1450,2023,445,22261⟩,92998964346880,466511127281⟩,6,2,1,306263,27⟩

theorem cover341 : Cover (Triangular src341) 2411 2334 [2345, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src342 : Request := ⟨⟨⟨1750,2442,537,28173⟩,163381988556800,989573241440⟩,10,2,1,306263,27⟩

theorem cover342 : Cover (Triangular src342) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src343 : Request := ⟨⟨⟨2600,3628,798,40111⟩,535425056505856,4816500515660⟩,20,2,1,306263,27⟩

theorem cover343 : Cover (Triangular src343) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src344 : Request := ⟨⟨⟨3950,5512,1213,50764⟩,1877062482395136,25652240151764⟩,32,2,1,306263,27⟩

theorem cover344 : Cover (Triangular src344) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src345 : Request := ⟨⟨⟨6900,9628,2118,91474⟩,9997036108906496,238575106344005⟩,65,2,1,306263,27⟩

theorem cover345 : Cover (Triangular src345) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src346 : Request := ⟨⟨⟨10000,13953,3070,164837⟩,30428373265940480,1052197377228338⟩,110,2,1,306263,27⟩

theorem cover346 : Cover (Triangular src346) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical6. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src384 : Request := ⟨⟨⟨1750,2442,527,35655⟩,161065121873920,975196209190⟩,4,2,1,306855,23⟩

theorem cover384 : Cover (Triangular src384) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src385 : Request := ⟨⟨⟨2100,2930,632,40111⟩,278060332482560,2019119590628⟩,6,2,1,306855,23⟩

theorem cover385 : Cover (Triangular src385) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src386 : Request := ⟨⟨⟨2100,2930,645,45124⟩,282396798484480,2051392203643⟩,8,2,1,306855,23⟩

theorem cover386 : Cover (Triangular src386) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src387 : Request := ⟨⟨⟨2600,3628,798,57109⟩,535425056505856,4816500515660⟩,13,2,1,306855,23⟩

theorem cover387 : Cover (Triangular src387) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src388 : Request := ⟨⟨⟨4800,6698,1474,102908⟩,3367547627110400,55918169002031⟩,32,2,1,306855,23⟩

theorem cover388 : Cover (Triangular src388) 2411 2334 [2338, 2351, 2387, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src389 : Request := ⟨⟨⟨6900,9628,2077,422931⟩,9849424459857920,234966243278304⟩,65,2,1,306855,23⟩

theorem cover389 : Cover (Triangular src389) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src390 : Request := ⟨⟨⟨10000,13955,3070,164837⟩,30428373265940480,1052683166434338⟩,65,2,1,306855,23⟩

theorem cover390 : Cover (Triangular src390) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src391 : Request := ⟨⟨⟨8300,11581,2498,3000000⟩,17139238515245056,491743896877039⟩,85,2,1,306855,23⟩

theorem cover391 : Cover (Triangular src391) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src392 : Request := ⟨⟨⟨1200,1674,361,31694⟩,51955677528064,215563369662⟩,0,2,1,306989,22⟩

theorem cover392 : Cover (Triangular src392) 2411 2334 [2338, 2352, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src393 : Request := ⟨⟨⟨1450,2023,445,31694⟩,92998964346880,466511127281⟩,1,2,1,306989,22⟩

theorem cover393 : Cover (Triangular src393) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src394 : Request := ⟨⟨⟨1450,2023,445,35655⟩,92998964346880,466511127281⟩,2,2,1,306989,22⟩

theorem cover394 : Cover (Triangular src394) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src395 : Request := ⟨⟨⟨1750,2442,537,40111⟩,163381988556800,989573241440⟩,4,2,1,306989,22⟩

theorem cover395 : Cover (Triangular src395) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src396 : Request := ⟨⟨⟨2100,2930,632,45124⟩,278060332482560,2019119590628⟩,6,2,1,306989,22⟩

theorem cover396 : Cover (Triangular src396) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src397 : Request := ⟨⟨⟨2600,3628,783,57109⟩,527755772952576,4745819470168⟩,10,2,1,306989,22⟩

theorem cover397 : Cover (Triangular src397) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src398 : Request := ⟨⟨⟨3950,5512,1213,81311⟩,1877062482395136,25652240151764⟩,20,2,1,306989,22⟩

theorem cover398 : Cover (Triangular src398) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src399 : Request := ⟨⟨⟨6900,9628,2077,185441⟩,9849424459857920,234966243278304⟩,50,2,1,306989,22⟩

theorem cover399 : Cover (Triangular src399) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src400 : Request := ⟨⟨⟨6900,9628,2077,602179⟩,9849424459857920,234966243278304⟩,65,2,1,306989,22⟩

theorem cover400 : Cover (Triangular src400) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src401 : Request := ⟨⟨⟨8300,11582,2548,234698⟩,17399709518790656,499541547131788⟩,65,2,1,306989,22⟩

theorem cover401 : Cover (Triangular src401) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src402 : Request := ⟨⟨⟨10000,13955,3010,208621⟩,29974681586237440,1036603432174989⟩,65,2,1,306989,22⟩

theorem cover402 : Cover (Triangular src402) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src403 : Request := ⟨⟨⟨1750,2442,537,31694⟩,163381988556800,989573241440⟩,0,2,1,307116,21⟩

theorem cover403 : Cover (Triangular src403) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src404 : Request := ⟨⟨⟨1750,2442,527,35655⟩,161065121873920,975196209190⟩,1,2,1,307116,21⟩

theorem cover404 : Cover (Triangular src404) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src405 : Request := ⟨⟨⟨1750,2442,527,40111⟩,161065121873920,975196209190⟩,2,2,1,307116,21⟩

theorem cover405 : Cover (Triangular src405) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src406 : Request := ⟨⟨⟨1750,2442,527,50764⟩,161065121873920,975196209190⟩,4,2,1,307116,21⟩

theorem cover406 : Cover (Triangular src406) 2411 2334 [2338, 2353, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src407 : Request := ⟨⟨⟨2100,2930,632,45124⟩,278060332482560,2019119590628⟩,4,2,1,307116,21⟩

theorem cover407 : Cover (Triangular src407) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src408 : Request := ⟨⟨⟨2600,3628,798,57109⟩,535425056505856,4816500515660⟩,8,2,1,307116,21⟩

theorem cover408 : Cover (Triangular src408) 2411 2334 [2337, 2349, 2382, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src409 : Request := ⟨⟨⟨3200,4465,963,91474⟩,983050615259136,10877088344236⟩,16,2,1,307116,21⟩

theorem cover409 : Cover (Triangular src409) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src410 : Request := ⟨⟨⟨5700,7954,1750,130242⟩,5637370734182400,111160708353364⟩,32,2,1,307116,21⟩

theorem cover410 : Cover (Triangular src410) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src411 : Request := ⟨⟨⟨4800,6698,1445,375939⟩,3317023033262080,55058665830093⟩,40,2,1,307116,21⟩

theorem cover411 : Cover (Triangular src411) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src412 : Request := ⟨⟨⟨6900,9628,2077,857398⟩,9849424459857920,234966243278304⟩,65,2,1,307116,21⟩

theorem cover412 : Cover (Triangular src412) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src413 : Request := ⟨⟨⟨10000,13955,3070,234698⟩,30428373265940480,1052683166434338⟩,65,2,1,307116,21⟩

theorem cover413 : Cover (Triangular src413) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src414 : Request := ⟨⟨⟨1450,2023,436,40111⟩,91566841790464,459151377566⟩,0,2,1,307237,20⟩

theorem cover414 : Cover (Triangular src414) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src415 : Request := ⟨⟨⟨1450,2023,436,45124⟩,91566841790464,459151377566⟩,1,2,1,307237,20⟩

theorem cover415 : Cover (Triangular src415) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src416 : Request := ⟨⟨⟨1750,2442,537,45124⟩,163381988556800,989573241440⟩,2,2,1,307237,20⟩

theorem cover416 : Cover (Triangular src416) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src417 : Request := ⟨⟨⟨1750,2442,527,50764⟩,161065121873920,975196209190⟩,3,2,1,307237,20⟩

theorem cover417 : Cover (Triangular src417) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src418 : Request := ⟨⟨⟨2100,2930,632,64247⟩,278060332482560,2019119590628⟩,6,2,1,307237,20⟩

theorem cover418 : Cover (Triangular src418) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinPhysical24_75663dcc90a9706a

-- merge9 module CP_EarlyJoinRescuePlans5
section Merged_CP_EarlyJoinRescuePlans5

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.CubicSingletons36
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,40⟩
  bank i := ![bank134 4282, bank143 4282, bank143 4817, bank155 5419, bank157 5419, bank193 7715, bank204 10983, bank228 12355, bank243 22261, bank338 64247, bank352 91474] i
  reserve i := ![0, 1, 2, 3, 4, 8, 13, 20, 40, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 40

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank134 4282
    · exact Checkpoint.EarlyJoinRanks.rank143 4282
    · exact Checkpoint.EarlyJoinRanks.rank143 4817
    · exact Checkpoint.EarlyJoinRanks.rank155 5419
    · exact Checkpoint.EarlyJoinRanks.rank157 5419
    · exact Checkpoint.EarlyJoinRanks.rank193 7715
    · exact Checkpoint.EarlyJoinRanks.rank204 10983
    · exact Checkpoint.EarlyJoinRanks.rank228 12355
    · exact Checkpoint.EarlyJoinRanks.rank243 22261
    · exact Checkpoint.EarlyJoinRanks.rank338 64247
    · exact Checkpoint.EarlyJoinRanks.rank352 91474
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1110⟩
    · exact ⟨_, cover1111⟩
    · exact ⟨_, cover1112⟩
    · exact ⟨_, cover1113⟩
    · exact ⟨_, cover1114⟩
    · exact ⟨_, cover1115⟩
    · exact ⟨_, cover1116⟩
    · exact ⟨_, cover1117⟩
    · exact ⟨_, cover1118⟩
    · exact ⟨_, cover1121⟩
    · exact ⟨_, cover1122⟩

def price : EarlyPrice := ⟨3, 40, 10, 65/100, 60/100, ![1424406966436, 187214713668, 33852906236, 1692661182], 874334085519052⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons36


namespace Lower6960.EarlyJoinRescueData.CubicSingletons4
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,8⟩
  bank i := ![bank220 50764, bank227 50764, bank227 57109, bank227 72277, bank252 91474, bank270 115771, bank315 185441, bank266 375939, bank359 334168, bank384 422931] i
  reserve i := ![0, 1, 2, 4, 10, 16, 32, 32, 65, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 8

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank220 50764
    · exact Checkpoint.EarlyJoinRanks.rank227 50764
    · exact Checkpoint.EarlyJoinRanks.rank227 57109
    · exact Checkpoint.EarlyJoinRanks.rank227 72277
    · exact Checkpoint.EarlyJoinRanks.rank252 91474
    · exact Checkpoint.EarlyJoinRanks.rank270 115771
    · exact Checkpoint.EarlyJoinRanks.rank315 185441
    · exact Checkpoint.EarlyJoinRanks.rank266 375939
    · exact Checkpoint.EarlyJoinRanks.rank359 334168
    · exact Checkpoint.EarlyJoinRanks.rank384 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover707⟩
    · exact ⟨_, cover708⟩
    · exact ⟨_, cover709⟩
    · exact ⟨_, cover710⟩
    · exact ⟨_, cover711⟩
    · exact ⟨_, cover712⟩
    · exact ⟨_, cover714⟩
    · exact ⟨_, cover713⟩
    · exact ⟨_, cover715⟩
    · exact ⟨_, cover716⟩

def price : EarlyPrice := ⟨3, 8, 9, 95/100, 80/100, ![1317153468126, 363374518707, 9374181460, 2343564930], 8779965458395233⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons4


namespace Lower6960.EarlyJoinRescueData.CubicSingletons5
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,9⟩
  bank i := ![bank221 45124, bank221 50764, bank221 57109, bank227 64247, bank236 72277, bank245 91474, bank269 115771, bank315 146522, bank332 208621, bank328 535271, bank382 535271] i
  reserve i := ![0, 1, 2, 4, 6, 10, 16, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 9

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 45124
    · exact Checkpoint.EarlyJoinRanks.rank221 50764
    · exact Checkpoint.EarlyJoinRanks.rank221 57109
    · exact Checkpoint.EarlyJoinRanks.rank227 64247
    · exact Checkpoint.EarlyJoinRanks.rank236 72277
    · exact Checkpoint.EarlyJoinRanks.rank245 91474
    · exact Checkpoint.EarlyJoinRanks.rank269 115771
    · exact Checkpoint.EarlyJoinRanks.rank315 146522
    · exact Checkpoint.EarlyJoinRanks.rank332 208621
    · exact Checkpoint.EarlyJoinRanks.rank328 535271
    · exact Checkpoint.EarlyJoinRanks.rank382 535271
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover717⟩
    · exact ⟨_, cover718⟩
    · exact ⟨_, cover719⟩
    · exact ⟨_, cover720⟩
    · exact ⟨_, cover721⟩
    · exact ⟨_, cover722⟩
    · exact ⟨_, cover723⟩
    · exact ⟨_, cover725⟩
    · exact ⟨_, cover727⟩
    · exact ⟨_, cover728⟩
    · exact ⟨_, cover729⟩

def price : EarlyPrice := ⟨3, 9, 10, 95/100, 80/100, ![1875396351169, 455098575280, 10545953390, 2343564930], 8365186230581416⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons5


namespace Lower6960.EarlyJoinRescueData.CubicSingletons6
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,10⟩
  bank i := ![bank220 45124, bank227 45124, bank227 50764, bank236 57109, bank245 72277, bank270 102908, bank332 164837, bank359 297039, bank342 857398, bank384 375939] i
  reserve i := ![0, 1, 2, 4, 8, 16, 32, 65, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 10

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank220 45124
    · exact Checkpoint.EarlyJoinRanks.rank227 45124
    · exact Checkpoint.EarlyJoinRanks.rank227 50764
    · exact Checkpoint.EarlyJoinRanks.rank236 57109
    · exact Checkpoint.EarlyJoinRanks.rank245 72277
    · exact Checkpoint.EarlyJoinRanks.rank270 102908
    · exact Checkpoint.EarlyJoinRanks.rank332 164837
    · exact Checkpoint.EarlyJoinRanks.rank359 297039
    · exact Checkpoint.EarlyJoinRanks.rank342 857398
    · exact Checkpoint.EarlyJoinRanks.rank384 375939
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover730⟩
    · exact ⟨_, cover731⟩
    · exact ⟨_, cover732⟩
    · exact ⟨_, cover733⟩
    · exact ⟨_, cover734⟩
    · exact ⟨_, cover735⟩
    · exact ⟨_, cover736⟩
    · exact ⟨_, cover737⟩
    · exact ⟨_, cover738⟩
    · exact ⟨_, cover739⟩

def price : EarlyPrice := ⟨3, 10, 9, 95/100, 80/100, ![3337792110936, 691840404966, 11717725320, 2343564930], 9784442671091593⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons6


namespace Lower6960.EarlyJoinRescueData.CubicSingletons7
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,11⟩
  bank i := ![bank221 40111, bank221 45124, bank221 50764, bank227 57109, bank245 81311, bank270 102908, bank315 130242, bank332 185441, bank382 475797, bank342 857398, bank355 1545055] i
  reserve i := ![0, 1, 2, 4, 10, 16, 25, 40, 110, 85, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 11

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 40111
    · exact Checkpoint.EarlyJoinRanks.rank221 45124
    · exact Checkpoint.EarlyJoinRanks.rank221 50764
    · exact Checkpoint.EarlyJoinRanks.rank227 57109
    · exact Checkpoint.EarlyJoinRanks.rank245 81311
    · exact Checkpoint.EarlyJoinRanks.rank270 102908
    · exact Checkpoint.EarlyJoinRanks.rank315 130242
    · exact Checkpoint.EarlyJoinRanks.rank332 185441
    · exact Checkpoint.EarlyJoinRanks.rank382 475797
    · exact Checkpoint.EarlyJoinRanks.rank342 857398
    · exact Checkpoint.EarlyJoinRanks.rank355 1545055
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover740⟩
    · exact ⟨_, cover741⟩
    · exact ⟨_, cover742⟩
    · exact ⟨_, cover743⟩
    · exact ⟨_, cover744⟩
    · exact ⟨_, cover745⟩
    · exact ⟨_, cover746⟩
    · exact ⟨_, cover747⟩
    · exact ⟨_, cover750⟩
    · exact ⟨_, cover748⟩
    · exact ⟨_, cover749⟩

def price : EarlyPrice := ⟨3, 11, 10, 95/100, 80/100, ![6616273147375, 1235295524140, 12889497250, 2343564930], 11778110211760103⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons7


namespace Lower6960.EarlyJoinRescueData.CubicSingletons8
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,12⟩
  bank i := ![bank220 40111, bank227 40111, bank227 45124, bank227 57109, bank236 72277, bank252 72277, bank270 91474, bank316 146522, bank359 264035, bank342 762132, bank384 334168] i
  reserve i := ![0, 1, 2, 4, 8, 10, 16, 32, 65, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 12

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank220 40111
    · exact Checkpoint.EarlyJoinRanks.rank227 40111
    · exact Checkpoint.EarlyJoinRanks.rank227 45124
    · exact Checkpoint.EarlyJoinRanks.rank227 57109
    · exact Checkpoint.EarlyJoinRanks.rank236 72277
    · exact Checkpoint.EarlyJoinRanks.rank252 72277
    · exact Checkpoint.EarlyJoinRanks.rank270 91474
    · exact Checkpoint.EarlyJoinRanks.rank316 146522
    · exact Checkpoint.EarlyJoinRanks.rank359 264035
    · exact Checkpoint.EarlyJoinRanks.rank342 762132
    · exact Checkpoint.EarlyJoinRanks.rank384 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover751⟩
    · exact ⟨_, cover752⟩
    · exact ⟨_, cover753⟩
    · exact ⟨_, cover754⟩
    · exact ⟨_, cover755⟩
    · exact ⟨_, cover756⟩
    · exact ⟨_, cover757⟩
    · exact ⟨_, cover758⟩
    · exact ⟨_, cover759⟩
    · exact ⟨_, cover760⟩
    · exact ⟨_, cover761⟩

def price : EarlyPrice := ⟨3, 12, 10, 90/100, 80/100, ![3560312594244, 622522220288, 14061266170, 2343564930], 8471424847118797⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons8

end Merged_CP_EarlyJoinRescuePlans5

-- merge9 module CP_EarlyJoinRescuePlans6
section Merged_CP_EarlyJoinRescuePlans6

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.CubicSingletons9
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,13⟩
  bank i := ![bank221 35655, bank221 40111, bank228 40111, bank227 45124, bank236 57109, bank245 72277, bank270 102908, bank303 164837, bank332 164837, bank342 762132, bank382 422931] i
  reserve i := ![0, 1, 2, 3, 6, 10, 20, 32, 40, 85, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 13

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 35655
    · exact Checkpoint.EarlyJoinRanks.rank221 40111
    · exact Checkpoint.EarlyJoinRanks.rank228 40111
    · exact Checkpoint.EarlyJoinRanks.rank227 45124
    · exact Checkpoint.EarlyJoinRanks.rank236 57109
    · exact Checkpoint.EarlyJoinRanks.rank245 72277
    · exact Checkpoint.EarlyJoinRanks.rank270 102908
    · exact Checkpoint.EarlyJoinRanks.rank303 164837
    · exact Checkpoint.EarlyJoinRanks.rank332 164837
    · exact Checkpoint.EarlyJoinRanks.rank342 762132
    · exact Checkpoint.EarlyJoinRanks.rank382 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover762⟩
    · exact ⟨_, cover763⟩
    · exact ⟨_, cover764⟩
    · exact ⟨_, cover765⟩
    · exact ⟨_, cover766⟩
    · exact ⟨_, cover767⟩
    · exact ⟨_, cover768⟩
    · exact ⟨_, cover772⟩
    · exact ⟨_, cover774⟩
    · exact ⟨_, cover775⟩
    · exact ⟨_, cover776⟩

def price : EarlyPrice := ⟨3, 13, 10, 90/100, 80/100, ![3857005246920, 624949851436, 15233038100, 2343564930], 7845630301193808⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons9


namespace Lower6960.EarlyJoinRescueData.HighQuadraticUpper0
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,50⟩
  bank i := ![bank134 4817, bank142 4817, bank143 5419, bank156 5419, bank156 6096, bank193 8679, bank222 12355, bank233 13899, bank249 19788, bank324 50764, bank376 102908] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 25, 40, 110, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 296085
  seedFloor := 41

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank134 4817
    · exact Checkpoint.EarlyJoinRanks.rank142 4817
    · exact Checkpoint.EarlyJoinRanks.rank143 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 6096
    · exact Checkpoint.EarlyJoinRanks.rank193 8679
    · exact Checkpoint.EarlyJoinRanks.rank222 12355
    · exact Checkpoint.EarlyJoinRanks.rank233 13899
    · exact Checkpoint.EarlyJoinRanks.rank249 19788
    · exact Checkpoint.EarlyJoinRanks.rank324 50764
    · exact Checkpoint.EarlyJoinRanks.rank376 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover145⟩
    · exact ⟨_, cover146⟩
    · exact ⟨_, cover147⟩
    · exact ⟨_, cover148⟩
    · exact ⟨_, cover149⟩
    · exact ⟨_, cover150⟩
    · exact ⟨_, cover151⟩
    · exact ⟨_, cover152⟩
    · exact ⟨_, cover153⟩
    · exact ⟨_, cover154⟩
    · exact ⟨_, cover155⟩

def price : EarlyPrice := ⟨2, 50, 10, 65/100, 60/100, ![2003067276028, 250241277918, 61313619150, 1226295000], 1200506284143853⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HighQuadraticUpper0


namespace Lower6960.EarlyJoinRescueData.HighQuadraticUpper1
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,56⟩
  bank i := ![bank101 3008, bank134 3384, bank133 3807, bank134 4282, bank142 4282, bank142 5419, bank156 5419, bank194 6858, bank219 10983, bank248 25043, bank336 64247] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 13, 25, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 292947
  seedFloor := 51

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank101 3008
    · exact Checkpoint.EarlyJoinRanks.rank134 3384
    · exact Checkpoint.EarlyJoinRanks.rank133 3807
    · exact Checkpoint.EarlyJoinRanks.rank134 4282
    · exact Checkpoint.EarlyJoinRanks.rank142 4282
    · exact Checkpoint.EarlyJoinRanks.rank142 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 5419
    · exact Checkpoint.EarlyJoinRanks.rank194 6858
    · exact Checkpoint.EarlyJoinRanks.rank219 10983
    · exact Checkpoint.EarlyJoinRanks.rank248 25043
    · exact Checkpoint.EarlyJoinRanks.rank336 64247
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover128⟩
    · exact ⟨_, cover129⟩
    · exact ⟨_, cover130⟩
    · exact ⟨_, cover131⟩
    · exact ⟨_, cover132⟩
    · exact ⟨_, cover133⟩
    · exact ⟨_, cover134⟩
    · exact ⟨_, cover135⟩
    · exact ⟨_, cover136⟩
    · exact ⟨_, cover137⟩
    · exact ⟨_, cover138⟩

def price : EarlyPrice := ⟨2, 56, 10, 60/100, 50/100, ![1400610170306, 160130223904, 38150696500, 681275000], 694672994440482⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HighQuadraticUpper1


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases0
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,1⟩
  bank i := ![bank221 64247, bank221 72277, bank220 91474, bank226 102908, bank236 102908, bank245 130242, bank245 115771, bank252 146522, bank303 185441, bank345 375939] i
  reserve i := ![0, 1, 2, 4, 6, 10, 8, 13, 20, 50] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 1

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 64247
    · exact Checkpoint.EarlyJoinRanks.rank221 72277
    · exact Checkpoint.EarlyJoinRanks.rank220 91474
    · exact Checkpoint.EarlyJoinRanks.rank226 102908
    · exact Checkpoint.EarlyJoinRanks.rank236 102908
    · exact Checkpoint.EarlyJoinRanks.rank245 130242
    · exact Checkpoint.EarlyJoinRanks.rank245 115771
    · exact Checkpoint.EarlyJoinRanks.rank252 146522
    · exact Checkpoint.EarlyJoinRanks.rank303 185441
    · exact Checkpoint.EarlyJoinRanks.rank345 375939
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover640⟩
    · exact ⟨_, cover641⟩
    · exact ⟨_, cover642⟩
    · exact ⟨_, cover643⟩
    · exact ⟨_, cover644⟩
    · exact ⟨_, cover646⟩
    · exact ⟨_, cover645⟩
    · exact ⟨_, cover647⟩
    · exact ⟨_, cover648⟩
    · exact ⟨_, cover651⟩

def price : EarlyPrice := ⟨3, 1, 9, 100/100, 80/100, ![146351924883, 295131519216, 668033652, 1336065588], 10482334019477994⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases0


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases1
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,3⟩
  bank i := ![bank220 64247, bank221 72277, bank221 81311, bank227 91474, bank245 130242, bank236 102908, bank251 146522, bank270 185441, bank303 208621, bank332 297039, bank382 762132] i
  reserve i := ![0, 1, 2, 4, 10, 6, 13, 20, 25, 40, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 2

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank220 64247
    · exact Checkpoint.EarlyJoinRanks.rank221 72277
    · exact Checkpoint.EarlyJoinRanks.rank221 81311
    · exact Checkpoint.EarlyJoinRanks.rank227 91474
    · exact Checkpoint.EarlyJoinRanks.rank245 130242
    · exact Checkpoint.EarlyJoinRanks.rank236 102908
    · exact Checkpoint.EarlyJoinRanks.rank251 146522
    · exact Checkpoint.EarlyJoinRanks.rank270 185441
    · exact Checkpoint.EarlyJoinRanks.rank303 208621
    · exact Checkpoint.EarlyJoinRanks.rank332 297039
    · exact Checkpoint.EarlyJoinRanks.rank382 762132
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover652⟩
    · exact ⟨_, cover653⟩
    · exact ⟨_, cover654⟩
    · exact ⟨_, cover655⟩
    · exact ⟨_, cover657⟩
    · exact ⟨_, cover656⟩
    · exact ⟨_, cover658⟩
    · exact ⟨_, cover659⟩
    · exact ⟨_, cover661⟩
    · exact ⟨_, cover663⟩
    · exact ⟨_, cover664⟩

def price : EarlyPrice := ⟨3, 3, 10, 95/100, 80/100, ![890081006556, 606170783945, 3515327830, 2343564930], 13258384564805745⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases1


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases10
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,5,1,15⟩
  bank i := ![bank134 9763, bank141 10983, bank141 13899, bank193 17590, bank224 35655, bank249 45124, bank262 164837, bank375 234698, bank319 857398, bank375 234698] i
  reserve i := ![0, 1, 3, 8, 25, 40, 85, 245, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643299
  seedFloor := 9

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank134 9763
    · exact Checkpoint.EarlyJoinRanks.rank141 10983
    · exact Checkpoint.EarlyJoinRanks.rank141 13899
    · exact Checkpoint.EarlyJoinRanks.rank193 17590
    · exact Checkpoint.EarlyJoinRanks.rank224 35655
    · exact Checkpoint.EarlyJoinRanks.rank249 45124
    · exact Checkpoint.EarlyJoinRanks.rank262 164837
    · exact Checkpoint.EarlyJoinRanks.rank375 234698
    · exact Checkpoint.EarlyJoinRanks.rank319 857398
    · exact Checkpoint.EarlyJoinRanks.rank375 234698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1465⟩
    · exact ⟨_, cover1466⟩
    · exact ⟨_, cover1467⟩
    · exact ⟨_, cover1468⟩
    · exact ⟨_, cover1469⟩
    · exact ⟨_, cover1470⟩
    · exact ⟨_, cover1473⟩
    · exact ⟨_, cover1475⟩
    · exact ⟨_, cover1474⟩
    · exact ⟨_, cover1475⟩

def price : EarlyPrice := ⟨5, 15, 9, 85/100, 70/100, ![5006686451608, 1365591271172, 17926945720, 4780536460], 2976797720622470⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases10

end Merged_CP_EarlyJoinRescuePlans6

-- merge9 module CP_EarlyJoinCases5
section Merged_CP_EarlyJoinCases5

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons8
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4961,132,4305,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons8.plan Lower6960.EarlyJoinRescueData.CubicSingletons8.plan Lower6960.EarlyJoinRescueData.CubicSingletons8.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 12 12 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons8.plan, Lower6960.EarlyJoinMainCases.CubicSingletons8.price, Lower6960.EarlyJoinMainCases.CubicSingletons8.valid, Lower6960.EarlyJoinMainCases.CubicSingletons8.priced, Lower6960.EarlyJoinMainCases.CubicSingletons8.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons8.plan, Lower6960.EarlyJoinRescueData.CubicSingletons8.price, Lower6960.EarlyJoinRescueData.CubicSingletons8.sources, Lower6960.EarlyJoinRescueData.CubicSingletons8.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 224919264845206166 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons8

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons9
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4928,132,4162,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons9.plan Lower6960.EarlyJoinRescueData.CubicSingletons9.plan Lower6960.EarlyJoinRescueData.CubicSingletons9.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 13 13 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons9.plan, Lower6960.EarlyJoinMainCases.CubicSingletons9.price, Lower6960.EarlyJoinMainCases.CubicSingletons9.valid, Lower6960.EarlyJoinMainCases.CubicSingletons9.priced, Lower6960.EarlyJoinMainCases.CubicSingletons9.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons9.plan, Lower6960.EarlyJoinRescueData.CubicSingletons9.price, Lower6960.EarlyJoinRescueData.CubicSingletons9.sources, Lower6960.EarlyJoinRescueData.CubicSingletons9.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 225306472731941572 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons9

namespace Lower6960.EarlyJoinPrefix.NearSavedHighQuadraticUpper0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4203,69,1058,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HighQuadraticUpper0.plan Lower6960.EarlyJoinRescueData.HighQuadraticUpper0.plan Lower6960.EarlyJoinRescueData.HighQuadraticUpper0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 41 50 296085 :=
  ⟨Lower6960.EarlyJoinMainCases.HighQuadraticUpper0.plan, Lower6960.EarlyJoinMainCases.HighQuadraticUpper0.price, Lower6960.EarlyJoinMainCases.HighQuadraticUpper0.valid, Lower6960.EarlyJoinMainCases.HighQuadraticUpper0.priced, Lower6960.EarlyJoinMainCases.HighQuadraticUpper0.sources,
   Lower6960.EarlyJoinRescueData.HighQuadraticUpper0.plan, Lower6960.EarlyJoinRescueData.HighQuadraticUpper0.price, Lower6960.EarlyJoinRescueData.HighQuadraticUpper0.sources, Lower6960.EarlyJoinRescueData.HighQuadraticUpper0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 204075617653959107 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHighQuadraticUpper0

namespace Lower6960.EarlyJoinPrefix.NearSavedHighQuadraticUpper1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,3998,50,849,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HighQuadraticUpper1.plan Lower6960.EarlyJoinRescueData.HighQuadraticUpper1.plan Lower6960.EarlyJoinRescueData.HighQuadraticUpper1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 51 56 292947 :=
  ⟨Lower6960.EarlyJoinMainCases.HighQuadraticUpper1.plan, Lower6960.EarlyJoinMainCases.HighQuadraticUpper1.price, Lower6960.EarlyJoinMainCases.HighQuadraticUpper1.valid, Lower6960.EarlyJoinMainCases.HighQuadraticUpper1.priced, Lower6960.EarlyJoinMainCases.HighQuadraticUpper1.sources,
   Lower6960.EarlyJoinRescueData.HighQuadraticUpper1.plan, Lower6960.EarlyJoinRescueData.HighQuadraticUpper1.price, Lower6960.EarlyJoinRescueData.HighQuadraticUpper1.sources, Lower6960.EarlyJoinRescueData.HighQuadraticUpper1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 192453735092208027 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHighQuadraticUpper1

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5422,223,7405,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases0.plan Lower6960.EarlyJoinRescueData.HigherHelperCases0.plan Lower6960.EarlyJoinRescueData.HigherHelperCases0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 1 1 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases0.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases0.price, Lower6960.EarlyJoinMainCases.HigherHelperCases0.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases0.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases0.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases0.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases0.price, Lower6960.EarlyJoinRescueData.HigherHelperCases0.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 214677882794035408 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases0

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5386,179,6947,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases1.plan Lower6960.EarlyJoinRescueData.HigherHelperCases1.plan Lower6960.EarlyJoinRescueData.HigherHelperCases1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 2 3 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases1.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases1.price, Lower6960.EarlyJoinMainCases.HigherHelperCases1.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases1.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases1.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases1.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases1.price, Lower6960.EarlyJoinRescueData.HigherHelperCases1.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 222378604269751082 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases1

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases10
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4774,65,1141,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases10.plan Lower6960.EarlyJoinRescueData.HigherHelperCases10.plan Lower6960.EarlyJoinRescueData.HigherHelperCases10.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 9 15 643299 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases10.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases10.price, Lower6960.EarlyJoinMainCases.HigherHelperCases10.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases10.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases10.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases10.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases10.price, Lower6960.EarlyJoinRescueData.HigherHelperCases10.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases10.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 207494758035842764 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases10

end Merged_CP_EarlyJoinCases5

-- merge9 module CP_Batch_EarlyJoinMainPlans15_34767b21ad4cb290
section Merged_CP_Batch_EarlyJoinMainPlans15_34767b21ad4cb290

/- Transported from Checkpoint.EarlyJoinMainPlans15. -/
section PackedOriginalSource











set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons12
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 5, 6, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 31 305576 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5803, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1175⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinFreeRows.free_11_57_2831
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_17_96_3290
    · exact Checkpoint.EarlyJoinFreeRows.free_23_92_5432
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [313937884, 313265142, 313710176, 313808975, 313388005, 313758981, 145473979, 145491475, 145452398, 103842298, 104728046, 73708983, 75679515, 80938548, 92327083, 92591054, 119098358, 166128770, 229320144], [1119330, 1122772, 1120495, 1119989, 1122144, 1120245, 2650656, 2650272, 2651129, 3793534, 3762069, 5432830, 5285736, 4927608, 4299170, 4285855, 3289618, 2299351, 1618671],
  ![121727718838080, 1612073016576, 206388129600, 5114599770], 168661375640491929⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 8, 8, 8, 11, 10, 15, 14, 13, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons12


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons13
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 32 305390 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5725, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1174⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_130_22726
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_175_125592
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [312121895, 311127446, 311278003, 311354470, 310817556, 311127659, 311038658, 145624690, 145623050, 145718924, 145463360, 68960557, 68904689, 93793428, 94153661, 111224954, 166299251, 229179952], [1128623, 1133711, 1132941, 1132550, 1135297, 1133710, 1134166, 2647351, 2647387, 2645284, 2650889, 5820345, 5825409, 4225206, 4207035, 3536472, 2296516, 1619823],
  ![121653302120640, 1612224130688, 206261956800, 5026606410], 167849451009707702⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 16, 16, 12, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons13


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons14
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 33 305197 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5648, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1173⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_20_115_3521
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinFreeRows.free_41_152_6378
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [311410282, 310971435, 310909248, 310455501, 311343595, 309494491, 309692895, 146978015, 146990435, 146969023, 103686397, 65405312, 61642365, 92972389, 93039338, 118797618, 165828031, 229087181], [1132264, 1134510, 1134828, 1137150, 1132605, 1142067, 1141052, 2617845, 2617638, 2617995, 3800116, 6144458, 6531739, 4266620, 4263243, 3298028, 2304353, 1620586],
  ![121604057418420, 1612324486384, 206178462900, 5075875980], 167662965474228960⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 11, 17, 18, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons14


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons15
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 34 304999 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5573, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1172⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_17_96_3290
    · exact Checkpoint.EarlyJoinFreeRows.free_23_92_5432
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [309318400, 309242746, 308474826, 308611122, 308654239, 307020913, 307406909, 161741740, 161661228, 94763204, 119393845, 72846580, 79965569, 92268012, 92433240, 119136910, 165712080, 228996820], [1142969, 1143356, 1147285, 1146588, 1146367, 1154725, 1152750, 2372311, 2373650, 4176825, 3281356, 5501390, 4989646, 4302149, 4293815, 3288540, 2306281, 1621330],
  ![121556091992400, 1612422140120, 206097138000, 5118143590], 166355588208512973⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 11, 9, 15, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons15


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons16
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 35 304795 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5500, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1171⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_20_81_5502
    · exact Checkpoint.EarlyJoinFreeRows.free_20_115_3521
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [308794762, 308093404, 308829578, 307465907, 307334670, 307987090, 307013133, 155448805, 155580537, 155722118, 103778402, 65539980, 61940025, 80515894, 93404037, 93359553, 145405998, 229254929], [1145648, 1149237, 1145470, 1152448, 1153120, 1149781, 1154765, 2476968, 2474777, 2472423, 3796232, 6130651, 6499742, 4952712, 4244847, 4247091, 2652147, 1619207],
  ![121693101411780, 1612143370036, 206329436100, 5052642420], 166225525443607438⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 11, 17, 17, 13, 12, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons16


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons17
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 36 304585 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5428, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1170⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_20_115_3521
    · exact Checkpoint.EarlyJoinFreeRows.free_23_92_5432
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_130_22726
    · exact Checkpoint.EarlyJoinFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [306149896, 305338423, 306012196, 304705004, 306166327, 305609074, 305661345, 304833414, 164074989, 163912804, 164015985, 163927006, 68392490, 82066779, 75527604, 75238655, 92534725, 92544877, 118912739, 165487909, 228822122], [1159182, 1163335, 1159887, 1166576, 1159098, 1161950, 1161682, 1165919, 2333507, 2336205, 2334489, 2335968, 5871838, 4860596, 5296230, 5316191, 4288696, 4288184, 3294809, 2310009, 1622766],
  ![121463358800040, 1612610689408, 205939909800, 5102139280], 164782167675099732⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 13, 14, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons17

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinMainPlans16. -/
section PackedOriginalSource











set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons18
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 37 304368 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5358, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1169⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_20_115_3521
    · exact Checkpoint.EarlyJoinFreeRows.free_23_92_5432
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_130_22726
    · exact Checkpoint.EarlyJoinFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [305066926, 303117202, 304038823, 304554303, 304989750, 303820617, 304841041, 306069707, 163168031, 162975809, 163074446, 162952896, 81726301, 81725991, 76892187, 79006931, 92089240, 92075016, 118804519, 165379689, 228737785], [1164724, 1174701, 1169985, 1167347, 1165119, 1171102, 1165880, 1159593, 2348591, 2351788, 2350147, 2352169, 4880819, 4880837, 5201962, 5055871, 4311167, 4311884, 3297835, 2311809, 1623460],
  ![121418591033700, 1612702115780, 205864006500, 5129725860], 164290454480807661⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 14, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons18


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons19
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 38 304146 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5289, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1168⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_20_112_3547
    · exact Checkpoint.EarlyJoinFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [304481800, 303758741, 303204053, 303101789, 304151149, 302401616, 303053190, 303857789, 162340771, 162283391, 162314381, 162215736, 81623961, 81623719, 64699093, 77678603, 91198772, 91187465, 118025740, 165056152, 228489924], [1167718, 1171418, 1174257, 1174780, 1169410, 1178363, 1175029, 1170912, 2362349, 2363303, 2362788, 2364428, 4886897, 4886912, 6216864, 5147635, 4356083, 4356653, 3319611, 2317190, 1625498],
  ![121287021457680, 1612969951416, 205640931600, 5182985500], 163532103828173975⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 17, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons19


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons2
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 21 307116 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6658, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1185⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_65_162_40650
    · exact Checkpoint.EarlyJoinFreeRows.free_76_178_80371
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
    · exact Checkpoint.EarlyJoinFreeRows.free_76_213_10766
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [329650768, 327835046, 327884130, 328483225, 327566228, 328618384, 327927736, 150492029, 150340294, 150484178, 150382262, 72396804, 72493904, 87413784, 87490355, 102105011, 150617209, 101901537, 233302171], [1043319, 1048297, 1048162, 1046520, 1049591, 1046149, 1048042, 2559404, 2561927, 2559534, 2561229, 5537147, 5529428, 4547001, 4543138, 3866877, 2557322, 3875467, 1585922],
  ![123841458410220, 1607770946444, 209971953900, 4636660920], 179354175006688379⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 4, 3, 3, 7, 7, 7, 7, 15, 15, 12, 12, 11, 7, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons2


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons20
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 39 303918 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5222, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1167⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_20_112_3547
    · exact Checkpoint.EarlyJoinFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_165_6130
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [303061266, 302213394, 301778032, 301687162, 303032913, 303021817, 302850678, 303316099, 164106333, 163824266, 164154650, 163965209, 82853478, 82815457, 64618140, 78338597, 92139058, 92139228, 117636314, 164666726, 228192942], [1174988, 1179326, 1181554, 1182019, 1175133, 1175189, 1176065, 1173684, 2332986, 2337677, 2332182, 2335333, 4813869, 4816127, 6225164, 5102041, 4308654, 4308645, 3330500, 2323666, 1627941],
  ![121129377472440, 1613290394148, 205373647800, 5125882160], 162705561170844120⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 17, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons20


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons21
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 11, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 40 303684 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5157, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1166⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_20_112_3547
    · exact Checkpoint.EarlyJoinFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [301683136, 300489820, 300942965, 300261180, 300261602, 299745169, 299600734, 303654353, 163068495, 163004800, 162716422, 163030870, 82910620, 82917016, 70700813, 70711883, 91245417, 91205570, 117713754, 164288925, 227904826], [1182040, 1188146, 1185827, 1189316, 1189314, 1191957, 1192696, 1171953, 2350246, 2351305, 2356101, 2350872, 4810475, 4810095, 5671977, 5671097, 4353730, 4355740, 3328334, 2329949, 1630310],
  ![120976439737320, 1613601733784, 205114343400, 5181899030], 161891728496166798⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 15, 15, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons21


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons3
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 22 306989 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6567, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1184⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_65_160_43523
    · exact Checkpoint.EarlyJoinFreeRows.free_76_177_92547
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [327852699, 327444610, 327504831, 327445160, 326869614, 326782045, 327432412, 161646755, 161882086, 162184729, 162174565, 72248836, 72565310, 86166030, 86436716, 106118716, 150011330, 233635485], [1048248, 1050213, 1049905, 1050210, 1053156, 1053604, 1050276, 2373891, 2369977, 2364944, 2365113, 5548910, 5523751, 4617117, 4601039, 3713780, 2567398, 1583181],
  ![124018388147700, 1607411102820, 210271936500, 4708158840], 178482859157918181⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 13, 13, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons3

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinMainPlans17. -/
section PackedOriginalSource











set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons4
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 23 306855 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6477, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1183⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [326724807, 325412055, 324808844, 325036910, 326236397, 325089316, 325641040, 150704297, 150720313, 150661781, 150508697, 71399298, 67843888, 85628938, 96210179, 96202967, 149575535, 232480432], [1053897, 1060614, 1063701, 1062534, 1056396, 1062266, 1059442, 2555874, 2555607, 2556581, 2559127, 5616448, 5921568, 4649018, 4115738, 4116043, 2574646, 1592680],
  ![123405262914240, 1608658575488, 209232388800, 4896739330], 177198806818328121⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons4


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons5
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 24 306716 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6389, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1182⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [324492616, 323014400, 322282344, 323365757, 324432770, 323091553, 322588613, 147799495, 147888956, 147953756, 147937766, 71287216, 68284463, 85284441, 95794473, 95721273, 149093841, 232112996], [1065319, 1072883, 1076630, 1071085, 1065625, 1072489, 1075062, 2604183, 2602695, 2601618, 2601884, 5625358, 5881631, 4669480, 4133288, 4136379, 2582657, 1595702],
  ![123210220536720, 1609055522884, 208901696400, 4920932030], 175867808719729213⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons5


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons6
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 25 306571 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6301, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1181⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_40_149_6281
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [322740184, 321561290, 321420303, 321368094, 321251202, 321057384, 320421087, 142222614, 140278143, 141015819, 140880920, 71175135, 67335869, 84361514, 96898003, 97011883, 148661497, 231745559], [1074287, 1080319, 1081041, 1081308, 1081906, 1082898, 1086154, 2721961, 2764605, 2748427, 2751386, 5634269, 5967618, 4724298, 4086701, 4081893, 2589847, 1598724],
  ![123015177628380, 1609452466996, 208571003100, 4861830680], 174806623601972089⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons6


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons7
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 26 306420 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6214, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1180⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_40_149_6281
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [321007666, 319004062, 319029316, 319492216, 319867450, 320809909, 319569862, 147180056, 147212697, 147238641, 147494233, 71064327, 67084746, 83678254, 97132464, 97503014, 148135927, 231382299], [1083152, 1093405, 1093276, 1090907, 1088987, 1084164, 1090510, 2614485, 2613942, 2613511, 2609260, 5643078, 5990382, 4764881, 4076802, 4061159, 2598588, 1601711],
  ![122822351955180, 1609845080496, 208244069100, 4858836300], 173743443196855302⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons7


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons8
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 25, 25, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 27 306263 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6129, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1179⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinFreeRows.free_40_151_6174
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_175_125592
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [319461571, 317447216, 317072193, 318035444, 317699855, 317106076, 319020301, 146846628, 147258469, 146881953, 146986964, 69881732, 69821071, 96972077, 96967884, 113191109, 168265406, 230681328], [1091064, 1101372, 1103291, 1098362, 1100079, 1103118, 1093322, 2620553, 2613181, 2619778, 2617696, 5737093, 5742341, 4083574, 4083751, 3468199, 2263817, 1607476],
  ![122450262528960, 1610602207392, 207613195200, 4858321370], 172666863351456989⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 7, 8, 7, 15, 16, 11, 11, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons8


namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons9
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 5, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 28 306100 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6045, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1178⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [318540081, 318374302, 318196270, 317927252, 317857303, 317454861, 318148201, 137930576, 137255180, 135511046, 137040362, 70842262, 72107371, 82798288, 96427962, 96020727, 147260205, 230676654], [1095779, 1096628, 1097539, 1098915, 1099273, 1101333, 1097785, 2816089, 2830901, 2869151, 2835612, 5660732, 5560157, 4817147, 4106544, 4123737, 2613152, 1607514],
  ![122447781476280, 1610607559956, 207608988600, 4912133340], 171726190910320491⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons9

end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinMainPlans15_34767b21ad4cb290

-- merge9 module CP_EarlyJoinRescuePlans10
section Merged_CP_EarlyJoinRescuePlans10

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.HigherHelperCases8
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,3⟩
  bank i := ![bank133 12355, bank134 13899, bank155 13899, bank155 15636, bank155 17590, bank192 22261, bank222 22261, bank233 40111, bank249 57109, bank247 146522, bank340 130242] i
  reserve i := ![0, 1, 2, 3, 4, 8, 10, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643299
  seedFloor := 2

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank133 12355
    · exact Checkpoint.EarlyJoinRanks.rank134 13899
    · exact Checkpoint.EarlyJoinRanks.rank155 13899
    · exact Checkpoint.EarlyJoinRanks.rank155 15636
    · exact Checkpoint.EarlyJoinRanks.rank155 17590
    · exact Checkpoint.EarlyJoinRanks.rank192 22261
    · exact Checkpoint.EarlyJoinRanks.rank222 22261
    · exact Checkpoint.EarlyJoinRanks.rank233 40111
    · exact Checkpoint.EarlyJoinRanks.rank249 57109
    · exact Checkpoint.EarlyJoinRanks.rank247 146522
    · exact Checkpoint.EarlyJoinRanks.rank340 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1439⟩
    · exact ⟨_, cover1440⟩
    · exact ⟨_, cover1441⟩
    · exact ⟨_, cover1442⟩
    · exact ⟨_, cover1443⟩
    · exact ⟨_, cover1444⟩
    · exact ⟨_, cover1445⟩
    · exact ⟨_, cover1446⟩
    · exact ⟨_, cover1447⟩
    · exact ⟨_, cover1449⟩
    · exact ⟨_, cover1451⟩

def price : EarlyPrice := ⟨5, 3, 10, 95/100, 80/100, ![171120552926, 230827111805, 2043795250, 2725061500], 1073639164187521⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases8


namespace Lower6960.EarlyJoinRescueData.HigherHelperCases9
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,8⟩
  bank i := ![bank142 10983, bank142 12355, bank142 13899, bank142 15636, bank142 17590, bank193 19788, bank228 28173, bank242 45124, bank309 102908, bank296 264035, bank365 208621] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 32, 85, 110, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643299
  seedFloor := 4

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank142 10983
    · exact Checkpoint.EarlyJoinRanks.rank142 12355
    · exact Checkpoint.EarlyJoinRanks.rank142 13899
    · exact Checkpoint.EarlyJoinRanks.rank142 15636
    · exact Checkpoint.EarlyJoinRanks.rank142 17590
    · exact Checkpoint.EarlyJoinRanks.rank193 19788
    · exact Checkpoint.EarlyJoinRanks.rank228 28173
    · exact Checkpoint.EarlyJoinRanks.rank242 45124
    · exact Checkpoint.EarlyJoinRanks.rank309 102908
    · exact Checkpoint.EarlyJoinRanks.rank296 264035
    · exact Checkpoint.EarlyJoinRanks.rank365 208621
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1452⟩
    · exact ⟨_, cover1453⟩
    · exact ⟨_, cover1454⟩
    · exact ⟨_, cover1455⟩
    · exact ⟨_, cover1456⟩
    · exact ⟨_, cover1457⟩
    · exact ⟨_, cover1458⟩
    · exact ⟨_, cover1459⟩
    · exact ⟨_, cover1462⟩
    · exact ⟨_, cover1463⟩
    · exact ⟨_, cover1464⟩

def price : EarlyPrice := ⟨5, 8, 10, 90/100, 80/100, ![822296346110, 421987417310, 7935353608, 3967689544], 1463846124824589⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.HigherHelperCases9


namespace Lower6960.EarlyJoinRescueData.MarkedExitCandidates0
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,40⟩
  bank i := ![bank78 4817, bank101 4817, bank133 6858, bank142 8679, bank193 12355, bank218 22261, bank240 25043, bank231 115771, bank263 40111, bank349 115771, bank318 535271] i
  reserve i := ![0, 1, 4, 8, 16, 32, 50, 65, 85, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771959
  seedFloor := 26

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank78 4817
    · exact Checkpoint.EarlyJoinRanks.rank101 4817
    · exact Checkpoint.EarlyJoinRanks.rank133 6858
    · exact Checkpoint.EarlyJoinRanks.rank142 8679
    · exact Checkpoint.EarlyJoinRanks.rank193 12355
    · exact Checkpoint.EarlyJoinRanks.rank218 22261
    · exact Checkpoint.EarlyJoinRanks.rank240 25043
    · exact Checkpoint.EarlyJoinRanks.rank231 115771
    · exact Checkpoint.EarlyJoinRanks.rank263 40111
    · exact Checkpoint.EarlyJoinRanks.rank349 115771
    · exact Checkpoint.EarlyJoinRanks.rank318 535271
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1628⟩
    · exact ⟨_, cover1629⟩
    · exact ⟨_, cover1630⟩
    · exact ⟨_, cover1631⟩
    · exact ⟨_, cover1632⟩
    · exact ⟨_, cover1633⟩
    · exact ⟨_, cover1634⟩
    · exact ⟨_, cover1635⟩
    · exact ⟨_, cover1636⟩
    · exact ⟨_, cover1638⟩
    · exact ⟨_, cover1637⟩

def price : EarlyPrice := ⟨6, 40, 10, 70/100, 60/100, ![8335086924494, 1122519813733, 32980890252, 4122625578], 2240481328061883⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.MarkedExitCandidates0


namespace Lower6960.EarlyJoinRescueData.MarkedExitCandidates1
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,56⟩
  bank i := ![bank78 3384, bank100 3384, bank100 3807, bank101 4282, bank134 5419, bank156 7715, bank225 15636, bank231 57109, bank240 25043, bank319 64247, bank318 234698] i
  reserve i := ![0, 1, 2, 3, 6, 13, 40, 65, 65, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771959
  seedFloor := 41

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank78 3384
    · exact Checkpoint.EarlyJoinRanks.rank100 3384
    · exact Checkpoint.EarlyJoinRanks.rank100 3807
    · exact Checkpoint.EarlyJoinRanks.rank101 4282
    · exact Checkpoint.EarlyJoinRanks.rank134 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 7715
    · exact Checkpoint.EarlyJoinRanks.rank225 15636
    · exact Checkpoint.EarlyJoinRanks.rank231 57109
    · exact Checkpoint.EarlyJoinRanks.rank240 25043
    · exact Checkpoint.EarlyJoinRanks.rank319 64247
    · exact Checkpoint.EarlyJoinRanks.rank318 234698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1643⟩
    · exact ⟨_, cover1644⟩
    · exact ⟨_, cover1645⟩
    · exact ⟨_, cover1646⟩
    · exact ⟨_, cover1647⟩
    · exact ⟨_, cover1648⟩
    · exact ⟨_, cover1649⟩
    · exact ⟨_, cover1650⟩
    · exact ⟨_, cover1651⟩
    · exact ⟨_, cover1654⟩
    · exact ⟨_, cover1655⟩

def price : EarlyPrice := ⟨6, 56, 10, 65/100, 70/100, ![5116509809804, 569715311602, 32962201776, 2943064152], 1483257114794603⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.MarkedExitCandidates1


namespace Lower6960.EarlyJoinRescueData.MarkedExitCandidates2
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,56⟩
  bank i := ![bank59 3384, bank78 3384, bank78 3807, bank100 4282, bank134 5419, bank193 8679, bank225 19788, bank295 50764, bank294 264035, bank335 72277, bank305 1085143] i
  reserve i := ![0, 1, 2, 4, 8, 20, 50, 145, 190, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900619
  seedFloor := 41

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank59 3384
    · exact Checkpoint.EarlyJoinRanks.rank78 3384
    · exact Checkpoint.EarlyJoinRanks.rank78 3807
    · exact Checkpoint.EarlyJoinRanks.rank100 4282
    · exact Checkpoint.EarlyJoinRanks.rank134 5419
    · exact Checkpoint.EarlyJoinRanks.rank193 8679
    · exact Checkpoint.EarlyJoinRanks.rank225 19788
    · exact Checkpoint.EarlyJoinRanks.rank295 50764
    · exact Checkpoint.EarlyJoinRanks.rank294 264035
    · exact Checkpoint.EarlyJoinRanks.rank335 72277
    · exact Checkpoint.EarlyJoinRanks.rank305 1085143
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1749⟩
    · exact ⟨_, cover1750⟩
    · exact ⟨_, cover1751⟩
    · exact ⟨_, cover1752⟩
    · exact ⟨_, cover1753⟩
    · exact ⟨_, cover1754⟩
    · exact ⟨_, cover1755⟩
    · exact ⟨_, cover1756⟩
    · exact ⟨_, cover1757⟩
    · exact ⟨_, cover1759⟩
    · exact ⟨_, cover1758⟩

def price : EarlyPrice := ⟨7, 56, 10, 65/100, 60/100, ![23656549286914, 2627507649732, 39153514808, 4195032144], 3958449080511297⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.MarkedExitCandidates2


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons0
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,19⟩
  bank i := ![bank236 45124, bank245 50764, bank252 57109, bank252 64247, bank270 81311, bank303 102908, bank347 185441, bank373 422931, bank386 334168, bank359 1220785, bank386 334168] i
  reserve i := ![0, 1, 3, 4, 8, 13, 32, 65, 65, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307353
  seedFloor := 19

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank236 45124
    · exact Checkpoint.EarlyJoinRanks.rank245 50764
    · exact Checkpoint.EarlyJoinRanks.rank252 57109
    · exact Checkpoint.EarlyJoinRanks.rank252 64247
    · exact Checkpoint.EarlyJoinRanks.rank270 81311
    · exact Checkpoint.EarlyJoinRanks.rank303 102908
    · exact Checkpoint.EarlyJoinRanks.rank347 185441
    · exact Checkpoint.EarlyJoinRanks.rank373 422931
    · exact Checkpoint.EarlyJoinRanks.rank386 334168
    · exact Checkpoint.EarlyJoinRanks.rank359 1220785
    · exact Checkpoint.EarlyJoinRanks.rank386 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover433⟩
    · exact ⟨_, cover434⟩
    · exact ⟨_, cover435⟩
    · exact ⟨_, cover436⟩
    · exact ⟨_, cover437⟩
    · exact ⟨_, cover438⟩
    · exact ⟨_, cover439⟩
    · exact ⟨_, cover441⟩
    · exact ⟨_, cover442⟩
    · exact ⟨_, cover440⟩
    · exact ⟨_, cover442⟩

def price : EarlyPrice := ⟨2, 19, 10, 85/100, 80/100, ![9029616824310, 531103070366, 22263663660, 1171793000], 11519796986388308⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons0

end Merged_CP_EarlyJoinRescuePlans10
