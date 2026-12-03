import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinMainPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescuePlans2
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMainPlans8_1f4c98421aa2a161
import ProximityPrize.SubmissionLower.CP_EarlyJoinSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescuePlans10
set_option Elab.async false

-- merge9 module CP_EarlyJoinCases1
section Merged_CP_EarlyJoinCases1

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons15
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4737,124,2829,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons15.plan Lower6960.EarlyJoinRescueData.CubicSingletons15.plan Lower6960.EarlyJoinRescueData.CubicSingletons15.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 19 19 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons15.plan, Lower6960.EarlyJoinMainCases.CubicSingletons15.price, Lower6960.EarlyJoinMainCases.CubicSingletons15.valid, Lower6960.EarlyJoinMainCases.CubicSingletons15.priced, Lower6960.EarlyJoinMainCases.CubicSingletons15.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons15.plan, Lower6960.EarlyJoinRescueData.CubicSingletons15.price, Lower6960.EarlyJoinRescueData.CubicSingletons15.sources, Lower6960.EarlyJoinRescueData.CubicSingletons15.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 219454442603439683 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons15

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons16
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4706,124,2656,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons16.plan Lower6960.EarlyJoinRescueData.CubicSingletons16.plan Lower6960.EarlyJoinRescueData.CubicSingletons16.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 20 20 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons16.plan, Lower6960.EarlyJoinMainCases.CubicSingletons16.price, Lower6960.EarlyJoinMainCases.CubicSingletons16.valid, Lower6960.EarlyJoinMainCases.CubicSingletons16.priced, Lower6960.EarlyJoinMainCases.CubicSingletons16.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons16.plan, Lower6960.EarlyJoinRescueData.CubicSingletons16.price, Lower6960.EarlyJoinRescueData.CubicSingletons16.sources, Lower6960.EarlyJoinRescueData.CubicSingletons16.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 219371674355438623 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons16

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons17
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4675,113,2448,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons17.plan Lower6960.EarlyJoinRescueData.CubicSingletons17.plan Lower6960.EarlyJoinRescueData.CubicSingletons17.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 21 21 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons17.plan, Lower6960.EarlyJoinMainCases.CubicSingletons17.price, Lower6960.EarlyJoinMainCases.CubicSingletons17.valid, Lower6960.EarlyJoinMainCases.CubicSingletons17.priced, Lower6960.EarlyJoinMainCases.CubicSingletons17.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons17.plan, Lower6960.EarlyJoinRescueData.CubicSingletons17.price, Lower6960.EarlyJoinRescueData.CubicSingletons17.sources, Lower6960.EarlyJoinRescueData.CubicSingletons17.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 217185568430175388 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons17

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons18
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4646,113,2267,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons18.plan Lower6960.EarlyJoinRescueData.CubicSingletons18.plan Lower6960.EarlyJoinRescueData.CubicSingletons18.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 22 22 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons18.plan, Lower6960.EarlyJoinMainCases.CubicSingletons18.price, Lower6960.EarlyJoinMainCases.CubicSingletons18.valid, Lower6960.EarlyJoinMainCases.CubicSingletons18.priced, Lower6960.EarlyJoinMainCases.CubicSingletons18.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons18.plan, Lower6960.EarlyJoinRescueData.CubicSingletons18.price, Lower6960.EarlyJoinRescueData.CubicSingletons18.sources, Lower6960.EarlyJoinRescueData.CubicSingletons18.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 215912460331657441 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons18

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons19
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4616,113,2121,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons19.plan Lower6960.EarlyJoinRescueData.CubicSingletons19.plan Lower6960.EarlyJoinRescueData.CubicSingletons19.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 23 23 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons19.plan, Lower6960.EarlyJoinMainCases.CubicSingletons19.price, Lower6960.EarlyJoinMainCases.CubicSingletons19.valid, Lower6960.EarlyJoinMainCases.CubicSingletons19.priced, Lower6960.EarlyJoinMainCases.CubicSingletons19.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons19.plan, Lower6960.EarlyJoinRescueData.CubicSingletons19.price, Lower6960.EarlyJoinRescueData.CubicSingletons19.sources, Lower6960.EarlyJoinRescueData.CubicSingletons19.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 214541886856029595 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons19

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,5152,155,5706,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons2.plan Lower6960.EarlyJoinRescueData.CubicSingletons2.plan Lower6960.EarlyJoinRescueData.CubicSingletons2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 6 6 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons2.plan, Lower6960.EarlyJoinMainCases.CubicSingletons2.price, Lower6960.EarlyJoinMainCases.CubicSingletons2.valid, Lower6960.EarlyJoinMainCases.CubicSingletons2.priced, Lower6960.EarlyJoinMainCases.CubicSingletons2.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons2.plan, Lower6960.EarlyJoinRescueData.CubicSingletons2.price, Lower6960.EarlyJoinRescueData.CubicSingletons2.sources, Lower6960.EarlyJoinRescueData.CubicSingletons2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 220031297855648564 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons2

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons20
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4587,113,1983,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons20.plan Lower6960.EarlyJoinRescueData.CubicSingletons20.plan Lower6960.EarlyJoinRescueData.CubicSingletons20.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 24 24 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons20.plan, Lower6960.EarlyJoinMainCases.CubicSingletons20.price, Lower6960.EarlyJoinMainCases.CubicSingletons20.valid, Lower6960.EarlyJoinMainCases.CubicSingletons20.priced, Lower6960.EarlyJoinMainCases.CubicSingletons20.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons20.plan, Lower6960.EarlyJoinRescueData.CubicSingletons20.price, Lower6960.EarlyJoinRescueData.CubicSingletons20.sources, Lower6960.EarlyJoinRescueData.CubicSingletons20.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 213420586462992540 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons20

end Merged_CP_EarlyJoinCases1

-- merge9 module CP_EarlyJoinMainPlans3
section Merged_CP_EarlyJoinMainPlans3

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.CubicSingletons21
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 5, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 25 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6046, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1410⟩⟩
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
    · exact Checkpoint.EarlyJoinFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [318560284, 318371886, 318238834, 317398389, 318353654, 317203932, 316262926, 147268297, 147357966, 147330602, 147319545, 70847491, 71022797, 83657280, 96809574, 96794715, 147216329, 230680829], [1095676, 1096640, 1097321, 1101622, 1096733, 1102617, 1107432, 2613017, 2611526, 2611981, 2612165, 5660316, 5646380, 4766126, 4090434, 4091061, 2613882, 1607480],
  ![122449997649780, 1610602691956, 207612746100, 4867019080], 171726532142308165⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons21


namespace Lower6960.EarlyJoinMainCases.CubicSingletons22
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 5, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 26 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5969, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1411⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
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

def price : Pricing := ⟨55/100, 90/100, [316872722, 316244349, 316798935, 316582257, 315486706, 314634250, 315693019, 146097610, 146095435, 146065265, 146007353, 70444877, 70460683, 82187542, 95985255, 95184785, 146844197, 230359323], [1104312, 1107527, 1104689, 1105798, 1111404, 1115766, 1110348, 2636979, 2637027, 2637689, 2638959, 5692324, 5691067, 4853423, 4125234, 4159027, 2620606, 1610124],
  ![122279335834860, 1610950354332, 207323390700, 4949124660], 170799594830334622⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 11, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons22


namespace Lower6960.EarlyJoinMainCases.CubicSingletons23
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 27 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5893, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1412⟩⟩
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

def price : Pricing := ⟨55/100, 90/100, [315519023, 313810136, 313831322, 313978013, 313751880, 314280867, 313808556, 146672199, 146460250, 146664988, 146587349, 72339958, 72750215, 81663118, 92851341, 93162524, 119591000, 166621412, 229695931], [1111239, 1119983, 1119875, 1119124, 1120282, 1117575, 1119992, 2624378, 2629026, 2624536, 2626239, 5541666, 5509051, 4884572, 4272725, 4257029, 3275843, 2291158, 1615580],
  ![121927194093420, 1611666867284, 206726337900, 5083139740], 169646846930965039⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 13, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons23


namespace Lower6960.EarlyJoinMainCases.CubicSingletons24
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 7, 7, 0, 0, 0, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 28 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5818, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1413⟩⟩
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
    · exact Checkpoint.EarlyJoinFreeRows.free_20_109_3631
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [314065844, 313056431, 313739106, 313423910, 312550243, 311771873, 312234714, 146566664, 146522235, 146798929, 104439358, 74576199, 75486602, 94569194, 94633016, 119635706, 166210877, 229382775], [1118675, 1123840, 1120347, 1121960, 1126431, 1130414, 1128045, 2626693, 2627667, 2621599, 3772094, 5363887, 5299063, 4186075, 4182856, 3274593, 2297986, 1618155],
  ![121760964625500, 1612005324480, 206444497500, 4980054800], 169019670515504715⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 10, 15, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons24


namespace Lower6960.EarlyJoinMainCases.CubicSingletons25
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 29 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5744, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1414⟩⟩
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
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [312506094, 311290955, 311650254, 312339869, 311170535, 310377337, 311187118, 146561426, 146501767, 146524901, 146663812, 68194073, 68213549, 82117313, 94825360, 95297204, 118637596, 165976447, 229202843], [1126657, 1132875, 1131036, 1127507, 1133491, 1137550, 1133406, 2626807, 2628116, 2627608, 2624562, 5889824, 5888059, 4857594, 4174201, 4154281, 3302502, 2301884, 1619635],
  ![121665453121260, 1612199510572, 206282558700, 4965928310], 167911402839018102⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 16, 16, 13, 11, 11, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons25


namespace Lower6960.EarlyJoinMainCases.CubicSingletons26
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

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
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 30 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5671, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1415⟩⟩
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
    · exact Checkpoint.EarlyJoinFreeRows.free_30_94_16634
    · exact Checkpoint.EarlyJoinFreeRows.free_41_152_6378
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [311875365, 311746435, 310587576, 310690565, 310643824, 311272026, 309873456, 146715841, 146704182, 146247937, 103671694, 94406371, 62582396, 81061494, 93470509, 93422871, 146141226, 229460952], [1129884, 1130544, 1136474, 1135947, 1136186, 1132971, 1140128, 2623421, 2623677, 2633683, 3800737, 4194288, 6433882, 4920306, 4241494, 4243897, 2636023, 1617512],
  ![121802462540640, 1611920740488, 206514856800, 5048842750], 168100700321268347⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 11, 12, 17, 13, 12, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons26

end Merged_CP_EarlyJoinMainPlans3

-- merge9 module CP_EarlyJoinRescuePlans3
section Merged_CP_EarlyJoinRescuePlans3

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.CubicSingletons25
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,29⟩
  bank i := ![bank196 7715, bank196 8679, bank204 9763, bank204 10983, bank222 12355, bank237 22261, bank267 31694, bank343 72277, bank326 130242, bank380 115771, bank356 102908] i
  reserve i := ![0, 1, 2, 3, 6, 16, 32, 85, 85, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 29

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank196 7715
    · exact Checkpoint.EarlyJoinRanks.rank196 8679
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank204 10983
    · exact Checkpoint.EarlyJoinRanks.rank222 12355
    · exact Checkpoint.EarlyJoinRanks.rank237 22261
    · exact Checkpoint.EarlyJoinRanks.rank267 31694
    · exact Checkpoint.EarlyJoinRanks.rank343 72277
    · exact Checkpoint.EarlyJoinRanks.rank326 130242
    · exact Checkpoint.EarlyJoinRanks.rank380 115771
    · exact Checkpoint.EarlyJoinRanks.rank356 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover970⟩
    · exact ⟨_, cover971⟩
    · exact ⟨_, cover972⟩
    · exact ⟨_, cover973⟩
    · exact ⟨_, cover974⟩
    · exact ⟨_, cover975⟩
    · exact ⟨_, cover976⟩
    · exact ⟨_, cover980⟩
    · exact ⟨_, cover979⟩
    · exact ⟨_, cover982⟩
    · exact ⟨_, cover981⟩

def price : EarlyPrice := ⟨3, 29, 10, 70/100, 70/100, ![1470366277548, 212990763911, 34658746580, 2390280510], 1592163989754991⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons25


namespace Lower6960.EarlyJoinRescueData.CubicSingletons26
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,30⟩
  bank i := ![bank155 8679, bank195 8679, bank192 9763, bank204 10983, bank223 10983, bank229 13899, bank253 25043, bank310 64247, bank344 64247, bank377 185441, bank368 115771] i
  reserve i := ![0, 1, 2, 4, 6, 10, 25, 65, 85, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 30

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank155 8679
    · exact Checkpoint.EarlyJoinRanks.rank195 8679
    · exact Checkpoint.EarlyJoinRanks.rank192 9763
    · exact Checkpoint.EarlyJoinRanks.rank204 10983
    · exact Checkpoint.EarlyJoinRanks.rank223 10983
    · exact Checkpoint.EarlyJoinRanks.rank229 13899
    · exact Checkpoint.EarlyJoinRanks.rank253 25043
    · exact Checkpoint.EarlyJoinRanks.rank310 64247
    · exact Checkpoint.EarlyJoinRanks.rank344 64247
    · exact Checkpoint.EarlyJoinRanks.rank377 185441
    · exact Checkpoint.EarlyJoinRanks.rank368 115771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover983⟩
    · exact ⟨_, cover984⟩
    · exact ⟨_, cover985⟩
    · exact ⟨_, cover986⟩
    · exact ⟨_, cover987⟩
    · exact ⟨_, cover988⟩
    · exact ⟨_, cover989⟩
    · exact ⟨_, cover992⟩
    · exact ⟨_, cover993⟩
    · exact ⟨_, cover995⟩
    · exact ⟨_, cover994⟩

def price : EarlyPrice := ⟨3, 30, 10, 70/100, 70/100, ![2165725940067, 271448267073, 35853876090, 2390280510], 1678482457290138⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons26


namespace Lower6960.EarlyJoinRescueData.CubicSingletons27
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,31⟩
  bank i := ![bank156 6858, bank195 7715, bank192 8679, bank193 9763, bank204 12355, bank222 12355, bank237 17590, bank249 31694, bank310 50764, bank368 102908, bank340 115771] i
  reserve i := ![0, 1, 2, 3, 6, 8, 16, 32, 65, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 31

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank156 6858
    · exact Checkpoint.EarlyJoinRanks.rank195 7715
    · exact Checkpoint.EarlyJoinRanks.rank192 8679
    · exact Checkpoint.EarlyJoinRanks.rank193 9763
    · exact Checkpoint.EarlyJoinRanks.rank204 12355
    · exact Checkpoint.EarlyJoinRanks.rank222 12355
    · exact Checkpoint.EarlyJoinRanks.rank237 17590
    · exact Checkpoint.EarlyJoinRanks.rank249 31694
    · exact Checkpoint.EarlyJoinRanks.rank310 50764
    · exact Checkpoint.EarlyJoinRanks.rank368 102908
    · exact Checkpoint.EarlyJoinRanks.rank340 115771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover996⟩
    · exact ⟨_, cover997⟩
    · exact ⟨_, cover998⟩
    · exact ⟨_, cover999⟩
    · exact ⟨_, cover1000⟩
    · exact ⟨_, cover1001⟩
    · exact ⟨_, cover1002⟩
    · exact ⟨_, cover1003⟩
    · exact ⟨_, cover1006⟩
    · exact ⟨_, cover1008⟩
    · exact ⟨_, cover1007⟩

def price : EarlyPrice := ⟨3, 31, 10, 70/100, 70/100, ![1397133573909, 189110269893, 30749465292, 1983854964], 1279781322955891⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons27


namespace Lower6960.EarlyJoinRescueData.CubicSingletons28
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,32⟩
  bank i := ![bank157 6096, bank196 6858, bank192 7715, bank193 9763, bank204 10983, bank222 13899, bank242 22261, bank310 45124, bank368 91474, bank340 91474, bank327 57109] i
  reserve i := ![0, 1, 2, 4, 6, 10, 25, 65, 145, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 32

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank157 6096
    · exact Checkpoint.EarlyJoinRanks.rank196 6858
    · exact Checkpoint.EarlyJoinRanks.rank192 7715
    · exact Checkpoint.EarlyJoinRanks.rank193 9763
    · exact Checkpoint.EarlyJoinRanks.rank204 10983
    · exact Checkpoint.EarlyJoinRanks.rank222 13899
    · exact Checkpoint.EarlyJoinRanks.rank242 22261
    · exact Checkpoint.EarlyJoinRanks.rank310 45124
    · exact Checkpoint.EarlyJoinRanks.rank368 91474
    · exact Checkpoint.EarlyJoinRanks.rank340 91474
    · exact Checkpoint.EarlyJoinRanks.rank327 57109
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1009⟩
    · exact ⟨_, cover1010⟩
    · exact ⟨_, cover1011⟩
    · exact ⟨_, cover1012⟩
    · exact ⟨_, cover1013⟩
    · exact ⟨_, cover1014⟩
    · exact ⟨_, cover1015⟩
    · exact ⟨_, cover1016⟩
    · exact ⟨_, cover1019⟩
    · exact ⟨_, cover1018⟩
    · exact ⟨_, cover1017⟩

def price : EarlyPrice := ⟨3, 32, 10, 70/100, 70/100, ![1139525646328, 183723542614, 31741383856, 1983854964], 1185539245010109⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons28


namespace Lower6960.EarlyJoinRescueData.CubicSingletons29
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,33⟩
  bank i := ![bank155 6096, bank156 6858, bank193 6858, bank193 7715, bank193 8679, bank204 9763, bank222 12355, bank242 19788, bank311 40111, bank353 115771, bank377 115771] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 65, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 33

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank155 6096
    · exact Checkpoint.EarlyJoinRanks.rank156 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 7715
    · exact Checkpoint.EarlyJoinRanks.rank193 8679
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank222 12355
    · exact Checkpoint.EarlyJoinRanks.rank242 19788
    · exact Checkpoint.EarlyJoinRanks.rank311 40111
    · exact Checkpoint.EarlyJoinRanks.rank353 115771
    · exact Checkpoint.EarlyJoinRanks.rank377 115771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1020⟩
    · exact ⟨_, cover1021⟩
    · exact ⟨_, cover1022⟩
    · exact ⟨_, cover1023⟩
    · exact ⟨_, cover1024⟩
    · exact ⟨_, cover1025⟩
    · exact ⟨_, cover1026⟩
    · exact ⟨_, cover1027⟩
    · exact ⟨_, cover1030⟩
    · exact ⟨_, cover1031⟩
    · exact ⟨_, cover1032⟩

def price : EarlyPrice := ⟨3, 33, 10, 70/100, 70/100, ![1487271253715, 229910205403, 39439261550, 2390280510], 1304233867613588⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons29


namespace Lower6960.EarlyJoinRescueData.CubicSingletons3
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := ⟨0,3,1,7⟩
  bank i := ![bank221 50764, bank227 57109, bank227 72277, bank245 102908, bank269 130242, bank303 164837, bank299 422931, bank358 375939, bank382 602179] i
  reserve i := ![0, 2, 4, 10, 16, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 7

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 50764
    · exact Checkpoint.EarlyJoinRanks.rank227 57109
    · exact Checkpoint.EarlyJoinRanks.rank227 72277
    · exact Checkpoint.EarlyJoinRanks.rank245 102908
    · exact Checkpoint.EarlyJoinRanks.rank269 130242
    · exact Checkpoint.EarlyJoinRanks.rank303 164837
    · exact Checkpoint.EarlyJoinRanks.rank299 422931
    · exact Checkpoint.EarlyJoinRanks.rank358 375939
    · exact Checkpoint.EarlyJoinRanks.rank382 602179
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover698⟩
    · exact ⟨_, cover699⟩
    · exact ⟨_, cover700⟩
    · exact ⟨_, cover701⟩
    · exact ⟨_, cover702⟩
    · exact ⟨_, cover703⟩
    · exact ⟨_, cover704⟩
    · exact ⟨_, cover705⟩
    · exact ⟨_, cover706⟩

def price : EarlyPrice := ⟨3, 7, 8, 95/100, 80/100, ![1640970292666, 498672620069, 8202412540, 2343564930], 9697500663908479⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons3

end Merged_CP_EarlyJoinRescuePlans3

-- merge9 module CP_EarlyJoinCases2
section Merged_CP_EarlyJoinCases2

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons21
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4558,113,1864,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons21.plan Lower6960.EarlyJoinRescueData.CubicSingletons21.plan Lower6960.EarlyJoinRescueData.CubicSingletons21.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 25 25 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons21.plan, Lower6960.EarlyJoinMainCases.CubicSingletons21.price, Lower6960.EarlyJoinMainCases.CubicSingletons21.valid, Lower6960.EarlyJoinMainCases.CubicSingletons21.priced, Lower6960.EarlyJoinMainCases.CubicSingletons21.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons21.plan, Lower6960.EarlyJoinRescueData.CubicSingletons21.price, Lower6960.EarlyJoinRescueData.CubicSingletons21.sources, Lower6960.EarlyJoinRescueData.CubicSingletons21.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 212509368667876247 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons21

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons22
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4530,114,1675,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons22.plan Lower6960.EarlyJoinRescueData.CubicSingletons22.plan Lower6960.EarlyJoinRescueData.CubicSingletons22.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 26 26 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons22.plan, Lower6960.EarlyJoinMainCases.CubicSingletons22.price, Lower6960.EarlyJoinMainCases.CubicSingletons22.valid, Lower6960.EarlyJoinMainCases.CubicSingletons22.priced, Lower6960.EarlyJoinMainCases.CubicSingletons22.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons22.plan, Lower6960.EarlyJoinRescueData.CubicSingletons22.price, Lower6960.EarlyJoinRescueData.CubicSingletons22.sources, Lower6960.EarlyJoinRescueData.CubicSingletons22.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 210493025564331374 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons22

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons23
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4502,114,1571,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons23.plan Lower6960.EarlyJoinRescueData.CubicSingletons23.plan Lower6960.EarlyJoinRescueData.CubicSingletons23.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 27 27 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons23.plan, Lower6960.EarlyJoinMainCases.CubicSingletons23.price, Lower6960.EarlyJoinMainCases.CubicSingletons23.valid, Lower6960.EarlyJoinMainCases.CubicSingletons23.priced, Lower6960.EarlyJoinMainCases.CubicSingletons23.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons23.plan, Lower6960.EarlyJoinRescueData.CubicSingletons23.price, Lower6960.EarlyJoinRescueData.CubicSingletons23.sources, Lower6960.EarlyJoinRescueData.CubicSingletons23.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209346031284433079 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons23

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons24
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4474,114,1480,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons24.plan Lower6960.EarlyJoinRescueData.CubicSingletons24.plan Lower6960.EarlyJoinRescueData.CubicSingletons24.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 28 28 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons24.plan, Lower6960.EarlyJoinMainCases.CubicSingletons24.price, Lower6960.EarlyJoinMainCases.CubicSingletons24.valid, Lower6960.EarlyJoinMainCases.CubicSingletons24.priced, Lower6960.EarlyJoinMainCases.CubicSingletons24.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons24.plan, Lower6960.EarlyJoinRescueData.CubicSingletons24.price, Lower6960.EarlyJoinRescueData.CubicSingletons24.sources, Lower6960.EarlyJoinRescueData.CubicSingletons24.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 208988187009752267 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons24

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons25
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4447,112,1402,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons25.plan Lower6960.EarlyJoinRescueData.CubicSingletons25.plan Lower6960.EarlyJoinRescueData.CubicSingletons25.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 29 29 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons25.plan, Lower6960.EarlyJoinMainCases.CubicSingletons25.price, Lower6960.EarlyJoinMainCases.CubicSingletons25.valid, Lower6960.EarlyJoinMainCases.CubicSingletons25.priced, Lower6960.EarlyJoinMainCases.CubicSingletons25.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons25.plan, Lower6960.EarlyJoinRescueData.CubicSingletons25.price, Lower6960.EarlyJoinRescueData.CubicSingletons25.sources, Lower6960.EarlyJoinRescueData.CubicSingletons25.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 207983407141461599 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons25

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons26
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4420,105,1316,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons26.plan Lower6960.EarlyJoinRescueData.CubicSingletons26.plan Lower6960.EarlyJoinRescueData.CubicSingletons26.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 30 30 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons26.plan, Lower6960.EarlyJoinMainCases.CubicSingletons26.price, Lower6960.EarlyJoinMainCases.CubicSingletons26.valid, Lower6960.EarlyJoinMainCases.CubicSingletons26.priced, Lower6960.EarlyJoinMainCases.CubicSingletons26.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons26.plan, Lower6960.EarlyJoinRescueData.CubicSingletons26.price, Lower6960.EarlyJoinRescueData.CubicSingletons26.sources, Lower6960.EarlyJoinRescueData.CubicSingletons26.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 207469895959302374 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons26

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons27
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4394,103,1245,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons27.plan Lower6960.EarlyJoinRescueData.CubicSingletons27.plan Lower6960.EarlyJoinRescueData.CubicSingletons27.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 31 31 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons27.plan, Lower6960.EarlyJoinMainCases.CubicSingletons27.price, Lower6960.EarlyJoinMainCases.CubicSingletons27.valid, Lower6960.EarlyJoinMainCases.CubicSingletons27.priced, Lower6960.EarlyJoinMainCases.CubicSingletons27.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons27.plan, Lower6960.EarlyJoinRescueData.CubicSingletons27.price, Lower6960.EarlyJoinRescueData.CubicSingletons27.sources, Lower6960.EarlyJoinRescueData.CubicSingletons27.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 206418705873099023 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons27

end Merged_CP_EarlyJoinCases2

-- merge9 module CP_EarlyJoinRescuePlans4
section Merged_CP_EarlyJoinRescuePlans4

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.CubicSingletons30
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,34⟩
  bank i := ![bank142 6096, bank156 6096, bank192 6858, bank193 6858, bank193 7715, bank204 10983, bank238 15636, bank268 25043, bank340 64247, bank377 102908, bank353 91474] i
  reserve i := ![0, 1, 2, 3, 4, 8, 20, 40, 110, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 34

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank142 6096
    · exact Checkpoint.EarlyJoinRanks.rank156 6096
    · exact Checkpoint.EarlyJoinRanks.rank192 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 7715
    · exact Checkpoint.EarlyJoinRanks.rank204 10983
    · exact Checkpoint.EarlyJoinRanks.rank238 15636
    · exact Checkpoint.EarlyJoinRanks.rank268 25043
    · exact Checkpoint.EarlyJoinRanks.rank340 64247
    · exact Checkpoint.EarlyJoinRanks.rank377 102908
    · exact Checkpoint.EarlyJoinRanks.rank353 91474
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1033⟩
    · exact ⟨_, cover1034⟩
    · exact ⟨_, cover1035⟩
    · exact ⟨_, cover1036⟩
    · exact ⟨_, cover1037⟩
    · exact ⟨_, cover1038⟩
    · exact ⟨_, cover1039⟩
    · exact ⟨_, cover1040⟩
    · exact ⟨_, cover1043⟩
    · exact ⟨_, cover1045⟩
    · exact ⟨_, cover1044⟩

def price : EarlyPrice := ⟨3, 34, 10, 65/100, 60/100, ![1362085965864, 224130671484, 40634391060, 2390280510], 1184321481799167⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons30


namespace Lower6960.EarlyJoinRescueData.CubicSingletons31
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,35⟩
  bank i := ![bank142 5419, bank157 5419, bank157 6096, bank192 6858, bank194 6858, bank204 9763, bank228 13899, bank250 19788, bank301 40111, bank353 81311, bank366 115771] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 32, 65, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 35

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank142 5419
    · exact Checkpoint.EarlyJoinRanks.rank157 5419
    · exact Checkpoint.EarlyJoinRanks.rank157 6096
    · exact Checkpoint.EarlyJoinRanks.rank192 6858
    · exact Checkpoint.EarlyJoinRanks.rank194 6858
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank228 13899
    · exact Checkpoint.EarlyJoinRanks.rank250 19788
    · exact Checkpoint.EarlyJoinRanks.rank301 40111
    · exact Checkpoint.EarlyJoinRanks.rank353 81311
    · exact Checkpoint.EarlyJoinRanks.rank366 115771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1046⟩
    · exact ⟨_, cover1047⟩
    · exact ⟨_, cover1048⟩
    · exact ⟨_, cover1049⟩
    · exact ⟨_, cover1050⟩
    · exact ⟨_, cover1051⟩
    · exact ⟨_, cover1052⟩
    · exact ⟨_, cover1053⟩
    · exact ⟨_, cover1056⟩
    · exact ⟨_, cover1057⟩
    · exact ⟨_, cover1058⟩

def price : EarlyPrice := ⟨3, 35, 10, 65/100, 60/100, ![1577408817750, 212247980703, 35630028750, 2036020695], 1093200689044764⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons31


namespace Lower6960.EarlyJoinRescueData.CubicSingletons32
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,36⟩
  bank i := ![bank142 4817, bank156 5419, bank156 6096, bank156 6858, bank193 8679, bank204 8679, bank228 12355, bank249 25043, bank324 72277, bank353 72277] i
  reserve i := ![0, 1, 2, 3, 6, 8, 16, 40, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 36

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank142 4817
    · exact Checkpoint.EarlyJoinRanks.rank156 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 6096
    · exact Checkpoint.EarlyJoinRanks.rank156 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 8679
    · exact Checkpoint.EarlyJoinRanks.rank204 8679
    · exact Checkpoint.EarlyJoinRanks.rank228 12355
    · exact Checkpoint.EarlyJoinRanks.rank249 25043
    · exact Checkpoint.EarlyJoinRanks.rank324 72277
    · exact Checkpoint.EarlyJoinRanks.rank353 72277
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1059⟩
    · exact ⟨_, cover1060⟩
    · exact ⟨_, cover1061⟩
    · exact ⟨_, cover1062⟩
    · exact ⟨_, cover1063⟩
    · exact ⟨_, cover1064⟩
    · exact ⟨_, cover1065⟩
    · exact ⟨_, cover1066⟩
    · exact ⟨_, cover1069⟩
    · exact ⟨_, cover1070⟩

def price : EarlyPrice := ⟨3, 36, 9, 65/100, 70/100, ![1012929124411, 161481540562, 29682802074, 1649059974], 921171946758408⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons32


namespace Lower6960.EarlyJoinRescueData.CubicSingletons33
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,37⟩
  bank i := ![bank142 4817, bank142 5419, bank156 5419, bank156 6096, bank156 7715, bank193 7715, bank204 9763, bank234 15636, bank310 45124, bank365 91474, bank375 130242] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 85, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 37

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank142 4817
    · exact Checkpoint.EarlyJoinRanks.rank142 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 6096
    · exact Checkpoint.EarlyJoinRanks.rank156 7715
    · exact Checkpoint.EarlyJoinRanks.rank193 7715
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank234 15636
    · exact Checkpoint.EarlyJoinRanks.rank310 45124
    · exact Checkpoint.EarlyJoinRanks.rank365 91474
    · exact Checkpoint.EarlyJoinRanks.rank375 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1071⟩
    · exact ⟨_, cover1072⟩
    · exact ⟨_, cover1073⟩
    · exact ⟨_, cover1074⟩
    · exact ⟨_, cover1075⟩
    · exact ⟨_, cover1076⟩
    · exact ⟨_, cover1077⟩
    · exact ⟨_, cover1078⟩
    · exact ⟨_, cover1081⟩
    · exact ⟨_, cover1082⟩
    · exact ⟨_, cover1083⟩

def price : EarlyPrice := ⟨3, 37, 10, 65/100, 70/100, ![1875984408312, 258090437514, 44219776520, 2390280510], 1148851639490159⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons33


namespace Lower6960.EarlyJoinRescueData.CubicSingletons34
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,38⟩
  bank i := ![bank134 4817, bank142 4817, bank155 6096, bank156 6858, bank193 6858, bank205 8679, bank223 12355, bank243 17590, bank310 40111, bank339 91474, bank366 81311] i
  reserve i := ![0, 1, 3, 4, 6, 10, 16, 32, 85, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 38

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank134 4817
    · exact Checkpoint.EarlyJoinRanks.rank142 4817
    · exact Checkpoint.EarlyJoinRanks.rank155 6096
    · exact Checkpoint.EarlyJoinRanks.rank156 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 6858
    · exact Checkpoint.EarlyJoinRanks.rank205 8679
    · exact Checkpoint.EarlyJoinRanks.rank223 12355
    · exact Checkpoint.EarlyJoinRanks.rank243 17590
    · exact Checkpoint.EarlyJoinRanks.rank310 40111
    · exact Checkpoint.EarlyJoinRanks.rank339 91474
    · exact Checkpoint.EarlyJoinRanks.rank366 81311
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1084⟩
    · exact ⟨_, cover1085⟩
    · exact ⟨_, cover1086⟩
    · exact ⟨_, cover1087⟩
    · exact ⟨_, cover1088⟩
    · exact ⟨_, cover1089⟩
    · exact ⟨_, cover1090⟩
    · exact ⟨_, cover1091⟩
    · exact ⟨_, cover1094⟩
    · exact ⟨_, cover1095⟩
    · exact ⟨_, cover1096⟩

def price : EarlyPrice := ⟨3, 38, 10, 65/100, 60/100, ![1353186590672, 195884188559, 38684029720, 2036020695], 939658481450579⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons34


namespace Lower6960.EarlyJoinRescueData.CubicSingletons35
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,39⟩
  bank i := ![bank135 4282, bank142 4817, bank142 5419, bank156 5419, bank156 6096, bank194 7715, bank234 13899, bank324 50764, bank376 102908, bank365 81311, bank338 72277] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 110, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 39

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank135 4282
    · exact Checkpoint.EarlyJoinRanks.rank142 4817
    · exact Checkpoint.EarlyJoinRanks.rank142 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 6096
    · exact Checkpoint.EarlyJoinRanks.rank194 7715
    · exact Checkpoint.EarlyJoinRanks.rank234 13899
    · exact Checkpoint.EarlyJoinRanks.rank324 50764
    · exact Checkpoint.EarlyJoinRanks.rank376 102908
    · exact Checkpoint.EarlyJoinRanks.rank365 81311
    · exact Checkpoint.EarlyJoinRanks.rank338 72277
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1097⟩
    · exact ⟨_, cover1098⟩
    · exact ⟨_, cover1099⟩
    · exact ⟨_, cover1100⟩
    · exact ⟨_, cover1101⟩
    · exact ⟨_, cover1102⟩
    · exact ⟨_, cover1103⟩
    · exact ⟨_, cover1106⟩
    · exact ⟨_, cover1109⟩
    · exact ⟨_, cover1108⟩
    · exact ⟨_, cover1107⟩

def price : EarlyPrice := ⟨3, 39, 10, 65/100, 60/100, ![1562392580268, 244063230402, 47824626150, 2452567950], 1047077354530539⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons35

end Merged_CP_EarlyJoinRescuePlans4

-- merge9 module CP_EarlyJoinCases3
section Merged_CP_EarlyJoinCases3

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons28
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4369,103,1185,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons28.plan Lower6960.EarlyJoinRescueData.CubicSingletons28.plan Lower6960.EarlyJoinRescueData.CubicSingletons28.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 32 32 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons28.plan, Lower6960.EarlyJoinMainCases.CubicSingletons28.price, Lower6960.EarlyJoinMainCases.CubicSingletons28.valid, Lower6960.EarlyJoinMainCases.CubicSingletons28.priced, Lower6960.EarlyJoinMainCases.CubicSingletons28.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons28.plan, Lower6960.EarlyJoinRescueData.CubicSingletons28.price, Lower6960.EarlyJoinRescueData.CubicSingletons28.sources, Lower6960.EarlyJoinRescueData.CubicSingletons28.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 206624228777451059 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons28

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons29
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4344,94,1136,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons29.plan Lower6960.EarlyJoinRescueData.CubicSingletons29.plan Lower6960.EarlyJoinRescueData.CubicSingletons29.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 33 33 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons29.plan, Lower6960.EarlyJoinMainCases.CubicSingletons29.price, Lower6960.EarlyJoinMainCases.CubicSingletons29.valid, Lower6960.EarlyJoinMainCases.CubicSingletons29.priced, Lower6960.EarlyJoinMainCases.CubicSingletons29.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons29.plan, Lower6960.EarlyJoinRescueData.CubicSingletons29.price, Lower6960.EarlyJoinRescueData.CubicSingletons29.sources, Lower6960.EarlyJoinRescueData.CubicSingletons29.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 205363102971862870 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons29

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons3
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,5119,155,5614,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons3.plan Lower6960.EarlyJoinRescueData.CubicSingletons3.plan Lower6960.EarlyJoinRescueData.CubicSingletons3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 7 7 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons3.plan, Lower6960.EarlyJoinMainCases.CubicSingletons3.price, Lower6960.EarlyJoinMainCases.CubicSingletons3.valid, Lower6960.EarlyJoinMainCases.CubicSingletons3.priced, Lower6960.EarlyJoinMainCases.CubicSingletons3.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons3.plan, Lower6960.EarlyJoinRescueData.CubicSingletons3.price, Lower6960.EarlyJoinRescueData.CubicSingletons3.sources, Lower6960.EarlyJoinRescueData.CubicSingletons3.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 222535523070760413 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons3

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons30
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4319,94,1085,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons30.plan Lower6960.EarlyJoinRescueData.CubicSingletons30.plan Lower6960.EarlyJoinRescueData.CubicSingletons30.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 34 34 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons30.plan, Lower6960.EarlyJoinMainCases.CubicSingletons30.price, Lower6960.EarlyJoinMainCases.CubicSingletons30.valid, Lower6960.EarlyJoinMainCases.CubicSingletons30.priced, Lower6960.EarlyJoinMainCases.CubicSingletons30.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons30.plan, Lower6960.EarlyJoinRescueData.CubicSingletons30.price, Lower6960.EarlyJoinRescueData.CubicSingletons30.sources, Lower6960.EarlyJoinRescueData.CubicSingletons30.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 204217652447777540 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons30

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons31
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4288,87,1064,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons31.plan Lower6960.EarlyJoinRescueData.CubicSingletons31.plan Lower6960.EarlyJoinRescueData.CubicSingletons31.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 35 35 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons31.plan, Lower6960.EarlyJoinMainCases.CubicSingletons31.price, Lower6960.EarlyJoinMainCases.CubicSingletons31.valid, Lower6960.EarlyJoinMainCases.CubicSingletons31.priced, Lower6960.EarlyJoinMainCases.CubicSingletons31.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons31.plan, Lower6960.EarlyJoinRescueData.CubicSingletons31.price, Lower6960.EarlyJoinRescueData.CubicSingletons31.sources, Lower6960.EarlyJoinRescueData.CubicSingletons31.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 203510385243512873 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons31

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons32
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4264,86,1017,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons32.plan Lower6960.EarlyJoinRescueData.CubicSingletons32.plan Lower6960.EarlyJoinRescueData.CubicSingletons32.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 36 36 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons32.plan, Lower6960.EarlyJoinMainCases.CubicSingletons32.price, Lower6960.EarlyJoinMainCases.CubicSingletons32.valid, Lower6960.EarlyJoinMainCases.CubicSingletons32.priced, Lower6960.EarlyJoinMainCases.CubicSingletons32.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons32.plan, Lower6960.EarlyJoinRescueData.CubicSingletons32.price, Lower6960.EarlyJoinRescueData.CubicSingletons32.sources, Lower6960.EarlyJoinRescueData.CubicSingletons32.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 202941406114397062 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons32

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons33
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4240,81,972,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons33.plan Lower6960.EarlyJoinRescueData.CubicSingletons33.plan Lower6960.EarlyJoinRescueData.CubicSingletons33.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 37 37 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons33.plan, Lower6960.EarlyJoinMainCases.CubicSingletons33.price, Lower6960.EarlyJoinMainCases.CubicSingletons33.valid, Lower6960.EarlyJoinMainCases.CubicSingletons33.priced, Lower6960.EarlyJoinMainCases.CubicSingletons33.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons33.plan, Lower6960.EarlyJoinRescueData.CubicSingletons33.price, Lower6960.EarlyJoinRescueData.CubicSingletons33.sources, Lower6960.EarlyJoinRescueData.CubicSingletons33.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 201731535767525219 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons33

end Merged_CP_EarlyJoinCases3

-- merge9 module CP_EarlyJoinCases4
section Merged_CP_EarlyJoinCases4

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons34
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨338,4217,79,945,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons34.plan Lower6960.EarlyJoinRescueData.CubicSingletons34.plan Lower6960.EarlyJoinRescueData.CubicSingletons34.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 38 38 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons34.plan, Lower6960.EarlyJoinMainCases.CubicSingletons34.price, Lower6960.EarlyJoinMainCases.CubicSingletons34.valid, Lower6960.EarlyJoinMainCases.CubicSingletons34.priced, Lower6960.EarlyJoinMainCases.CubicSingletons34.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons34.plan, Lower6960.EarlyJoinRescueData.CubicSingletons34.price, Lower6960.EarlyJoinRescueData.CubicSingletons34.sources, Lower6960.EarlyJoinRescueData.CubicSingletons34.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 201147956292401886 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons34

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons35
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4194,78,917,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons35.plan Lower6960.EarlyJoinRescueData.CubicSingletons35.plan Lower6960.EarlyJoinRescueData.CubicSingletons35.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 39 39 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons35.plan, Lower6960.EarlyJoinMainCases.CubicSingletons35.price, Lower6960.EarlyJoinMainCases.CubicSingletons35.valid, Lower6960.EarlyJoinMainCases.CubicSingletons35.priced, Lower6960.EarlyJoinMainCases.CubicSingletons35.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons35.plan, Lower6960.EarlyJoinRescueData.CubicSingletons35.price, Lower6960.EarlyJoinRescueData.CubicSingletons35.sources, Lower6960.EarlyJoinRescueData.CubicSingletons35.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 201331019435418632 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons35

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons36
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4172,73,919,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons36.plan Lower6960.EarlyJoinRescueData.CubicSingletons36.plan Lower6960.EarlyJoinRescueData.CubicSingletons36.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 40 40 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons36.plan, Lower6960.EarlyJoinMainCases.CubicSingletons36.price, Lower6960.EarlyJoinMainCases.CubicSingletons36.valid, Lower6960.EarlyJoinMainCases.CubicSingletons36.priced, Lower6960.EarlyJoinMainCases.CubicSingletons36.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons36.plan, Lower6960.EarlyJoinRescueData.CubicSingletons36.price, Lower6960.EarlyJoinRescueData.CubicSingletons36.sources, Lower6960.EarlyJoinRescueData.CubicSingletons36.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 200826012340241697 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons36

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons4
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,5085,157,5197,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons4.plan Lower6960.EarlyJoinRescueData.CubicSingletons4.plan Lower6960.EarlyJoinRescueData.CubicSingletons4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 8 8 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons4.plan, Lower6960.EarlyJoinMainCases.CubicSingletons4.price, Lower6960.EarlyJoinMainCases.CubicSingletons4.valid, Lower6960.EarlyJoinMainCases.CubicSingletons4.priced, Lower6960.EarlyJoinMainCases.CubicSingletons4.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons4.plan, Lower6960.EarlyJoinRescueData.CubicSingletons4.price, Lower6960.EarlyJoinRescueData.CubicSingletons4.sources, Lower6960.EarlyJoinRescueData.CubicSingletons4.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 223168329293412300 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons4

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons5
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,5052,145,5066,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons5.plan Lower6960.EarlyJoinRescueData.CubicSingletons5.plan Lower6960.EarlyJoinRescueData.CubicSingletons5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 9 9 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons5.plan, Lower6960.EarlyJoinMainCases.CubicSingletons5.price, Lower6960.EarlyJoinMainCases.CubicSingletons5.valid, Lower6960.EarlyJoinMainCases.CubicSingletons5.priced, Lower6960.EarlyJoinMainCases.CubicSingletons5.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons5.plan, Lower6960.EarlyJoinRescueData.CubicSingletons5.price, Lower6960.EarlyJoinRescueData.CubicSingletons5.sources, Lower6960.EarlyJoinRescueData.CubicSingletons5.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 223060712500792253 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons5

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons6
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,5027,132,4721,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons6.plan Lower6960.EarlyJoinRescueData.CubicSingletons6.plan Lower6960.EarlyJoinRescueData.CubicSingletons6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 10 10 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons6.plan, Lower6960.EarlyJoinMainCases.CubicSingletons6.price, Lower6960.EarlyJoinMainCases.CubicSingletons6.valid, Lower6960.EarlyJoinMainCases.CubicSingletons6.priced, Lower6960.EarlyJoinMainCases.CubicSingletons6.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons6.plan, Lower6960.EarlyJoinRescueData.CubicSingletons6.price, Lower6960.EarlyJoinRescueData.CubicSingletons6.sources, Lower6960.EarlyJoinRescueData.CubicSingletons6.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 224172893538708241 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons6

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons7
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4994,124,4584,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons7.plan Lower6960.EarlyJoinRescueData.CubicSingletons7.plan Lower6960.EarlyJoinRescueData.CubicSingletons7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 11 11 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons7.plan, Lower6960.EarlyJoinMainCases.CubicSingletons7.price, Lower6960.EarlyJoinMainCases.CubicSingletons7.valid, Lower6960.EarlyJoinMainCases.CubicSingletons7.priced, Lower6960.EarlyJoinMainCases.CubicSingletons7.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons7.plan, Lower6960.EarlyJoinRescueData.CubicSingletons7.price, Lower6960.EarlyJoinRescueData.CubicSingletons7.sources, Lower6960.EarlyJoinRescueData.CubicSingletons7.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 224551580825977803 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons7

end Merged_CP_EarlyJoinCases4
