import ProximityPrize.SubmissionLower.R6970Height2313MainReuse
import ProximityPrize.SubmissionLower.R6970Height2313Helper
import ProximityPrize.SubmissionLower.R6970Height2313MainFast
import ProximityPrize.SubmissionLower.Z6969FastCeil
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalGeometry
import ProximityPrize.SubmissionLower.Z6969Pack0632
import ProximityPrize.SubmissionLower.Z6969Pack0700
import ProximityPrize.SubmissionLower.Z6969Pack0711
import ProximityPrize.SubmissionLower.Z6969Pack0720
import ProximityPrize.SubmissionLower.Band2327_MainFree
import ProximityPrize.SubmissionLower.Band2327_MainHeads

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal0
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal0.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree1_0, Koala6971.Band2327.MainFree.bankfree8_0, Koala6971.Band2327.MainFree.bankfree14_0, Koala6971.Band2327.MainFree.bankfree21_0, Koala6971.Band2327.MainFree.bankfree30_1, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree73_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree111_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree145_0, Koala6971.Band2327.MainFree.bankfree119_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree208_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1204
    historyValues := [![14004, 175565, 817414, 4588168],
    ![23965/2, 296485/2, 671145, 3690379],
    ![17372/3, 642572/9, 630208, 3356224],
    ![7059/2, 43229, 3148042/9, 17140438/9],
    ![15956/9, 67039/3, 1807291/8, 10121311/8],
    ![73046/81, 972692/81, 123018, 13092785/18],
    ![73648/121, 10266, 5612896/49, 13092785/18],
    ![73648/121, 10266, 5612896/49, 10870715/18],
    ![73648/121, 95140/11, 96122, 412164],
    ![232688/441, 3479248/441, 3825583/49, 412164],
    ![232688/441, 3479248/441, 3825583/49, 412164],
    ![5584/11, 3479248/441, 307241/4, 412164],
    ![5584/11, 3162248/441, 507223/7, 62932508/225],
    ![5584/11, 3162248/441, 507223/7, 62932508/225],
    ![1645901/3362, 10738590/1681, 48030616/841, 62932508/225],
    ![1333371/3362, 10738590/1681, 48030616/841, 62932508/225],
    ![1333371/3362, 2529928/441, 7130552/147, 97357689/400],
    ![1333371/3362, 15188075/2738, 7130552/147, 19366865/81],
    ![953281/2738, 15188075/2738, 7130552/147, 19366865/81],
    ![930251/2738, 15188075/2738, 7130552/147, 19366865/81],
    ![459746/1369, 15188075/2738, 7130552/147, 19366865/81]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 19, 0, 3, 0, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 2 308334 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 8714, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1204⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free1_0
    · exact Koala6971.Band2327.MainFree.free8_0
    · exact Koala6971.Band2327.MainFree.free14_0
    · exact Koala6971.Band2327.MainFree.free21_0
    · exact Koala6971.Band2327.MainFree.free30_1
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free73_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free111_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free145_0
    · exact Koala6971.Band2327.MainFree.free119_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free208_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3338437096912429/6134542498791424, 2679091908545334764547751/3117546748282808393793536, [366681366, 366057846, 366057843, 366057847, 366057848, 366057847, 366057849, 366057849, 160052710, 160297750, 160297724, 160052944, 70418531, 84234143, 74358530, 102063638, 112501519, 112501519, 130527733, 217166559, 240136493], [941269, 942977, 942977, 942977, 942977, 942977, 942977, 942977, 2399035, 2394962, 2394962, 2399031, 5691176, 4729169, 5378127, 3866421, 3490156, 3490156, 2976744, 1717644, 1528845], ![127469253214260, 1603032254610, 258428205210, 4153285640], 208756926384549724⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal0

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal1
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal1.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree1_0, Koala6971.Band2327.MainFree.bankfree8_0, Koala6971.Band2327.MainFree.bankfree14_0, Koala6971.Band2327.MainFree.bankfree21_0, Koala6971.Band2327.MainFree.bankfree31_1, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree73_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree111_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree145_0, Koala6971.Band2327.MainFree.bankfree119_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree209_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1203
    historyValues := [![14019, 175028, 815931, 4559259],
    ![23965/2, 589155/4, 1333679/2, 7288435/2],
    ![17372/3, 212810/3, 630208, 3356224],
    ![7059/2, 687195/16, 1042553/3, 16926035/9],
    ![32167/18, 790505/36, 223592, 19541955/16],
    ![73046/81, 107435/9, 2201135/18, 25858025/36],
    ![73648/121, 1236300/121, 798074/7, 25858025/36],
    ![73648/121, 1236300/121, 798074/7, 21469475/36],
    ![73648/121, 1038910/121, 4675861/49, 412164],
    ![232688/441, 1153718/147, 7610291/98, 412164],
    ![232688/441, 1153718/147, 7610291/98, 412164],
    ![5584/11, 1153718/147, 307241/4, 412164],
    ![5584/11, 3138050/441, 7047167/98, 12429062/45],
    ![5584/11, 3138050/441, 7047167/98, 12429062/45],
    ![1645901/3362, 10673190/1681, 1646140/29, 12429062/45],
    ![1333371/3362, 10673190/1681, 1646140/29, 12429062/45],
    ![1333371/3362, 7579660/1323, 7094600/147, 481966050/2209],
    ![1333371/3362, 30203495/5476, 7094600/147, 481966050/2209],
    ![953281/2738, 30203495/5476, 7094600/147, 481966050/2209],
    ![930251/2738, 30203495/5476, 7094600/147, 481966050/2209],
    ![459746/1369, 30203495/5476, 7094600/147, 481966050/2209]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 19, 0, 3, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 3 308320 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 8605, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1203⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free1_0
    · exact Koala6971.Band2327.MainFree.free8_0
    · exact Koala6971.Band2327.MainFree.free14_0
    · exact Koala6971.Band2327.MainFree.free21_0
    · exact Koala6971.Band2327.MainFree.free31_1
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free73_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free111_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free145_0
    · exact Koala6971.Band2327.MainFree.free119_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free209_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨333469734160183/611587075342336, 2160009568910302987396909/2478878269302169906708480, [364708621, 364103014, 364103009, 364103009, 364103012, 364103012, 364103013, 364103013, 164256829, 164260239, 164256911, 164260230, 62629727, 83506303, 74028296, 101308911, 112061675, 112061675, 130103828, 216742654, 239812836], [946674, 948333, 948333, 948333, 948333, 948333, 948333, 948333, 2329156, 2329099, 2329155, 2329100, 6425369, 4772375, 5404366, 3898265, 3505421, 3505421, 2986035, 1721128, 1531505], ![127297449605520, 1602641212164, 257923758260, 4171450990], 207337300933051007⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal1

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal2
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal2.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree1_0, Koala6971.Band2327.MainFree.bankfree8_0, Koala6971.Band2327.MainFree.bankfree14_0, Koala6971.Band2327.MainFree.bankfree22_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree73_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree111_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree145_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1202
    historyValues := [![14037, 174661, 813884, 4532918],
    ![23965/2, 585375/4, 1325147/2, 7196959/2],
    ![17372/3, 211442/3, 630208, 3356224],
    ![28537/8, 343337/8, 1028873/3, 16484180/9],
    ![16211/9, 782029/36, 3564627/16, 19126747/16],
    ![73046/81, 106799/9, 2188067/18, 25533485/36],
    ![73648/121, 1230468/121, 5560382/49, 25533485/36],
    ![73648/121, 1230468/121, 5560382/49, 21200015/36],
    ![73648/121, 1031350/121, 663151/7, 412164],
    ![232688/441, 1147742/147, 7569791/98, 412164],
    ![232688/441, 1147742/147, 7569791/98, 412164],
    ![5584/11, 1147742/147, 307241/4, 412164],
    ![5584/11, 3114074/441, 999101/14, 61365334/225],
    ![5584/11, 3114074/441, 999101/14, 61365334/225],
    ![1645901/3362, 10608390/1681, 47448188/841, 61365334/225],
    ![668847/1681, 10608390/1681, 47448188/841, 61365334/225],
    ![668847/1681, 7524364/1323, 7094600/147, 3485689/16],
    ![668847/1681, 810327/148, 135019703/2809, 3485689/16],
    ![953281/2738, 810327/148, 135019703/2809, 3485689/16],
    ![930251/2738, 810327/148, 135019703/2809, 3485689/16],
    ![459746/1369, 810327/148, 135019703/2809, 3485689/16]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 19, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 4 308300 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 8497, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1202⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free1_0
    · exact Koala6971.Band2327.MainFree.free8_0
    · exact Koala6971.Band2327.MainFree.free14_0
    · exact Koala6971.Band2327.MainFree.free22_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free73_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free111_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free145_0
    · exact Koala6971.Band2327.MainFree.free120_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨2224407668413747/4068692199473152, 4841453294542413588759113/5485526020211947209752576, [362778591, 362172443, 362172442, 362172443, 362172443, 362172444, 362172444, 362172444, 166390512, 166446079, 166446068, 166390769, 70820441, 82785141, 71306164, 100626662, 110921009, 110921009, 129700497, 216339323, 239503877], [951962, 953622, 953622, 953622, 953622, 953622, 953622, 953622, 2293691, 2292768, 2292768, 2293687, 5659243, 4815185, 5620650, 3927051, 3545006, 3545006, 2994876, 1724443, 1534045], ![127133447989140, 1602269186420, 257443794370, 4218557140], 205976566980670261⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal2

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal3
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal3.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree1_0, Koala6971.Band2327.MainFree.bankfree8_0, Koala6971.Band2327.MainFree.bankfree14_0, Koala6971.Band2327.MainFree.bankfree23_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree73_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree111_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree145_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree182_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1201
    historyValues := [![14048, 174209, 812310, 4507803],
    ![23965/2, 581595/4, 1316615/2, 7105483/2],
    ![17372/3, 210074/3, 630208, 3356224],
    ![3599, 168877/4, 1020494/3, 15947489/9],
    ![16211/9, 776953/36, 3541407/16, 18883639/16],
    ![73046/81, 106163/9, 2174999/18, 25208945/36],
    ![73648/121, 1224636/121, 5534246/49, 25208945/36],
    ![73648/121, 1224636/121, 5534246/49, 20930555/36],
    ![73648/121, 1023790/121, 4608253/49, 412164],
    ![232688/441, 1141766/147, 153659/2, 412164],
    ![232688/441, 1141766/147, 153659/2, 412164],
    ![5584/11, 1141766/147, 307241/4, 412164],
    ![5584/11, 3090098/441, 6940247/98, 60585358/225],
    ![5584/11, 3090098/441, 6940247/98, 60585358/225],
    ![1645901/3362, 10543590/1681, 47158316/841, 60585358/225],
    ![668847/1681, 10543590/1681, 47158316/841, 60585358/225],
    ![668847/1681, 7469068/1323, 7094600/147, 3485689/16],
    ![668847/1681, 29769663/5476, 134069411/2809, 3485689/16],
    ![957173/2738, 29769663/5476, 134069411/2809, 3485689/16],
    ![930251/2738, 29769663/5476, 134069411/2809, 3485689/16],
    ![459746/1369, 29769663/5476, 134069411/2809, 3485689/16]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 19, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 5 308275 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 8389, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1201⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free1_0
    · exact Koala6971.Band2327.MainFree.free8_0
    · exact Koala6971.Band2327.MainFree.free14_0
    · exact Koala6971.Band2327.MainFree.free23_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free73_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free111_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free145_0
    · exact Koala6971.Band2327.MainFree.free120_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free182_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6671613783439697/12174467501391872, 21980918330230441731357205/24557183792209728737640448, [360815190, 360208710, 360208710, 360208712, 360208712, 360208711, 360208711, 360208711, 164792762, 164925113, 164925104, 164792818, 82129874, 82063978, 74108143, 99878026, 111138755, 111138755, 129336243, 215773265, 239072005], [957341, 959002, 959002, 959002, 959002, 959002, 959002, 959002, 2320248, 2318048, 2318048, 2320247, 4854083, 4857995, 5398022, 3958638, 3537450, 3537450, 3002859, 1729096, 1537595], ![126904201694100, 1601747279366, 256770185350, 4209565500], 204553079964939132⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal3

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal4
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal4.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree1_0, Koala6971.Band2327.MainFree.bankfree8_0, Koala6971.Band2327.MainFree.bankfree14_0, Koala6971.Band2327.MainFree.bankfree23_0, Koala6971.Band2327.MainFree.bankfree26_0, Koala6971.Band2327.MainFree.bankfree38_0, Koala6971.Band2327.MainFree.bankfree49_0, Koala6971.Band2327.MainFree.bankfree62_0, Koala6971.Band2327.MainFree.bankfree73_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree116_1, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree148_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree182_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1200
    historyValues := [![14287, 173094, 805876, 4366139],
    ![23965/2, 288925/2, 654081, 3507427],
    ![17372/3, 626156/9, 630208, 3356224],
    ![3599, 335507/8, 3041152/9, 15744082/9],
    ![60658/25, 722768/25, 211854, 1110916],
    ![69802/49, 819502/49, 3708252/25, 19346752/25],
    ![20312/25, 242307/25, 760463/8, 7991929/16],
    ![20312/25, 242307/25, 760463/8, 7991929/16],
    ![232688/441, 3407536/441, 3744583/49, 7991929/16],
    ![232688/441, 3407536/441, 3744583/49, 49426976/121],
    ![5584/11, 3407536/441, 3744583/49, 49426976/121],
    ![5584/11, 74966/11, 14382232/225, 6758112/25],
    ![5584/11, 74966/11, 14382232/225, 28063557/121],
    ![5584/11, 10093816/1681, 45328408/841, 28063557/121],
    ![668847/1681, 10093816/1681, 45328408/841, 28063557/121],
    ![668847/1681, 2471428/441, 7094600/147, 3485689/16],
    ![668847/1681, 14779597/2738, 133127918/2809, 3485689/16],
    ![957173/2738, 14779597/2738, 133127918/2809, 3485689/16],
    ![930251/2738, 14779597/2738, 133127918/2809, 3485689/16],
    ![459746/1369, 14779597/2738, 133127918/2809, 3485689/16]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 19, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 6 308244 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 8282, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1200⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free1_0
    · exact Koala6971.Band2327.MainFree.free8_0
    · exact Koala6971.Band2327.MainFree.free14_0
    · exact Koala6971.Band2327.MainFree.free23_0
    · exact Koala6971.Band2327.MainFree.free26_0
    · exact Koala6971.Band2327.MainFree.free38_0
    · exact Koala6971.Band2327.MainFree.free49_0
    · exact Koala6971.Band2327.MainFree.free62_0
    · exact Koala6971.Band2327.MainFree.free73_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free116_1
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free148_0
    · exact Koala6971.Band2327.MainFree.free120_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free182_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6614710613592011/12098731545460736, 42733113064976007223590415/48505198667061186604826624, [359526442, 358975923, 358975922, 358975924, 358975926, 358975924, 160834826, 160834826, 161438852, 161438843, 161395733, 119658634, 76694018, 69510286, 96436755, 109771408, 109771408, 128775427, 215212448, 238644132], [960872, 962380, 962380, 962380, 962380, 962380, 2386035, 2386035, 2375995, 2375995, 2376712, 3272088, 5212682, 5767227, 4103835, 3584902, 3584902, 3017311, 1733705, 1541111], ![126677078148240, 1601759870508, 256102813120, 4266033380], 202793053148909167⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal4

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal5
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal5.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree1_0, Koala6971.Band2327.MainFree.bankfree8_0, Koala6971.Band2327.MainFree.bankfree14_0, Koala6971.Band2327.MainFree.bankfree20_0, Koala6971.Band2327.MainFree.bankfree25_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree62_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree116_0, Koala6971.Band2327.MainFree.bankfree121_0, Koala6971.Band2327.MainFree.bankfree148_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree182_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1199
    historyValues := [![14265, 172184, 801387, 4218973],
    ![23965/2, 574105/4, 1299709/2, 6924225/2],
    ![17372/3, 622090/9, 630208, 3356224],
    ![28151/8, 670755/16, 1014826/3, 1793050],
    ![60148/25, 28906, 211365, 4558225/4],
    ![16211/9, 766895/36, 211365, 4558225/4],
    ![18775/16, 861195/64, 132886, 651249],
    ![86978/121, 1012630/121, 4552463/49, 23535825/49],
    ![86978/121, 1012630/121, 4552463/49, 23535825/49],
    ![86978/121, 1012630/121, 459536/5, 48788400/121],
    ![127905/242, 1820443/242, 549021/8, 48788400/121],
    ![127905/242, 3122020/441, 549021/8, 764744/3],
    ![672960/1681, 3122020/441, 549021/8, 764744/3],
    ![672960/1681, 10022340/1681, 45010404/841, 764744/3],
    ![672960/1681, 29348725/5476, 132186425/2809, 106343125/486],
    ![957173/2738, 29348725/5476, 132186425/2809, 106343125/486],
    ![930251/2738, 29348725/5476, 132186425/2809, 106343125/486],
    ![459746/1369, 29348725/5476, 132186425/2809, 106343125/486]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 7, 0, 0, 0, 0, 6, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 7 308207 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 8175, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1199⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free1_0
    · exact Koala6971.Band2327.MainFree.free8_0
    · exact Koala6971.Band2327.MainFree.free14_0
    · exact Koala6971.Band2327.MainFree.free20_0
    · exact Koala6971.Band2327.MainFree.free25_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free62_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free116_0
    · exact Koala6971.Band2327.MainFree.free121_0
    · exact Koala6971.Band2327.MainFree.free148_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free182_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨13910112036681716008558291489/25449942429939773052039462912, 34686436/39230919, [356506933, 355896166, 355896166, 355896165, 355896171, 355896169, 355896173, 183338938, 183338932, 183338929, 183338930, 80997037, 77453226, 111722398, 109875656, 128214610, 214651632, 238216259], [969145, 970818, 970818, 970818, 970818, 970818, 970818, 2070810, 2070810, 2070810, 2070810, 4921331, 5160264, 3517195, 3581284, 3032984, 1738315, 1544628], ![126449954602380, 1602221629516, 255435442080, 4261727960], 200917985047692989⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal5

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal6
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal6.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree8_0, Koala6971.Band2327.MainFree.bankfree14_0, Koala6971.Band2327.MainFree.bankfree23_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree115_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree148_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1198
    historyValues := [![14457, 171815, 803958, 4292841],
    ![23965/2, 570395/4, 1291335/2, 6834443/2],
    ![17372/3, 618062/9, 630208, 3356224],
    ![3599, 165517/4, 3000682/9, 15339169/9],
    ![16211/9, 84657/4, 3472607/16, 18163319/16],
    ![73046/81, 938507/81, 712093/6, 24247345/36],
    ![73648/121, 1207356/121, 5456806/49, 24247345/36],
    ![73648/121, 1207356/121, 5456806/49, 20132155/36],
    ![73648/121, 1005039/121, 644604/7, 1615441/4],
    ![127905/242, 1811221/242, 549021/8, 1615441/4],
    ![127905/242, 1811221/242, 549021/8, 47122960/121],
    ![5584/11, 1811221/242, 549021/8, 47122960/121],
    ![5584/11, 3061510/441, 549021/8, 12574116/49],
    ![5584/11, 100799/15, 9016324/147, 114716973/484],
    ![5584/11, 9951532/1681, 44695372/841, 114716973/484],
    ![668847/1681, 9951532/1681, 44695372/841, 114716973/484],
    ![668847/1681, 2425438/441, 6545648/135, 10384803/46],
    ![668847/1681, 29140223/5476, 131253731/2809, 314892725/1458],
    ![479479/1369, 29140223/5476, 131253731/2809, 314892725/1458],
    ![930251/2738, 29140223/5476, 131253731/2809, 314892725/1458],
    ![459746/1369, 29140223/5476, 131253731/2809, 314892725/1458]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 10, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 8 308165 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 8069, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1198⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free8_0
    · exact Koala6971.Band2327.MainFree.free14_0
    · exact Koala6971.Band2327.MainFree.free23_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free85_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free115_0
    · exact Koala6971.Band2327.MainFree.free144_0
    · exact Koala6971.Band2327.MainFree.free148_0
    · exact Koala6971.Band2327.MainFree.free120_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨437830372677059/800647238647808, 2853205065781095271415317/3186267884731718424330240, [356759023, 356241878, 356241877, 356241880, 356241883, 356241881, 356241881, 356241881, 168579677, 169026046, 169026037, 168579809, 118747237, 74761675, 74594654, 94854755, 108370946, 108370946, 127751588, 214096056, 237792384], [968454, 969871, 969871, 969871, 969871, 969871, 969871, 969871, 2257304, 2249885, 2249885, 2257302, 3297558, 5346096, 5359366, 4170584, 3633504, 3633504, 3045923, 1742882, 1548112], ![126224953274880, 1602679000896, 254774306640, 4323869760], 200511298254495626⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal6

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal7
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal7.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree2_0, Koala6971.Band2327.MainFree.bankfree8_0, Koala6971.Band2327.MainFree.bankfree14_0, Koala6971.Band2327.MainFree.bankfree23_0, Koala6971.Band2327.MainFree.bankfree25_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree73_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree121_0, Koala6971.Band2327.MainFree.bankfree152_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1197
    historyValues := [![14393, 170464, 797733, 4167145],
    ![23965/2, 141680, 641520, 3372754],
    ![17372/3, 614072/9, 630208, 3356224],
    ![3599, 328829/8, 2980732/9, 15139564/9],
    ![60148/25, 713366/25, 211365, 4558225/4],
    ![16211/9, 126163/6, 211365, 4481741/4],
    ![18775/16, 424795/32, 132886, 651249],
    ![86978/121, 999126/121, 4492328/49, 22928356/49],
    ![86978/121, 999126/121, 4492328/49, 22928356/49],
    ![232688/441, 3354748/441, 3684958/49, 22928356/49],
    ![232688/441, 3354748/441, 3684958/49, 6213911/18],
    ![232688/441, 827159/121, 4846208/75, 18938392/75],
    ![672960/1681, 827159/121, 4846208/75, 18938392/75],
    ![672960/1681, 9913304/1681, 44439408/841, 204738512/841],
    ![672960/1681, 2408428/441, 1300024/27, 5124834/23],
    ![479479/1369, 2408428/441, 1300024/27, 5124834/23],
    ![479479/1369, 7233422/1369, 130329836/2809, 31080625/144],
    ![930251/2738, 7233422/1369, 130329836/2809, 31080625/144],
    ![459746/1369, 7233422/1369, 130329836/2809, 31080625/144]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 9 308117 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7964, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1197⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free2_0
    · exact Koala6971.Band2327.MainFree.free8_0
    · exact Koala6971.Band2327.MainFree.free14_0
    · exact Koala6971.Band2327.MainFree.free23_0
    · exact Koala6971.Band2327.MainFree.free25_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free73_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free121_0
    · exact Koala6971.Band2327.MainFree.free152_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3266259888288359/5957615473393664, 5333638632093648025972783/5880625852053468806643712, [352859790, 352344376, 352344373, 352344381, 352344377, 352344378, 352344380, 159389323, 159389323, 159548176, 159548165, 80604896, 82992655, 94328418, 103561997, 103561997, 127201254, 213545722, 237372509], [979137, 980549, 980549, 980549, 980549, 980549, 980549, 2410061, 2410061, 2407421, 2407421, 4944609, 4802866, 4195830, 3803201, 3803201, 3061303, 1747405, 1551563], ![126002075227380, 1603131991216, 254119409180, 4525809190], 197748245452127742⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal7

namespace Koala6971.Band2327.MainCases.NormalSeedOne0
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.NormalSeedOne0.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree23_0, Koala6971.Band2327.MainFree.bankfree26_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree112_0, Koala6971.Band2327.MainFree.bankfree108_1, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1205
    historyValues := [![14807, 172311, 807068, 4116394],
    ![12303, 148436, 670804, 3582544],
    ![53398/9, 643676/9, 620224, 3104644],
    ![3599, 346889/8, 349348, 16774424/9],
    ![60658/25, 746616/25, 425125/2, 1162562],
    ![16211/9, 398699/18, 425125/2, 1162562],
    ![18775/16, 448445/32, 132886, 651249],
    ![89110/121, 1044800/121, 676320/7, 480249],
    ![89110/121, 1044800/121, 168893/2, 3971903/9],
    ![127905/242, 938453/121, 15563536/225, 3971903/9],
    ![127905/242, 50948/7, 15563536/225, 2523664/9],
    ![73733/150, 50948/7, 15563536/225, 2523664/9],
    ![668847/1681, 50948/7, 15563536/225, 2523664/9],
    ![668847/1681, 10465880/1681, 46997968/841, 19315736/75],
    ![668847/1681, 7656327/1369, 2335925/48, 124322500/529],
    ![953281/2738, 7656327/1369, 2335925/48, 124322500/529],
    ![930251/2738, 7656327/1369, 2335925/48, 124322500/529],
    ![459746/1369, 7656327/1369, 2335925/48, 124322500/529]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 3, 0, 0, 5, 5, 0, 0, 7, 0, 0, 0, 0, 6, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 13, 12, 0, 3, 23, 22, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 1 308341 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 8824, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1205⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free23_0
    · exact Koala6971.Band2327.MainFree.free26_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free112_0
    · exact Koala6971.Band2327.MainFree.free108_1
    · exact Koala6971.Band2327.MainFree.free120_0
    · exact Koala6971.Band2327.MainFree.free150_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6375960101800823/12043555488923648, 18072912067122200878664075/24031896617247440411557888, [371589750, 370992289, 370992283, 370992282, 370992289, 370992286, 370992291, 157144976, 157144976, 157144976, 115270357, 90725721, 91317966, 117314232, 115567675, 130907428, 217546254, 240428068], [927821, 929458, 929458, 929458, 929458, 929458, 929458, 2447365, 2447365, 2447365, 3394722, 4377450, 4347594, 3337604, 3386413, 2968422, 1714523, 1526449], ![127624027055760, 1603382372534, 258880042260, 4029831470], 210229315393342649⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.NormalSeedOne0

namespace Koala6971.Band2327.MainCases.QuadraticSingletons0
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons0.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree49_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree153_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree176_0, Koala6971.Band2327.MainFree.bankfree170_0, Koala6971.Band2327.MainFree.bankfree212_0] i
    head := Koala6971.Band2327.MainHeads.src1187
    historyValues := [![15035, 166401, 773437, 3743649],
    ![12303, 131651, 1190543/2, 2825354],
    ![53398/9, 570941/9, 1190543/2, 2825354],
    ![29433/8, 612377/16, 2772070/9, 4272826/3],
    ![63824/25, 660103/25, 409431/2, 3837681/4],
    ![72196/49, 747417/49, 3368527/25, 15497693/25],
    ![20312/25, 891171/100, 760463/8, 7991929/16],
    ![95350/121, 923690/121, 4160663/49, 17870712/49],
    ![95350/121, 923690/121, 673387/9, 12967201/36],
    ![127905/242, 444398/63, 549021/8, 12967201/36],
    ![127905/242, 444398/63, 549021/8, 10686361/36],
    ![127905/242, 69349/11, 2022489/32, 16548502/75],
    ![1358449/3362, 69349/11, 2022489/32, 16548502/75],
    ![1358449/3362, 9232820/1681, 2479011/49, 178540104/841],
    ![1358449/3362, 2245636/441, 6055952/135, 25984906/135],
    ![967337/2738, 2245636/441, 6055952/135, 25984906/135],
    ![938035/2738, 2245636/441, 6055952/135, 25984906/135],
    ![462287/1369, 2245636/441, 6055952/135, 25984906/135],
    ![462287/1369, 6743541/1369, 27891192/625, 118330884/625]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 24, 24] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 19 307309 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6959, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1187⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free30_0
    · exact Koala6971.Band2327.MainFree.free40_0
    · exact Koala6971.Band2327.MainFree.free49_0
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free98_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free153_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free176_0
    · exact Koala6971.Band2327.MainFree.free170_0
    · exact Koala6971.Band2327.MainFree.free212_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨814134152394304508178559829/1482910498843343853765787648, 70812277/75758704, [336286257, 335832430, 335832436, 335832429, 335832437, 335832436, 335832435, 146597493, 146597493, 146597493, 146597493, 73063241, 73063241, 88313769, 101033294, 109247633, 148462782, 101057369, 235588426], [1024545, 1025789, 1025789, 1025789, 1025789, 1025789, 1025789, 2624521, 2624521, 2624521, 2624521, 5481043, 5481043, 4499042, 3909894, 3603079, 2591676, 3908879, 1566227], ![125055048289320, 1605057007124, 212029583400, 4652773860], 184190693280346124⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons0

namespace Koala6971.Band2327.MainCases.RepricedHelperCases0
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.RepricedHelperCases0.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree66_0, Koala6971.Band2327.MainFree.bankfree91_0, Koala6971.Band2327.MainFree.bankfree116_1, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree130_0, Koala6971.Band2327.MainFree.bankfree166_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1426
    historyValues := [![16062, 158863, 733843, 3222576],
    ![25417/2, 225219/2, 522144, 2414916],
    ![54680/9, 491210/9, 522144, 4291485/2],
    ![29433/8, 264801/8, 799540/3, 1030292],
    ![64334/25, 564868/25, 204686, 3728761/4],
    ![17323/9, 100759/6, 1361115/8, 2574891/4],
    ![18775/16, 86055/8, 622482/5, 12187314/25],
    ![89110/121, 798450/121, 517140/7, 7683984/25],
    ![89110/121, 798450/121, 517140/7, 7683984/25],
    ![259130/441, 348142/63, 449295/8, 43080972/169],
    ![259130/441, 632994/121, 2741334/49, 9242424/49],
    ![259130/441, 632994/121, 2741334/49, 20412324/121],
    ![1374849/3362, 632994/121, 2741334/49, 20412324/121],
    ![1374849/3362, 7896696/1681, 2212752/49, 165649],
    ![1374849/3362, 5751308/1323, 21283800/529, 281954340/1849],
    ![953281/2738, 5751308/1323, 21283800/529, 281954340/1849],
    ![953281/2738, 5766236/1369, 103604830/2601, 93010701/625],
    ![462287/1369, 5766236/1369, 103604830/2601, 93010701/625]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 8, 8, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 0, 3, 26, 27, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 41 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5034, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1426⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free66_0
    · exact Koala6971.Band2327.MainFree.free91_0
    · exact Koala6971.Band2327.MainFree.free116_1
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free130_0
    · exact Koala6971.Band2327.MainFree.free166_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨2836275939195664553812633851/5341495839482162077617356800, 67476573/71891330, [301244944, 300960626, 300960626, 300960627, 300960626, 300960628, 300960626, 149346748, 149346748, 149346748, 100320209, 66831781, 66834179, 76861113, 91682888, 89326314, 139969276, 228930142], [1183608, 1185062, 1185062, 1185062, 1185062, 1185062, 1185062, 2576983, 2576983, 2576983, 3939981, 6009889, 6009672, 5201145, 4329197, 4447997, 2769801, 1620954], ![121520697976440, 1612241388608, 206037127800, 5305167900], 161871076970300192⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.RepricedHelperCases0

namespace Koala6971.Band2327.MainCases.RepricedHelperCases1
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.RepricedHelperCases1.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree112_0, Koala6971.Band2327.MainFree.bankfree92_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1683
    historyValues := [![15806, 160907, 745839, 3268604],
    ![25417/2, 116661, 529746, 2414916],
    ![54680/9, 508730/9, 529746, 2332440],
    ![29433/8, 137109/4, 827864/3, 1119936],
    ![64334/25, 585454/25, 204686, 3728761/4],
    ![17323/9, 52241/3, 352707/2, 699732],
    ![18775/16, 356265/32, 3220596/25, 13247712/25],
    ![89110/121, 826920/121, 535536/7, 2166912/7],
    ![89110/121, 826920/121, 673387/9, 2166912/7],
    ![308092/441, 2452172/441, 904475/16, 12780625/64],
    ![65315/96, 2452172/441, 904475/16, 12780625/64],
    ![65315/96, 2452172/441, 904475/16, 20412324/121],
    ![813/2, 2452172/441, 904475/16, 20412324/121],
    ![813/2, 8176664/1681, 2295655/49, 20412324/121],
    ![813/2, 853652/189, 10083525/242, 87142225/529],
    ![953281/2738, 853652/189, 10083525/242, 87142225/529],
    ![953281/2738, 5994093/1369, 6972798/169, 13147876/81],
    ![462287/1369, 5994093/1369, 6972798/169, 13147876/81]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 5 26 643189 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5472, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1683⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free112_0
    · exact Koala6971.Band2327.MainFree.free92_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free129_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨92207304476513370630812727/172545857884596941470121984, 34256214/36546209, [310149076, 309927779, 309927781, 309927782, 309927783, 309927782, 309927781, 154674004, 154674012, 103309256, 103309255, 68495356, 60727298, 79698389, 93951041, 92936131, 142368153, 230760554], [1138070, 1139201, 1139201, 1139201, 1139201, 1139201, 1139201, 2488436, 2488436, 3813865, 3813865, 5859176, 6633318, 5005252, 4214854, 4266018, 2717221, 1605910], ![122492317274280, 1610266805536, 207684498600, 5105357040], 167527204232390729⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 18 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.RepricedHelperCases1

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal10
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal10.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree23_0, Koala6971.Band2327.MainFree.bankfree25_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree116_1, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree125_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1194
    historyValues := [![14914, 168863, 788906, 3909874],
    ![12303, 137897, 1246757/2, 3107118],
    ![53398/9, 598007/9, 620224, 3104644],
    ![3599, 161149/4, 2921642/9, 4849451/3],
    ![60148/25, 699682/25, 211365, 4558225/4],
    ![16211/9, 742361/36, 211365, 17226903/16],
    ![18775/16, 832485/64, 132886, 651249],
    ![89110/121, 968685/121, 627138/7, 3030588/7],
    ![89110/121, 968685/121, 2821097/36, 9186151/24],
    ![127905/242, 3231542/441, 549021/8, 9186151/24],
    ![127905/242, 787515/121, 4573508/75, 6244848/25],
    ![127905/242, 787515/121, 4573508/75, 51864381/242],
    ![677069/1681, 787515/121, 4573508/75, 51864381/242],
    ![677069/1681, 9669600/1681, 43452180/841, 51864381/242],
    ![677069/1681, 2358046/441, 10608784/225, 51864381/242],
    ![479479/1369, 2358046/441, 10608784/225, 51864381/242],
    ![479479/1369, 28321951/5476, 127593347/2809, 597316650/2809],
    ![930251/2738, 28321951/5476, 127593347/2809, 597316650/2809],
    ![459746/1369, 28321951/5476, 127593347/2809, 597316650/2809]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 7, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 12 307939 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7653, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1194⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free23_0
    · exact Koala6971.Band2327.MainFree.free25_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free116_1
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free125_0
    · exact Koala6971.Band2327.MainFree.free150_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨359211268250889/655748900061184, 128262785597950158195079/142489790661501768433664, [349906388, 349396520, 349396520, 349396513, 349396520, 349396519, 349396519, 148286135, 148286135, 148286135, 116465504, 74775366, 74775294, 91972634, 103997062, 103997062, 125571217, 211915684, 236128878], [987229, 988626, 988626, 988626, 988626, 988626, 988626, 2594612, 2594612, 2594612, 3361323, 5345151, 5345156, 4314590, 3785295, 3785295, 3106856, 1760803, 1561785], ![125341931019960, 1604473949052, 252179663960, 4504501050], 194505903250397392⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal10

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal11
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal11.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1193
    historyValues := [![14668, 169618, 791717, 4136993],
    ![12303, 136979, 1238495/2, 3065706],
    ![53398/9, 594029/9, 1238495/2, 3065706],
    ![29433/8, 637833/16, 962306/3, 1545438],
    ![16211/9, 737567/36, 3361237/16, 16997301/16],
    ![73046/81, 911053/81, 2073601/18, 2521195/4],
    ![73648/121, 1179384/121, 5331450/49, 2521195/4],
    ![73648/121, 1179384/121, 5331450/49, 2093305/4],
    ![73648/121, 968261/121, 621220/7, 19194642/49],
    ![127905/242, 3213794/441, 549021/8, 19194642/49],
    ![127905/242, 3213794/441, 549021/8, 44097840/121],
    ![5584/11, 3213794/441, 549021/8, 44097840/121],
    ![5584/11, 1553269/242, 13451008/225, 6280754/25],
    ![5584/11, 1553269/242, 13451008/225, 6280754/25],
    ![5584/11, 9600240/1681, 43143324/841, 198349668/841],
    ![668847/1681, 9600240/1681, 43143324/841, 198349668/841],
    ![668847/1681, 2341522/441, 10535072/225, 5518942/25],
    ![668847/1681, 28121317/5476, 126695849/2809, 589355550/2809],
    ![479479/1369, 28121317/5476, 126695849/2809, 589355550/2809],
    ![930251/2738, 28121317/5476, 126695849/2809, 589355550/2809],
    ![459746/1369, 28121317/5476, 126695849/2809, 589355550/2809]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 13 307868 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7551, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1193⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free85_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free113_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free150_0
    · exact Koala6971.Band2327.MainFree.free120_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨14709198566406501967655798235/26655422074099957269532377088, 622312863/665331079, [347459994, 346928676, 346928672, 346928675, 346928676, 346928680, 346928675, 346928675, 166759996, 166760033, 166774686, 166774663, 82086581, 86732151, 67036473, 90980907, 103280892, 103280892, 125036606, 211381074, 235720999], [993931, 995387, 995387, 995387, 995387, 995387, 995387, 995387, 2287550, 2287549, 2287306, 2287306, 4856653, 4580882, 5991345, 4364585, 3815062, 3815062, 3121796, 1765197, 1565138], ![125125420689180, 1604914313876, 251543478060, 4539923780], 193607356118293584⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal11

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal12
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal12.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree62_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree104_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree125_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1192
    historyValues := [![14880, 167834, 780837, 3857817],
    ![12303, 136070, 615157, 3024700],
    ![53398/9, 590090/9, 615157, 3024700],
    ![29433/8, 316745/8, 2867324/9, 4574300/3],
    ![16211/9, 183205/9, 1669761/8, 8384975/8],
    ![18775/16, 102665/8, 132886, 651249],
    ![86978/121, 966230/121, 620834/7, 21448550/49],
    ![86978/121, 966230/121, 620834/7, 21448550/49],
    ![86978/121, 966230/121, 620834/7, 425395],
    ![127905/242, 3196220/441, 549021/8, 20815300/49],
    ![127905/242, 3196220/441, 549021/8, 50332200/169],
    ![127905/242, 794263/121, 2022489/32, 708644/3],
    ![127905/242, 794263/121, 2022489/32, 25244325/121],
    ![677069/1681, 794263/121, 2022489/32, 25244325/121],
    ![677069/1681, 9531560/1681, 42837496/841, 25244325/121],
    ![677069/1681, 2325160/441, 31386248/675, 25244325/121],
    ![953281/2738, 2325160/441, 31386248/675, 25244325/121],
    ![953281/2738, 6991005/1369, 125641012/2809, 567287700/2809],
    ![930251/2738, 6991005/1369, 125641012/2809, 567287700/2809],
    ![459746/1369, 6991005/1369, 125641012/2809, 567287700/2809]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 7, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 14 307792 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7450, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1192⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free62_0
    · exact Koala6971.Band2327.MainFree.free72_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free104_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free125_0
    · exact Koala6971.Band2327.MainFree.free150_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨71936452771157/130352559423488, 77974837983847885887329/84457649672192828375040, [344634358, 344144949, 344144943, 344144948, 344144947, 344144948, 147650610, 147650610, 147650610, 147650610, 147650610, 114714977, 74534667, 70787152, 90439927, 102652486, 101453735, 124174332, 210813158, 235288698], [1001673, 1003014, 1003014, 1003014, 1003014, 1003014, 2605175, 2605175, 2605175, 2605175, 2605175, 3413340, 5364133, 5661888, 4391857, 3841576, 3892155, 3145893, 1769865, 1568691], ![124895946672360, 1605380640852, 250867658020, 4631664450], 190854667403503241⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal12

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal13
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal13.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree121_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1191
    historyValues := [![14668, 169015, 788300, 4105838],
    ![12303, 135170, 611107, 2984100],
    ![53398/9, 586190/9, 611107, 2984100],
    ![29433/8, 314595/8, 316436, 1504300],
    ![16211/9, 182030/9, 1659011/8, 8272425/8],
    ![73046/81, 900400/81, 1024640/9, 3681125/6],
    ![73648/121, 106230/11, 5282808/49, 3681125/6],
    ![73648/121, 106230/11, 970310/9, 3056375/6],
    ![73648/121, 953990/121, 4285024/49, 381300],
    ![127905/242, 3178820/441, 549021/8, 381300],
    ![127905/242, 3178820/441, 549021/8, 42924000/121],
    ![5584/11, 3178820/441, 549021/8, 42924000/121],
    ![5584/11, 1530355/242, 475361/8, 733628/3],
    ![5584/11, 1530355/242, 475361/8, 733628/3],
    ![5584/11, 9463560/1681, 4971219/98, 193069800/841],
    ![672960/1681, 9463560/1681, 4971219/98, 193069800/841],
    ![672960/1681, 2308960/441, 1154424/25, 644644/3],
    ![672960/1681, 6940605/1369, 27891192/625, 559673100/2809],
    ![479479/1369, 6940605/1369, 27891192/625, 559673100/2809],
    ![930251/2738, 6940605/1369, 27891192/625, 559673100/2809],
    ![459746/1369, 6940605/1369, 27891192/625, 559673100/2809]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 15 307710 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7350, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1191⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free85_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free113_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free150_0
    · exact Koala6971.Band2327.MainFree.free121_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨13538525383284102435951140967/24634621679870739771836858368, 72235689/77194796, [343567830, 343036509, 343036508, 343036508, 343036511, 343036512, 343036512, 343036514, 168329041, 168586492, 168586482, 168329140, 81353571, 85759061, 72515807, 90178749, 104272537, 104272537, 124192035, 210536503, 235075894], [1004595, 1006051, 1006051, 1006051, 1006051, 1006051, 1006051, 1006051, 2261470, 2257191, 2257191, 2261469, 4900166, 4638646, 5524539, 4405024, 3775735, 3775735, 3145398, 1772139, 1570440], ![124782986053080, 1605610196696, 250538438570, 4493124650], 191074049431417114⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal13

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal14
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal14.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree121_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1190
    historyValues := [![14668, 168718, 786617, 4090493],
    ![12303, 134279, 1214195/2, 2943906],
    ![53398/9, 582329/9, 1214195/2, 2943906],
    ![29433/8, 624933/16, 314302, 1484038],
    ![16211/9, 723467/36, 3296737/16, 16322001/16],
    ![73046/81, 895153/81, 2037301/18, 7263085/12],
    ![73648/121, 105744/11, 5258850/49, 7263085/12],
    ![73648/121, 105744/11, 1927453/18, 6030415/12],
    ![73648/121, 946961/121, 4253740/49, 18432042/49],
    ![127905/242, 3161594/441, 549021/8, 18432042/49],
    ![127905/242, 3161594/441, 549021/8, 42345840/121],
    ![5584/11, 3161594/441, 549021/8, 42345840/121],
    ![5584/11, 1519069/242, 475361/8, 18093662/75],
    ![5584/11, 1519069/242, 475361/8, 18093662/75],
    ![5584/11, 9396240/1681, 4971219/98, 190469268/841],
    ![672960/1681, 9396240/1681, 4971219/98, 190469268/841],
    ![672960/1681, 2292922/441, 3439424/75, 15899026/75],
    ![672960/1681, 6890709/1369, 27891192/625, 552134646/2809],
    ![479479/1369, 6890709/1369, 27891192/625, 552134646/2809],
    ![930251/2738, 6890709/1369, 27891192/625, 552134646/2809],
    ![459746/1369, 6890709/1369, 27891192/625, 552134646/2809]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 16 307620 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7251, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1190⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free85_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free113_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free150_0
    · exact Koala6971.Band2327.MainFree.free121_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1681431236952440102229765915/3066183216062285722047217664, 72070755/77029862, [341650794, 341119472, 341119475, 341119474, 341119478, 341119476, 341119480, 341119480, 166697714, 166697715, 167139897, 167139871, 70496896, 85279829, 72423544, 89348051, 102348134, 102348134, 124038448, 210382915, 234956202], [1009847, 1011303, 1011303, 1011303, 1011303, 1011303, 1011303, 1011303, 2288585, 2288585, 2281235, 2281236, 5684950, 4667095, 5531870, 4446901, 3854418, 3854418, 3149690, 1773401, 1571424], ![124719451145640, 1605739455048, 250355668850, 4586757420], 189925570808061585⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal14

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal15
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal15.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree62_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree116_1, Koala6971.Band2327.MainFree.bankfree110_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree125_0, Koala6971.Band2327.MainFree.bankfree153_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1189
    historyValues := [![14987, 166778, 774361, 3786128],
    ![12303, 133397, 1206257/2, 2904118],
    ![53398/9, 578507/9, 1206257/2, 2904118],
    ![29433/8, 620719/16, 2809706/9, 4391942/3],
    ![63824/25, 669221/25, 409431/2, 3837681/4],
    ![72196/49, 757699/49, 682901/5, 15929731/25],
    ![81850/81, 281950/27, 3816329/36, 5844001/12],
    ![89110/121, 936185/121, 606138/7, 2832588/7],
    ![89110/121, 936185/121, 606138/7, 2832588/7],
    ![89110/121, 936185/121, 606138/7, 8904256/25],
    ![127905/242, 3144542/441, 549021/8, 8904256/25],
    ![5584/11, 3144542/441, 549021/8, 8904256/25],
    ![5584/11, 758015/121, 120717/2, 5836848/25],
    ![5584/11, 136607/22, 118331/2, 5836848/25],
    ![5584/11, 136607/22, 118331/2, 5103081/25],
    ![677069/1681, 136607/22, 118331/2, 5103081/25],
    ![677069/1681, 9368620/1681, 2479011/49, 5103081/25],
    ![677069/1681, 6836236/1323, 6144416/135, 87142225/441],
    ![953281/2738, 6836236/1323, 6144416/135, 87142225/441],
    ![953281/2738, 6841317/1369, 27891192/625, 544672338/2809],
    ![930251/2738, 6841317/1369, 27891192/625, 544672338/2809],
    ![459746/1369, 6841317/1369, 27891192/625, 544672338/2809]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 17 307522 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7153, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1189⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free30_0
    · exact Koala6971.Band2327.MainFree.free40_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free62_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free116_1
    · exact Koala6971.Band2327.MainFree.free110_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free125_0
    · exact Koala6971.Band2327.MainFree.free153_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨820443742599915328727939487/1486326975110295392973488128, 70899497/75845924, [339243737, 338751648, 338751647, 338751650, 338751651, 338751653, 338751651, 166211253, 166211265, 166211265, 166211255, 166211258, 94700938, 112917212, 69954985, 66709068, 89020859, 101038065, 99749563, 123592053, 210230879, 234837719], [1016442, 1017790, 1017790, 1017790, 1017790, 1017790, 1017790, 2296671, 2296671, 2296671, 2296671, 2296671, 4177074, 3475730, 5728007, 6021006, 4463396, 3909693, 3964059, 3162165, 1774651, 1572398], ![124656557999580, 1605867375556, 250174746010, 4717230210], 187327584652351361⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal15

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal16
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal16.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree153_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree185_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree175_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1188
    historyValues := [![14990, 166758, 777576, 3796251],
    ![12303, 132515, 1198319/2, 2864330],
    ![53398/9, 574685/9, 1198319/2, 2864330],
    ![29433/8, 616505/16, 2790694/9, 4331770/3],
    ![16211/9, 238085/12, 3254597/16, 15880805/16],
    ![18775/16, 799595/64, 132886, 651249],
    ![89110/121, 929815/121, 602022/7, 2793780/7],
    ![89110/121, 929815/121, 2709271/36, 12967201/36],
    ![127905/242, 3127490/441, 549021/8, 12967201/36],
    ![127905/242, 3127490/441, 549021/8, 10686361/36],
    ![127905/242, 768983/121, 2022489/32, 3355358/15],
    ![127905/242, 768983/121, 436196/7, 5103081/25],
    ![1358449/3362, 768983/121, 436196/7, 5103081/25],
    ![1358449/3362, 9300020/1681, 2479011/49, 5103081/25],
    ![1358449/3362, 2262020/441, 6099728/135, 5268674/27],
    ![966147/2738, 2262020/441, 6099728/135, 5268674/27],
    ![966147/2738, 6791925/1369, 27891192/625, 537210030/2809],
    ![466774/1369, 6791925/1369, 27891192/625, 537210030/2809],
    ![459746/1369, 6791925/1369, 27891192/625, 537210030/2809]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 10, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 18 307418 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7055, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1188⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free98_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free153_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free185_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free175_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨424460191910207339367567689/773557074932619049487564800, 71216233/76162660, [338330686, 337858208, 337858207, 337858214, 337858212, 337858213, 153553760, 153553770, 153553768, 153553770, 112619400, 72591926, 69720100, 88690902, 101419477, 101419477, 115874769, 210561093, 234719236], [1018944, 1020238, 1020238, 1020238, 1020238, 1020238, 2507056, 2507056, 2507056, 2507056, 3486065, 5518491, 5748219, 4480030, 3893600, 3893600, 3377831, 1771937, 1573372], ![124593664853520, 1605995296064, 250567700670, 4633384000], 187088023641735845⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal16

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal8
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal8.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree2_0, Koala6971.Band2327.MainFree.bankfree8_0, Koala6971.Band2327.MainFree.bankfree14_0, Koala6971.Band2327.MainFree.bankfree23_0, Koala6971.Band2327.MainFree.bankfree26_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree121_0, Koala6971.Band2327.MainFree.bankfree152_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1196
    historyValues := [![14458, 169804, 795750, 4130148],
    ![23965/2, 563045/4, 1274745/2, 6656573/2],
    ![17372/3, 610082/9, 630208, 6656573/2],
    ![3599, 40828, 2960782/9, 14939959/9],
    ![60658/25, 704156/25, 211854, 1110916],
    ![16211/9, 250681/12, 211854, 17690609/16],
    ![18775/16, 843815/64, 132886, 651249],
    ![89110/121, 982075/121, 635790/7, 3112164/7],
    ![89110/121, 982075/121, 635790/7, 3112164/7],
    ![127905/242, 1792951/242, 549021/8, 3112164/7],
    ![127905/242, 1792951/242, 549021/8, 24527939/72],
    ![127905/242, 820439/121, 4806518/75, 18688702/75],
    ![672960/1681, 820439/121, 4806518/75, 18688702/75],
    ![672960/1681, 9840224/1681, 44115168/841, 6966868/29],
    ![672960/1681, 2391418/441, 6454592/135, 10817521/49],
    ![479479/1369, 2391418/441, 6454592/135, 10817521/49],
    ![479479/1369, 28727153/5476, 129405941/2809, 31080625/144],
    ![930251/2738, 28727153/5476, 129405941/2809, 31080625/144],
    ![459746/1369, 28727153/5476, 129405941/2809, 31080625/144]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 10 308063 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7859, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1196⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free2_0
    · exact Koala6971.Band2327.MainFree.free8_0
    · exact Koala6971.Band2327.MainFree.free14_0
    · exact Koala6971.Band2327.MainFree.free23_0
    · exact Koala6971.Band2327.MainFree.free26_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free121_0
    · exact Koala6971.Band2327.MainFree.free152_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3256406128086617/5934642932744192, 42697589108585681639524525/46682895610912052099416064, [351124930, 350626912, 350626914, 350626913, 350626919, 350626918, 350626918, 150587650, 150587650, 150587650, 150587650, 80404135, 81784538, 93525927, 104780313, 104780313, 126650920, 212995388, 236952634], [983890, 985255, 985255, 985255, 985255, 985255, 985255, 2556357, 2556357, 2556357, 2556357, 4956527, 4874583, 4236285, 3758113, 3758113, 3076682, 1751928, 1555015], ![125779197179880, 1603585512356, 253464511720, 4472154470], 196361681801787331⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal8

namespace Koala6971.Band2327.MainCases.HighQuadraticFinal9
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticFinal9.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1195
    historyValues := [![14668, 170287, 795254, 4164143],
    ![12303, 138815, 1255019/2, 3148530],
    ![53398/9, 601985/9, 620224, 3104644],
    ![29433/8, 646605/16, 325166, 1587190],
    ![16211/9, 747155/36, 3405097/16, 17456505/16],
    ![73046/81, 921865/81, 2098285/18, 7767925/12],
    ![73648/121, 1190400/121, 5380818/49, 7767925/12],
    ![73648/121, 1190400/121, 5380818/49, 6449575/12],
    ![73648/121, 982745/121, 4413004/49, 19713210/49],
    ![127905/242, 3249290/441, 549021/8, 19713210/49],
    ![127905/242, 3249290/441, 549021/8, 4117200/11],
    ![5584/11, 3249290/441, 549021/8, 4117200/11],
    ![5584/11, 1576525/242, 13658272/225, 3870262/15],
    ![5584/11, 1576525/242, 8807828/147, 10022985/44],
    ![5584/11, 9738960/1681, 43761036/841, 10022985/44],
    ![668847/1681, 9738960/1681, 43761036/841, 10022985/44],
    ![668847/1681, 2374570/441, 1186944/25, 10817521/49],
    ![668847/1681, 28522585/5476, 128490845/2809, 605277750/2809],
    ![479479/1369, 28522585/5476, 128490845/2809, 605277750/2809],
    ![930251/2738, 28522585/5476, 128490845/2809, 605277750/2809],
    ![459746/1369, 28522585/5476, 128490845/2809, 605277750/2809]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 10, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 11 308004 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7755, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1195⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free85_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free113_0
    · exact Koala6971.Band2327.MainFree.free144_0
    · exact Koala6971.Band2327.MainFree.free150_0
    · exact Koala6971.Band2327.MainFree.free120_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6541524309096211/11903272637956096, 42897578329959389782200113/46950624019037407101845504, [351456294, 350972186, 350972181, 350972181, 350972184, 350972187, 350972183, 350972185, 167868209, 167913612, 167913601, 167868382, 116990722, 74761617, 67734645, 92515178, 105482202, 105482202, 126105827, 212450295, 236536757], [982982, 984309, 984309, 984309, 984309, 984309, 984309, 984309, 2269130, 2268375, 2268375, 2269127, 3346645, 5346101, 5928093, 4287239, 3733755, 3733755, 3091915, 1756409, 1558433], ![125558441350740, 1604034115048, 252815851050, 4443168450], 196290462943981391⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticFinal9

namespace Koala6971.Band2327.MainCases.HighQuadraticUpper0
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticUpper0.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree88_0, Koala6971.Band2327.MainFree.bankfree87_1, Koala6971.Band2327.MainFree.bankfree127_0, Koala6971.Band2327.MainFree.bankfree131_0, Koala6971.Band2327.MainFree.bankfree166_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree189_0, Koala6971.Band2327.MainFree.bankfree176_0, Koala6971.Band2327.MainFree.bankfree170_0, Koala6971.Band2327.MainFree.bankfree214_0] i
    head := Koala6971.Band2327.MainHeads.src1165
    historyValues := [![15955, 159149, 734285, 3237084],
    ![25417/2, 113960, 522144, 2414916],
    ![54680/9, 497050/9, 522144, 2207975],
    ![29433/8, 66985/2, 2426944/9, 3180520/3],
    ![64334/25, 114346/5, 204686, 3728761/4],
    ![17323/9, 17000, 688843/4, 1324785/2],
    ![18775/16, 348235/32, 3148472/25, 2508156/5],
    ![89110/121, 807940/121, 523272/7, 7683984/25],
    ![89110/121, 807940/121, 523272/7, 7683984/25],
    ![89110/121, 807940/121, 523272/7, 1483552/5],
    ![27491/49, 287641/49, 1882881/32, 3760680/13],
    ![27491/49, 643590/121, 2801100/49, 1339400/7],
    ![689574/1681, 643590/121, 2801100/49, 1339400/7],
    ![689574/1681, 8005320/1681, 2242755/49, 165649],
    ![689574/1681, 215780/49, 9833865/242, 290131800/1849],
    ![490994/1369, 215780/49, 9833865/242, 290131800/1849],
    ![938035/2738, 215780/49, 9833865/242, 290131800/1849],
    ![462287/1369, 215780/49, 9833865/242, 290131800/1849],
    ![462287/1369, 5842375/1369, 34984964/867, 111471364/729]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 8, 0, 0, 8, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 26, 26] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 41 296041 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5180, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1165⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free88_0
    · exact Koala6971.Band2327.MainFree.free87_1
    · exact Koala6971.Band2327.MainFree.free127_0
    · exact Koala6971.Band2327.MainFree.free131_0
    · exact Koala6971.Band2327.MainFree.free166_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free189_0
    · exact Koala6971.Band2327.MainFree.free176_0
    · exact Koala6971.Band2327.MainFree.free170_0
    · exact Koala6971.Band2327.MainFree.free214_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨2851242877190322787658920695/5347570218972454787787784192, 67458255/71932196, [303283048, 302959145, 302959140, 302959144, 302959147, 302959145, 302959142, 163046899, 163046899, 163046889, 163046889, 74214941, 74214949, 76636650, 87566734, 101842049, 140536076, 100000000, 229579936], [1173184, 1174841, 1174841, 1174841, 1174841, 1174841, 1174841, 2349267, 2349267, 2349267, 2349267, 5389536, 5389535, 5216643, 4536701, 3875771, 2757378, 3953492, 1615614], ![121865621627520, 1611540733304, 206621942400, 5398674190], 163045944834818202⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticUpper0

namespace Koala6971.Band2327.MainCases.HighQuadraticUpper1
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HighQuadraticUpper1.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree43_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree76_0, Koala6971.Band2327.MainFree.bankfree106_0, Koala6971.Band2327.MainFree.bankfree138_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1164
    historyValues := [![15974, 156432, 719797, 3112822],
    ![25417/2, 108817, 522144, 2414916],
    ![54680/9, 158270/3, 522144, 1970980],
    ![29433/8, 127993/4, 2319080/9, 2839136/3],
    ![64334/25, 545598/25, 204686, 3728761/4],
    ![73988/49, 617066/49, 1054568/9, 4669921/9],
    ![81850/81, 231370/27, 784007/9, 6007401/16],
    ![86978/121, 785366/121, 3540428/49, 8288641/25],
    ![86978/121, 760240/121, 3429808/49, 6594624/25],
    ![86978/121, 760240/121, 3429808/49, 6594624/25],
    ![86978/121, 760240/121, 3429808/49, 6594624/25],
    ![230860/361, 2247400/361, 66312, 6594624/25],
    ![230860/361, 272527/50, 9827632/169, 32386496/169],
    ![230860/361, 272527/50, 9827632/169, 32386496/169],
    ![965824/1681, 7572888/1681, 397844/9, 116432320/729],
    ![1358449/3362, 7572888/1681, 397844/9, 116432320/729],
    ![1358449/3362, 5541388/1323, 21283800/529, 21582520/147],
    ![1358449/3362, 5552421/1369, 99813560/2601, 27867841/196],
    ![479479/1369, 5552421/1369, 99813560/2601, 27867841/196],
    ![930251/2738, 5552421/1369, 99813560/2601, 27867841/196],
    ![459746/1369, 5552421/1369, 99813560/2601, 27867841/196]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 7, 7, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 22, 24, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 51 292903 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 4624, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1164⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free43_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free76_0
    · exact Koala6971.Band2327.MainFree.free106_0
    · exact Koala6971.Band2327.MainFree.free138_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨992780973161038004660010505/1886712158631994451800621056, 6077155/6474051, [290401330, 290077849, 290077851, 290077853, 290077857, 290077857, 290077855, 290077856, 160331157, 160331150, 160331147, 160331152, 68797757, 80165575, 56251359, 77797652, 90224839, 90224839, 112480489, 198824957, 226120123], [1239065, 1240719, 1240719, 1240719, 1240719, 1240719, 1240719, 1240719, 2394406, 2394407, 2394407, 2394406, 5831780, 4972996, 7176693, 5136484, 4402700, 4402700, 3490886, 1884125, 1644051], ![120029083690860, 1615273635752, 236601698830, 5239213680], 156454659909962559⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 19 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HighQuadraticUpper1

namespace Koala6971.Band2327.MainCases.QuadraticSingletons1
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons1.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree49_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree153_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree175_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1186
    historyValues := [![15035, 166116, 771822, 3728259],
    ![12303, 130796, 591424, 2786784],
    ![53398/9, 567236/9, 591424, 2786784],
    ![29433/8, 152073/4, 305960, 1404832],
    ![63824/25, 655638/25, 409431/2, 3837681/4],
    ![72196/49, 742382/49, 3346012/25, 15286128/25],
    ![20312/25, 442783/50, 760463/8, 7991929/16],
    ![95350/121, 917040/121, 4130928/49, 17626752/49],
    ![95350/121, 917040/121, 673387/9, 17626752/49],
    ![127905/242, 3094256/441, 549021/8, 17626752/49],
    ![127905/242, 3094256/441, 549021/8, 10686361/36],
    ![127905/242, 756759/121, 2022489/32, 5440864/25],
    ![1358449/3362, 756759/121, 2022489/32, 5440864/25],
    ![1358449/3362, 9166320/1681, 2479011/49, 10284849/49],
    ![1358449/3362, 6688268/1323, 6012632/135, 8543392/45],
    ![967337/2738, 6688268/1323, 6012632/135, 8543392/45],
    ![466774/1369, 6688268/1323, 6012632/135, 8543392/45],
    ![459746/1369, 6688268/1323, 6012632/135, 8543392/45]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 20 307193 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6864, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1186⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free30_0
    · exact Koala6971.Band2327.MainFree.free40_0
    · exact Koala6971.Band2327.MainFree.free49_0
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free98_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free153_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free175_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨25886428421500623726515157863/47255071257210962912032587776, 70654007/75600434, [334411812, 333957984, 333957989, 333957992, 333957992, 333957991, 333957990, 148015701, 148015701, 148256961, 148256950, 72549425, 72430106, 90010241, 104062727, 116218485, 210853247, 234949320], [1029681, 1030924, 1030924, 1030924, 1030924, 1030924, 1030924, 2599107, 2599107, 2595097, 2595097, 5521868, 5531348, 4413519, 3783016, 3368226, 1769535, 1571481], ![124715798042400, 1605747111300, 250915363930, 4501789380], 184866450572604396⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons1

namespace Koala6971.Band2327.MainCases.QuadraticSingletons10
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons10.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1177
    historyValues := [![15517, 162220, 752965, 3446929],
    ![25417/2, 122100, 554442, 2414916],
    ![54680/9, 532250/9, 554442, 2414916],
    ![29433/8, 71715/2, 865888/3, 1240280],
    ![63052/25, 123106/5, 206024, 3924361/4],
    ![17323/9, 54740/3, 738783/4, 1549845/2],
    ![18775/16, 372435/32, 132886, 2934252/5],
    ![89110/121, 865140/121, 560232/7, 2399760/7],
    ![89110/121, 865140/121, 673387/9, 2399760/7],
    ![127905/242, 2954360/441, 3347758/49, 2399760/7],
    ![127905/242, 2954360/441, 3347758/49, 9740641/36],
    ![127905/242, 705303/121, 3094872/49, 12723489/64],
    ![1358449/3362, 705303/121, 3094872/49, 12723489/64],
    ![1358449/3362, 8595320/1681, 2411785/49, 9536925/49],
    ![1358449/3362, 896660/189, 10586265/242, 42427575/242],
    ![953281/2738, 896660/189, 10586265/242, 42427575/242],
    ![953281/2738, 6290445/1369, 7072947/169, 29582721/169],
    ![462287/1369, 6290445/1369, 7072947/169, 29582721/169]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 5, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 29 305888 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6060, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1177⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free29_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1520425277357315361635450613/2811199082245287223154180096, 34473783/36878723, [319693510, 319289238, 319289235, 319289241, 319289241, 319289239, 319289239, 146060883, 146060883, 146060883, 146060883, 72694192, 73937726, 83365063, 97230035, 96035997, 143985563, 232004790], [1089257, 1091324, 1091324, 1091324, 1091324, 1091324, 1091324, 2636283, 2636283, 2636283, 2636283, 5510366, 5411562, 4780759, 4070365, 4120744, 2681770, 1595683], ![123152782627800, 1608924180420, 208804311000, 4903685360], 173047237858911391⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons10

namespace Koala6971.Band2327.MainCases.QuadraticSingletons11
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons11.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1176
    historyValues := [![15531, 161945, 751431, 3429133],
    ![25417/2, 485329/4, 550956, 2414916],
    ![54680/9, 58770, 550956, 2414916],
    ![29433/8, 570151/16, 2581562/9, 3669878/3],
    ![64334/25, 609189/25, 204686, 3728761/4],
    ![17323/9, 217549/12, 2936291/16, 6114471/8],
    ![18775/16, 740305/64, 132886, 14470317/25],
    ![89110/121, 859745/121, 556746/7, 2366892/7],
    ![89110/121, 859745/121, 673387/9, 2366892/7],
    ![127905/242, 2939918/441, 6662897/98, 2366892/7],
    ![127905/242, 2939918/441, 6662897/98, 19538813/72],
    ![127905/242, 699991/121, 6142683/98, 12723489/64],
    ![813/2, 699991/121, 6142683/98, 12723489/64],
    ![813/2, 8536224/1681, 4790785/98, 37625215/196],
    ![813/2, 6234124/1323, 5257650/121, 167385885/968],
    ![479479/1369, 6234124/1323, 5257650/121, 167385885/968],
    ![479479/1369, 6248613/1369, 4323935/104, 167385885/968],
    ![930251/2738, 6248613/1369, 4323935/104, 167385885/968],
    ![459746/1369, 6248613/1369, 4323935/104, 167385885/968]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 30 305713 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5977, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1176⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free98_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free129_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨57590892147614199612974719/106662017523334414514257920, 6883129/7360878, [318062947, 317678620, 317678625, 317678623, 317678623, 317678624, 317678624, 139680939, 139680939, 140586909, 140586909, 72666610, 72666645, 82783140, 93821808, 93062905, 118432939, 204777407, 230671274], [1097596, 1099561, 1099561, 1099561, 1099561, 1099561, 1099561, 2776121, 2776121, 2756263, 2756263, 5512557, 5512554, 4815304, 4221369, 4259627, 3306341, 1819475, 1606643], ![122444925664680, 1610362701076, 243685114330, 5068956130], 173228859743502213⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons11

namespace Koala6971.Band2327.MainCases.QuadraticSingletons12
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons12.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree57_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree96_0, Koala6971.Band2327.MainFree.bankfree92_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1175
    historyValues := [![15740, 161580, 749391, 3345014],
    ![25417/2, 120583, 547554, 2414916],
    ![54680/9, 58410, 547554, 2414916],
    ![29433/8, 141667/4, 2565848/9, 3620144/3],
    ![63824/25, 610142/25, 409431/2, 3837681/4],
    ![72196/49, 691078/49, 3116596/25, 4959529/9],
    ![81850/81, 256810/27, 869549/9, 1204258/3],
    ![81850/81, 256810/27, 869549/9, 1204258/3],
    ![228296/289, 2214868/289, 673387/9, 3860272/11],
    ![228296/289, 569999/81, 427463/6, 2437259/9],
    ![65315/96, 569999/81, 427463/6, 2437259/9],
    ![65315/96, 694807/121, 3048378/49, 12723489/64],
    ![813/2, 694807/121, 3048378/49, 12723489/64],
    ![813/2, 8478552/1681, 2379395/49, 9278830/49],
    ![813/2, 6192652/1323, 10446045/242, 1876335/11],
    ![479479/1369, 6192652/1323, 10446045/242, 1876335/11],
    ![479479/1369, 6207789/1369, 13961927/338, 1876335/11],
    ![930251/2738, 6207789/1369, 13961927/338, 1876335/11],
    ![459746/1369, 6207789/1369, 13961927/338, 1876335/11]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 5, 6, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 31 305532 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5896, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1175⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free30_0
    · exact Koala6971.Band2327.MainFree.free40_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free57_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free96_0
    · exact Koala6971.Band2327.MainFree.free92_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free129_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6017757034439586398797209269/11138194088237299946614685696, 68661503/73406998, [317470670, 317079146, 317079148, 317079145, 317079145, 317079147, 145491417, 145491417, 145491417, 103936859, 104728046, 74761878, 75679515, 82128650, 93349160, 92591054, 117987378, 204331846, 230331405], [1100625, 1102627, 1102627, 1102627, 1102627, 1102627, 2648765, 2648765, 2648765, 3787385, 3759927, 5346082, 5282726, 4854156, 4245197, 4283414, 3318793, 1823137, 1609437], ![122264516402100, 1610729682360, 243154896740, 5097262660], 172765118620132902⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons12

namespace Koala6971.Band2327.MainCases.QuadraticSingletons13
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons13.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree130_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree175_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1174
    historyValues := [![15531, 161462, 748694, 3403051],
    ![25417/2, 119843, 544194, 2414916],
    ![54680/9, 522490/9, 544194, 2414916],
    ![29433/8, 140807/4, 2550328/9, 3571024/3],
    ![64334/25, 601622/25, 204686, 3728761/4],
    ![17323/9, 17901, 181234, 743721],
    ![18775/16, 365725/32, 3305564/25, 14080536/25],
    ![89110/121, 849280/121, 549984/7, 2303136/7],
    ![89110/121, 849280/121, 673387/9, 2303136/7],
    ![127905/242, 2911904/441, 3299812/49, 2303136/7],
    ![127905/242, 2911904/441, 3299812/49, 2376563/9],
    ![127905/242, 689687/121, 3025698/49, 12723489/64],
    ![1374849/3362, 689687/121, 3025698/49, 12723489/64],
    ![1374849/3362, 8421592/1681, 2363595/49, 9152930/49],
    ![1374849/3362, 6167469/1369, 6972798/169, 147621712/867],
    ![967337/2738, 6167469/1369, 6972798/169, 147621712/867],
    ![466774/1369, 6167469/1369, 6972798/169, 147621712/867],
    ![459746/1369, 6167469/1369, 6972798/169, 147621712/867]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 32 305346 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5816, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1174⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free98_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free130_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free175_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨122058082288231851418754877/226898772353732255773884416, 68626659/73340554, [314806400, 314422072, 314422074, 314422078, 314422077, 314422077, 314422077, 145623026, 145623026, 145623026, 145623026, 68904784, 68904773, 95161864, 94153661, 109997727, 204632489, 230191199], [1114251, 1116216, 1116216, 1116216, 1116216, 1116216, 1116216, 2645880, 2645880, 2645880, 2645880, 5822083, 5822084, 4157626, 4204640, 3577048, 1820666, 1610589], ![122190092253180, 1610880750496, 243512661910, 5003521600], 171544860351261504⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons13

namespace Koala6971.Band2327.MainCases.QuadraticSingletons14
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons14.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree115_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree152_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1173
    historyValues := [![15531, 161764, 750110, 3393127],
    ![25417/2, 476449/4, 540876, 2414916],
    ![54680/9, 173110/3, 540876, 2414916],
    ![29433/8, 559831/16, 2535002/9, 3522518/3],
    ![64334/25, 597909/25, 204686, 3728761/4],
    ![17323/9, 213469/12, 2881811/16, 5868951/8],
    ![18775/16, 727105/64, 3286051/25, 13889277/25],
    ![89110/121, 844145/121, 546666/7, 2271852/7],
    ![89110/121, 844145/121, 673387/9, 2271852/7],
    ![127905/242, 2898158/441, 6568577/98, 2271852/7],
    ![127905/242, 2525150/441, 2837428/49, 10171701/49],
    ![127905/242, 2525150/441, 2837428/49, 8639922/49],
    ![813/2, 2525150/441, 2837428/49, 8639922/49],
    ![813/2, 8363312/1681, 2347652/49, 8639922/49],
    ![813/2, 6127653/1369, 6972798/169, 145616534/867],
    ![479479/1369, 6127653/1369, 6972798/169, 145616534/867],
    ![930251/2738, 6127653/1369, 6972798/169, 145616534/867],
    ![459746/1369, 6127653/1369, 6972798/169, 145616534/867]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 33 305153 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5737, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1173⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free115_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free129_0
    · exact Koala6971.Band2327.MainFree.free152_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨5987624742520836296823163611/11160658712404600478347821056, 17199702/18370247, [314001975, 313637877, 313637875, 313637879, 313637879, 313637878, 313637879, 146977963, 146977956, 146977956, 104545966, 66111090, 62493035, 94304535, 93039338, 117683210, 204027678, 230095687], [1118365, 1120227, 1120227, 1120227, 1120227, 1120227, 1120227, 2616355, 2616355, 2616355, 3766246, 6075180, 6439376, 4197034, 4260815, 3327293, 1825637, 1611374], ![122139392573340, 1610983782788, 242792936820, 5070369850], 171222568517406412⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons14

namespace Koala6971.Band2327.MainCases.QuadraticSingletons15
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons15.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree96_0, Koala6971.Band2327.MainFree.bankfree92_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1172
    historyValues := [![15692, 160887, 746066, 3319995],
    ![25417/2, 473637/4, 537684, 2414916],
    ![54680/9, 516290/9, 537684, 9652005/4],
    ![29433/8, 556563/16, 840086/3, 1158618],
    ![64334/25, 594337/25, 204686, 3728761/4],
    ![17323/9, 212177/12, 2864559/16, 5791203/8],
    ![18775/16, 722925/64, 3267279/25, 13705281/25],
    ![89110/121, 839205/121, 543474/7, 2241756/7],
    ![89110/121, 839205/121, 673387/9, 2241756/7],
    ![89110/121, 558484/81, 5026861/72, 2080103/8],
    ![65315/96, 558484/81, 5026861/72, 2080103/8],
    ![65315/96, 61797/11, 5963511/98, 12723489/64],
    ![813/2, 61797/11, 5963511/98, 12723489/64],
    ![813/2, 8311232/1681, 4665965/98, 35635995/196],
    ![813/2, 164577/37, 6972798/169, 2817402/17],
    ![967337/2738, 164577/37, 6972798/169, 2817402/17],
    ![930251/2738, 164577/37, 6972798/169, 2817402/17],
    ![459746/1369, 164577/37, 6972798/169, 2817402/17]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 34 304955 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5661, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1172⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free96_0
    · exact Koala6971.Band2327.MainFree.free92_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free129_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨185165143898462516014295613/345001960124991716466884608, 68429847/73082912, [312517606, 312147551, 312147550, 312147553, 312147551, 312147552, 312147556, 161661171, 161661171, 94698106, 119393845, 74934606, 79965569, 93601461, 92433240, 117999764, 203909772, 230003802], [1125956, 1127849, 1127849, 1127849, 1127849, 1127849, 1127849, 2372300, 2372300, 4177194, 3279488, 5334157, 4986805, 4232478, 4291370, 3318447, 1826606, 1612130], ![122090618177640, 1611083332368, 242652628680, 5106730300], 170195961738970824⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons15

namespace Koala6971.Band2327.MainCases.QuadraticSingletons16
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons16.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree81_0, Koala6971.Band2327.MainFree.bankfree115_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1171
    historyValues := [![15597, 161288, 747779, 3366731],
    ![25417/2, 470825/4, 534492, 2414916],
    ![54680/9, 513250/9, 534492, 9522425/4],
    ![29433/8, 553295/16, 2505514/9, 3429190/3],
    ![64334/25, 118153/5, 204686, 3728761/4],
    ![17323/9, 70295/4, 2847307/16, 5713455/8],
    ![18775/16, 718745/64, 3248507/25, 2704257/5],
    ![89110/121, 834265/121, 540282/7, 2211660/7],
    ![89110/121, 834265/121, 673387/9, 2211660/7],
    ![235552/441, 2920454/441, 66642, 2211660/7],
    ![235552/441, 2490190/441, 399788/7, 9902205/49],
    ![235552/441, 2490190/441, 399788/7, 8411010/49],
    ![813/2, 2490190/441, 399788/7, 8411010/49],
    ![813/2, 8257120/1681, 4635945/98, 8411010/49],
    ![813/2, 223460/49, 5090070/121, 87142225/529],
    ![953281/2738, 223460/49, 5090070/121, 87142225/529],
    ![953281/2738, 6051045/1369, 6972798/169, 141758470/867],
    ![462287/1369, 6051045/1369, 6972798/169, 141758470/867]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 35 304751 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5585, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1171⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free81_0
    · exact Koala6971.Band2327.MainFree.free115_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free129_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨169473757315547678093137071/316896399208637347004416000, 6862911/7325255, [311327051, 310979166, 310979166, 310979172, 310979172, 310979171, 310979169, 155580504, 155580504, 155580504, 103720329, 65560125, 61940025, 80478391, 94610413, 93359553, 142543461, 230897172], [1132045, 1133824, 1133824, 1133824, 1133824, 1133824, 1133824, 2473369, 2473369, 2473369, 3796521, 6125096, 6496042, 4952119, 4181614, 4244673, 2713379, 1604787], ![122564836841040, 1610119348188, 207807454800, 5051161380], 168363471548933331⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons16

namespace Koala6971.Band2327.MainCases.QuadraticSingletons17
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons17.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree115_0, Koala6971.Band2327.MainFree.bankfree92_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree130_0, Koala6971.Band2327.MainFree.bankfree164_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1170
    historyValues := [![15582, 161121, 742130, 3393044],
    ![25417/2, 468087/4, 531384, 2414916],
    ![54680/9, 510290/9, 531384, 9396255/4],
    ![29433/8, 550113/16, 830386/3, 1127918],
    ![5710/3, 156820/9, 1421377/8, 11402259/16],
    ![18775/16, 714675/64, 3230229/25, 13342131/25],
    ![86978/121, 842134/121, 541889/7, 8288641/25],
    ![73648/121, 842134/121, 541889/7, 8288641/25],
    ![73648/121, 823421/121, 3703900/49, 14008962/49],
    ![73648/121, 823421/121, 70756, 14008962/49],
    ![73648/121, 823421/121, 70756, 14008962/49],
    ![73648/121, 823421/121, 70756, 9740641/36],
    ![73648/121, 117770/21, 56736, 9771003/49],
    ![73648/121, 117770/21, 56736, 9771003/49],
    ![73648/121, 117770/21, 56736, 9771003/49],
    ![1374849/3362, 117770/21, 56736, 9771003/49],
    ![1374849/3362, 8217808/1681, 329561/7, 34085535/196],
    ![1374849/3362, 6013749/1369, 6972798/169, 13147876/81],
    ![967337/2738, 6013749/1369, 6972798/169, 13147876/81],
    ![930251/2738, 6013749/1369, 6972798/169, 13147876/81],
    ![459746/1369, 6013749/1369, 6972798/169, 13147876/81]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 36 304541 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5511, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1170⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free69_0
    · exact Koala6971.Band2327.MainFree.free72_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free115_0
    · exact Koala6971.Band2327.MainFree.free92_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free130_0
    · exact Koala6971.Band2327.MainFree.free164_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨2927782241631864486565236015/5459840063855525903030812672, 34040883/36341683, [309029344, 308654614, 308654618, 308654618, 308654619, 308654619, 308654619, 308654622, 164015964, 164015956, 164015967, 164015967, 68392490, 82066779, 75238644, 75238655, 92534711, 92534711, 117767055, 203677063, 229822451], [1143796, 1145713, 1145713, 1145713, 1145713, 1145713, 1145713, 1145713, 2333160, 2333160, 2333160, 2333160, 5868495, 4857828, 5313165, 5313164, 4286255, 4286255, 3324950, 1828519, 1613620], ![121994353439820, 1611278697484, 242375704970, 5100643450], 168331274855878640⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons17

namespace Koala6971.Band2327.MainCases.QuadraticSingletons18
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons18.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree115_0, Koala6971.Band2327.MainFree.bankfree92_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree130_0, Koala6971.Band2327.MainFree.bankfree164_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1169
    historyValues := [![15582, 161022, 741536, 3387929],
    ![25417/2, 116365, 528402, 2414916],
    ![54680/9, 169150/3, 528402, 2318800],
    ![29433/8, 136765/4, 2477384/9, 3340160/3],
    ![5710/3, 103955/6, 706677/4, 703460],
    ![18775/16, 355385/32, 3212692/25, 2634048/5],
    ![86978/121, 837590/121, 3772988/49, 8288641/25],
    ![73648/121, 837590/121, 3772988/49, 8288641/25],
    ![73648/121, 818380/121, 3681464/49, 13828480/49],
    ![73648/121, 818380/121, 70756, 13828480/49],
    ![73648/121, 818380/121, 70756, 13828480/49],
    ![73648/121, 818380/121, 70756, 9740641/36],
    ![73648/121, 2456840/441, 56736, 9645120/49],
    ![73648/121, 2456840/441, 56736, 9645120/49],
    ![73648/121, 2456840/441, 56736, 9645120/49],
    ![1374849/3362, 2456840/441, 56736, 9645120/49],
    ![1374849/3362, 8166120/1681, 2292585/49, 8411600/49],
    ![1374849/3362, 5977965/1369, 6972798/169, 13147876/81],
    ![967337/2738, 5977965/1369, 6972798/169, 13147876/81],
    ![930251/2738, 5977965/1369, 6972798/169, 13147876/81],
    ![459746/1369, 5977965/1369, 6972798/169, 13147876/81]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 37 304324 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5440, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1169⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free69_0
    · exact Koala6971.Band2327.MainFree.free72_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free115_0
    · exact Koala6971.Band2327.MainFree.free92_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free130_0
    · exact Koala6971.Band2327.MainFree.free164_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3336393951049111996659394791/6234669379468142925685194752, 4862919/5189527, [307762444, 307449987, 307449992, 307449992, 307449992, 307449993, 307449993, 307449992, 163074421, 163074431, 163074429, 163074431, 81726301, 81725991, 78254338, 79006931, 92074998, 92074998, 117656906, 203566914, 229736611], [1150275, 1151873, 1151873, 1151873, 1151873, 1151873, 1151873, 1151873, 2348809, 2348809, 2348809, 2348809, 4878040, 4878058, 5104953, 5052992, 4309430, 4309430, 3328028, 1829425, 1614326], ![121948787851020, 1611371557844, 242244627660, 5128221700], 167691717055417682⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons18

namespace Koala6971.Band2327.MainCases.QuadraticSingletons19
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons19.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree112_0, Koala6971.Band2327.MainFree.bankfree138_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree164_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1168
    historyValues := [![15843, 160475, 739151, 3359776],
    ![25417/2, 231435/2, 525462, 2414916],
    ![54680/9, 504650/9, 525462, 4577925/2],
    ![29433/8, 272025/8, 273756, 1099060],
    ![5710/3, 310115/18, 351361/2, 5555265/8],
    ![18775/16, 88365/8, 3195402/25, 2600154/5],
    ![86978/121, 833110/121, 3753038/49, 8288641/25],
    ![73648/121, 833110/121, 3753038/49, 8288641/25],
    ![73648/121, 813410/121, 3659344/49, 13650540/49],
    ![73648/121, 813410/121, 70756, 13650540/49],
    ![73648/121, 813410/121, 70756, 13650540/49],
    ![73648/121, 813410/121, 70756, 9740641/36],
    ![73648/121, 2429120/441, 904475/16, 12780625/64],
    ![73648/121, 2429120/441, 904475/16, 12780625/64],
    ![73648/121, 161113/30, 6293392/121, 22458121/121],
    ![1358449/3362, 161113/30, 6293392/121, 22458121/121],
    ![1358449/3362, 8115160/1681, 2278445/49, 1530169/9],
    ![1358449/3362, 4340, 6277166/153, 111471364/729],
    ![479479/1369, 4340, 6277166/153, 111471364/729],
    ![930251/2738, 4340, 6277166/153, 111471364/729],
    ![459746/1369, 4340, 6277166/153, 111471364/729]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 38 304102 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5370, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1168⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free69_0
    · exact Koala6971.Band2327.MainFree.free72_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free112_0
    · exact Koala6971.Band2327.MainFree.free138_0
    · exact Koala6971.Band2327.MainFree.free144_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free164_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨138170857514407226290564865/257947098992175861221818368, 403885/430934, [307338530, 306946678, 306946685, 306946684, 306946682, 306946686, 306946686, 306946686, 162314360, 162314353, 162314364, 162314364, 81623716, 81623716, 65503315, 77678603, 91187458, 91187458, 116834081, 203178548, 229440304], [1152443, 1154447, 1154447, 1154447, 1154447, 1154447, 1154447, 1154447, 2361443, 2361443, 2361443, 2361443, 4884130, 4884130, 6130918, 5144704, 4354173, 4354173, 3351023, 1832617, 1616761], ![121791502169280, 1611691032356, 241782472120, 5181465870], 167042632066764699⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons19

namespace Koala6971.Band2327.MainCases.QuadraticSingletons2
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons2.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree49_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree162_0, Koala6971.Band2327.MainFree.bankfree178_0, Koala6971.Band2327.MainFree.bankfree170_0, Koala6971.Band2327.MainFree.bankfree213_0] i
    head := Koala6971.Band2327.MainHeads.src1185
    historyValues := [![15071, 165546, 770552, 3700039],
    ![12303, 129950, 587617, 2748620],
    ![53398/9, 563570/9, 587617, 2748620],
    ![29433/8, 302125/8, 2735404/9, 4156780/3],
    ![63824/25, 130244/5, 409431/2, 3837681/4],
    ![72196/49, 737400/49, 3323734/25, 3015358/5],
    ![20312/25, 44001/5, 760463/8, 7991929/16],
    ![95350/121, 910460/121, 4101506/49, 17385360/49],
    ![95350/121, 910460/121, 673387/9, 17385360/49],
    ![127905/242, 439700/63, 549021/8, 17385360/49],
    ![127905/242, 439700/63, 549021/8, 10686361/36],
    ![127905/242, 750743/121, 2022489/32, 3219812/15],
    ![1358449/3362, 750743/121, 2022489/32, 3219812/15],
    ![1358449/3362, 9100840/1681, 2486525/49, 170468600/841],
    ![1358449/3362, 2213380/441, 5969768/135, 5055836/27],
    ![484796/1323, 2213380/441, 5969768/135, 5055836/27],
    ![471856/1369, 2213380/441, 5969768/135, 5055836/27],
    ![462287/1369, 2213380/441, 5969768/135, 5055836/27],
    ![462287/1369, 6648285/1369, 2298821/52, 5055836/27]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 25, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 21 307072 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6770, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1185⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free30_0
    · exact Koala6971.Band2327.MainFree.free40_0
    · exact Koala6971.Band2327.MainFree.free49_0
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free98_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free162_0
    · exact Koala6971.Band2327.MainFree.free178_0
    · exact Koala6971.Band2327.MainFree.free170_0
    · exact Koala6971.Band2327.MainFree.free213_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6430310107558893913653346769/11774902131595189923295002624, 35257387/37737987, [332683202, 332228549, 332228551, 332228555, 332228553, 332228551, 332228550, 150340264, 150340264, 150382187, 150382180, 72493931, 72493931, 87728391, 87490355, 103118940, 147840425, 101901537, 234983893], [1034417, 1035662, 1035662, 1035662, 1035662, 1035662, 1035662, 2560469, 2560469, 2559772, 2559772, 5526277, 5526277, 4528552, 4540552, 3821895, 2602020, 3873261, 1571196], ![124734150082260, 1605709365332, 211485503700, 4631363040], 181885588523867438⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons2

namespace Koala6971.Band2327.MainCases.QuadraticSingletons20
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons20.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree112_0, Koala6971.Band2327.MainFree.bankfree138_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree165_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1167
    historyValues := [![15843, 160199, 737840, 3349288],
    ![25417/2, 460317/4, 522564, 2414916],
    ![54680/9, 501890/9, 522564, 9038205/4],
    ![29433/8, 541083/16, 816806/3, 1084938],
    ![5710/3, 154195/9, 1397647/8, 10967769/16],
    ![18775/16, 703125/64, 3178359/25, 12833721/25],
    ![86978/121, 828694/121, 533339/7, 8288641/25],
    ![73648/121, 828694/121, 533339/7, 8288641/25],
    ![73648/121, 73501/11, 3637540/49, 13475142/49],
    ![73648/121, 73501/11, 70756, 13475142/49],
    ![73648/121, 73501/11, 70756, 13475142/49],
    ![73648/121, 73501/11, 70756, 9740641/36],
    ![73648/121, 2413526/441, 904475/16, 12780625/64],
    ![73648/121, 2413526/441, 904475/16, 12780625/64],
    ![73648/121, 80039/15, 6293392/121, 22458121/121],
    ![1358449/3362, 80039/15, 6293392/121, 22458121/121],
    ![1358449/3362, 8081372/1681, 323308/7, 38167684/225],
    ![1358449/3362, 11810953/2738, 106073779/2601, 111471364/729],
    ![479479/1369, 11810953/2738, 106073779/2601, 111471364/729],
    ![930251/2738, 11810953/2738, 106073779/2601, 111471364/729],
    ![459746/1369, 11810953/2738, 106073779/2601, 111471364/729]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 39 303874 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5301, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1167⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free69_0
    · exact Koala6971.Band2327.MainFree.free72_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free112_0
    · exact Koala6971.Band2327.MainFree.free138_0
    · exact Koala6971.Band2327.MainFree.free144_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free165_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1443184800395227187932148079/2698979148571090650499383296, 33878119/36135148, [305856341, 305485973, 305485970, 305485974, 305485978, 305485979, 305485976, 305485975, 164154612, 164154611, 164154621, 164154621, 82815444, 82815444, 65404433, 78338597, 92139005, 92139005, 116431403, 202775870, 229133209], [1160024, 1161918, 1161918, 1161918, 1161918, 1161918, 1161918, 1161918, 2330855, 2330855, 2330855, 2330855, 4813386, 4813386, 6141050, 5099136, 4306203, 4306203, 3362276, 1836496, 1619285], ![121628490001380, 1612022322056, 241303285300, 5124381570], 166151953780643894⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons20

namespace Koala6971.Band2327.MainCases.CubicSingletons0
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons0.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree1_0, Koala6971.Band2327.MainFree.bankfree8_0, Koala6971.Band2327.MainFree.bankfree14_0, Koala6971.Band2327.MainFree.bankfree23_0, Koala6971.Band2327.MainFree.bankfree26_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree121_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1389
    historyValues := [![14353, 171310, 797992, 4205592],
    ![23965/2, 568365/4, 1286753/2, 6785317/2],
    ![17372/3, 205286/3, 630208, 3356224],
    ![3599, 41227, 996554/3, 15228911/9],
    ![60658/25, 710844/25, 211854, 1110916],
    ![16211/9, 759187/36, 211854, 1110916],
    ![18775/16, 852175/64, 132886, 651249],
    ![89110/121, 991955/121, 642174/7, 3172356/7],
    ![89110/121, 991955/121, 642174/7, 3172356/7],
    ![127905/242, 1806175/242, 549021/8, 3172356/7],
    ![127905/242, 1806175/242, 549021/8, 25002331/72],
    ![127905/242, 830167/121, 4863974/75, 19050158/75],
    ![672960/1681, 830167/121, 4863974/75, 19050158/75],
    ![672960/1681, 9913040/1681, 44536204/841, 210432948/841],
    ![672960/1681, 29026137/5476, 130743389/2809, 31080625/144],
    ![479479/1369, 29026137/5476, 130743389/2809, 31080625/144],
    ![930251/2738, 29026137/5476, 130743389/2809, 31080625/144],
    ![459746/1369, 29026137/5476, 130743389/2809, 31080625/144]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 4 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 8011, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1389⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free1_0
    · exact Koala6971.Band2327.MainFree.free8_0
    · exact Koala6971.Band2327.MainFree.free14_0
    · exact Koala6971.Band2327.MainFree.free23_0
    · exact Koala6971.Band2327.MainFree.free26_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free121_0
    · exact Koala6971.Band2327.MainFree.free150_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6577610796657997/11974812696051712, 42943347685097589205905769/47516677408525604184129536, [353769143, 353292908, 353292905, 353292911, 353292909, 353292909, 353292907, 172941279, 172941274, 172941290, 172941280, 82487924, 83025611, 110317833, 108772278, 127447594, 213792062, 237560453], [976646, 977950, 977950, 977950, 977950, 977950, 977950, 2196155, 2196155, 2196155, 2196155, 4832828, 4800910, 3565939, 3619576, 3054418, 1745380, 1550019], ![126101839661460, 1602929613232, 254412553780, 4307295440], 198708381817025692⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons0

namespace Koala6971.Band2327.MainCases.CubicSingletons1
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons1.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree2_0, Koala6971.Band2327.MainFree.bankfree8_0, Koala6971.Band2327.MainFree.bankfree14_0, Koala6971.Band2327.MainFree.bankfree23_0, Koala6971.Band2327.MainFree.bankfree25_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree73_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree121_0, Koala6971.Band2327.MainFree.bankfree152_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1390
    historyValues := [![14419, 170131, 797058, 4146972],
    ![23965/2, 282485/2, 639545, 3351579],
    ![17372/3, 612172/9, 630208, 3351579],
    ![3599, 327779/8, 2971232/9, 5014838/3],
    ![60148/25, 711166/25, 211365, 4558225/4],
    ![16211/9, 188657/9, 211365, 8907207/8],
    ![18775/16, 105855/8, 132886, 651249],
    ![89110/121, 985650/121, 638100/7, 3133944/7],
    ![89110/121, 985650/121, 638100/7, 3133944/7],
    ![232688/441, 478064/63, 3675583/49, 3133944/7],
    ![232688/441, 478064/63, 3675583/49, 4116599/12],
    ![232688/441, 823959/121, 4827308/75, 6273164/25],
    ![672960/1681, 823959/121, 4827308/75, 6273164/25],
    ![672960/1681, 9878504/1681, 44285008/841, 203453112/841],
    ![672960/1681, 342904/63, 431896/9, 5092659/23],
    ![479479/1369, 342904/63, 431896/9, 5092659/23],
    ![479479/1369, 14417669/2738, 129889886/2809, 31080625/144],
    ![930251/2738, 14417669/2738, 129889886/2809, 31080625/144],
    ![459746/1369, 14417669/2738, 129889886/2809, 31080625/144]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 5 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7914, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1390⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free2_0
    · exact Koala6971.Band2327.MainFree.free8_0
    · exact Koala6971.Band2327.MainFree.free14_0
    · exact Koala6971.Band2327.MainFree.free23_0
    · exact Koala6971.Band2327.MainFree.free25_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free73_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free121_0
    · exact Koala6971.Band2327.MainFree.free152_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨326083138347755/594628654923776, 213488353393236631158637/234331282928250533183488, [352030688, 351571921, 351571920, 351571917, 351571922, 351571917, 351571919, 148209004, 148209011, 148209011, 148209009, 80404085, 82644606, 93946279, 102220372, 101887243, 126939190, 213283658, 237172568], [981409, 982666, 982666, 982666, 982666, 982666, 982666, 2595894, 2595894, 2595894, 2595894, 4956530, 4823527, 4215095, 3859808, 3873864, 3068626, 1749559, 1553207], ![125895942545760, 1603348053052, 253807553020, 4609898160], 197098946992292520⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons1

namespace Koala6971.Band2327.MainCases.CubicSingletons10
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons10.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree73_0, Koala6971.Band2327.MainFree.bankfree74_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree104_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree121_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1399
    historyValues := [![14634, 168247, 784013, 4076631],
    ![12303, 132686, 599929, 2872044],
    ![53398/9, 575426/9, 599929, 2872044],
    ![29433/8, 308661/8, 931460/3, 1447812],
    ![16211/9, 178787/9, 1629341/8, 7961787/8],
    ![73046/81, 885772/81, 1007942/9, 1180965/2],
    ![73648/121, 1153626/121, 5216016/49, 1180965/2],
    ![73648/121, 1153626/121, 951956/9, 980535/2],
    ![73648/121, 931740/121, 4196658/49, 18166032/49],
    ![232688/441, 458144/63, 3518083/49, 18166032/49],
    ![232688/441, 458144/63, 3518083/49, 18166032/49],
    ![5584/11, 458144/63, 3518083/49, 18166032/49],
    ![5584/11, 2619912/361, 11752008/169, 47791944/169],
    ![5584/11, 770199/121, 2022489/32, 5607324/25],
    ![5584/11, 9275880/1681, 4971219/98, 185819832/841],
    ![672960/1681, 9275880/1681, 4971219/98, 185819832/841],
    ![672960/1681, 6795788/1323, 6108392/135, 978308/5],
    ![672960/1681, 6801501/1369, 27891192/625, 538656804/2809],
    ![479479/1369, 6801501/1369, 27891192/625, 538656804/2809],
    ![930251/2738, 6801501/1369, 27891192/625, 538656804/2809],
    ![459746/1369, 6801501/1369, 27891192/625, 538656804/2809]] }

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 14 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7074, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1399⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free73_0
    · exact Koala6971.Band2327.MainFree.free74_0
    · exact Koala6971.Band2327.MainFree.free74_2
    · exact Koala6971.Band2327.MainFree.free104_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free150_0
    · exact Koala6971.Band2327.MainFree.free121_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨831779333152600365053155221/1523638734923979788614893568, 71832909/76792016, [338087820, 337653616, 337653614, 337653613, 337653617, 337653617, 337653617, 337653620, 166883298, 166965237, 166965231, 166883337, 166965229, 74761592, 71417432, 88842587, 102844584, 102844584, 123763851, 210108319, 234742207], [1019609, 1020799, 1020799, 1020799, 1020799, 1020799, 1020799, 1020799, 2285501, 2284139, 2284139, 2285500, 2284139, 5346102, 5611809, 4472383, 3833471, 3833471, 3157364, 1775658, 1573183], ![124605858319740, 1605970407848, 250028899610, 4561830660], 187843945383508206⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons10
