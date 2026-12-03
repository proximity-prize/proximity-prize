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

namespace Koala6971.Band2327.MainCases.CubicSingletons11
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons11.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree49_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree153_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree184_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1400
    historyValues := [![15035, 166476, 773862, 3747699],
    ![12303, 131876, 596284, 2835504],
    ![53398/9, 571916/9, 596284, 2835504],
    ![29433/8, 153363/4, 925640/3, 1429392],
    ![63824/25, 661278/25, 409431/2, 3837681/4],
    ![72196/49, 748742/49, 3374452/25, 15553368/25],
    ![20312/25, 446323/50, 760463/8, 7991929/16],
    ![95350/121, 925440/121, 4168488/49, 17934912/49],
    ![95350/121, 925440/121, 1347997/18, 12967201/36],
    ![127905/242, 3115136/441, 549021/8, 12967201/36],
    ![127905/242, 3115136/441, 549021/8, 10686361/36],
    ![127905/242, 764439/121, 2022489/32, 5535984/25],
    ![1358449/3362, 764439/121, 2022489/32, 5535984/25],
    ![1358449/3362, 9250320/1681, 2479011/49, 179181504/841],
    ![1358449/3362, 964244/189, 6067352/135, 2897584/15],
    ![481425/1369, 964244/189, 6067352/135, 2897584/15],
    ![481425/1369, 6756141/1369, 27891192/625, 118330884/625],
    ![930251/2738, 6756141/1369, 27891192/625, 118330884/625],
    ![459746/1369, 6756141/1369, 27891192/625, 118330884/625]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 15 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6984, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1400⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free184_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨26099504437264991651809700893/47509503628842118422846242816, 70857259/75803686, [336779532, 336365168, 336365167, 336365171, 336365172, 336365174, 336365171, 146408066, 146408066, 146408066, 146408066, 73161143, 73161145, 88411981, 101257802, 101257802, 123826030, 209968694, 234633396], [1023194, 1024329, 1024329, 1024329, 1024329, 1024329, 1024329, 2628673, 2628673, 2628673, 2628673, 5473265, 5473264, 4494091, 3900422, 3900422, 3155626, 1776806, 1574077], ![124548099264720, 1606087625604, 249862745860, 4641502180], 185944331350945805⟩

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
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons11

namespace Koala6971.Band2327.MainCases.QuadraticSingletons21
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons21.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree112_0, Koala6971.Band2327.MainFree.bankfree138_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree131_0, Koala6971.Band2327.MainFree.bankfree164_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1166
    historyValues := [![15843, 159931, 736567, 3339104],
    ![25417/2, 228919/2, 522144, 2414916],
    ![54680/9, 499210/9, 522144, 4461985/2],
    ![29433/8, 269101/8, 2437420/9, 3213676/3],
    ![5710/3, 306715/18, 347519/2, 5414573/8],
    ![18775/16, 43715/4, 632362/5, 12671514/25],
    ![86978/121, 74946/11, 3714278/49, 8288641/25],
    ![73648/121, 74946/11, 3714278/49, 8288641/25],
    ![73648/121, 803754/121, 516624/7, 13304828/49],
    ![73648/121, 803754/121, 70756, 13304828/49],
    ![73648/121, 803754/121, 70756, 13304828/49],
    ![73648/121, 803754/121, 70756, 32670628/121],
    ![73648/121, 2398384/441, 904475/16, 12780625/64],
    ![73648/121, 2398384/441, 904475/16, 12780625/64],
    ![73648/121, 159073/30, 6293392/121, 22458121/121],
    ![689574/1681, 159073/30, 6293392/121, 22458121/121],
    ![689574/1681, 8016152/1681, 2250973/49, 1530169/9],
    ![689574/1681, 5870536/1369, 2067730/51, 111471364/729],
    ![967337/2738, 5870536/1369, 2067730/51, 111471364/729],
    ![930251/2738, 5870536/1369, 2067730/51, 111471364/729],
    ![459746/1369, 5870536/1369, 2067730/51, 111471364/729]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 40 303640 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5234, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1166⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free131_0
    · exact Koala6971.Band2327.MainFree.free164_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1640878558973476060323401847/3074066281618408916358529024, 16914327/18036851, [304417114, 304068224, 304068224, 304068233, 304068232, 304068229, 304068230, 304068232, 163030851, 163030851, 163030851, 163030853, 82917013, 82917013, 73546344, 73546367, 91205513, 91205513, 116474856, 202384864, 228835016], [1167384, 1169169, 1169169, 1169169, 1169169, 1169169, 1169169, 1169169, 2349534, 2349534, 2349534, 2349534, 4807357, 4807357, 5442659, 5442657, 4353263, 4353263, 3361061, 1841210, 1621736], ![121470203193120, 1612344096064, 240837988160, 5180382970], 165272182367514175⟩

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
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons21

namespace Koala6971.Band2327.MainCases.QuadraticSingletons3
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons3.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree49_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree160_0, Koala6971.Band2327.MainFree.bankfree177_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1184
    historyValues := [![15071, 165267, 768971, 3684973],
    ![12303, 129113, 1167701/2, 2710862],
    ![53398/9, 559943/9, 1167701/2, 2710862],
    ![29433/8, 600251/16, 2717362/9, 4099678/3],
    ![63824/25, 646849/25, 409431/2, 3837681/4],
    ![72196/49, 732471/49, 3301693/25, 14869679/25],
    ![20312/25, 874533/100, 760463/8, 7991929/16],
    ![95350/121, 903950/121, 581771/7, 17146536/49],
    ![95350/121, 903950/121, 673387/9, 17146536/49],
    ![127905/242, 3061718/441, 549021/8, 17146536/49],
    ![127905/242, 3061718/441, 549021/8, 10686361/36],
    ![127905/242, 744791/121, 2022489/32, 15877906/75],
    ![1358449/3362, 744791/121, 2022489/32, 15877906/75],
    ![1358449/3362, 9034624/1681, 2486525/49, 39627025/196],
    ![1358449/3362, 2197508/441, 5320950/121, 24931918/135],
    ![482572/1323, 2197508/441, 5320950/121, 24931918/135],
    ![469910/1369, 2197508/441, 5320950/121, 24931918/135],
    ![462287/1369, 2197508/441, 5320950/121, 24931918/135]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 22 306945 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6677, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1184⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free160_0
    · exact Koala6971.Band2327.MainFree.free177_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3194931535664982872105790439/5863304213026587592466890752, 17589959/18830259, [330844871, 330390217, 330390222, 330390220, 330390220, 330390220, 330390220, 161882079, 161882079, 162174493, 162174483, 72565321, 72565310, 87360646, 86436716, 106704305, 147090898, 235190016], [1039453, 1040699, 1040699, 1040699, 1040699, 1040699, 1040699, 2368628, 2368628, 2363768, 2363768, 5520605, 5520606, 4547091, 4598419, 3691343, 2614478, 1569502], ![124843564293120, 1605487064184, 211671014400, 4690387380], 180942923298602570⟩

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
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons3

namespace Koala6971.Band2327.MainCases.QuadraticSingletons4
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons4.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree49_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree153_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree180_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1183
    historyValues := [![15269, 164369, 766037, 3603856],
    ![25417/2, 507825/4, 576492, 5116545/2],
    ![54680/9, 553250/9, 576492, 5116545/2],
    ![29433/8, 596295/16, 299946, 1347730],
    ![63824/25, 25701, 409431/2, 3837681/4],
    ![72196/49, 727595/49, 3279889/25, 2932959/5],
    ![20312/25, 173821/20, 760463/8, 7991929/16],
    ![95350/121, 897510/121, 4043601/49, 16910280/49],
    ![95350/121, 897510/121, 673387/9, 16910280/49],
    ![127905/242, 3045710/441, 549021/8, 16910280/49],
    ![127905/242, 3045710/441, 549021/8, 10686361/36],
    ![127905/242, 67173/11, 2022489/32, 1043942/5],
    ![1358449/3362, 67173/11, 2022489/32, 1043942/5],
    ![1358449/3362, 8971020/1681, 2479011/49, 1043942/5],
    ![1358449/3362, 133580/27, 5320950/121, 1639226/9],
    ![1358449/3362, 6555045/1369, 58939251/1352, 1639226/9],
    ![476343/1369, 6555045/1369, 58939251/1352, 1639226/9],
    ![462287/1369, 6555045/1369, 58939251/1352, 1639226/9]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 23 306811 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6585, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1183⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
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
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free180_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3621883274145231020955623043/6650151613365219551294259200, 70088743/75035170, [329722793, 329283549, 329283549, 329283548, 329283553, 329283555, 329283552, 150704272, 150704272, 150704287, 150704287, 71797676, 68325607, 86844524, 96210179, 97339730, 146826757, 234207648], [1042528, 1043731, 1043731, 1043731, 1043731, 1043731, 1043731, 2554419, 2554419, 2554419, 2554419, 5581597, 5874554, 4574211, 4113395, 4065736, 2619496, 1577577], ![124322103711360, 1606547339172, 210786883200, 4894940050], 179708740528359895⟩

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
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons4

namespace Koala6971.Band2327.MainCases.QuadraticSingletons5
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons5.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree153_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree180_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1182
    historyValues := [![15221, 163806, 762300, 3624605],
    ![25417/2, 252229/2, 572670, 2522919],
    ![54680/9, 549610/9, 572670, 2522919],
    ![29433/8, 296191/8, 2681860/9, 3987316/3],
    ![63052/25, 635494/25, 206024, 3924361/4],
    ![5710/3, 338215/18, 191557, 6718043/8],
    ![18775/16, 192185/16, 132886, 15721974/25],
    ![89110/121, 893350/121, 578460/7, 2571624/7],
    ![89110/121, 893350/121, 578460/7, 2571624/7],
    ![127905/242, 3029876/441, 549021/8, 2571624/7],
    ![127905/242, 3029876/441, 549021/8, 10133887/36],
    ![127905/242, 733079/121, 2022489/32, 15442732/75],
    ![1358449/3362, 733079/121, 2022489/32, 15442732/75],
    ![1358449/3362, 8907320/1681, 2479011/49, 15442732/75],
    ![1358449/3362, 103156/21, 5320950/121, 87142225/484],
    ![1358449/3362, 6509181/1369, 29265467/676, 87142225/484],
    ![476343/1369, 6509181/1369, 29265467/676, 87142225/484],
    ![462287/1369, 6509181/1369, 29265467/676, 87142225/484]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 24 306672 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6494, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1182⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free29_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free153_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free180_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨261114357947598195114347591/480185045713223177245556736, 23240839/24889648, [327047386, 326609201, 326609202, 326609206, 326609203, 326609204, 326609201, 147888909, 147888909, 147937692, 147937681, 71681774, 68284463, 86487034, 95794473, 96839161, 146326189, 233825819], [1051647, 1053888, 1053888, 1053888, 1053888, 1053888, 1053888, 2601214, 2601214, 2600403, 2600404, 5590806, 5878282, 4595432, 4130935, 4086857, 2630468, 1580715], ![124119421241580, 1606959125896, 210443237100, 4915812650], 178018478201215789⟩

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
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons5

namespace Koala6971.Band2327.MainCases.QuadraticSingletons6
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons6.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree149_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1181
    historyValues := [![15221, 163536, 760770, 3610025],
    ![25417/2, 125282, 568890, 2487954],
    ![54680/9, 546010/9, 568890, 2487954],
    ![29433/8, 36782, 2664400/9, 3932056/3],
    ![63052/25, 631354/25, 206024, 3924361/4],
    ![5710/3, 335965/18, 761143/4, 3312469/4],
    ![18775/16, 381895/32, 132886, 15504084/25],
    ![89110/121, 887500/121, 574680/7, 2535984/7],
    ![89110/121, 887500/121, 574680/7, 2535984/7],
    ![127905/242, 3014216/441, 549021/8, 2535984/7],
    ![127905/242, 3014216/441, 549021/8, 4996721/18],
    ![127905/242, 727319/121, 2022489/32, 15228712/75],
    ![1358449/3362, 727319/121, 2022489/32, 15228712/75],
    ![1358449/3362, 54111/10, 2428458/49, 15228712/75],
    ![1358449/3362, 716972/147, 5320950/121, 87142225/484],
    ![953281/2738, 716972/147, 5320950/121, 87142225/484],
    ![953281/2738, 6463821/1369, 7265888/169, 87142225/484],
    ![462287/1369, 6463821/1369, 7265888/169, 87142225/484]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 25 306527 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6404, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1181⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free29_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free149_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨508753705810113972925262113/937038136980452449294745600, 1421989/1520830, [325254856, 324836589, 324836587, 324836591, 324836589, 324836588, 324836589, 140278105, 140278105, 140880848, 140880838, 71567145, 67802536, 85622062, 98064612, 97011883, 145877821, 233448186], [1060814, 1062953, 1062953, 1062953, 1062953, 1062953, 1062953, 2763032, 2763032, 2749821, 2749821, 5599914, 5921942, 4646779, 4035151, 4079569, 2640295, 1583819], ![123918966092520, 1607366644404, 210103367400, 4854687110], 176921092718112307⟩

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
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons6

namespace Koala6971.Band2327.MainCases.QuadraticSingletons7
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons7.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree149_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree180_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1180
    historyValues := [![15221, 163272, 759274, 3595769],
    ![25417/2, 124468, 565194, 2453766],
    ![54680/9, 180830/3, 565194, 2453766],
    ![29433/8, 73091/2, 2647328/9, 3878024/3],
    ![63052/25, 627306/25, 206024, 3924361/4],
    ![5710/3, 37085/2, 756171/4, 3266951/4],
    ![18775/16, 379475/32, 132886, 15291036/25],
    ![89110/121, 881780/121, 570984/7, 2501136/7],
    ![89110/121, 881780/121, 570984/7, 2501136/7],
    ![127905/242, 2998904/441, 549021/8, 2501136/7],
    ![127905/242, 2998904/441, 549021/8, 4928059/18],
    ![127905/242, 721687/121, 2022489/32, 15019448/75],
    ![1358449/3362, 721687/121, 2022489/32, 15019448/75],
    ![1358449/3362, 53737/10, 2411870/49, 15019448/75],
    ![1358449/3362, 6407692/1323, 5320950/121, 87142225/484],
    ![476343/1369, 6407692/1323, 5320950/121, 87142225/484],
    ![476343/1369, 6419469/1369, 7216531/169, 60117267/338],
    ![462287/1369, 6419469/1369, 7216531/169, 60117267/338]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 26 306376 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6316, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1180⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free29_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free149_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free180_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨774537757851980960321860331/1429263576082354072717361152, 34782659/37187864, [323502160, 323103810, 323103806, 323103814, 323103813, 323103811, 323103810, 147212644, 147212644, 147238577, 147238580, 71455063, 67548226, 84928328, 98024944, 97210796, 145347056, 233078945], [1069778, 1071815, 1071815, 1071815, 1071815, 1071815, 1071815, 2612455, 2612455, 2612024, 2612024, 5608819, 5944982, 4687961, 4036825, 4071176, 2651929, 1586854], ![123722965584900, 1607765095660, 209771050500, 4844699440], 175833014538719634⟩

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
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons7

namespace Koala6971.Band2327.MainCases.QuadraticSingletons8
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons8.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree151_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree175_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1179
    historyValues := [![15271, 162932, 759346, 3551220],
    ![25417/2, 494653/4, 561540, 4839933/2],
    ![54680/9, 59890, 561540, 4839933/2],
    ![29433/8, 580987/16, 2630450/9, 3824606/3],
    ![63052/25, 623304/25, 206024, 3924361/4],
    ![5710/3, 55265/3, 1502511/8, 12887801/16],
    ![18775/16, 754165/64, 132886, 15080409/25],
    ![89110/121, 876125/121, 567330/7, 2466684/7],
    ![89110/121, 876125/121, 673387/9, 2466684/7],
    ![127905/242, 2983766/441, 549021/8, 2466684/7],
    ![127905/242, 2983766/441, 549021/8, 20362601/72],
    ![127905/242, 716119/121, 2022489/32, 12723489/64],
    ![813/2, 716119/121, 2022489/32, 12723489/64],
    ![813/2, 2135017/400, 2396428/49, 9686095/49],
    ![813/2, 6375621/1369, 57341879/1352, 237156717/1352],
    ![967337/2738, 6375621/1369, 57341879/1352, 237156717/1352],
    ![466774/1369, 6375621/1369, 57341879/1352, 237156717/1352],
    ![459746/1369, 6375621/1369, 57341879/1352, 237156717/1352]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 25, 25, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 27 306219 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6229, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1179⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free29_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free98_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free129_0
    · exact Koala6971.Band2327.MainFree.free151_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free175_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨193062524164125687060518511/357383694111013068385288192, 17400753/18595696, [322296943, 321897577, 321897579, 321897577, 321897582, 321897596, 321897596, 147258439, 147258439, 147258439, 147258439, 70398181, 70288961, 98415990, 96967884, 112011084, 206645846, 231728646], [1075942, 1077984, 1077984, 1077984, 1077984, 1077984, 1077984, 2611693, 2611693, 2611693, 2611693, 5692793, 5701471, 4020326, 4081425, 3507176, 1804118, 1597952], ![123006199869720, 1609221754104, 245908556740, 4856895750], 176580243837586216⟩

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
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuadraticSingletons8

namespace Koala6971.Band2327.MainCases.QuadraticSingletons9
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuadraticSingletons9.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1178
    historyValues := [![15513, 162455, 754493, 3462858],
    ![25417/2, 122877, 557970, 2414916],
    ![54680/9, 535610/9, 557970, 2414916],
    ![29433/8, 144333/4, 290440, 1257472],
    ![63052/25, 619394/25, 206024, 3924361/4],
    ![5710/3, 329465/18, 746453/4, 794496],
    ![18775/16, 374745/32, 132886, 14874624/25],
    ![89110/121, 870600/121, 563760/7, 2433024/7],
    ![89110/121, 870600/121, 673387/9, 2433024/7],
    ![127905/242, 2968976/441, 549021/8, 2433024/7],
    ![127905/242, 2968976/441, 549021/8, 9740641/36],
    ![127905/242, 710679/121, 2022489/32, 12723489/64],
    ![1358449/3362, 710679/121, 2022489/32, 12723489/64],
    ![1358449/3362, 8655128/1681, 2428375/49, 9669120/49],
    ![1358449/3362, 128972/27, 5320950/121, 21507840/121],
    ![953281/2738, 128972/27, 5320950/121, 21507840/121],
    ![953281/2738, 6332781/1369, 14240121/338, 29582721/169],
    ![462287/1369, 6332781/1369, 14240121/338, 29582721/169]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 21, 22, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 2 28 306056 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6144, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1178⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free29_0
    · exact Koala6971.Band2327.MainFree.free35_0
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
  ⟨135928372105763245378445273/250900034372917491447889920, 6906413/7390719, [321373592, 320969401, 320969397, 320969401, 320969401, 320969406, 320969404, 137255130, 137255130, 137255149, 137255149, 71235995, 72107371, 84042563, 97640600, 96020727, 144447626, 232357247], [1080664, 1082731, 1082731, 1082731, 1082731, 1082731, 1082731, 2829290, 2829290, 2829290, 2829290, 5626225, 5556991, 4740542, 4053042, 4121389, 2671643, 1592786], ![123339873852540, 1608543863668, 209121522300, 4904452910], 174075090336236421⟩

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

end Koala6971.Band2327.MainCases.QuadraticSingletons9

namespace Koala6971.Band2327.MainCases.CubicSingletons12
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons12.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree12_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree49_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree153_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree184_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree175_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1401
    historyValues := [![15236, 165548, 770921, 3665465],
    ![25247/2, 260941/2, 589001, 2704956],
    ![54680/9, 565690/9, 589001, 2704956],
    ![29433/8, 152417/4, 2759848/9, 4234144/3],
    ![63824/25, 657142/25, 409431/2, 3837681/4],
    ![72196/49, 744078/49, 3353596/25, 15357392/25],
    ![20312/25, 443727/50, 760463/8, 7991929/16],
    ![95350/121, 919280/121, 4140944/49, 17708928/49],
    ![95350/121, 919280/121, 673387/9, 12967201/36],
    ![127905/242, 442832/63, 549021/8, 12967201/36],
    ![127905/242, 442832/63, 549021/8, 10686361/36],
    ![127905/242, 758807/121, 2022489/32, 16398688/75],
    ![1358449/3362, 758807/121, 2022489/32, 16398688/75],
    ![1358449/3362, 9188720/1681, 2479011/49, 176923776/841],
    ![1358449/3362, 2234884/441, 6027224/135, 25749664/135],
    ![481425/1369, 2234884/441, 6027224/135, 25749664/135],
    ![481425/1369, 6711789/1369, 27891192/625, 118330884/625],
    ![466774/1369, 6711789/1369, 27891192/625, 118330884/625],
    ![459746/1369, 6711789/1369, 27891192/625, 118330884/625]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 16 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6896, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1401⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free12_0
    · exact Koala6971.Band2327.MainFree.free18_0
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
    · exact Koala6971.Band2327.MainFree.free184_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free175_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3236248415646315752123580075/5893354038559351241399861248, 70567375/75513802, [335783922, 335345406, 335345403, 335345409, 335345408, 335345412, 335345409, 157797712, 157797712, 157797712, 157797712, 72894855, 72894855, 88066276, 100803762, 100803762, 115485238, 210314422, 234527003], [1025921, 1027123, 1027123, 1027123, 1027123, 1027123, 1027123, 2436516, 2436516, 2436516, 2436516, 5494422, 5494422, 4511518, 3919579, 3919579, 3388717, 1773964, 1574952], ![124491623732460, 1606202698492, 250274162180, 4664299010], 185032218456435969⟩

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
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons12

namespace Koala6971.Band2327.MainCases.CubicSingletons13
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons13.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree34_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree105_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree153_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree180_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1402
    historyValues := [![15038, 165453, 769367, 3758822],
    ![12303, 130292, 589156, 2764048],
    ![53398/9, 565052/9, 589156, 2764048],
    ![29433/8, 151471/4, 2742776/9, 4180112/3],
    ![33449/18, 348611/18, 787267/4, 1820289/2],
    ![18775/16, 393005/32, 132886, 651249],
    ![89110/121, 913760/121, 591648/7, 2695968/7],
    ![89110/121, 913760/121, 591648/7, 2695968/7],
    ![127905/242, 3084512/441, 549021/8, 2695968/7],
    ![127905/242, 3084512/441, 549021/8, 341056],
    ![127905/242, 3084512/441, 549021/8, 45273200/169],
    ![127905/242, 753175/121, 2022489/32, 16189424/75],
    ![127905/242, 753175/121, 2987176/49, 5103081/25],
    ![1358449/3362, 753175/121, 2987176/49, 5103081/25],
    ![1358449/3362, 9127120/1681, 2479011/49, 5103081/25],
    ![1358449/3362, 6659596/1323, 5987096/135, 25421072/135],
    ![476343/1369, 6659596/1323, 5987096/135, 25421072/135],
    ![476343/1369, 180201/37, 14984963/338, 25421072/135],
    ![462287/1369, 180201/37, 14984963/338, 25421072/135]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 6, 0, 0, 7, 7, 0, 0, 10, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 17 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6808, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1402⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free34_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free85_0
    · exact Koala6971.Band2327.MainFree.free105_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free153_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free180_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨8560819799244091908532752685/15649273686222371734419406848, 23469277/25118086, [332773800, 332331260, 332331260, 332331262, 332331263, 332331265, 147083265, 147083265, 147301323, 147092033, 147301314, 110777082, 70836505, 69311542, 87720571, 100261939, 100261939, 148053424, 235143338], [1034169, 1035381, 1035381, 1035381, 1035381, 1035381, 2614605, 2614605, 2610981, 2614459, 2610981, 3550001, 5657966, 5785233, 4528946, 3942440, 3942440, 2598480, 1569886], ![124818786677160, 1605537608512, 211629004200, 4691503600], 181954892126242527⟩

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
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons13

namespace Koala6971.Band2327.MainCases.CubicSingletons14
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons14.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree49_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree176_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1403
    historyValues := [![15071, 165399, 769719, 3692101],
    ![12303, 129509, 1171265/2, 2728726],
    ![53398/9, 561659/9, 1171265/2, 2728726],
    ![29433/8, 602143/16, 2725898/9, 4126694/3],
    ![63824/25, 648917/25, 409431/2, 3837681/4],
    ![72196/49, 734803/49, 3312121/25, 14967667/25],
    ![20312/25, 877129/100, 760463/8, 7991929/16],
    ![95350/121, 907030/121, 4086169/49, 17259528/49],
    ![95350/121, 907030/121, 673387/9, 17259528/49],
    ![127905/242, 438482/63, 549021/8, 17259528/49],
    ![127905/242, 438482/63, 549021/8, 10686361/36],
    ![127905/242, 747607/121, 2022489/32, 15982538/75],
    ![1358449/3362, 747607/121, 2022489/32, 15982538/75],
    ![1358449/3362, 9065952/1681, 2486525/49, 39627025/196],
    ![1358449/3362, 6615052/1323, 5947424/135, 25096214/135],
    ![967337/2738, 6615052/1323, 5947424/135, 25096214/135],
    ![938035/2738, 6615052/1323, 5947424/135, 25096214/135],
    ![462287/1369, 6615052/1323, 5947424/135, 25096214/135]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 18 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6721, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1403⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free176_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨801232180145655845692652481/1468810403963657128826109952, 8804559/9424709, [331714619, 331299498, 331299497, 331299502, 331299502, 331299503, 331299503, 150135724, 150135724, 150135724, 150135724, 74253337, 74253337, 87534633, 100202807, 107902845, 147117993, 235318115], [1037070, 1038208, 1038208, 1038208, 1038208, 1038208, 1038208, 2563869, 2563869, 2563869, 2563869, 5386485, 5386485, 4538320, 3944935, 3649749, 2614028, 1568449], ![124911561804300, 1605348787840, 211786303500, 4694472650], 181434483578934933⟩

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
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons14

namespace Koala6971.Band2327.MainCases.CubicSingletons15
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons15.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree12_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree34_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree64_0, Koala6971.Band2327.MainFree.bankfree86_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree116_1, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree180_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1404
    historyValues := [![15201, 164377, 764019, 3634343],
    ![25247/2, 128047, 578128, 5204373/2],
    ![54680/9, 61690, 578128, 5204373/2],
    ![29433/8, 299201/8, 2709020/9, 4073276/3],
    ![33449/18, 172174/9, 777697/4, 7095063/8],
    ![18775/16, 97055/8, 132886, 16060914/25],
    ![89110/121, 902450/121, 584340/7, 2627064/7],
    ![89110/121, 902450/121, 584340/7, 2627064/7],
    ![243156/361, 2513652/361, 11359680/169, 313600],
    ![127905/242, 3054236/441, 11359680/169, 313600],
    ![127905/242, 3054236/441, 11359680/169, 10352357/36],
    ![127905/242, 727394/121, 120717/2, 5413344/25],
    ![127905/242, 727394/121, 120717/2, 5413344/25],
    ![1358449/3362, 727394/121, 120717/2, 5413344/25],
    ![1358449/3362, 9004008/1681, 2486525/49, 39627025/196],
    ![1358449/3362, 134092/27, 5320950/121, 24771356/135],
    ![1358449/3362, 6579741/1369, 29579557/676, 24771356/135],
    ![476343/1369, 6579741/1369, 29579557/676, 24771356/135],
    ![462287/1369, 6579741/1369, 29579557/676, 24771356/135]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 6, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 19 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6634, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1404⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free12_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free34_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free64_0
    · exact Koala6971.Band2327.MainFree.free86_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free116_1
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free180_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1053292666270168661975995519/1928704364844366472283160576, 17465597/18705897, [329681618, 329236459, 329236455, 329236455, 329236461, 329236462, 146815805, 146815805, 146815805, 146815826, 146815826, 54346243, 70838847, 70838856, 87190614, 96474719, 97609266, 147096294, 234413248], [1042640, 1043860, 1043860, 1043860, 1043860, 1043860, 2619736, 2619736, 2619736, 2619736, 2619736, 7435338, 5657780, 5657780, 4555662, 4102233, 4054364, 2614389, 1575887], ![124431240303360, 1606325443772, 210971923200, 4881657270], 179664106835330279⟩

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
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 20 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons15

namespace Koala6971.Band2327.MainCases.CubicSingletons16
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons16.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree49_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree153_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree180_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1405
    historyValues := [![15269, 164261, 765425, 3598024],
    ![25417/2, 506493/4, 574980, 5088573/2],
    ![54680/9, 551810/9, 574980, 5088573/2],
    ![29433/8, 594747/16, 299170, 1340362],
    ![63824/25, 640833/25, 409431/2, 3837681/4],
    ![72196/49, 725687/49, 3271357/25, 14584623/25],
    ![20312/25, 866981/100, 760463/8, 7991929/16],
    ![95350/121, 894990/121, 4032333/49, 16817832/49],
    ![95350/121, 894990/121, 673387/9, 16817832/49],
    ![127905/242, 3039446/441, 549021/8, 16817832/49],
    ![127905/242, 3039446/441, 549021/8, 10686361/36],
    ![127905/242, 736599/121, 2022489/32, 5191174/25],
    ![1358449/3362, 736599/121, 2022489/32, 5191174/25],
    ![1358449/3362, 8945820/1681, 2479011/49, 5191174/25],
    ![1358449/3362, 6526988/1323, 5320950/121, 8151322/45],
    ![1358449/3362, 176673/37, 4521363/104, 8151322/45],
    ![476343/1369, 176673/37, 4521363/104, 8151322/45],
    ![462287/1369, 176673/37, 4521363/104, 8151322/45]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 20 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6549, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1405⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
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
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free180_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1405224112921381448557617733/2582266949513366493013737472, 23344033/24992842, [329004053, 328604742, 328604742, 328604738, 328604746, 328604744, 328604743, 149848501, 149848501, 149969379, 149969369, 71751824, 68221571, 86703099, 96077909, 97141703, 146628730, 234056595], [1044497, 1045591, 1045591, 1045591, 1045591, 1045591, 1045591, 2568643, 2568643, 2566634, 2566634, 5585241, 5883980, 4582606, 4118976, 4074091, 2623837, 1578818], ![124241921757900, 1606710028740, 210650935500, 4901581440], 179260916857464321⟩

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
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons16

namespace Koala6971.Band2327.MainCases.CubicSingletons17
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons17.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree149_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree180_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1406
    historyValues := [![15221, 163719, 761807, 3619907],
    ![25417/2, 503385/4, 571452, 5023305/2],
    ![54680/9, 548450/9, 571452, 5023305/2],
    ![29433/8, 591135/16, 892078/3, 1323170],
    ![63052/25, 126832/5, 206024, 3924361/4],
    ![5710/3, 168745/9, 1529179/8, 13376085/16],
    ![18775/16, 767145/64, 132886, 3130353/5],
    ![89110/121, 891465/121, 577242/7, 2560140/7],
    ![89110/121, 891465/121, 577242/7, 2560140/7],
    ![127905/242, 3024830/441, 549021/8, 2560140/7],
    ![127905/242, 3024830/441, 549021/8, 6725755/24],
    ![127905/242, 731223/121, 2022489/32, 1024918/5],
    ![1358449/3362, 731223/121, 2022489/32, 1024918/5],
    ![1358449/3362, 217481/40, 4879913/98, 1024918/5],
    ![1358449/3362, 6483980/1323, 5320950/121, 87142225/484],
    ![1358449/3362, 6494565/1369, 58400811/1352, 87142225/484],
    ![476343/1369, 6494565/1369, 58400811/1352, 87142225/484],
    ![462287/1369, 6494565/1369, 58400811/1352, 87142225/484]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 21 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6465, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1406⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free29_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free149_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free180_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨510847140032092367685344735/939637566691164566927179776, 69757379/74623962, [326469793, 326071439, 326071440, 326071440, 326071447, 326071445, 326071443, 146034644, 146034644, 146034644, 146034644, 71644838, 67978820, 86102945, 95685823, 96679640, 146166667, 233704137], [1054601, 1056638, 1056638, 1056638, 1056638, 1056638, 1056638, 2636858, 2636858, 2636858, 2636858, 5593741, 5905972, 4618233, 4135519, 4093587, 2633964, 1581715], ![124054830002340, 1607090342208, 210333723300, 4921267610], 177661141966033501⟩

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
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons17

namespace Koala6971.Band2327.MainCases.CubicSingletons18
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons18.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree92_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree149_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree180_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1407
    historyValues := [![15369, 163360, 761184, 3519785],
    ![25417/2, 250157/2, 567966, 2479407],
    ![54680/9, 60570, 567966, 2479407],
    ![29433/8, 293783/8, 2660132/9, 3918548/3],
    ![63052/25, 630342/25, 206024, 3924361/4],
    ![5710/3, 111805/6, 189975, 6602179/8],
    ![18775/16, 190645/16, 132886, 15450822/25],
    ![89110/121, 886070/121, 573756/7, 2527272/7],
    ![89110/121, 886070/121, 573756/7, 2527272/7],
    ![89110/121, 886070/121, 452545/6, 9959111/36],
    ![65315/96, 886070/121, 73953, 9959111/36],
    ![65315/96, 725911/121, 2022489/32, 15176396/75],
    ![1358449/3362, 725911/121, 2022489/32, 15176396/75],
    ![1358449/3362, 21607/4, 2424311/49, 15176396/75],
    ![1358449/3362, 920212/189, 5320950/121, 87142225/484],
    ![476343/1369, 920212/189, 5320950/121, 87142225/484],
    ![476343/1369, 6452733/1369, 29014195/676, 121490943/676],
    ![462287/1369, 6452733/1369, 29014195/676, 121490943/676]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 7, 0, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 22 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6382, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1407⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free29_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free92_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free149_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free180_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6239994360600748112825903689/11491672626678442415416672256, 69727043/74562712, [325828958, 325444482, 325444481, 325444482, 325444482, 325444484, 325444487, 162722240, 162722237, 103936859, 78611255, 75593937, 67738959, 85448628, 98132577, 97320058, 145710105, 233355876], [1057878, 1059844, 1059844, 1059844, 1059844, 1059844, 1059844, 2354663, 2354663, 3787385, 5080311, 5288635, 5927702, 4657074, 4032284, 4066566, 2643971, 1584578], ![123869966098320, 1607466390744, 210020288400, 4839213540], 177213020599611820⟩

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
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons18

namespace Koala6971.Band2327.MainCases.CubicSingletons19
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons19.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree5_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree149_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree180_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1408
    historyValues := [![15221, 163224, 759002, 3593177],
    ![25417/2, 124320, 564522, 2447550],
    ![54680/9, 541850/9, 564522, 2447550],
    ![29433/8, 73005/2, 881408/3, 1289400],
    ![63052/25, 125314/5, 206024, 3924361/4],
    ![5710/3, 333365/18, 755267/4, 3258675/4],
    ![18775/16, 379035/32, 132886, 610092],
    ![89110/121, 880740/121, 570312/7, 356400],
    ![89110/121, 880740/121, 570312/7, 356400],
    ![127905/242, 2996120/441, 549021/8, 356400],
    ![127905/242, 2996120/441, 549021/8, 546175/2],
    ![127905/242, 720663/121, 2022489/32, 199752],
    ![1358449/3362, 720663/121, 2022489/32, 199752],
    ![1358449/3362, 53669/10, 344122/7, 199752],
    ![1358449/3362, 6399500/1323, 5320950/121, 87142225/484],
    ![476343/1369, 6399500/1323, 5320950/121, 87142225/484],
    ![476343/1369, 6411405/1369, 7207557/169, 59964975/338],
    ![462287/1369, 6411405/1369, 7207557/169, 59964975/338]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 23 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6300, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1408⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free5_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free29_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free149_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free180_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨386882089900293006252056863/714151640857687617895202816, 69545983/74350738, [323183488, 322805043, 322805040, 322805040, 322805043, 322805059, 322805054, 147166730, 147166730, 147389004, 147388997, 71434685, 67501988, 84802195, 97998851, 97186337, 145259044, 233011811], [1071408, 1073343, 1073343, 1073343, 1073343, 1073343, 1073343, 2613218, 2613218, 2609523, 2609523, 5610439, 5949171, 4695448, 4037926, 4072208, 2653858, 1587406], ![123687329515020, 1607837640244, 209710629900, 4845927520], 175636141147749945⟩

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
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons19

namespace Koala6971.Band2327.MainCases.CubicSingletons2
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons2.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1391
    historyValues := [![14668, 170476, 796325, 4173719],
    ![12303, 139382, 630061, 3174108],
    ![53398/9, 604442/9, 620224, 3104644],
    ![29433/8, 324657/8, 326524, 1600084],
    ![16211/9, 187529/9, 1709321/8, 8799159/8],
    ![73046/81, 925204/81, 1052954/9, 3915515/6],
    ![73648/121, 1193802/121, 5396064/49, 3915515/6],
    ![73648/121, 1193802/121, 5396064/49, 3250985/6],
    ![73648/121, 987218/121, 4432912/49, 1615441/4],
    ![127905/242, 3260252/441, 549021/8, 1615441/4],
    ![127905/242, 3260252/441, 549021/8, 45657120/121],
    ![5584/11, 3260252/441, 549021/8, 45657120/121],
    ![5584/11, 1583707/242, 2744456/45, 19508516/75],
    ![5584/11, 1583707/242, 8849660/147, 55574253/242],
    ![5584/11, 9781800/1681, 43951800/841, 55574253/242],
    ![668847/1681, 9781800/1681, 43951800/841, 55574253/242],
    ![668847/1681, 2384776/441, 3576008/75, 10817521/49],
    ![668847/1681, 14323253/2738, 129045182/2809, 31080625/144],
    ![479479/1369, 14323253/2738, 129045182/2809, 31080625/144],
    ![930251/2738, 14323253/2738, 129045182/2809, 31080625/144],
    ![459746/1369, 14323253/2738, 129045182/2809, 31080625/144]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 10, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 6 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7818, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1391⟩⟩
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
  ⟨1307203698597239/2383339902205952, 8519146537490736679053083/9411320844048445871226880, [352676226, 352211478, 352211475, 352211480, 352211480, 352211480, 352211484, 352211484, 166983613, 166983885, 167617911, 167617903, 117403824, 74761605, 67950257, 92988996, 106547183, 106547183, 126436027, 212780495, 236788682], [979640, 980913, 980913, 980913, 980913, 980913, 980913, 980913, 2283833, 2283829, 2273290, 2273290, 3335101, 5346101, 5908560, 4263353, 3696796, 3696796, 3082688, 1753695, 1556362], ![125692168179240, 1603762108528, 253208789050, 4399187240], 197118247878031534⟩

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

end Koala6971.Band2327.MainCases.CubicSingletons2

namespace Koala6971.Band2327.MainCases.CubicSingletons20
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons20.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree151_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree175_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1409
    historyValues := [![15517, 162697, 755674, 3472687],
    ![25417/2, 494283/4, 561120, 4832163/2],
    ![54680/9, 538610/9, 561120, 4832163/2],
    ![29433/8, 580557/16, 876170/3, 1272822],
    ![63052/25, 622844/25, 206024, 3924361/4],
    ![17323/9, 221663/12, 2991225/16, 6362037/8],
    ![18775/16, 753615/64, 132886, 15056199/25],
    ![89110/121, 875475/121, 566910/7, 2462724/7],
    ![89110/121, 875475/121, 673387/9, 2462724/7],
    ![127905/242, 2982026/441, 549021/8, 2462724/7],
    ![127905/242, 2982026/441, 549021/8, 2258879/8],
    ![127905/242, 715479/121, 2022489/32, 12723489/64],
    ![813/2, 715479/121, 2022489/32, 12723489/64],
    ![813/2, 2133287/400, 2394508/49, 9672100/49],
    ![813/2, 6370581/1369, 57297009/1352, 236775987/1352],
    ![967337/2738, 6370581/1369, 57297009/1352, 236775987/1352],
    ![466774/1369, 6370581/1369, 57297009/1352, 236775987/1352],
    ![459746/1369, 6370581/1369, 57297009/1352, 236775987/1352]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 25, 25, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 24 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6219, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1409⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free98_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free129_0
    · exact Koala6971.Band2327.MainFree.free151_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free175_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1537762868383081521606443549/2831600175775383373424623616, 34624139/37012297, [322908397, 322524340, 322524338, 322524338, 322524341, 322524340, 322524339, 146915014, 146915014, 146923529, 146923521, 70364304, 70258459, 98322681, 96937676, 111956077, 206590839, 231686687], [1072815, 1074779, 1074779, 1074779, 1074779, 1074779, 1074779, 2617562, 2617562, 2617375, 2617375, 5695485, 5703894, 4024263, 4082700, 3509085, 1804570, 1598297], ![122983927193340, 1609267093648, 245843098410, 4858413000], 176479256081649339⟩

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
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons20

namespace Koala6971.Band2327.MainCases.CubicSingletons21
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons21.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree180_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1410
    historyValues := [![15513, 162440, 754408, 3462048],
    ![25417/2, 491323/4, 557760, 2414916],
    ![54680/9, 59490, 557760, 2414916],
    ![29433/8, 577117/16, 2612990/9, 3769346/3],
    ![63052/25, 619164/25, 206024, 3924361/4],
    ![5710/3, 54890/3, 1492341/8, 12701591/16],
    ![18775/16, 749215/64, 132886, 14862519/25],
    ![89110/121, 870275/121, 563550/7, 347292],
    ![89110/121, 870275/121, 673387/9, 347292],
    ![127905/242, 2968106/441, 549021/8, 347292],
    ![127905/242, 2968106/441, 549021/8, 9740641/36],
    ![127905/242, 710359/121, 2022489/32, 12723489/64],
    ![1358449/3362, 710359/121, 2022489/32, 12723489/64],
    ![1358449/3362, 8651568/1681, 4854775/98, 5520715/28],
    ![1358449/3362, 6317068/1323, 5320950/121, 171922695/968],
    ![476343/1369, 6317068/1323, 5320950/121, 171922695/968],
    ![476343/1369, 6330261/1369, 56938049/1352, 29582721/169],
    ![462287/1369, 6330261/1369, 56938049/1352, 29582721/169]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 21, 22, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 25 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6139, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1410⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free29_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free180_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨873589182842114865297942669/1612637939155871095017439232, 4932789/5278609, [321272547, 320888562, 320888562, 320888566, 320888567, 320888565, 320888565, 147357911, 147357911, 147357911, 147357911, 71229627, 74573936, 84002235, 97736289, 96794715, 144373423, 232336268], [1081181, 1083145, 1083145, 1083145, 1083145, 1083145, 1083145, 2610040, 2610040, 2610040, 2610040, 5626731, 5361013, 4742936, 4049004, 4088732, 2673269, 1592958], ![123328737779760, 1608566269672, 209102641200, 4865591080], 174003830788213304⟩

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
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons21

namespace Koala6971.Band2327.MainCases.CubicSingletons22
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons22.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree29_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1411
    historyValues := [![15467, 162299, 751420, 3477384],
    ![25417/2, 122100, 554442, 2414916],
    ![54680/9, 532250/9, 554442, 2414916],
    ![29433/8, 71715/2, 865888/3, 1240280],
    ![63052/25, 123106/5, 206024, 3924361/4],
    ![17323/9, 54740/3, 738783/4, 1549845/2],
    ![18775/16, 372435/32, 132886, 2934252/5],
    ![89110/121, 865140/121, 560232/7, 2399760/7],
    ![89110/121, 865140/121, 560232/7, 2399760/7],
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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 5, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 26 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6060, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1411⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free29_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free65_0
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
  ⟨144408508061262866614578473/266659304000992540599779328, 34399349/36804684, [319175418, 318812476, 318812470, 318812473, 318812476, 318812475, 318812477, 146095382, 146095382, 146095382, 146095382, 72609482, 73983717, 83365063, 97230035, 95184785, 143985563, 232004790], [1091906, 1093762, 1093762, 1093762, 1093762, 1093762, 1093762, 2635527, 2635527, 2635527, 2635527, 5517096, 5407908, 4780759, 4070365, 4156659, 2681770, 1595683], ![123152782627800, 1608924180420, 208804311000, 4946424210], 172758258745763540⟩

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

end Koala6971.Band2327.MainCases.CubicSingletons22

namespace Koala6971.Band2327.MainCases.CubicSingletons23
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons23.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1412
    historyValues := [![15531, 161960, 751516, 3429943],
    ![25417/2, 242757/2, 551166, 2414916],
    ![54680/9, 529130/9, 551166, 2414916],
    ![29433/8, 285183/8, 286948, 1224316],
    ![64334/25, 609424/25, 204686, 3728761/4],
    ![17323/9, 108817/6, 1468713/8, 3059793/4],
    ![18775/16, 185145/16, 132886, 14482422/25],
    ![89110/121, 860070/121, 556956/7, 2368872/7],
    ![89110/121, 860070/121, 673387/9, 2368872/7],
    ![127905/242, 2940788/441, 3332431/49, 2368872/7],
    ![127905/242, 2940788/441, 3332431/49, 3259193/12],
    ![127905/242, 700311/121, 3072759/49, 12723489/64],
    ![813/2, 700311/121, 3072759/49, 12723489/64],
    ![813/2, 8539784/1681, 342340/7, 18828345/98],
    ![813/2, 6236684/1323, 956325/22, 83762955/484],
    ![479479/1369, 6236684/1323, 956325/22, 83762955/484],
    ![479479/1369, 6251133/1369, 28116795/676, 83762955/484],
    ![930251/2738, 6251133/1369, 28116795/676, 83762955/484],
    ![459746/1369, 6251133/1369, 28116795/676, 83762955/484]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 27 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5982, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1412⟩⟩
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
  ⟨504126242632408860556403957/933546150991012788072087552, 17209729/18404694, [318164082, 317799987, 317799984, 317799984, 317799989, 317799985, 317799986, 146460226, 146460226, 146587288, 146587278, 72749997, 72750215, 82823540, 93850984, 93162524, 118460443, 204804910, 230692254], [1097078, 1098941, 1098941, 1098941, 1098941, 1098941, 1098941, 2627530, 2627530, 2624745, 2624745, 5505932, 5505914, 4812905, 4219899, 4254605, 3305572, 1819249, 1606471], ![122456062268280, 1610340298356, 243717842900, 5062979950], 173289816484161773⟩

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

end Koala6971.Band2327.MainCases.CubicSingletons23

namespace Koala6971.Band2327.MainCases.CubicSingletons24
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons24.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree109_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1413
    historyValues := [![15531, 161834, 750423, 3413186],
    ![25417/2, 241351/2, 547974, 2414916],
    ![54680/9, 526090/9, 547974, 2414916],
    ![29433/8, 283549/8, 2567788/9, 3626284/3],
    ![64334/25, 605852/25, 204686, 3728761/4],
    ![17323/9, 36057/2, 1460087/8, 3020919/4],
    ![18775/16, 46025/4, 132886, 14298426/25],
    ![89110/121, 855130/121, 553764/7, 2338776/7],
    ![89110/121, 855130/121, 673387/9, 2338776/7],
    ![127905/242, 2927564/441, 3317497/49, 2338776/7],
    ![127905/242, 281172/49, 58029, 10796168/49],
    ![127905/242, 281172/49, 58029, 10796168/49],
    ![813/2, 281172/49, 58029, 10796168/49],
    ![813/2, 8485672/1681, 2381370/49, 18589135/98],
    ![813/2, 6212829/1369, 27946289/676, 149906092/867],
    ![967337/2738, 6212829/1369, 27946289/676, 149906092/867],
    ![930251/2738, 6212829/1369, 27946289/676, 149906092/867],
    ![459746/1369, 6212829/1369, 27946289/676, 149906092/867]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 7, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 28 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5906, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1413⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free109_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free129_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨376248395889605895355183163/697797954719507149871906816, 4296542/4593407, [316722064, 316310759, 316310758, 316310758, 316310759, 316310760, 316310760, 146522197, 146522197, 146522197, 105436923, 76492433, 79260932, 95911027, 94633016, 118476845, 204386854, 230373364], [1104453, 1106557, 1106557, 1106557, 1106557, 1106557, 1106557, 2626172, 2626172, 2626172, 3735326, 5226600, 5035455, 4126017, 4180475, 3305114, 1822685, 1609092], ![122286789078480, 1610684342816, 243220356260, 4974765250], 172654869641051320⟩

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
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons24

namespace Koala6971.Band2327.MainCases.CubicSingletons25
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons25.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1414
    historyValues := [![15531, 161504, 748932, 3405319],
    ![25417/2, 239945/2, 544782, 2414916],
    ![54680/9, 174350/3, 544782, 2414916],
    ![29433/8, 281915/8, 2553044/9, 3579620/3],
    ![64334/25, 120456/5, 204686, 3728761/4],
    ![17323/9, 107525/6, 1451461/8, 2982045/4],
    ![18775/16, 183055/16, 3309022/25, 2822886/5],
    ![89110/121, 77290/11, 550572/7, 2308680/7],
    ![89110/121, 77290/11, 673387/9, 2308680/7],
    ![127905/242, 2914340/441, 3302563/49, 2308680/7],
    ![127905/242, 2914340/441, 3302563/49, 9529135/36],
    ![127905/242, 690583/121, 3029667/49, 12723489/64],
    ![813/2, 690583/121, 3029667/49, 12723489/64],
    ![813/2, 8431560/1681, 2366360/49, 18349925/98],
    ![813/2, 6158860/1323, 10389615/242, 7421325/44],
    ![953281/2738, 6158860/1323, 10389615/242, 7421325/44],
    ![953281/2738, 6174525/1369, 6972798/169, 7421325/44],
    ![930251/2738, 6174525/1369, 6972798/169, 7421325/44],
    ![459746/1369, 6174525/1369, 6972798/169, 7421325/44]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 29 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5830, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1414⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨4789931751627107192683864653/8900898504862451792839966720, 13729399/14673442, [315089578, 314745707, 314745705, 314745709, 314745709, 314745711, 314745710, 146501753, 146501753, 146524829, 146524818, 71624204, 71624226, 82061246, 96040026, 95007611, 117533132, 204171957, 230208125], [1112802, 1114561, 1114561, 1114561, 1114561, 1114561, 1114561, 2626620, 2626620, 2626114, 2626114, 5595381, 5595379, 4858157, 4120574, 4164135, 3331487, 1824451, 1610450], ![122199076912500, 1610862551500, 242964628830, 4955320650], 171481459995394071⟩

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
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons25

namespace Koala6971.Band2327.MainCases.CubicSingletons26
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons26.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree115_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree94_0, Koala6971.Band2327.MainFree.bankfree152_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1415
    historyValues := [![15531, 161821, 750433, 3396319],
    ![25417/2, 119288, 541674, 2414916],
    ![54680/9, 520090/9, 541674, 2414916],
    ![29433/8, 70081/2, 2538688/9, 3534184/3],
    ![64334/25, 598802/25, 204686, 3728761/4],
    ![17323/9, 17816, 721531/4, 1472097/2],
    ![18775/16, 364075/32, 3290744/25, 13935276/25],
    ![89110/121, 845380/121, 547464/7, 2279376/7],
    ![89110/121, 845380/121, 673387/9, 2279376/7],
    ![127905/242, 2901464/441, 3288022/49, 2279376/7],
    ![127905/242, 361360/63, 2842292/49, 10205388/49],
    ![127905/242, 361360/63, 2842292/49, 8668536/49],
    ![66257/150, 361360/63, 2842292/49, 8668536/49],
    ![66257/150, 8376536/1681, 2351319/49, 8668536/49],
    ![66257/150, 680108/147, 10326345/242, 40299195/242],
    ![479479/1369, 680108/147, 10326345/242, 40299195/242],
    ![479479/1369, 6137229/1369, 6972798/169, 40299195/242],
    ![462287/1369, 6137229/1369, 6972798/169, 40299195/242]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 30 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5756, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1415⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free94_0
    · exact Koala6971.Band2327.MainFree.free152_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨5996266329960322876595523819/11171288938575656973709082624, 34412844/36757987, [314386288, 314062641, 314062643, 314062647, 314062645, 314062647, 314062646, 146704139, 146704139, 146704139, 104687544, 94406371, 63426043, 82199675, 94460310, 93422871, 143254312, 231103913], [1116399, 1118054, 1118054, 1118054, 1118054, 1118054, 1118054, 2622184, 2622184, 2622184, 3761333, 4191900, 6343772, 4849939, 4189181, 4241481, 2697798, 1603087], ![122674579098660, 1609895891632, 207993521700, 5047362390], 170216244487449236⟩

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
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons26

namespace Koala6971.Band2327.MainCases.CubicSingletons27
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons27.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree115_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree130_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree175_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1416
    historyValues := [![15531, 161605, 749209, 3384223],
    ![25417/2, 118622, 538650, 2414916],
    ![54680/9, 517210/9, 538650, 2414916],
    ![29433/8, 34847, 2524720/9, 3489976/3],
    ![64334/25, 595418/25, 204686, 3728761/4],
    ![17323/9, 17714, 717445/4, 1453683/2],
    ![18775/16, 362095/32, 654592/5, 13760964/25],
    ![89110/121, 840700/121, 544440/7, 321552],
    ![89110/121, 840700/121, 673387/9, 321552],
    ![127905/242, 2888936/441, 3273874/49, 321552],
    ![127905/242, 2512960/441, 2823860/49, 205668],
    ![127905/242, 2512960/441, 2823860/49, 174696],
    ![1374849/3362, 2512960/441, 2823860/49, 174696],
    ![1374849/3362, 8327608/1681, 2337525/49, 174696],
    ![1374849/3362, 6100941/1369, 6972798/169, 144271288/867],
    ![967337/2738, 6100941/1369, 6972798/169, 144271288/867],
    ![466774/1369, 6100941/1369, 6972798/169, 144271288/867],
    ![459746/1369, 6100941/1369, 6972798/169, 144271288/867]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 31 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5684, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1416⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free130_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free175_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨186444642423294708117596075/347948688296959517516234752, 68731811/73394356, [312929944, 312586071, 312586074, 312586075, 312586076, 312586076, 312586074, 134365878, 134365874, 134365874, 104195353, 64926549, 62207432, 93915274, 92600980, 109792943, 204427705, 230031609], [1123847, 1125606, 1125606, 1125606, 1125606, 1125606, 1125606, 2892618, 2892618, 2892618, 3778414, 6190018, 6468641, 4216658, 4282914, 3584155, 1822349, 1611901], ![122105378689380, 1611053092776, 243268968950, 5096667660], 170676298045762859⟩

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
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons27

namespace Koala6971.Band2327.MainCases.CubicSingletons28
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons28.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree77_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree75_0, Koala6971.Band2327.MainFree.bankfree104_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1417
    historyValues := [![15206, 162405, 753389, 3643760],
    ![25417/2, 117956, 535626, 2414916],
    ![54680/9, 514330/9, 535626, 2392115],
    ![29433/8, 69307/2, 2510752/9, 3445768/3],
    ![16211/9, 35913/2, 184022, 3158153/4],
    ![73046/81, 808286/81, 306497/3, 9030025/16],
    ![73648/121, 97698/11, 4862212/49, 9030025/16],
    ![73648/121, 97698/11, 284911/3, 6225025/16],
    ![73648/121, 75400/11, 3739052/49, 14411616/49],
    ![235552/441, 417848/63, 66642, 14411616/49],
    ![235552/441, 417848/63, 66642, 14411616/49],
    ![11191/21, 137920/21, 3175666/49, 14411616/49],
    ![11191/21, 2315816/361, 445896/7, 11410884/49],
    ![11191/21, 676631/121, 2967864/49, 12723489/64],
    ![11191/21, 164743/30, 6293392/121, 22458121/121],
    ![813/2, 164743/30, 6293392/121, 22458121/121],
    ![813/2, 8276344/1681, 2323305/49, 8831885/49],
    ![813/2, 6064653/1369, 6972798/169, 142443784/867],
    ![479479/1369, 6064653/1369, 6972798/169, 142443784/867],
    ![930251/2738, 6064653/1369, 6972798/169, 142443784/867],
    ![459746/1369, 6064653/1369, 6972798/169, 142443784/867]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 6, 6, 0, 0, 8, 7, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 32 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5612, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1417⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free77_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free75_0
    · exact Koala6971.Band2327.MainFree.free104_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free144_0
    · exact Koala6971.Band2327.MainFree.free129_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨32923051151206517653583267/61862771435208872652439552, 2660369/2838619, [311180012, 310858846, 310858845, 310858850, 310858850, 310858850, 311291865, 311291858, 155645916, 156416943, 156416937, 156416937, 156416932, 104277956, 71899884, 77178426, 93139548, 91934712, 117489286, 203833754, 229944561], [1132797, 1134440, 1134440, 1134440, 1134440, 1134440, 1132225, 1132225, 2472282, 2459466, 2459466, 2459466, 2459466, 3775547, 5573477, 5179237, 4255764, 4316502, 3332712, 1827231, 1612617], ![122059171870020, 1611147294264, 242562167260, 5136637380], 170417156115919942⟩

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
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons28

namespace Koala6971.Band2327.MainCases.CubicSingletons29
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons29.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree81_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree75_0, Koala6971.Band2327.MainFree.bankfree99_0, Koala6971.Band2327.MainFree.bankfree127_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1418
    historyValues := [![15206, 162239, 752454, 3637072],
    ![25417/2, 234617/2, 532686, 2414916],
    ![54680/9, 170510/3, 532686, 4724555/2],
    ![29433/8, 275723/8, 2497172/9, 3402788/3],
    ![16211/9, 160786/9, 1464651/8, 6237521/8],
    ![73046/81, 268192/27, 915256/9, 9030025/16],
    ![73648/121, 1070898/121, 4845272/49, 9030025/16],
    ![73648/121, 1070898/121, 850078/9, 6225025/16],
    ![73648/121, 824500/121, 3717142/49, 14231856/49],
    ![235552/441, 416188/63, 66642, 14231856/49],
    ![235552/441, 416188/63, 66642, 14231856/49],
    ![11191/21, 137360/21, 64809, 14231856/49],
    ![11191/21, 137360/21, 64809, 4502875/18],
    ![11191/21, 665672/121, 2899202/49, 10031020/49],
    ![11191/21, 163693/30, 6293392/121, 22458121/121],
    ![1358449/3362, 163693/30, 6293392/121, 22458121/121],
    ![1358449/3362, 8226504/1681, 2309480/49, 17443445/98],
    ![1358449/3362, 6029373/1369, 6972798/169, 13147876/81],
    ![479479/1369, 6029373/1369, 6972798/169, 13147876/81],
    ![930251/2738, 6029373/1369, 6972798/169, 13147876/81],
    ![459746/1369, 6029373/1369, 6972798/169, 13147876/81]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 33 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5542, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1418⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free41_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free48_0
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free81_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free75_0
    · exact Koala6971.Band2327.MainFree.free99_0
    · exact Koala6971.Band2327.MainFree.free127_0
    · exact Koala6971.Band2327.MainFree.free144_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1492683316154353860592356435/2809921795002521605545918464, 34566919/36870344, [309856710, 309613406, 309613404, 309613403, 309613403, 309613405, 309613403, 309613404, 154806693, 154986068, 154986060, 155188320, 155188309, 106617680, 66625500, 77178426, 92385006, 91004130, 117380689, 203725157, 229859930], [1139565, 1140809, 1140809, 1140809, 1140809, 1140809, 1140809, 1140809, 2486231, 2483249, 2483249, 2479888, 2479888, 3694349, 6028577, 5179237, 4293802, 4363415, 3335747, 1828124, 1613312], ![122014248042600, 1611238285960, 242432936830, 5192463850], 169730774785901852⟩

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
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons29

namespace Koala6971.Band2327.MainCases.CubicSingletons3
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons3.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1392
    historyValues := [![14668, 170191, 794710, 4159279],
    ![12303, 138527, 1252427/2, 3135538],
    ![53398/9, 600737/9, 620224, 3104644],
    ![29433/8, 645229/16, 2920286/9, 4741922/3],
    ![16211/9, 745651/36, 3398217/16, 17384473/16],
    ![73046/81, 102241/9, 2094413/18, 23207615/36],
    ![73648/121, 1188672/121, 767582/7, 23207615/36],
    ![73648/121, 1188672/121, 767582/7, 19268885/36],
    ![73648/121, 980473/121, 4402892/49, 19631866/49],
    ![127905/242, 3243722/441, 549021/8, 19631866/49],
    ![127905/242, 3243722/441, 549021/8, 45102320/121],
    ![5584/11, 3243722/441, 549021/8, 45102320/121],
    ![5584/11, 1572877/242, 908384/15, 57814378/225],
    ![5584/11, 1572877/242, 2928860/49, 109797891/484],
    ![5584/11, 9717200/1681, 1505660/29, 109797891/484],
    ![668847/1681, 9717200/1681, 1505660/29, 109797891/484],
    ![668847/1681, 2369386/441, 31978112/675, 10817521/49],
    ![668847/1681, 28459641/5476, 128209277/2809, 602780150/2809],
    ![479479/1369, 28459641/5476, 128209277/2809, 602780150/2809],
    ![930251/2738, 28459641/5476, 128209277/2809, 602780150/2809],
    ![459746/1369, 28459641/5476, 128209277/2809, 602780150/2809]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 7 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7723, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1392⟩⟩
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
  ⟨327209559438725/594838449815552, 26902197884891173465179/29312083006944909983744, [350836646, 350371898, 350371901, 350371904, 350371900, 350371901, 350371899, 350371899, 170456405, 170501411, 170566824, 170566802, 116790633, 74761631, 67625128, 92274508, 104957162, 104957162, 125938106, 212282574, 236408795], [984680, 985953, 985953, 985953, 985953, 985953, 985953, 985953, 2226110, 2225568, 2224779, 2224779, 3352237, 5346100, 5938015, 4299372, 3751976, 3751976, 3096602, 1757787, 1559485], ![125490516561900, 1604172310480, 252616263060, 4464851440], 195868601869202851⟩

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
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons3

namespace Koala6971.Band2327.MainCases.CubicSingletons30
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons30.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree115_0, Koala6971.Band2327.MainFree.bankfree92_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree130_0, Koala6971.Band2327.MainFree.bankfree164_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1419
    historyValues := [![15582, 161022, 741536, 3387929],
    ![25417/2, 233359/2, 529830, 2414916],
    ![54680/9, 508810/9, 529830, 4666585/2],
    ![29433/8, 274261/8, 2483980/9, 3361036/3],
    ![5710/3, 312715/18, 354299/2, 5662853/8],
    ![18775/16, 11135, 644218/5, 13252554/25],
    ![86978/121, 839766/121, 3782678/49, 8288641/25],
    ![73648/121, 839766/121, 3782678/49, 8288641/25],
    ![73648/121, 820794/121, 3692208/49, 1987844/7],
    ![73648/121, 820794/121, 70756, 1987844/7],
    ![73648/121, 820794/121, 70756, 1987844/7],
    ![73648/121, 820794/121, 70756, 9740641/36],
    ![73648/121, 2464660/441, 56736, 1386486/7],
    ![73648/121, 2464660/441, 56736, 1386486/7],
    ![73648/121, 2464660/441, 56736, 1386486/7],
    ![1374849/3362, 2464660/441, 56736, 1386486/7],
    ![1374849/3362, 8190872/1681, 2299453/49, 2418335/14],
    ![1374849/3362, 5995101/1369, 6972798/169, 13147876/81],
    ![967337/2738, 5995101/1369, 6972798/169, 13147876/81],
    ![930251/2738, 5995101/1369, 6972798/169, 13147876/81],
    ![459746/1369, 5995101/1369, 6972798/169, 13147876/81]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 34 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5474, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1419⟩⟩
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
  ⟨1669974814066804288230037583/3117334689734071462842597376, 4861909/5189527, [308292232, 307995360, 307995361, 307995364, 307995362, 307995363, 307995363, 307995362, 164100698, 164100699, 164100699, 164100689, 81970807, 57118686, 75330723, 75330747, 92046754, 91580920, 117709654, 203619662, 229777717], [1147566, 1149084, 1149084, 1149084, 1149084, 1149084, 1149084, 1149084, 2331751, 2331751, 2331751, 2331751, 4863526, 7065324, 5306808, 5306806, 4310854, 4334337, 3326554, 1828991, 1613988], ![121970607737940, 1611327132788, 242307397780, 5157861030], 167942274960627807⟩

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
    · exact Pricing.height_from_critical Band.near _ 19 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons30

namespace Koala6971.Band2327.MainCases.CubicSingletons31
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons31.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree112_0, Koala6971.Band2327.MainFree.bankfree138_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree164_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1420
    historyValues := [![15843, 160623, 739854, 3365400],
    ![25417/2, 464239/4, 527016, 2414916],
    ![54680/9, 168710/3, 527016, 9218935/4],
    ![29433/8, 545641/16, 2470982/9, 3319898/3],
    ![5710/3, 17280, 1409625/8, 11187083/16],
    ![18775/16, 708955/64, 3204541/25, 13090347/25],
    ![86978/121, 835478/121, 3763583/49, 8288641/25],
    ![73648/121, 835478/121, 3763583/49, 8288641/25],
    ![73648/121, 816037/121, 3671036/49, 13744594/49],
    ![73648/121, 816037/121, 70756, 13744594/49],
    ![73648/121, 816037/121, 70756, 13744594/49],
    ![73648/121, 816037/121, 70756, 9740641/36],
    ![73648/121, 812494/147, 904475/16, 12780625/64],
    ![73648/121, 812494/147, 904475/16, 12780625/64],
    ![73648/121, 80834/15, 6293392/121, 22458121/121],
    ![1358449/3362, 80834/15, 6293392/121, 22458121/121],
    ![1358449/3362, 8142096/1681, 2285919/49, 33442295/196],
    ![1358449/3362, 322203/74, 107053961/2601, 399609742/2601],
    ![479479/1369, 322203/74, 107053961/2601, 399609742/2601],
    ![930251/2738, 322203/74, 107053961/2601, 399609742/2601],
    ![459746/1369, 322203/74, 107053961/2601, 399609742/2601]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 35 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5407, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1420⟩⟩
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
  ⟨11640513122548731267870719055/21709929912578796560110845952, 16977021/18116917, [308133327, 307762961, 307762963, 307762961, 307762962, 307762965, 307762964, 307762965, 162801361, 162801366, 162801370, 162801370, 81625940, 81625940, 66166250, 78780736, 92791491, 92791491, 117050009, 203394477, 229604977], [1148379, 1150273, 1150273, 1150273, 1150273, 1150273, 1150273, 1150273, 2353348, 2353348, 2353348, 2353348, 4883998, 4883998, 6070183, 5068609, 4273310, 4273310, 3344988, 1830842, 1615408], ![121878913891140, 1611513619028, 242039427630, 5085238900], 167525156308397184⟩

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
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons31

namespace Koala6971.Band2327.MainCases.CubicSingletons32
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons32.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree88_0, Koala6971.Band2327.MainFree.bankfree87_1, Koala6971.Band2327.MainFree.bankfree127_0, Koala6971.Band2327.MainFree.bankfree130_0, Koala6971.Band2327.MainFree.bankfree166_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree181_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1421
    historyValues := [![15955, 159793, 737344, 3263488],
    ![25417/2, 461797/4, 524244, 2414916],
    ![54680/9, 167830/3, 524244, 9106405/4],
    ![29433/8, 542803/16, 2458178/9, 3279374/3],
    ![64334/25, 579297/25, 204686, 3728761/4],
    ![17323/9, 206737/12, 2791919/16, 5463843/8],
    ![18775/16, 705325/64, 3188239/25, 12930561/25],
    ![89110/121, 818405/121, 530034/7, 7683984/25],
    ![89110/121, 818405/121, 530034/7, 7683984/25],
    ![89110/121, 818405/121, 530034/7, 7648312/25],
    ![27491/49, 290861/49, 5774127/98, 3877566/13],
    ![27491/49, 59401/11, 2844731/49, 197290],
    ![1374849/3362, 59401/11, 2844731/49, 197290],
    ![1374849/3362, 8125104/1681, 4551681/98, 665445/4],
    ![1374849/3362, 5908492/1323, 4985760/121, 299149410/1849],
    ![953281/2738, 5908492/1323, 4985760/121, 299149410/1849],
    ![953281/2738, 11852673/2738, 106443659/2601, 111471364/729],
    ![462287/1369, 11852673/2738, 106443659/2601, 111471364/729]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 8, 0, 0, 8, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 0, 3, 26, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 36 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5341, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1421⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free130_0
    · exact Koala6971.Band2327.MainFree.free166_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free181_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨5774676047440738243013150723/10784471552874467127607689216, 33845933/36115989, [306759521, 306435618, 306435615, 306435618, 306435617, 306435616, 306435618, 162133747, 162133755, 162133755, 162133749, 75510086, 75510088, 78840451, 93338564, 91758567, 141760901, 230296490], [1155405, 1157061, 1157061, 1157061, 1157061, 1157061, 1157061, 2364445, 2364445, 2364445, 2364445, 5294424, 5294424, 5064486, 4245731, 4325382, 2730531, 1609724], ![122245982821800, 1610767366840, 207266841000, 5165775720], 165177170326679674⟩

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
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons32

namespace Koala6971.Band2327.MainCases.CubicSingletons33
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons33.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree88_0, Koala6971.Band2327.MainFree.bankfree87_1, Koala6971.Band2327.MainFree.bankfree127_0, Koala6971.Band2327.MainFree.bankfree94_0, Koala6971.Band2327.MainFree.bankfree165_0, Koala6971.Band2327.MainFree.bankfree190_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree176_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1422
    historyValues := [![15955, 159537, 736128, 3252992],
    ![25417/2, 459429/4, 522144, 2414916],
    ![54680/9, 500930/9, 522144, 8997285/4],
    ![29433/8, 540051/16, 815254/3, 1080026],
    ![64334/25, 576289/25, 204686, 3728761/4],
    ![17323/9, 205649/12, 2777391/16, 5398371/8],
    ![18775/16, 701805/64, 3172431/25, 12775617/25],
    ![89110/121, 814245/121, 527346/7, 7683984/25],
    ![89110/121, 814245/121, 527346/7, 7683984/25],
    ![89110/121, 814245/121, 527346/7, 7556664/25],
    ![27491/49, 289581/49, 1882881/32, 3831102/13],
    ![27491/49, 649507/121, 2827387/49, 9551370/49],
    ![66257/150, 649507/121, 2827387/49, 9551370/49],
    ![66257/150, 8063804/1681, 2258308/49, 38167684/225],
    ![983773/2738, 8063804/1681, 2258308/49, 38167684/225],
    ![983773/2738, 11785921/2738, 105851851/2601, 111471364/729],
    ![938035/2738, 11785921/2738, 105851851/2601, 111471364/729],
    ![459746/1369, 11785921/2738, 105851851/2601, 111471364/729]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 8, 0, 0, 8, 8, 1, 0, 0, 0, 0, 1, 14, 14, 3, 0, 0, 0, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 37 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5277, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1422⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free94_0
    · exact Koala6971.Band2327.MainFree.free165_0
    · exact Koala6971.Band2327.MainFree.free190_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free176_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨5330460158620856448699413/9971165638903475457228800, 689878/735845, [305377569, 305053665, 305053664, 305053663, 305053663, 305053666, 305053663, 162947115, 162947122, 162947122, 162947114, 98121618, 84941222, 91517538, 90896204, 101560273, 203774371, 229026394], [1162472, 1164129, 1164129, 1164129, 1164129, 1164129, 1164129, 2350925, 2350925, 2350925, 2350925, 4032746, 4687195, 4337533, 4368855, 3887660, 1827719, 1620163], ![121571790463080, 1612137601556, 242491501490, 5198937450], 165842826044605351⟩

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
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons33

namespace Koala6971.Band2327.MainCases.CubicSingletons34
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons34.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree64_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree76_0, Koala6971.Band2327.MainFree.bankfree97_0, Koala6971.Band2327.MainFree.bankfree116_1, Koala6971.Band2327.MainFree.bankfree86_1, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree166_0, Koala6971.Band2327.MainFree.bankfree191_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree174_0] i
    head := Koala6971.Band2327.MainHeads.src1423
    historyValues := [![15922, 158602, 731335, 3230015],
    ![25417/2, 228549/2, 522144, 2414916],
    ![54680/9, 498410/9, 522144, 4444935/2],
    ![29433/8, 268671/8, 811180/3, 1067132],
    ![64334/25, 573328/25, 204686, 3728761/4],
    ![17323/9, 102289/6, 1381545/8, 2666961/4],
    ![18775/16, 174585/16, 631374/5, 12623094/25],
    ![89110/121, 73650/11, 524700/7, 7683984/25],
    ![89110/121, 73650/11, 524700/7, 7683984/25],
    ![89110/121, 73650/11, 524700/7, 7683984/25],
    ![230860/361, 2347700/361, 66312, 7683984/25],
    ![230860/361, 2347700/361, 66312, 715187/3],
    ![230860/361, 643614/121, 398382/7, 9572904/49],
    ![27432/49, 643614/121, 398382/7, 9572904/49],
    ![27432/49, 643614/121, 398382/7, 9572904/49],
    ![27432/49, 8030616/1681, 2249742/49, 165649],
    ![987665/2738, 8030616/1681, 2249742/49, 165649],
    ![987665/2738, 5860106/1369, 105269290/2601, 111471364/729],
    ![930251/2738, 5860106/1369, 105269290/2601, 111471364/729]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 14, 3, 0, 0, 0, 0, 3, 26, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 38 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5214, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1423⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free64_0
    · exact Koala6971.Band2327.MainFree.free72_0
    · exact Koala6971.Band2327.MainFree.free76_0
    · exact Koala6971.Band2327.MainFree.free97_0
    · exact Koala6971.Band2327.MainFree.free116_1
    · exact Koala6971.Band2327.MainFree.free86_1
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free166_0
    · exact Koala6971.Band2327.MainFree.free191_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free174_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨11329149876863519063484454959/21208299002634114520494112768, 67137639/71625554, [302822662, 302451362, 302451364, 302451363, 302451364, 302451364, 302451368, 150169904, 150169904, 150169904, 150344858, 150344852, 48388627, 62568867, 82641608, 95200992, 94190277, 117412164, 230831866], [1175539, 1177438, 1177438, 1177438, 1177438, 1177438, 1177438, 2563301, 2563301, 2563301, 2560393, 2560393, 8373672, 6431605, 4823705, 4155976, 4202794, 3334868, 1605323], ![122530171110120, 1610189402804, 207748679400, 5001324860], 163397244267358786⟩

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
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 22 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons34

namespace Koala6971.Band2327.MainCases.CubicSingletons35
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons35.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree138_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree131_0, Koala6971.Band2327.MainFree.bankfree164_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1424
    historyValues := [![15843, 159616, 735035, 3326640],
    ![25417/2, 113701, 522144, 2414916],
    ![54680/9, 165310/3, 522144, 2196040],
    ![29433/8, 133669/4, 2421512/9, 3163328/3],
    ![5710/3, 101555/6, 690405/4, 666218],
    ![18775/16, 347465/32, 3141556/25, 12472992/25],
    ![86978/121, 819158/121, 3690908/49, 8288641/25],
    ![73648/121, 819158/121, 3690908/49, 8288641/25],
    ![73648/121, 797932/121, 3590456/49, 1870912/7],
    ![73648/121, 797932/121, 70756, 1870912/7],
    ![73648/121, 797932/121, 70756, 1870912/7],
    ![73648/121, 797932/121, 70756, 32158784/121],
    ![73648/121, 1279783/242, 2753406/49, 1377424/7],
    ![73648/121, 1279783/242, 2753406/49, 1377424/7],
    ![73648/121, 157843/30, 6293392/121, 4577874/25],
    ![689574/1681, 157843/30, 6293392/121, 4577874/25],
    ![689574/1681, 7956456/1681, 2234409/49, 1530169/9],
    ![689574/1681, 5827773/1369, 104695976/2601, 95190928/625],
    ![967337/2738, 5827773/1369, 104695976/2601, 95190928/625],
    ![930251/2738, 5827773/1369, 104695976/2601, 95190928/625],
    ![459746/1369, 5827773/1369, 104695976/2601, 95190928/625]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 0, 1, 10, 11, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 39 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5152, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1424⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free113_0
    · exact Koala6971.Band2327.MainFree.free138_0
    · exact Koala6971.Band2327.MainFree.free144_0
    · exact Koala6971.Band2327.MainFree.free131_0
    · exact Koala6971.Band2327.MainFree.free164_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨11414722099949306940883211687/21430107358781509381600051200, 33770879/35999565, [302667918, 302340516, 302340509, 302340517, 302340515, 302340515, 302340514, 302340514, 162182287, 162182304, 162182304, 162182286, 84803697, 84803697, 70728482, 70728502, 92038513, 92038511, 115996311, 201906319, 228470063], [1176330, 1178005, 1178005, 1178005, 1178005, 1178005, 1178005, 1178005, 2363638, 2363638, 2363638, 2363638, 4695359, 4695359, 5666549, 5666548, 4311269, 4311269, 3374435, 1846979, 1624736], ![121276478841660, 1612738050412, 240268519610, 5130410110], 164215246703658560⟩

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
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons35

namespace Koala6971.Band2327.MainCases.CubicSingletons36
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons36.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree58_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree71_0, Koala6971.Band2327.MainFree.bankfree88_0, Koala6971.Band2327.MainFree.bankfree105_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree131_0, Koala6971.Band2327.MainFree.bankfree165_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1425
    historyValues := [![15843, 159399, 733981, 3318198],
    ![25417/2, 452621/4, 522144, 2414916],
    ![54680/9, 493570/9, 522144, 8683565/4],
    ![29433/8, 532139/16, 2410066/9, 3127102/3],
    ![5710/3, 151595/9, 1374143/8, 10537417/16],
    ![18775/16, 691685/64, 3126983/25, 12330153/25],
    ![86978/121, 815382/121, 3674093/49, 8288641/25],
    ![73648/121, 815382/121, 3674093/49, 8288641/25],
    ![73648/121, 793070/121, 3576605/49, 13078824/49],
    ![73648/121, 793070/121, 70756, 13078824/49],
    ![73648/121, 793070/121, 70756, 13078824/49],
    ![73648/121, 793070/121, 70756, 13078824/49],
    ![73648/121, 2220402/361, 64600, 225625],
    ![73648/121, 643415/121, 5641455/98, 18166731/98],
    ![73648/121, 78479/15, 6293392/121, 72407181/400],
    ![689574/1681, 78479/15, 6293392/121, 72407181/400],
    ![689574/1681, 7929116/1681, 2221140/49, 38167684/225],
    ![689574/1681, 11594009/2738, 11572267/289, 188201629/1250],
    ![967337/2738, 11594009/2738, 11572267/289, 188201629/1250],
    ![930251/2738, 11594009/2738, 11572267/289, 188201629/1250],
    ![459746/1369, 11594009/2738, 11572267/289, 188201629/1250]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 8, 8, 0, 1, 10, 11, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 40 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5093, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1425⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free42_2
    · exact Koala6971.Band2327.MainFree.free58_0
    · exact Koala6971.Band2327.MainFree.free69_0
    · exact Koala6971.Band2327.MainFree.free71_0
    · exact Koala6971.Band2327.MainFree.free88_0
    · exact Koala6971.Band2327.MainFree.free105_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free144_0
    · exact Koala6971.Band2327.MainFree.free131_0
    · exact Koala6971.Band2327.MainFree.free165_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨5682072421920991786271201789/10684185855232383724705284096, 33732257/35947674, [301423367, 301094506, 301094507, 301094511, 301094513, 301094515, 301094510, 301094511, 161464252, 161464242, 161464249, 161464242, 161464244, 94698343, 67884699, 67884706, 91459813, 91459813, 115651992, 201562000, 228207475], [1182695, 1184377, 1184377, 1184377, 1184377, 1184377, 1184377, 1184377, 2375573, 2375573, 2375573, 2375573, 2375573, 4177184, 5914499, 5914498, 4340443, 4340443, 3384057, 1851129, 1626894], ![121137091879500, 1613021220980, 239858780000, 5165127170], 163457292836590356⟩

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
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons36

namespace Koala6971.Band2327.MainCases.CubicSingletons4
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons4.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1393
    historyValues := [![14668, 169849, 793026, 4148928],
    ![12303, 137672, 622366, 3096968],
    ![53398/9, 597032/9, 620224, 3096968],
    ![29433/8, 80143/2, 2901856/9, 4683592/3],
    ![16211/9, 41177/2, 211112, 4292657/4],
    ![73046/81, 915134/81, 347153/3, 5730535/9],
    ![73648/121, 1183542/121, 5350084/49, 5730535/9],
    ![73648/121, 1183542/121, 5350084/49, 4757965/9],
    ![73648/121, 973728/121, 624696/7, 19390376/49],
    ![127905/242, 3227192/441, 549021/8, 19390376/49],
    ![127905/242, 3227192/441, 549021/8, 44547520/121],
    ![5584/11, 3227192/441, 549021/8, 44547520/121],
    ![5584/11, 1562047/242, 2705848/45, 57103208/225],
    ![5584/11, 1562047/242, 2705848/45, 57103208/225],
    ![5584/11, 9652600/1681, 43376480/841, 200372304/841],
    ![668847/1681, 9652600/1681, 43376480/841, 200372304/841],
    ![668847/1681, 2353996/441, 31772152/675, 10817521/49],
    ![668847/1681, 7068194/1369, 127373372/2809, 595365400/2809],
    ![479479/1369, 7068194/1369, 127373372/2809, 595365400/2809],
    ![930251/2738, 7068194/1369, 127373372/2809, 595365400/2809],
    ![459746/1369, 7068194/1369, 127373372/2809, 595365400/2809]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 8 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7628, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1393⟩⟩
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
  ⟨727530484207937/1318980484595712, 4825156115489952246600425/5188333162394040164941824, [348951022, 348439068, 348439065, 348439066, 348439069, 348439070, 348439071, 348439071, 170456285, 171075549, 171075539, 170652381, 82087383, 86967607, 67299999, 91560019, 103747401, 103747401, 125440185, 211784652, 236028908], [989846, 991249, 991249, 991249, 991249, 991249, 991249, 991249, 2226112, 2218646, 2218646, 2223748, 4856605, 4566905, 5967470, 4335391, 3795379, 3795379, 3110517, 1761880, 1562607], ![125288864944560, 1604581981612, 252023735880, 4516501010], 194642189110182449⟩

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
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons4

namespace Koala6971.Band2327.MainCases.CubicSingletons5
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons5.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree23_0, Koala6971.Band2327.MainFree.bankfree26_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree125_0, Koala6971.Band2327.MainFree.bankfree152_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree210_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1394
    historyValues := [![14923, 167872, 784069, 3878870],
    ![12303, 136826, 618559, 3058804],
    ![53398/9, 593366/9, 618559, 3058804],
    ![3599, 319799/8, 966344/3, 14322134/9],
    ![60658/25, 689856/25, 211854, 1110916],
    ![16211/9, 184192/9, 1678791/8, 8479517/8],
    ![18775/16, 206485/16, 132886, 651249],
    ![89110/121, 960950/121, 622140/7, 2983464/7],
    ![89110/121, 960950/121, 233237/3, 13564967/36],
    ![127905/242, 3210836/441, 549021/8, 13564967/36],
    ![127905/242, 3210836/441, 549021/8, 10686361/36],
    ![127905/242, 799639/121, 2022489/32, 17915852/75],
    ![677069/1681, 799639/121, 2022489/32, 17915852/75],
    ![677069/1681, 9614024/1681, 43111568/841, 193684072/841],
    ![677069/1681, 2338768/441, 6313672/135, 49558652/225],
    ![479479/1369, 2338768/441, 6313672/135, 49558652/225],
    ![479479/1369, 14043939/2738, 126546266/2809, 588028700/2809],
    ![930251/2738, 14043939/2738, 126546266/2809, 588028700/2809],
    ![459746/1369, 14043939/2738, 126546266/2809, 588028700/2809]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 9 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7534, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1394⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free98_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free125_0
    · exact Koala6971.Band2327.MainFree.free152_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free210_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3221993721217109/5867403669929984, 10388166572061748558944965/11407764396602309438603264, [346780556, 346329304, 346329310, 346329309, 346329308, 346329309, 346329310, 147358091, 147358091, 147358103, 147358103, 74819241, 74702727, 91152525, 103067420, 103067420, 124947504, 211291972, 235653019], [995793, 997029, 997029, 997029, 997029, 997029, 997029, 2610037, 2610037, 2610037, 2610037, 5342122, 5350780, 4355934, 3824069, 3824069, 3124286, 1765929, 1565697], ![125089335545580, 1604987795936, 251437446680, 4550642110], 192284961374697004⟩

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
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons5

namespace Koala6971.Band2327.MainCases.CubicSingletons6
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons6.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree62_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree116_1, Koala6971.Band2327.MainFree.bankfree110_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree121_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree179_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree170_0] i
    head := Koala6971.Band2327.MainHeads.src1395
    historyValues := [![14880, 168184, 782701, 3855122],
    ![12303, 135980, 614752, 3020640],
    ![53398/9, 589700/9, 614752, 3020640],
    ![29433/8, 158265/4, 318376, 1522720],
    ![16211/9, 366175/18, 834343/4, 1046715],
    ![18775/16, 410385/32, 132886, 651249],
    ![86978/121, 965590/121, 4342988/49, 21419760/49],
    ![86978/121, 965590/121, 4342988/49, 21419760/49],
    ![86978/121, 965590/121, 4342988/49, 44401920/121],
    ![127905/242, 3194480/441, 549021/8, 44401920/121],
    ![127905/242, 774948/121, 120717/2, 1214208/5],
    ![127905/242, 766980/121, 118331/2, 1214208/5],
    ![127905/242, 766980/121, 118331/2, 25210440/121],
    ![672960/1681, 766980/121, 118331/2, 25210440/121],
    ![672960/1681, 9524760/1681, 42807216/841, 25210440/121],
    ![672960/1681, 2323540/441, 3484952/75, 25210440/121],
    ![945497/2738, 2323540/441, 3484952/75, 25210440/121],
    ![945497/2738, 6985965/1369, 125551272/2809, 566526240/2809],
    ![462287/1369, 6985965/1369, 125551272/2809, 566526240/2809]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 10 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7440, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1395⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free4_0
    · exact Koala6971.Band2327.MainFree.free9_0
    · exact Koala6971.Band2327.MainFree.free17_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free32_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free62_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free116_1
    · exact Koala6971.Band2327.MainFree.free110_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free121_0
    · exact Koala6971.Band2327.MainFree.free150_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free179_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1623197953099513/2939156502151168, 331916687078217314173369/357819531919720599519232, [345013138, 344562879, 344562878, 344562881, 344562880, 344562879, 150469884, 150469884, 150469864, 150469860, 92897403, 114854287, 74761617, 69755332, 91927760, 108048711, 106941105, 148900288, 236233110], [1000635, 1001869, 1001869, 1001869, 1001869, 1001869, 2558315, 2558315, 2558315, 2558315, 4267971, 3408506, 5346101, 5745027, 4316852, 3644687, 3683125, 2584404, 1560929], ![125397259450200, 1604361865020, 212609799000, 4403189040], 189755034939892195⟩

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
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons6
