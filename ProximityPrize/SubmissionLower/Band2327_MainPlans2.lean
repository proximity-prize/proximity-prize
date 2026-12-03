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

namespace Koala6971.Band2327.MainCases.CubicSingletons7
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons7.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1396
    historyValues := [![14668, 169009, 788266, 4105528],
    ![12303, 135152, 611026, 2983288],
    ![53398/9, 586112/9, 611026, 2983288],
    ![29433/8, 39319, 2847536/9, 4511672/3],
    ![16211/9, 364013/18, 414699/2, 4135087/4],
    ![73046/81, 300098/27, 1024519/9, 5520185/9],
    ![73648/121, 1168422/121, 5282324/49, 5520185/9],
    ![73648/121, 1168422/121, 970177/9, 4583315/9],
    ![73648/121, 953848/121, 612056/7, 18678616/49],
    ![127905/242, 3178472/441, 549021/8, 18678616/49],
    ![127905/242, 3178472/441, 549021/8, 3901120/11],
    ![5584/11, 3178472/441, 549021/8, 3901120/11],
    ![5584/11, 1530127/242, 475361/8, 55007128/225],
    ![5584/11, 1530127/242, 475361/8, 55007128/225],
    ![5584/11, 9462200/1681, 4971219/98, 193017264/841],
    ![668847/1681, 9462200/1681, 4971219/98, 193017264/841],
    ![668847/1681, 2308636/441, 31165112/675, 48335144/225],
    ![668847/1681, 6939597/1369, 27891192/625, 559520808/2809],
    ![479479/1369, 6939597/1369, 27891192/625, 559520808/2809],
    ![930251/2738, 6939597/1369, 27891192/625, 559520808/2809],
    ![459746/1369, 6939597/1369, 27891192/625, 559520808/2809]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 11 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7348, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1396⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨13538525383284102435951140967/24634621679870739771836858368, 72235689/77194796, [343529102, 343036509, 343036508, 343036509, 343036511, 343036512, 343036512, 343036514, 169532092, 169596365, 169532204, 169596344, 80220871, 85759061, 67225139, 89614902, 102457987, 102457987, 124188933, 210533400, 235073476], [1004701, 1006051, 1006051, 1006051, 1006051, 1006051, 1006051, 1006051, 2241474, 2240406, 2241472, 2240406, 4969178, 4638646, 5974252, 4433449, 3849783, 3849783, 3145485, 1772164, 1570460], ![124781702530320, 1605612872384, 250534746000, 4581241770], 191048976872843799⟩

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
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end Koala6971.Band2327.MainCases.CubicSingletons7

namespace Koala6971.Band2327.MainCases.CubicSingletons8
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons8.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1397
    historyValues := [![14668, 168733, 786702, 4091268],
    ![12303, 134324, 607300, 2945936],
    ![53398/9, 582524/9, 607300, 2945936],
    ![29433/8, 156287/4, 2829688/9, 4455184/3],
    ![16211/9, 120617/6, 824453/4, 2041657/2],
    ![73046/81, 895418/81, 113217, 5451070/9],
    ![73648/121, 1163454/121, 5260060/49, 5451070/9],
    ![73648/121, 1163454/121, 321353/3, 4525930/9],
    ![73648/121, 947316/121, 4255320/49, 18444752/49],
    ![127905/242, 3162464/441, 549021/8, 18444752/49],
    ![127905/242, 3162464/441, 549021/8, 42375040/121],
    ![5584/11, 3162464/441, 549021/8, 42375040/121],
    ![5584/11, 12559/2, 475361/8, 54318416/225],
    ![5584/11, 12559/2, 475361/8, 54318416/225],
    ![5584/11, 9399640/1681, 4971219/98, 190600608/841],
    ![668847/1681, 9399640/1681, 4971219/98, 190600608/841],
    ![668847/1681, 327676/63, 30965656/675, 47729968/225],
    ![668847/1681, 6893229/1369, 27891192/625, 552515376/2809],
    ![479479/1369, 6893229/1369, 27891192/625, 552515376/2809],
    ![930251/2738, 6893229/1369, 27891192/625, 552515376/2809],
    ![459746/1369, 6893229/1369, 27891192/625, 552515376/2809]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 12 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7256, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1397⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨4485866679119709304081289591/8178964536148736332127010816, 72082417/77041524, [341747614, 341255025, 341255022, 341255019, 341255025, 341255028, 341255027, 341255024, 167678532, 167678598, 167724103, 167724094, 65013774, 85313713, 66359271, 89260845, 102308023, 102308023, 124046205, 210390672, 234962247], [1009582, 1010932, 1010932, 1010932, 1010932, 1010932, 1010932, 1010932, 2272283, 2272282, 2271525, 2271525, 6181080, 4665083, 6052696, 4451298, 3856110, 3856110, 3149473, 1773337, 1571374], ![124722659952540, 1605732765828, 250364899680, 4588770900], 189973966095407061⟩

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
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.CubicSingletons8

namespace Koala6971.Band2327.MainCases.CubicSingletons9
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.CubicSingletons9.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree4_0, Koala6971.Band2327.MainFree.bankfree9_0, Koala6971.Band2327.MainFree.bankfree17_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree32_0, Koala6971.Band2327.MainFree.bankfree41_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree48_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree74_2, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree150_0, Koala6971.Band2327.MainFree.bankfree120_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1398
    historyValues := [![14668, 168457, 785138, 4077008],
    ![12303, 133496, 603574, 2908584],
    ![53398/9, 578936/9, 603574, 2908584],
    ![29433/8, 77649/2, 937280/3, 1466232],
    ![16211/9, 359689/18, 204877, 4031541/4],
    ![73046/81, 890542/81, 1013387/9, 597995],
    ![73648/121, 1158486/121, 5237796/49, 597995],
    ![73648/121, 1158486/121, 957941/9, 496505],
    ![73648/121, 940784/121, 4226248/49, 18210888/49],
    ![127905/242, 3146456/441, 549021/8, 18210888/49],
    ![127905/242, 3146456/441, 549021/8, 41837760/121],
    ![5584/11, 3146456/441, 549021/8, 41837760/121],
    ![5584/11, 1509151/242, 475361/8, 5958856/25],
    ![5584/11, 1509151/242, 475361/8, 5958856/25],
    ![5584/11, 9337080/1681, 4971219/98, 188183952/841],
    ![668847/1681, 9337080/1681, 4971219/98, 188183952/841],
    ![668847/1681, 2278828/441, 410216/9, 5236088/25],
    ![668847/1681, 6846861/1369, 27891192/625, 545509944/2809],
    ![479479/1369, 6846861/1369, 27891192/625, 545509944/2809],
    ![930251/2738, 6846861/1369, 27891192/625, 545509944/2809],
    ![459746/1369, 6846861/1369, 27891192/625, 545509944/2809]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 13 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7164, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1398⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨209027031978269634161328693/381881544959196457562963968, 71930811/76889918, [339966126, 339492897, 339492902, 339492901, 339492902, 339492902, 339492899, 339492902, 167963288, 167963321, 168198531, 168198524, 81915988, 84873167, 66269655, 88906787, 102667050, 102667050, 123903476, 210247944, 234851018], [1014463, 1015760, 1015760, 1015760, 1015760, 1015760, 1015760, 1015760, 2267550, 2267549, 2263640, 2263640, 4866780, 4691235, 6060815, 4469146, 3840962, 3840962, 3153462, 1774511, 1572289], ![124663617374760, 1605853190092, 250195053360, 4570744780], 188901261731411496⟩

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

end Koala6971.Band2327.MainCases.CubicSingletons9

namespace Koala6971.Band2327.MainCases.HigherHelperCases0
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases0.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree16_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree33_1, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree93_0, Koala6971.Band2327.MainFree.bankfree89_2, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree122_0, Koala6971.Band2327.MainFree.bankfree147_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree211_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1387
    historyValues := [![14758, 171614, 797962, 4132263],
    ![24861/2, 285727/2, 651919, 3327828],
    ![53228/9, 208762/3, 622650, 3164841],
    ![29433/8, 167553/4, 337000, 1699552],
    ![5468/3, 128737/6, 872823/4, 1141281],
    ![36739/32, 437473/32, 1209338/9, 6295081/9],
    ![86206/121, 8412, 4604856/49, 24164640/49],
    ![86206/121, 8412, 4604856/49, 24164640/49],
    ![63754/121, 920200/121, 68816, 23384064/49],
    ![63754/121, 920200/121, 68816, 350464],
    ![63754/121, 920200/121, 68816, 350464],
    ![63754/121, 829753/121, 14493464/225, 20167648/75],
    ![63754/121, 829753/121, 14493464/225, 28138104/121],
    ![82583/200, 829753/121, 14493464/225, 28138104/121],
    ![82583/200, 620307/100, 9553992/169, 28138104/121],
    ![82583/200, 7425548/1323, 7094600/147, 3485689/16],
    ![481736/1323, 7425548/1323, 7094600/147, 3485689/16],
    ![481736/1323, 29341130/5329, 6816725/144, 115240225/529],
    ![1835316/5329, 29341130/5329, 6816725/144, 115240225/529]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 12, 0, 0, 3, 20, 19, 3, 0, 0, 0, 0, 3, 23, 22, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 1 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 8304, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1387⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free16_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free33_1
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free93_0
    · exact Koala6971.Band2327.MainFree.free89_2
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free122_0
    · exact Koala6971.Band2327.MainFree.free147_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free211_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1080105672957269/1999310352809984, 68251366983130365782983/82784504540286326472704, [361515600, 361018625, 361018624, 361018621, 361018626, 361018628, 188866023, 188865995, 188866033, 125910693, 87998777, 125910693, 77816503, 74030625, 100641713, 94048835, 109091251, 144996512, 243501268], [955422, 956783, 956783, 956783, 956783, 956783, 2004180, 2004181, 2004180, 3097369, 4514921, 3097369, 5135183, 5404181, 3926416, 4209924, 3608506, 2659612, 1501189], ![129255343079760, 1596519309092, 219151141200, 4294122480], 203456872679859318⟩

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
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases0

namespace Koala6971.Band2327.MainCases.HigherHelperCases1
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases1.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree16_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree28_0, Koala6971.Band2327.MainFree.bankfree33_1, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree83_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree122_0, Koala6971.Band2327.MainFree.bankfree147_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree211_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1388
    historyValues := [![14883, 171002, 795121, 4053409],
    ![24861/2, 283963/2, 1295753/2, 6577109/2],
    ![53228/9, 207488/3, 622650, 3164841],
    ![29433/8, 332999/8, 3013988/9, 5038484/3],
    ![62542/25, 719346/25, 412255/2, 8251133/8],
    ![5468/3, 42651/2, 412255/2, 8251133/8],
    ![36739/32, 434827/32, 1209338/9, 6295081/9],
    ![86206/121, 1011678/121, 4577024/49, 23879460/49],
    ![86206/121, 1011678/121, 4577024/49, 23879460/49],
    ![63754/121, 83267/11, 68816, 23108096/49],
    ![63754/121, 83267/11, 68816, 11357104/25],
    ![63754/121, 823873/121, 575552/9, 59788916/225],
    ![82583/200, 823873/121, 575552/9, 59788916/225],
    ![82583/200, 1232431/200, 2764747/49, 7286928/29],
    ![82583/200, 7375372/1323, 7094600/147, 114904515/529],
    ![481736/1323, 7375372/1323, 7094600/147, 114904515/529],
    ![481736/1323, 29145620/5329, 6816725/144, 114904515/529],
    ![1835316/5329, 29145620/5329, 6816725/144, 114904515/529]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 12, 0, 3, 20, 20, 3, 0, 0, 0, 0, 3, 23, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 3 2 385913 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 8206, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1388⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free16_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free28_0
    · exact Koala6971.Band2327.MainFree.free33_1
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free83_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free122_0
    · exact Koala6971.Band2327.MainFree.free147_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free211_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨430496775135251/796870930595840, 2602450273544889886270663/3156282261017653149696000, [360243672, 359734603, 359734605, 359734603, 359734611, 359734609, 359734610, 162477587, 162477587, 162477587, 162477587, 78759745, 78759759, 100139864, 90647890, 103831948, 144841909, 243380785], [958907, 960301, 960301, 960301, 960301, 960301, 960301, 2358730, 2358730, 2358730, 2358730, 5070059, 5070058, 3947591, 4381374, 3791811, 2663001, 1502179], ![129191388293700, 1596649154720, 219042706500, 4512255090], 202236329425208572⟩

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
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases1

namespace Koala6971.Band2327.MainCases.HigherHelperCases2
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases2.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree33_1, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree83_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1544
    historyValues := [![15077, 170755, 792888, 3925853],
    ![24861/2, 273775/2, 624529, 3061730],
    ![29433/8, 160415/4, 2904184/9, 4690960/3],
    ![5468/3, 123425/6, 836967/4, 2100045/2],
    ![36739/32, 419545/32, 1209338/9, 6295081/9],
    ![86206/121, 976020/121, 4416280/49, 22232400/49],
    ![86206/121, 976020/121, 4416280/49, 22232400/49],
    ![86206/121, 976020/121, 4416280/49, 2114752/5],
    ![63754/121, 3244240/441, 68816, 2114752/5],
    ![63754/121, 789913/121, 13784312/225, 11133008/45],
    ![661132/1323, 2355940/441, 31798168/675, 10817521/49],
    ![481736/1323, 2355940/441, 31798168/675, 10817521/49],
    ![1835316/5329, 2355940/441, 31798168/675, 10817521/49]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 0, 7, 7, 3, 3, 21, 20, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 1 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7640, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1544⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free33_1
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free83_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3244556750581/5909222785024, 10474089852906370864239/11686668040536787517440, [352773750, 352338730, 352338734, 352338733, 352338736, 149881516, 149881516, 149881515, 149881516, 110221519, 108615557, 144033150, 242756809], [979373, 980565, 980565, 980565, 980565, 2568094, 2568094, 2568094, 2568094, 3569281, 3625015, 2680727, 1507308], ![128860169353380, 1597322593316, 218481128100, 3697515300], 198561424011837820⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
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
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases2

namespace Koala6971.Band2327.MainCases.HigherHelperCases3
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases3.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree33_1, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree83_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1545
    historyValues := [![15077, 170506, 791477, 3912158],
    ![24861/2, 272281/2, 2484421/4, 12113871/4],
    ![29433/8, 638091/16, 320898, 1546666],
    ![5468/3, 122761/6, 832485/4, 16617843/16],
    ![36739/32, 52163/4, 1209338/9, 6295081/9],
    ![86206/121, 970791/121, 4392708/49, 21990870/49],
    ![86206/121, 970791/121, 4392708/49, 21990870/49],
    ![86206/121, 970791/121, 4392708/49, 10458888/25],
    ![63754/121, 3229798/441, 68816, 10458888/25],
    ![63754/121, 784933/121, 13695668/225, 18353434/75],
    ![661132/1323, 47806/9, 3513136/75, 10817521/49],
    ![481736/1323, 47806/9, 3513136/75, 10817521/49],
    ![1835316/5329, 47806/9, 3513136/75, 10817521/49]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 0, 7, 7, 3, 3, 21, 20, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 2 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7557, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1545⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free33_1
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free83_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6561663601457647/11919217049731072, 42722811373091949581929505/47076488809242879743492096, [351132591, 350697573, 350697576, 350697575, 350697574, 149242601, 149242599, 149242597, 149242602, 109408614, 107701110, 143587431, 242416755], [983869, 985061, 985061, 985061, 985061, 2578714, 2578714, 2578714, 2578714, 3597493, 3656750, 2690497, 1510103], ![128679661889100, 1597689497880, 218175079500, 3729885000], 197445237337159951⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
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
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases3

namespace Koala6971.Band2327.MainCases.HigherHelperCases4
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases4.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree33_1, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree93_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree139_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1546
    historyValues := [![15150, 170262, 789490, 3846280],
    ![24861/2, 269311/2, 614299, 2962344],
    ![29433/8, 157749/4, 952024/3, 1512896],
    ![5468/3, 121441/6, 823575/4, 1015938],
    ![36739/32, 412849/32, 1209338/9, 6295081/9],
    ![86206/121, 960396/121, 4345848/49, 3072960/7],
    ![86206/121, 960396/121, 4345848/49, 3072960/7],
    ![86206/121, 960396/121, 4345848/49, 350464],
    ![63754/121, 3201088/441, 68816, 350464],
    ![63754/121, 156917/25, 2818696/49, 6007401/25],
    ![481736/1323, 156917/25, 2818696/49, 6007401/25],
    ![481736/1323, 2315764/441, 10420168/225, 16208192/75],
    ![1835316/5329, 2315764/441, 10420168/225, 16208192/75]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 1, 10, 9, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 4 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7392, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1546⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free33_1
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free93_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free139_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6565068090175447/11900335509471232, 43146682960325928363169221/46927456776550193096032256, [348699824, 348235996, 348235997, 348235997, 348235998, 148462587, 148462585, 95114114, 116412927, 108505469, 106989428, 142701364, 241740745], [990534, 991805, 991805, 991805, 991805, 2591679, 2591679, 4159641, 3362792, 3628835, 3681448, 2709918, 1515659], ![128320822260900, 1598418716960, 217566670500, 3755076960], 195768637355668932⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases4

namespace Koala6971.Band2327.MainCases.HigherHelperCases5
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases5.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree36_0, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree93_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree139_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1547
    historyValues := [![15194, 168890, 782112, 3760548],
    ![24861/2, 262039/2, 597634, 2800441],
    ![29433/8, 76703/2, 2777696/9, 4290632/3],
    ![5710/3, 116855/6, 794139/4, 3614543/4],
    ![36739/32, 401941/32, 1209338/9, 6295081/9],
    ![86206/121, 934944/121, 4231112/49, 20335080/49],
    ![86206/121, 934944/121, 4231112/49, 20335080/49],
    ![86206/121, 934944/121, 4231112/49, 41368960/121],
    ![63754/121, 447256/63, 68816, 41368960/121],
    ![63754/121, 456409/75, 8200760/147, 11418392/49],
    ![481736/1323, 456409/75, 8200760/147, 11418392/49],
    ![481736/1323, 6751756/1323, 6069176/135, 26093192/135],
    ![1835316/5329, 6751756/1323, 6069176/135, 26093192/135]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 7, 0, 0, 1, 10, 10, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 9 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6988, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1547⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free36_0
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free93_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free139_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨156063788637254600086823191/284231620810146195701760000, 13339157/14361900, [340806492, 340361641, 340361646, 340361645, 340361644, 145358624, 145358625, 83927935, 116145602, 106043095, 104683599, 140466098, 240035879], [1012161, 1013379, 1013379, 1013379, 1013379, 2651675, 2651675, 4747346, 3370263, 3714290, 3761470, 2758911, 1529672], ![127415845290780, 1600258317676, 216032291100, 3836699400], 190476925285891220⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases5

namespace Koala6971.Band2327.MainCases.HigherHelperCases6
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases6.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree63_0, Koala6971.Band2327.MainFree.bankfree108_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree167_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1548
    historyValues := [![15594, 166613, 771641, 3591028],
    ![24861/2, 252337/2, 2301601/4, 10337747/4],
    ![6218, 546439/9, 2301601/4, 10337747/4],
    ![29433/8, 590447/16, 2673130/9, 3959686/3],
    ![17323/9, 75191/4, 3043435/16, 6597327/8],
    ![81850/81, 89290/9, 3626953/36, 5268833/12],
    ![81850/81, 89290/9, 3626953/36, 5268833/12],
    ![77032/121, 713624/121, 470327/8, 15108769/64],
    ![63754/121, 713624/121, 470327/8, 15108769/64],
    ![505124/1323, 713624/121, 470327/8, 15108769/64],
    ![505124/1323, 239844/49, 5320950/121, 87142225/484],
    ![1835316/5329, 239844/49, 5320950/121, 87142225/484]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 16 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6449, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1548⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free63_0
    · exact Koala6971.Band2327.MainFree.free108_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free167_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨47614831336743796447233943/87648563662375727153545216, 518233/560968, [332045702, 331678245, 331678245, 331678248, 331678249, 167341101, 167341090, 155408013, 101656835, 100222282, 141596564, 238467002], [1036163, 1037170, 1037170, 1037170, 1037170, 2277891, 2277891, 2476236, 3883585, 3944113, 2734133, 1542567], ![126583054001640, 1601951049508, 214620301800, 4022995260], 184791788877120202⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases6

namespace Koala6971.Band2327.MainCases.QuarticIntervals0
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuarticIntervals0.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree30_0, Koala6971.Band2327.MainFree.bankfree40_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree68_0, Koala6971.Band2327.MainFree.bankfree90_0, Koala6971.Band2327.MainFree.bankfree84_0, Koala6971.Band2327.MainFree.bankfree127_0, Koala6971.Band2327.MainFree.bankfree152_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree125_0, Koala6971.Band2327.MainFree.bankfree188_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree177_0, Koala6971.Band2327.MainFree.bankfree173_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1549
    historyValues := [![15674, 161917, 746559, 3354288],
    ![25417/2, 476671/4, 541128, 2414916],
    ![54680/9, 57730, 541128, 2414916],
    ![29433/8, 560089/16, 2536166/9, 3526202/3],
    ![63824/25, 602951/25, 409431/2, 3837681/4],
    ![72196/49, 97567/7, 616067/5, 4959529/9],
    ![89110/121, 844535/121, 546918/7, 2274228/7],
    ![89110/121, 844535/121, 546918/7, 2274228/7],
    ![254956/361, 2332584/361, 3073290/49, 13579225/49],
    ![127905/242, 2332584/361, 3073290/49, 13579225/49],
    ![127905/242, 677933/121, 2953673/49, 819025/4],
    ![127905/242, 8367488/1681, 2348810/49, 36910261/196],
    ![127905/242, 8367488/1681, 2348810/49, 8648958/49],
    ![677069/1681, 8367488/1681, 2348810/49, 8648958/49],
    ![977501/2738, 8367488/1681, 2348810/49, 8648958/49],
    ![977501/2738, 6130677/1369, 6972798/169, 145768826/867],
    ![469910/1369, 6130677/1369, 6972798/169, 145768826/867],
    ![927871/2738, 6130677/1369, 6972798/169, 145768826/867],
    ![459746/1369, 6130677/1369, 6972798/169, 145768826/867]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 8, 7, 0, 1, 14, 14, 0, 0, 0, 10, 1, 0, 0, 0, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 26 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5743, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1549⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free30_0
    · exact Koala6971.Band2327.MainFree.free40_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free68_0
    · exact Koala6971.Band2327.MainFree.free90_0
    · exact Koala6971.Band2327.MainFree.free84_0
    · exact Koala6971.Band2327.MainFree.free127_0
    · exact Koala6971.Band2327.MainFree.free152_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free125_0
    · exact Koala6971.Band2327.MainFree.free188_0
    · exact Koala6971.Band2327.MainFree.free212_0
    · exact Koala6971.Band2327.MainFree.free177_0
    · exact Koala6971.Band2327.MainFree.free173_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1136362463800057277671869355/2105943824869563373279248384, 1629787/1741341, [314404846, 314078917, 314078914, 314078917, 314078917, 314078919, 149310401, 149310401, 149399283, 149399262, 78519725, 93450520, 60294637, 94231898, 93468242, 100636984, 124358114, 203688865, 230102941], [1116304, 1117971, 1117971, 1117971, 1117971, 1117971, 2577587, 2577587, 2576110, 2576110, 5086630, 4240087, 6683105, 4200696, 4239193, 3926616, 3140757, 1828422, 1611315], ![122143243141620, 1610976286544, 242389749350, 5044639670], 171045016442128819⟩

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
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 18 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuarticIntervals0

namespace Koala6971.Band2327.MainCases.QuarticIntervals1
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuarticIntervals1.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree115_0, Koala6971.Band2327.MainFree.bankfree92_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree130_0, Koala6971.Band2327.MainFree.bankfree164_0, Koala6971.Band2327.MainFree.bankfree212_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1550
    historyValues := [![15582, 161049, 741698, 3389324],
    ![25417/2, 467199/4, 530376, 2414916],
    ![54680/9, 509330/9, 530376, 9355335/4],
    ![29433/8, 549081/16, 276278, 1123006],
    ![5710/3, 156520/9, 1418665/8, 11352603/16],
    ![18775/16, 713355/64, 3224301/25, 13284027/25],
    ![86978/121, 76418/11, 3786383/49, 8288641/25],
    ![73648/121, 76418/11, 3786383/49, 8288641/25],
    ![73648/121, 821717/121, 3696316/49, 13947954/49],
    ![73648/121, 821717/121, 70756, 13947954/49],
    ![73648/121, 821717/121, 70756, 13947954/49],
    ![73648/121, 821717/121, 70756, 9740641/36],
    ![73648/121, 822550/147, 56736, 9728451/49],
    ![73648/121, 822550/147, 56736, 9728451/49],
    ![73648/121, 822550/147, 56736, 9728451/49],
    ![1374849/3362, 822550/147, 56736, 9728451/49],
    ![1374849/3362, 8200336/1681, 2302079/49, 33937095/196],
    ![1374849/3362, 6001653/1369, 6972798/169, 13147876/81],
    ![967337/2738, 6001653/1369, 6972798/169, 13147876/81],
    ![930251/2738, 6001653/1369, 6972798/169, 13147876/81],
    ![459746/1369, 6001653/1369, 6972798/169, 13147876/81]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 30 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5487, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1550⟩⟩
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
  ⟨835342815279747879980489855/1558667344867035731421298688, 4861505/5189527, [308538592, 308213512, 308213509, 308213509, 308213513, 308213509, 308213510, 308213514, 163955773, 163955773, 163955773, 163955752, 61878332, 81498679, 79388189, 81728827, 92171467, 91608080, 117729822, 203639830, 229793434], [1146306, 1147969, 1147969, 1147969, 1147969, 1147969, 1147969, 1147969, 2334160, 2334160, 2334160, 2334160, 6502363, 4891552, 5026669, 4877890, 4304567, 4332968, 3325990, 1828825, 1613859], ![121978950635880, 1611310271636, 242331397700, 5156231920], 168065827353801526⟩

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
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuarticIntervals1

namespace Koala6971.Band2327.MainCases.QuarticIntervals2
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuarticIntervals2.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree104_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree114_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree131_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree190_0, Koala6971.Band2327.MainFree.bankfree179_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1551
    historyValues := [![15935, 159103, 734239, 3291024],
    ![25417/2, 458319/4, 522144, 2414916],
    ![54680/9, 499730/9, 522144, 8946135/4],
    ![29433/8, 538761/16, 813314/3, 1073886],
    ![64334/25, 574879/25, 204686, 3728761/4],
    ![17323/9, 205139/12, 2770581/16, 5367681/8],
    ![18775/16, 700155/64, 3165021/25, 12702987/25],
    ![89110/121, 73845/11, 526086/7, 7683984/25],
    ![89110/121, 73845/11, 526086/7, 7683984/25],
    ![221468/361, 73845/11, 70756, 7683984/25],
    ![221468/361, 73845/11, 70756, 7683984/25],
    ![221468/361, 2239896/361, 445896/7, 11410884/49],
    ![221468/361, 653271/121, 5728773/98, 18716049/98],
    ![221468/361, 58639/11, 5558003/98, 18716049/98],
    ![221468/361, 58639/11, 5558003/98, 20412324/121],
    ![689574/1681, 58639/11, 5558003/98, 20412324/121],
    ![689574/1681, 8016464/1681, 643205/14, 20412324/121],
    ![689574/1681, 11754631/2738, 105574441/2601, 111471364/729],
    ![983773/2738, 11754631/2738, 105574441/2601, 111471364/729],
    ![945497/2738, 11754631/2738, 105574441/2601, 111471364/729],
    ![930251/2738, 11754631/2738, 105574441/2601, 111471364/729],
    ![459746/1369, 11754631/2738, 105574441/2601, 111471364/729]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 8, 8, 0, 0, 8, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 34 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5247, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1551⟩⟩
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
    · exact Koala6971.Band2327.MainFree.free69_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free104_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free114_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free131_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free190_0
    · exact Koala6971.Band2327.MainFree.free179_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨2856661624375231611400464809/5347453651637172762446921728, 33719951/35965706, [304211581, 303931123, 303931121, 303931123, 303931122, 303931125, 303931121, 131327241, 131327240, 131327241, 131327241, 131327244, 71951626, 101310369, 64508834, 60011970, 89835271, 88686852, 93813592, 115418297, 202460731, 228892874], [1168436, 1169870, 1169870, 1169870, 1169870, 1169870, 1169870, 2959220, 2959220, 2959220, 2959220, 2959220, 5569366, 3898204, 6232820, 6715632, 4422339, 4480234, 4221784, 3390588, 1840295, 1621261], ![121500915376680, 1612281962236, 240928269890, 5331478460], 164673357133423809⟩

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
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 18 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuarticIntervals2

namespace Koala6971.Band2327.MainCases.QuarticIntervals3
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuarticIntervals3.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree42_2, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree69_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree138_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree131_0, Koala6971.Band2327.MainFree.bankfree164_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1552
    historyValues := [![15843, 159112, 732641, 3307488],
    ![25417/2, 225071/2, 522144, 2414916],
    ![54680/9, 163630/3, 522144, 4284665/2],
    ![29433/8, 264629/8, 2397068/9, 3085964/3],
    ![5710/3, 100505/6, 341643/2, 5199397/8],
    ![18775/16, 10750, 3110434/25, 12167946/25],
    ![86978/121, 811094/121, 3654998/49, 8288641/25],
    ![73648/121, 811094/121, 3654998/49, 8288641/25],
    ![73648/121, 71726/11, 3550640/49, 1825156/7],
    ![73648/121, 71726/11, 70756, 1825156/7],
    ![73648/121, 71726/11, 70756, 1825156/7],
    ![73648/121, 71726/11, 70756, 31372292/121],
    ![73648/121, 1265419/242, 2721402/49, 1343737/7],
    ![73648/121, 1265419/242, 2721402/49, 1343737/7],
    ![73648/121, 155953/30, 6293392/121, 35727321/200],
    ![689574/1681, 155953/30, 6293392/121, 35727321/200],
    ![689574/1681, 7864728/1681, 2208957/49, 1530169/9],
    ![689574/1681, 5762064/1369, 103530854/2601, 92862889/625],
    ![967337/2738, 5762064/1369, 103530854/2601, 92862889/625],
    ![930251/2738, 5762064/1369, 103530854/2601, 92862889/625],
    ![459746/1369, 5762064/1369, 103530854/2601, 92862889/625]] }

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

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 38 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5026, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1552⟩⟩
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
  ⟨2825796705721880581152235903/5322944509191549332016332800, 16839877/17941595, [299961312, 299655385, 299655389, 299655389, 299655389, 299655390, 299655390, 299655389, 161065100, 161065111, 161065111, 161065104, 82042913, 82042913, 71900299, 71900308, 91595604, 91595604, 115260986, 201170994, 227909282], [1190173, 1191737, 1191737, 1191737, 1191737, 1191737, 1191737, 1191737, 2382207, 2382207, 2382207, 2382207, 4859245, 4859245, 5573444, 5573443, 4333597, 4333597, 3394984, 1855843, 1629345], ![120978805071240, 1613342994988, 239393482860, 5156980430], 162587134001122193⟩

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

end Koala6971.Band2327.MainCases.QuarticIntervals3

namespace Koala6971.Band2327.MainCases.QuarticIntervals4
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuarticIntervals4.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree39_0, Koala6971.Band2327.MainFree.bankfree46_0, Koala6971.Band2327.MainFree.bankfree55_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree82_0, Koala6971.Band2327.MainFree.bankfree87_1, Koala6971.Band2327.MainFree.bankfree105_0, Koala6971.Band2327.MainFree.bankfree137_0, Koala6971.Band2327.MainFree.bankfree144_0, Koala6971.Band2327.MainFree.bankfree131_0, Koala6971.Band2327.MainFree.bankfree164_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree175_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1553
    historyValues := [![16058, 157243, 723661, 3147364],
    ![25417/2, 444481/4, 522144, 2414916],
    ![54680/9, 161590/3, 522144, 8308465/4],
    ![29433/8, 522679/16, 2367386/9, 2992022/3],
    ![64334/25, 557301/25, 204686, 3728761/4],
    ![11819/6, 16436, 2671689/16, 4848635/8],
    ![2483/2, 166581/16, 603826/5, 10998361/25],
    ![22791/25, 740611/100, 182091/2, 989219/3],
    ![86978/121, 801302/121, 3611393/49, 989219/3],
    ![86978/121, 801302/121, 3611393/49, 989219/3],
    ![86978/121, 801302/121, 3611393/49, 7270516/25],
    ![27491/49, 281501/49, 1882881/32, 2474329/9],
    ![27491/49, 281501/49, 1882881/32, 16202725/72],
    ![27491/49, 629335/121, 5516715/98, 17381991/98],
    ![27491/49, 76829/15, 1034127/20, 69279441/400],
    ![689574/1681, 76829/15, 1034127/20, 69279441/400],
    ![689574/1681, 7753344/1681, 2178051/49, 120558020/729],
    ![689574/1681, 11364549/2738, 102116063/2601, 180071969/1250],
    ![967337/2738, 11364549/2738, 102116063/2601, 180071969/1250],
    ![466774/1369, 11364549/2738, 102116063/2601, 180071969/1250],
    ![459746/1369, 11364549/2738, 102116063/2601, 180071969/1250]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 3, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 8, 0, 0, 0, 7, 0, 0, 8, 8, 0, 1, 11, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 41 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 4873, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1553⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free39_0
    · exact Koala6971.Band2327.MainFree.free46_0
    · exact Koala6971.Band2327.MainFree.free55_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free82_0
    · exact Koala6971.Band2327.MainFree.free87_1
    · exact Koala6971.Band2327.MainFree.free105_0
    · exact Koala6971.Band2327.MainFree.free137_0
    · exact Koala6971.Band2327.MainFree.free144_0
    · exact Koala6971.Band2327.MainFree.free131_0
    · exact Koala6971.Band2327.MainFree.free164_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free175_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1377858263674740128527610885/2596700016082100126234968064, 8317781/8860964, [295933290, 295644815, 295644813, 295644815, 295644815, 295644816, 295644815, 220000000, 147345394, 147345394, 147345394, 147345394, 147345394, 94698391, 67626407, 75779345, 86987111, 86987111, 106125588, 200760350, 227228333], [1210773, 1212248, 1212248, 1212248, 1212248, 1212248, 1212248, 1694355, 2610248, 2610248, 2610248, 2610248, 2610248, 4177182, 5937899, 5275834, 4565921, 4565921, 3711427, 1860793, 1634942], ![120617343723060, 1614077758012, 238904816500, 5433445990], 159630902737379855⟩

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
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuarticIntervals4

namespace Koala6971.Band2327.MainCases.QuarticIntervals5
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuarticIntervals5.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree43_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree70_0, Koala6971.Band2327.MainFree.bankfree85_0, Koala6971.Band2327.MainFree.bankfree76_0, Koala6971.Band2327.MainFree.bankfree113_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree165_0, Koala6971.Band2327.MainFree.bankfree126_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree216_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1554
    historyValues := [![16029, 156451, 721346, 3107402],
    ![25417/2, 218781/2, 522144, 2414916],
    ![54680/9, 477290/9, 522144, 3994815/2],
    ![29433/8, 257319/8, 259012, 959068],
    ![64334/25, 548512/25, 204686, 3728761/4],
    ![73988/49, 620414/49, 1054568/9, 4669921/9],
    ![81850/81, 232610/27, 525451/6, 6007401/16],
    ![89110/121, 70530/11, 502524/7, 7683984/25],
    ![89110/121, 764846/121, 3443200/49, 6461764/25],
    ![89110/121, 764846/121, 3443200/49, 6461764/25],
    ![89110/121, 764846/121, 3443200/49, 6461764/25],
    ![230860/361, 2257940/361, 66312, 6461764/25],
    ![230860/361, 1226659/242, 2635042/49, 8769849/49],
    ![230860/361, 1226659/242, 2635042/49, 8769849/49],
    ![990104/1681, 7631192/1681, 9983648/225, 38600144/243],
    ![1358449/3362, 7631192/1681, 9983648/225, 38600144/243],
    ![1358449/3362, 5573132/1323, 21283800/529, 7290635/49],
    ![1358449/3362, 301917/74, 33442024/867, 2205225/16],
    ![479479/1369, 301917/74, 33442024/867, 2205225/16],
    ![930251/2738, 301917/74, 33442024/867, 2205225/16],
    ![459746/1369, 301917/74, 33442024/867, 2205225/16]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 22, 24, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 45 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 4686, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1554⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free43_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free70_0
    · exact Koala6971.Band2327.MainFree.free85_0
    · exact Koala6971.Band2327.MainFree.free76_0
    · exact Koala6971.Band2327.MainFree.free113_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free165_0
    · exact Koala6971.Band2327.MainFree.free126_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free216_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1559965743957101419351786517/2961289049265720357027840000, 9516037/10138500, [291924216, 291637980, 291637981, 291637984, 291637980, 291637982, 291637981, 291637984, 160263664, 160263664, 160263654, 160263656, 85867206, 80131834, 56834093, 78092084, 90570467, 90570467, 112816685, 199161153, 226376728], [1231277, 1232741, 1232741, 1232740, 1232741, 1232740, 1232741, 1232740, 2395528, 2395528, 2395528, 2395528, 4632227, 4975326, 7101867, 5116156, 4385277, 4385277, 3479219, 1880072, 1641942], ![120165294756960, 1614996827192, 237001772070, 5218479630], 157175675845787012⟩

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

end Koala6971.Band2327.MainCases.QuarticIntervals5

namespace Koala6971.Band2327.MainCases.QuarticIntervals6
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuarticIntervals6.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree35_0, Koala6971.Band2327.MainFree.bankfree44_0, Koala6971.Band2327.MainFree.bankfree51_0, Koala6971.Band2327.MainFree.bankfree47_0, Koala6971.Band2327.MainFree.bankfree56_0, Koala6971.Band2327.MainFree.bankfree67_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree97_0, Koala6971.Band2327.MainFree.bankfree116_1, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree161_0, Koala6971.Band2327.MainFree.bankfree128_0, Koala6971.Band2327.MainFree.bankfree206_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1555
    historyValues := [![15974, 156497, 719900, 3140754],
    ![25417/2, 107855, 522144, 2414916],
    ![54680/9, 470650/9, 522144, 1926650],
    ![29433/8, 126875/4, 2298904/9, 2775280/3],
    ![5710/3, 288865/18, 654697/4, 1168985/2],
    ![18775/16, 330085/32, 2985452/25, 2188584/5],
    ![20312/25, 74727/10, 849581/9, 3194510/9],
    ![80398/121, 76310/11, 3794148/49, 3194510/9],
    ![80398/121, 753880/121, 3403880/49, 270400],
    ![80398/121, 753880/121, 3403880/49, 270400],
    ![80398/121, 753880/121, 3403880/49, 270400],
    ![80398/121, 503560/81, 62857, 10837264/49],
    ![80398/121, 54788/11, 2606152/49, 8298720/49],
    ![80398/121, 54788/11, 2606152/49, 8298720/49],
    ![965824/1681, 7498840/1681, 397844/9, 113813600/729],
    ![33263/82, 7498840/1681, 397844/9, 113813600/729],
    ![33263/82, 5484820/1323, 74095656/1849, 2890540/21],
    ![33263/82, 5498185/1369, 27894236/729, 2890540/21],
    ![967337/2738, 5498185/1369, 27894236/729, 2890540/21],
    ![930251/2738, 5498185/1369, 27894236/729, 2890540/21],
    ![459746/1369, 5498185/1369, 27894236/729, 2890540/21]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 23, 24, 0, 3, 26, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 49 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 4520, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1555⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free35_0
    · exact Koala6971.Band2327.MainFree.free44_0
    · exact Koala6971.Band2327.MainFree.free51_0
    · exact Koala6971.Band2327.MainFree.free47_0
    · exact Koala6971.Band2327.MainFree.free56_0
    · exact Koala6971.Band2327.MainFree.free67_0
    · exact Koala6971.Band2327.MainFree.free72_0
    · exact Koala6971.Band2327.MainFree.free97_0
    · exact Koala6971.Band2327.MainFree.free116_1
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free161_0
    · exact Koala6971.Band2327.MainFree.free128_0
    · exact Koala6971.Band2327.MainFree.free206_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨247429154994942617264007475/471890513739498520539561984, 6078613/6475509, [288796674, 288508830, 288508833, 288508838, 288508834, 288508836, 288508836, 288508837, 159930499, 159930509, 159930509, 159930508, 57583779, 76092506, 55667259, 78268318, 90777367, 90777367, 112615468, 198525476, 225889784], [1247272, 1248744, 1248744, 1248744, 1248744, 1248744, 1248744, 1248744, 2401066, 2401066, 2401066, 2401066, 7005603, 5254212, 7251694, 5103988, 4374846, 4374846, 3486202, 1887735, 1645944], ![119906815142880, 1615522044736, 236245316440, 5206067760], 155683597452742986⟩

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
    · exact Pricing.height_from_critical Band.near _ 19 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end Koala6971.Band2327.MainCases.QuarticIntervals6

namespace Koala6971.Band2327.MainCases.QuarticIntervals7
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.QuarticIntervals7.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree43_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree54_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree70_0, Koala6971.Band2327.MainFree.bankfree87_0, Koala6971.Band2327.MainFree.bankfree95_0, Koala6971.Band2327.MainFree.bankfree116_1, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree165_0, Koala6971.Band2327.MainFree.bankfree129_0, Koala6971.Band2327.MainFree.bankfree206_0, Koala6971.Band2327.MainFree.bankfree214_0, Koala6971.Band2327.MainFree.bankfree186_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1556
    historyValues := [![16235, 155047, 715050, 3042640],
    ![25417/2, 213009/2, 522144, 2414916],
    ![6218, 153788/3, 521391, 3628233/2],
    ![29433/8, 250611/8, 756860/3, 895212],
    ![64334/25, 533848/25, 204686, 895212],
    ![73988/49, 603566/49, 1054568/9, 4669921/9],
    ![81850/81, 226370/27, 511463/6, 6007401/16],
    ![89110/121, 755550/121, 489420/7, 7683984/25],
    ![89110/121, 742694/121, 3344608/49, 6461764/25],
    ![89110/121, 742694/121, 3344608/49, 6461764/25],
    ![244020/361, 2115020/361, 445170/7, 15249025/64],
    ![244020/361, 2115020/361, 445170/7, 27302508/121],
    ![244020/361, 594054/121, 366822/7, 166464],
    ![244020/361, 594054/121, 366822/7, 166464],
    ![990104/1681, 7402808/1681, 9983648/225, 9541921/64],
    ![813/2, 7402808/1681, 9983648/225, 9541921/64],
    ![813/2, 5405980/1323, 73041828/1849, 932391/7],
    ![813/2, 5422046/1369, 27894236/729, 932391/7],
    ![967337/2738, 5422046/1369, 27894236/729, 932391/7],
    ![930251/2738, 5422046/1369, 27894236/729, 932391/7],
    ![459746/1369, 5422046/1369, 27894236/729, 932391/7]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 23, 24, 0, 3, 26, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 4 53 514551 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 4374, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1556⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free43_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free54_0
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free70_0
    · exact Koala6971.Band2327.MainFree.free87_0
    · exact Koala6971.Band2327.MainFree.free95_0
    · exact Koala6971.Band2327.MainFree.free116_1
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free165_0
    · exact Koala6971.Band2327.MainFree.free129_0
    · exact Koala6971.Band2327.MainFree.free206_0
    · exact Koala6971.Band2327.MainFree.free214_0
    · exact Koala6971.Band2327.MainFree.free186_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1105772415678294011262428851/2116184343916539302785843200, 150838867/160798275, [285908684, 285637971, 285637971, 285637980, 285637976, 285637977, 285637977, 285637980, 158632433, 158632422, 158632434, 158632428, 55719909, 73659088, 55204665, 79369878, 92070494, 92070494, 112381100, 198291108, 225707140], [1262042, 1263426, 1263426, 1263426, 1263426, 1263426, 1263426, 1263426, 2422642, 2422642, 2422642, 2422642, 7244933, 5433701, 7313039, 5027933, 4309657, 4309657, 3494335, 1890560, 1647446], ![119809864054800, 1615719533480, 235966418520, 5128491830], 153776632232360553⟩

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
    · exact Pricing.height_from_critical Band.near _ 19 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 20 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.QuarticIntervals7

namespace Koala6971.Band2327.MainCases.HigherHelperCases10
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases10.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree63_0, Koala6971.Band2327.MainFree.bankfree89_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree147_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree211_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1681
    historyValues := [![15642, 167357, 772628, 3605760],
    ![24861/2, 253687/2, 578494, 2614493],
    ![29433/8, 74209/2, 2687680/9, 4005736/3],
    ![17323/9, 18904, 765115/4, 1668513/2],
    ![81850/81, 29930/3, 911782/9, 1332527/3],
    ![81850/81, 29930/3, 911782/9, 1332527/3],
    ![250848/361, 2476096/361, 11168864/169, 48956096/169],
    ![83994/121, 65723/11, 972681/16, 47533864/225],
    ![63754/121, 65723/11, 972681/16, 47533864/225],
    ![63754/121, 136498/25, 2452736/49, 47533864/225],
    ![481736/1323, 136498/25, 2452736/49, 47533864/225],
    ![481736/1323, 25790030/5329, 1090676/25, 4609609/25],
    ![1835316/5329, 25790030/5329, 1090676/25, 4609609/25]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 5 9 643189 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6524, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1681⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free63_0
    · exact Koala6971.Band2327.MainFree.free89_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free147_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free211_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨12979755116368435991027911357/23679264161928833068032851968, 70789771/75683146, [334144082, 333785037, 333785037, 333785037, 148366608, 148366595, 148366598, 36920622, 69476093, 97937389, 103853873, 137771937, 237972705], [1030414, 1031398, 1031398, 1031398, 2593274, 2593274, 2593274, 11035972, 5770325, 4040519, 3790886, 2817963, 1546630], ![126320671268100, 1602484499820, 214175434500, 4511154340], 185214400538239001⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 29 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases10

namespace Koala6971.Band2327.MainCases.HigherHelperCases11
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases11.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree28_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree83_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree122_0, Koala6971.Band2327.MainFree.bankfree159_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree187_0, Koala6971.Band2327.MainFree.bankfree230_0, Koala6971.Band2327.MainFree.bankfree172_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1682
    historyValues := [![14998, 164204, 757660, 3651276],
    ![24861/2, 245479/2, 559684, 2569609],
    ![6218, 530818/9, 559684, 2516703],
    ![29433/8, 35879, 2599216/9, 3725752/3],
    ![62542/25, 620998/25, 412255/2, 4044121/4],
    ![17323/9, 18258, 739237/4, 1551891/2],
    ![36739/32, 377101/32, 1209338/9, 15224612/25],
    ![86206/121, 876984/121, 3969832/49, 17657880/49],
    ![86206/121, 876984/121, 3969832/49, 17657880/49],
    ![63754/121, 2970712/441, 3360246/49, 17657880/49],
    ![63754/121, 2970712/441, 3360246/49, 8398112/25],
    ![63754/121, 695593/121, 972681/16, 13271449/64],
    ![82583/200, 695593/121, 972681/16, 13271449/64],
    ![82583/200, 1054439/200, 48984, 37491129/196],
    ![82583/200, 2093572/441, 10593105/242, 42483585/242],
    ![1969478/5329, 2093572/441, 10593105/242, 42483585/242],
    ![1969478/5329, 11994260/2601, 26978545/648, 53830745/324],
    ![1876266/5329, 11994260/2601, 26978545/648, 53830745/324],
    ![1835316/5329, 11994260/2601, 26978545/648, 53830745/324]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 5 16 643189 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6068, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1682⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free28_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free83_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free122_0
    · exact Koala6971.Band2327.MainFree.free159_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free187_0
    · exact Koala6971.Band2327.MainFree.free230_0
    · exact Koala6971.Band2327.MainFree.free172_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨62650787648836418574217527/116199715001433268368179200, 354259/378695, [318660872, 318345754, 318345759, 318345754, 318345759, 318345759, 318345759, 147449259, 147449259, 147449259, 147449259, 71628170, 71628170, 84040258, 89634283, 125419251, 102332965, 132274046, 235429295], [1094538, 1096149, 1096149, 1096149, 1096149, 1096149, 1096149, 2608522, 2608522, 2608522, 2608522, 5595065, 5595065, 4740678, 4432472, 3111102, 3855058, 2938468, 1567535], ![124970578371900, 1605228733480, 213212726700, 5288873400], 175313217749356300⟩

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
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases11

namespace Koala6971.Band2327.MainCases.HigherHelperCases12
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases12.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree63_0, Koala6971.Band2327.MainFree.bankfree89_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree147_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree211_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1760
    historyValues := [![15642, 167561, 773784, 3616436],
    ![24861/2, 254911/2, 581299, 2641744],
    ![29433/8, 149149/4, 2700872/9, 4047488/3],
    ![17323/9, 57001/3, 384487/2, 842952],
    ![81850/81, 270730/27, 916355/9, 1346416/3],
    ![81850/81, 270730/27, 916355/9, 1346416/3],
    ![250848/361, 2488608/361, 11224896/169, 49466368/169],
    ![83994/121, 727033/121, 972681/16, 48029312/225],
    ![63754/121, 727033/121, 972681/16, 48029312/225],
    ![63754/121, 548831/100, 2465350/49, 48029312/225],
    ![481736/1323, 548831/100, 2465350/49, 48029312/225],
    ![481736/1323, 25925690/5329, 1090676/25, 4609609/25],
    ![1835316/5329, 25925690/5329, 1090676/25, 4609609/25]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 6 1 771827 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6592, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1760⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free63_0
    · exact Koala6971.Band2327.MainFree.free89_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free147_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free211_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨13038465661217352995195566523/23750206884513400387836837888, 70877831/75796434, [335527066, 335168022, 335168023, 335168024, 148797997, 148798002, 148797997, 37055626, 69700604, 98302511, 103936835, 137879213, 238056306], [1026625, 1027609, 1027609, 1027609, 2586104, 2586104, 2586104, 10995211, 5749985, 4025114, 3787386, 2815612, 1545943], ![126365048350920, 1602394372164, 214250675400, 4506989340], 186029461902193624⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 29 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases12

namespace Koala6971.Band2327.MainCases.HigherHelperCases13
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases13.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree36_0, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree93_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree139_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1761
    historyValues := [![15194, 167522, 774360, 3688500],
    ![24861/2, 253831/2, 578824, 2617699],
    ![29433/8, 37126, 2689232/9, 4010648/3],
    ![5710/3, 37685/2, 768375/4, 3378677/4],
    ![36739/32, 389629/32, 1209338/9, 16388788/25],
    ![86206/121, 906216/121, 585944/7, 19008120/49],
    ![86206/121, 906216/121, 585944/7, 19008120/49],
    ![86206/121, 906216/121, 585944/7, 38669440/121],
    ![63754/121, 3051448/441, 68816, 38669440/121],
    ![63754/121, 440221/75, 7912568/147, 10673288/49],
    ![695824/1323, 6518284/1323, 5320950/121, 24390488/135],
    ![481736/1323, 6518284/1323, 5320950/121, 24390488/135],
    ![1835316/5329, 6518284/1323, 5320950/121, 24390488/135]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 7, 0, 0, 1, 10, 10, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 6 2 771827 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6532, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1761⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free36_0
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free93_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free139_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨346383640315250037466197533/636961060929677186499084288, 3781049/4063059, [331736652, 331371360, 331371364, 331371363, 331371363, 133659424, 138047274, 61731567, 91366025, 96754550, 94443752, 138553788, 238572487], [1037010, 1038011, 1038011, 1038011, 1038011, 2908102, 2811928, 6517755, 4345171, 4090427, 4190016, 2800826, 1541700], ![126639047549340, 1601837241308, 214715238300, 4273816320], 184679978304159057⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 18 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases13

namespace Koala6971.Band2327.MainCases.HigherHelperCases14
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases14.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree63_0, Koala6971.Band2327.MainFree.bankfree108_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree167_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1762
    historyValues := [![15594, 166508, 771046, 3584868],
    ![24861/2, 251707/2, 1147913/2, 5140821/2],
    ![6218, 60556, 1147913/2, 5140821/2],
    ![29433/8, 294471/8, 296260, 1312732],
    ![17323/9, 112489/6, 1517745/8, 3280761/4],
    ![81850/81, 267170/27, 602923/6, 873373/2],
    ![81850/81, 267170/27, 602923/6, 873373/2],
    ![77032/121, 711734/121, 470327/8, 15108769/64],
    ![63754/121, 711734/121, 470327/8, 15108769/64],
    ![505124/1323, 711734/121, 470327/8, 15108769/64],
    ![505124/1323, 6457868/1323, 5320950/121, 87142225/484],
    ![1835316/5329, 6457868/1323, 5320950/121, 87142225/484]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 6 4 771827 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6414, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1762⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free63_0
    · exact Koala6971.Band2327.MainFree.free108_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free167_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6169697408219817238985/11366378433098559782912, 1345/1456, [331335552, 331008673, 331008675, 331008677, 331008680, 166979883, 166979862, 155436578, 101489769, 100127842, 141539486, 238422520], [1038109, 1039005, 1039005, 1039005, 1039005, 2283895, 2283896, 2475761, 3890634, 3948098, 2735384, 1542933], ![126559442066400, 1601999250740, 214580268000, 4027059960], 184381075512879428⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases14

namespace Koala6971.Band2327.MainCases.HigherHelperCases15
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases15.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree28_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree83_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree122_0, Koala6971.Band2327.MainFree.bankfree159_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree230_0, Koala6971.Band2327.MainFree.bankfree172_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1763
    historyValues := [![14998, 164375, 758629, 3660681],
    ![24861/2, 246505/2, 2248141/4, 2569609],
    ![6218, 533155/9, 2248141/4, 10161375/4],
    ![29433/8, 576515/16, 2610274/9, 3760750/3],
    ![62542/25, 124724/5, 412255/2, 4044121/4],
    ![17323/9, 73355/4, 2969887/16, 6265875/8],
    ![36739/32, 23665/2, 1209338/9, 614705],
    ![86206/121, 880575/121, 3986020/49, 363750],
    ![86206/121, 880575/121, 3986020/49, 363750],
    ![63754/121, 2980630/441, 6742779/98, 363750],
    ![63754/121, 2980630/441, 6742779/98, 339080],
    ![63754/121, 699013/121, 972681/16, 13271449/64],
    ![82583/200, 699013/121, 972681/16, 13271449/64],
    ![82583/200, 211891/40, 48984, 765375/4],
    ![82583/200, 233700/49, 483720/11, 171530625/968],
    ![481736/1323, 233700/49, 483720/11, 171530625/968],
    ![481736/1323, 24100525/5202, 108413215/2592, 217345625/1296],
    ![1876266/5329, 24100525/5202, 108413215/2592, 217345625/1296],
    ![1835316/5329, 24100525/5202, 108413215/2592, 217345625/1296]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 6 9 771827 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6125, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1763⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free28_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free83_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free122_0
    · exact Koala6971.Band2327.MainFree.free159_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free230_0
    · exact Koala6971.Band2327.MainFree.free172_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3494484459707177915734811/6472358812532867139108864, 88688/94797, [319783430, 319488009, 319488006, 319488010, 319488010, 319488009, 319488014, 147088921, 147088921, 147088921, 147088921, 69987966, 69987966, 84272064, 83365182, 125771035, 102160601, 132593888, 235673279], [1088797, 1090308, 1090308, 1090308, 1090308, 1090308, 1090308, 2614511, 2614511, 2614511, 2614511, 5725386, 5725386, 4726918, 4780752, 3101271, 3862330, 2931457, 1565530], ![125100089958780, 1604965682836, 213810759500, 5272160700], 176002297839009486⟩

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
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases15

namespace Koala6971.Band2327.MainCases.HigherHelperCases16
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases16.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree33_0, Koala6971.Band2327.MainFree.bankfree42_0, Koala6971.Band2327.MainFree.bankfree55_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree108_0, Koala6971.Band2327.MainFree.bankfree103_1, Koala6971.Band2327.MainFree.bankfree124_0, Koala6971.Band2327.MainFree.bankfree159_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree187_0, Koala6971.Band2327.MainFree.bankfree230_0, Koala6971.Band2327.MainFree.bankfree172_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1764
    historyValues := [![15707, 163523, 756785, 3413802],
    ![24861/2, 239575/2, 546154, 2569609],
    ![6218, 517370/9, 546154, 2380665],
    ![29433/8, 69995/2, 2535584/9, 3524360/3],
    ![65616/25, 119296/5, 203904, 891136],
    ![73478/49, 680560/49, 122652, 4752400/9],
    ![22791/25, 7987, 182091/2, 370881],
    ![22791/25, 7987, 432786/5, 327754],
    ![77032/121, 675338/121, 470327/8, 1593670/7],
    ![77032/121, 675338/121, 470327/8, 1593670/7],
    ![41419/100, 675338/121, 470327/8, 1593670/7],
    ![41419/100, 41023/8, 48984, 37491129/196],
    ![41419/100, 6112780/1323, 937515/22, 40187175/242],
    ![1969478/5329, 6112780/1323, 937515/22, 40187175/242],
    ![1969478/5329, 11672000/2601, 49707388/1225, 814735600/5041],
    ![1876266/5329, 11672000/2601, 49707388/1225, 814735600/5041],
    ![1835316/5329, 11672000/2601, 49707388/1225, 814735600/5041]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 35, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 6 16 771827 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5740, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1764⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free33_0
    · exact Koala6971.Band2327.MainFree.free42_0
    · exact Koala6971.Band2327.MainFree.free55_0
    · exact Koala6971.Band2327.MainFree.free72_0
    · exact Koala6971.Band2327.MainFree.free108_0
    · exact Koala6971.Band2327.MainFree.free103_1
    · exact Koala6971.Band2327.MainFree.free124_0
    · exact Koala6971.Band2327.MainFree.free159_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free187_0
    · exact Koala6971.Band2327.MainFree.free230_0
    · exact Koala6971.Band2327.MainFree.free172_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨124508116731338597840343073/231872573551758165691858944, 707659/756531, [317252476, 316961358, 316961357, 316961358, 316961357, 316961356, 159978133, 159978122, 56282923, 72387305, 72387317, 82750269, 86823530, 121472851, 100554101, 130495182, 234071925], [1101741, 1103230, 1103230, 1103230, 1103230, 1103230, 2400274, 2400274, 7172640, 5534749, 5534748, 4817255, 4575457, 3221388, 3930113, 2977457, 1578692], ![124250059228500, 1606693489140, 210664732500, 5476359600], 173898575743618755⟩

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
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 19 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases16

namespace Koala6971.Band2327.MainCases.HigherHelperCases7
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases7.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree63_0, Koala6971.Band2327.MainFree.bankfree89_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree147_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1678
    historyValues := [![15642, 169013, 782012, 3692424],
    ![24861/2, 263623/2, 601264, 2835707],
    ![29433/8, 38588, 2794768/9, 4344664/3],
    ![17323/9, 19686, 796441/4, 1809687/2],
    ![81850/81, 93470/9, 948904/9, 1445273/3],
    ![81850/81, 93470/9, 948904/9, 1445273/3],
    ![250848/361, 2577664/361, 11623712/169, 53098304/169],
    ![83994/121, 756073/121, 972681/16, 51555736/225],
    ![63754/121, 756073/121, 972681/16, 51555736/225],
    ![63754/121, 284519/50, 2555132/49, 51555736/225],
    ![661132/1323, 2264572/441, 30575416/675, 46545928/225],
    ![481736/1323, 2264572/441, 30575416/675, 46545928/225],
    ![1835316/5329, 2264572/441, 30575416/675, 46545928/225]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 0, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 5 1 643189 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7076, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1678⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free63_0
    · exact Koala6971.Band2327.MainFree.free89_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free147_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨409061855934607/738460536143872, 2687071996220532643054929/2891233531462290124046336, [345370658, 344991274, 344991273, 344991277, 148821767, 148821767, 148821767, 94646905, 71298588, 96111866, 94574267, 141004412, 240446082], [999656, 1000695, 1000695, 1000695, 2585709, 2585709, 2585709, 4179774, 5621252, 4117543, 4183436, 2747112, 1526301], ![127633589247240, 1599816030108, 216401473800, 4267104720], 192211602139816470⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases7

namespace Koala6971.Band2327.MainCases.HigherHelperCases8
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases8.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree36_0, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree93_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree139_0, Koala6971.Band2327.MainFree.bankfree198_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1679
    historyValues := [![15194, 168944, 782418, 3763392],
    ![24861/2, 262363/2, 1196753/2, 5615309/2],
    ![29433/8, 307199/8, 2781188/9, 4301684/3],
    ![5710/3, 117005/6, 198789, 7247707/8],
    ![36739/32, 402427/32, 1209338/9, 6295081/9],
    ![86206/121, 85098/11, 4236224/49, 20387460/49],
    ![86206/121, 85098/11, 4236224/49, 20387460/49],
    ![86206/121, 85098/11, 4236224/49, 41475520/121],
    ![63754/121, 3133924/441, 68816, 41475520/121],
    ![63754/121, 457048/75, 8212136/147, 11447804/49],
    ![661132/1323, 2253232/441, 30423656/675, 46085468/225],
    ![481736/1323, 2253232/441, 30423656/675, 46085468/225],
    ![1835316/5329, 2253232/441, 30423656/675, 46085468/225]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 7, 0, 0, 1, 10, 10, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 5 2 643189 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 7006, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1679⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free36_0
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free93_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free139_0
    · exact Koala6971.Band2327.MainFree.free198_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨80002513217531430760964185051/145646893849328577908161118208, 106748729/114942681, [341164512, 340739553, 340739549, 340739557, 340739557, 145513202, 145513202, 72503796, 106925608, 101142056, 99340597, 140628504, 240159290], [1011180, 1012344, 1012344, 1012344, 1012344, 2648287, 2648287, 5525493, 3683663, 3905305, 3981314, 2755352, 1528658], ![127481354317800, 1600125347920, 216143361000, 4060940280], 190603039614934881⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases8

namespace Koala6971.Band2327.MainCases.HigherHelperCases9
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases9.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree63_0, Koala6971.Band2327.MainFree.bankfree89_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree147_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree211_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1680
    historyValues := [![15642, 168383, 778442, 3659454],
    ![24861/2, 259843/2, 1185203/2, 5503099/2],
    ![29433/8, 304189/8, 2754028/9, 4215724/3],
    ![17323/9, 38777/2, 1569047/8, 3511959/4],
    ![81850/81, 10230, 1869563/18, 2804761/6],
    ![81850/81, 10230, 1869563/18, 2804761/6],
    ![250848/361, 2539024/361, 11450672/169, 51522464/169],
    ![83994/121, 743473/121, 972681/16, 50025676/225],
    ![63754/121, 743473/121, 972681/16, 50025676/225],
    ![63754/121, 1120541/200, 2516177/49, 50025676/225],
    ![481736/1323, 1120541/200, 2516177/49, 50025676/225],
    ![481736/1323, 26472320/5329, 14881335/338, 257972785/1352],
    ![1835316/5329, 26472320/5329, 14881335/338, 257972785/1352]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 5 4 643189 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6866, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1680⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free63_0
    · exact Koala6971.Band2327.MainFree.free89_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free147_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free211_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨1659394225004092215466398553/3004511151444804173036519424, 35615683/38125626, [341099678, 340720298, 340720294, 340720298, 149070477, 149070477, 149070477, 40779823, 70605247, 99773737, 103493640, 138788158, 238753688], [1011357, 1012397, 1012397, 1012397, 2581575, 2581575, 2581575, 9971381, 5676341, 3963039, 3806085, 2795689, 1540211], ![126735232664160, 1601641914412, 214878319200, 4529241150], 189460200355505243⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 26 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases9

namespace Koala6971.Band2327.MainCases.MarkedExitCandidates0
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.MarkedExitCandidates0.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree63_0, Koala6971.Band2327.MainFree.bankfree108_0, Koala6971.Band2327.MainFree.bankfree139_0, Koala6971.Band2327.MainFree.bankfree167_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1765
    historyValues := [![16077, 162056, 746188, 3365516],
    ![24861/2, 230503/2, 528990, 2569609],
    ![6218, 496706/9, 528990, 2171631],
    ![29433/8, 33643, 2437808/9, 3214904/3],
    ![17323/9, 51238/3, 692021/4, 1339107/2],
    ![81850/81, 243610/27, 825164/9, 6007401/16],
    ![81850/81, 243610/27, 825164/9, 6007401/16],
    ![77032/121, 648122/121, 2767494/49, 1453738/7],
    ![77032/121, 394213/75, 6196128/121, 9625077/50],
    ![505124/1323, 394213/75, 6196128/121, 9625077/50],
    ![505124/1323, 5854732/1323, 9881745/242, 293268360/1849],
    ![1835316/5329, 5854732/1323, 9881745/242, 293268360/1849]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 8, 8, 0, 1, 10, 11, 3, 0, 0, 0, 0, 3, 22, 23, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 6 26 771827 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5236, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1765⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free63_0
    · exact Koala6971.Band2327.MainFree.free108_0
    · exact Koala6971.Band2327.MainFree.free139_0
    · exact Koala6971.Band2327.MainFree.free167_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨453600920441584414356815477/851952755104195056931176448, 21012373/22558877, [308588844, 308273213, 308273212, 308273216, 308273212, 147271199, 147271196, 115564816, 91217430, 90096752, 135880433, 234098371], [1146049, 1147663, 1147663, 1147663, 1147663, 2611481, 2611481, 3386493, 4352662, 4409158, 2859422, 1578475], ![124264097294220, 1606665149864, 210688533900, 4497341160], 169667353314542617⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.MarkedExitCandidates0

namespace Koala6971.Band2327.MainCases.RepricedHelperCases2
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.RepricedHelperCases2.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree6_0, Koala6971.Band2327.MainFree.bankfree13_0, Koala6971.Band2327.MainFree.bankfree18_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree31_0, Koala6971.Band2327.MainFree.bankfree39_0, Koala6971.Band2327.MainFree.bankfree46_0, Koala6971.Band2327.MainFree.bankfree55_0, Koala6971.Band2327.MainFree.bankfree53_0, Koala6971.Band2327.MainFree.bankfree74_1, Koala6971.Band2327.MainFree.bankfree98_0, Koala6971.Band2327.MainFree.bankfree91_0, Koala6971.Band2327.MainFree.bankfree138_0, Koala6971.Band2327.MainFree.bankfree118_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree131_0, Koala6971.Band2327.MainFree.bankfree153_0, Koala6971.Band2327.MainFree.bankfree216_0, Koala6971.Band2327.MainFree.bankfree183_0, Koala6971.Band2327.MainFree.bankfree174_0, Koala6971.Band2327.MainFree.bankfree169_0] i
    head := Koala6971.Band2327.MainHeads.src1684
    historyValues := [![16206, 157081, 723653, 3098961],
    ![25417/2, 109816, 522144, 2414916],
    ![54680/9, 159710/3, 522144, 2017015],
    ![29433/8, 64577/2, 2340032/9, 2905448/3],
    ![64334/25, 550674/25, 204686, 3728761/4],
    ![11819/6, 48697/3, 659709/4, 1177085/2],
    ![2483/2, 329073/32, 2982188/25, 10680124/25],
    ![22791/25, 182791/25, 182091/2, 960596/3],
    ![86978/121, 792278/121, 3571208/49, 960596/3],
    ![86978/121, 792278/121, 3571208/49, 34079864/121],
    ![86978/121, 514465/81, 1156169/18, 218089],
    ![259130/441, 2379614/441, 449295/8, 218089],
    ![259130/441, 2379614/441, 449295/8, 13638807/64],
    ![259130/441, 614993/121, 2663502/49, 1240460/7],
    ![259130/441, 614993/121, 2663502/49, 8017191/50],
    ![689574/1681, 614993/121, 2663502/49, 8017191/50],
    ![689574/1681, 7673920/1681, 3305348/75, 8017191/50],
    ![689574/1681, 11219873/2738, 100759484/2601, 2205225/16],
    ![479479/1369, 11219873/2738, 100759484/2601, 2205225/16],
    ![930251/2738, 11219873/2738, 100759484/2601, 2205225/16],
    ![459746/1369, 11219873/2738, 100759484/2601, 2205225/16]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 3, 4, 0, 0, 4, 0, 0, 0, 0, 6, 0, 0, 6, 6, 0, 0, 7, 0, 0, 0, 0, 8, 0, 0, 8, 8, 0, 0, 0, 11, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 5 41 643189 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 4732, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1684⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free6_0
    · exact Koala6971.Band2327.MainFree.free13_0
    · exact Koala6971.Band2327.MainFree.free18_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free31_0
    · exact Koala6971.Band2327.MainFree.free39_0
    · exact Koala6971.Band2327.MainFree.free46_0
    · exact Koala6971.Band2327.MainFree.free55_0
    · exact Koala6971.Band2327.MainFree.free53_0
    · exact Koala6971.Band2327.MainFree.free74_1
    · exact Koala6971.Band2327.MainFree.free98_0
    · exact Koala6971.Band2327.MainFree.free91_0
    · exact Koala6971.Band2327.MainFree.free138_0
    · exact Koala6971.Band2327.MainFree.free118_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free131_0
    · exact Koala6971.Band2327.MainFree.free153_0
    · exact Koala6971.Band2327.MainFree.free216_0
    · exact Koala6971.Band2327.MainFree.free183_0
    · exact Koala6971.Band2327.MainFree.free174_0
    · exact Koala6971.Band2327.MainFree.free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨13769569641326105796418551/26484998522825834688544768, 650369/723181, [294270564, 293941920, 293941922, 293941928, 293941924, 293941924, 293941924, 220000000, 187124487, 187124478, 147276174, 124749658, 90899666, 124749658, 61759568, 57531987, 85270167, 85828385, 113090307, 199434774, 226585402], [1219277, 1220958, 1220957, 1220957, 1220957, 1220957, 1220957, 1694355, 2025175, 2025175, 2611399, 3129815, 4368681, 3129815, 6514533, 7012254, 4667668, 4634531, 3469723, 1876773, 1640227], ![120276063089640, 1614771756308, 237327381060, 5554524920], 158912062737716871⟩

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
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 18 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 19 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.RepricedHelperCases2

namespace Koala6971.Band2327.MainCases.HigherHelperCases17
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases17.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree28_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree83_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree122_0, Koala6971.Band2327.MainFree.bankfree159_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree230_0, Koala6971.Band2327.MainFree.bankfree172_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1767
    historyValues := [![14998, 164513, 759411, 3668271],
    ![24861/2, 247333/2, 2255731/4, 2569609],
    ![6218, 59449, 2255731/4, 10237689/4],
    ![29433/8, 578493/16, 291022, 1262998],
    ![62542/25, 625736/25, 412255/2, 4044121/4],
    ![17323/9, 220847/12, 2980329/16, 6312933/8],
    ![36739/32, 189941/16, 1209338/9, 15483039/25],
    ![86206/121, 883473/121, 3999084/49, 17957610/49],
    ![86206/121, 883473/121, 3999084/49, 17957610/49],
    ![63754/121, 2988634/441, 68816, 17957610/49],
    ![63754/121, 2988634/441, 68816, 8540664/25],
    ![63754/121, 701773/121, 972681/16, 13271449/64],
    ![82583/200, 701773/121, 972681/16, 13271449/64],
    ![82583/200, 1063503/200, 48984, 37785033/196],
    ![82583/200, 6333452/1323, 5320950/121, 1428255/8],
    ![481736/1323, 6333452/1323, 5320950/121, 1428255/8],
    ![481736/1323, 1422995/306, 108815945/2592, 72992645/432],
    ![1876266/5329, 1422995/306, 108815945/2592, 72992645/432],
    ![1835316/5329, 1422995/306, 108815945/2592, 72992645/432]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 7 1 900465 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6171, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1767⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free28_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free83_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free122_0
    · exact Koala6971.Band2327.MainFree.free159_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free230_0
    · exact Koala6971.Band2327.MainFree.free172_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨31549579355147112279386739/58371422850171723463000064, 355143/379579, [320689354, 320393929, 320393930, 320393931, 320393934, 320393933, 320393933, 147237738, 147237738, 147237738, 147237738, 70138104, 70138104, 84459135, 83429736, 126046121, 102418719, 132852006, 235870179], [1084164, 1085674, 1085674, 1085674, 1085674, 1085674, 1085674, 2612038, 2612038, 2612038, 2612038, 5713457, 5713457, 4715813, 4776920, 3093584, 3851439, 2925800, 1563912], ![125204608416780, 1604753435676, 214278405700, 5259092800], 176546375933857813⟩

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
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases17

namespace Koala6971.Band2327.MainCases.HigherHelperCases18
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases18.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree28_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree83_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree122_0, Koala6971.Band2327.MainFree.bankfree159_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree230_0, Koala6971.Band2327.MainFree.bankfree172_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1768
    historyValues := [![14998, 164360, 758544, 3659856],
    ![24861/2, 246415/2, 561829, 2569609],
    ![6218, 177650/3, 561829, 2538270],
    ![29433/8, 144075/4, 869768/3, 1252560],
    ![62542/25, 124678/5, 412255/2, 4044121/4],
    ![17323/9, 54995/3, 185547, 782595],
    ![36739/32, 378505/32, 1209338/9, 3071016/5],
    ![86206/121, 880260/121, 3984600/49, 17809200/49],
    ![86206/121, 880260/121, 3984600/49, 17809200/49],
    ![63754/121, 425680/63, 3370412/49, 17809200/49],
    ![63754/121, 425680/63, 3370412/49, 1694016/5],
    ![63754/121, 698713/121, 972681/16, 13271449/64],
    ![82583/200, 698713/121, 972681/16, 13271449/64],
    ![82583/200, 211803/40, 48984, 37491129/196],
    ![82583/200, 6307340/1323, 10637565/242, 21423825/121],
    ![481736/1323, 6307340/1323, 10637565/242, 21423825/121],
    ![481736/1323, 708550/153, 3386545/81, 3016225/18],
    ![1876266/5329, 708550/153, 3386545/81, 3016225/18],
    ![1835316/5329, 708550/153, 3386545/81, 3016225/18]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 7 2 900465 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6120, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1768⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free28_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free83_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free122_0
    · exact Koala6971.Band2327.MainFree.free159_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free230_0
    · exact Koala6971.Band2327.MainFree.free172_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨15720868505108992608401457/29120391777499537821663232, 177359/189577, [319684960, 319409231, 319409234, 319409235, 319409234, 319409236, 319409235, 154901291, 154901291, 154901291, 154901291, 69984932, 69984932, 84251730, 83340174, 125711149, 102132545, 132565831, 235651877], [1089300, 1090710, 1090710, 1090710, 1090710, 1090710, 1090710, 2484658, 2484658, 2484658, 2484658, 5725627, 5725627, 4728125, 4782237, 3102945, 3863514, 2932072, 1565706], ![125088729349140, 1604988822988, 213708953300, 5275006500], 175942684659472028⟩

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
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases18

namespace Koala6971.Band2327.MainCases.HigherHelperCases19
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases19.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree28_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree83_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree122_0, Koala6971.Band2327.MainFree.bankfree159_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree158_0, Koala6971.Band2327.MainFree.bankfree230_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1769
    historyValues := [![14998, 164063, 756861, 3643521],
    ![24861/2, 244633/2, 2230981/4, 2569609],
    ![6218, 176297/3, 2230981/4, 9988839/4],
    ![29433/8, 572043/16, 863366/3, 1232298],
    ![62542/25, 618836/25, 412255/2, 4044121/4],
    ![17323/9, 218297/12, 2946279/16, 6159483/8],
    ![36739/32, 46979/4, 1209338/9, 15106689/25],
    ![86206/121, 874023/121, 565212/7, 17521110/49],
    ![86206/121, 874023/121, 565212/7, 17521110/49],
    ![63754/121, 2962534/441, 957445/14, 17521110/49],
    ![63754/121, 2962534/441, 957445/14, 8333064/25],
    ![63754/121, 692773/121, 972681/16, 13271449/64],
    ![82583/200, 692773/121, 972681/16, 13271449/64],
    ![82583/200, 1050303/200, 48984, 37491129/196],
    ![82583/200, 6256652/1323, 5276460/121, 168618105/968],
    ![481736/1323, 6256652/1323, 5276460/121, 168618105/968],
    ![481736/1323, 23896165/5202, 107502695/2592, 7913155/48],
    ![1835316/5329, 23896165/5202, 107502695/2592, 7913155/48]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 7 4 900465 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 6021, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1769⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free28_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free83_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free122_0
    · exact Koala6971.Band2327.MainFree.free159_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free158_0
    · exact Koala6971.Band2327.MainFree.free230_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨499656659395899176666938581/927720792373071773696000000, 707753/756625, [317735254, 317459524, 317459523, 317459527, 317459531, 317459528, 317459527, 147055704, 147055704, 147070971, 147070962, 74439385, 75521512, 83849120, 82845020, 124525409, 134174499, 235228115], [1099272, 1100682, 1100682, 1100682, 1100682, 1100682, 1100682, 2615063, 2615063, 2614809, 2614810, 5371703, 5293635, 4752025, 4811630, 3136082, 2896813, 1569189], ![124863788004300, 1605446034640, 211705303500, 5331339400], 174866422589748898⟩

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
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases19

namespace Koala6971.Band2327.MainCases.HigherHelperCases20
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases20.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree33_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree42_1, Koala6971.Band2327.MainFree.bankfree52_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree83_1, Koala6971.Band2327.MainFree.bankfree83_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree124_0, Koala6971.Band2327.MainFree.bankfree159_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree187_0, Koala6971.Band2327.MainFree.bankfree230_0, Koala6971.Band2327.MainFree.bankfree172_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1770
    historyValues := [![15027, 163252, 752548, 3592342],
    ![24861/2, 240259/2, 1095443/2, 2569609],
    ![6218, 172976/3, 1095443/2, 4792851/2],
    ![29433/8, 280797/8, 847652/3, 1182564],
    ![65616/25, 598304/25, 203904, 891136],
    ![17323/9, 107083/6, 1445559/8, 2955447/4],
    ![36739/32, 369271/32, 3329446/25, 14497002/25],
    ![86206/121, 858714/121, 3887472/49, 16813980/49],
    ![86206/121, 858714/121, 3887472/49, 16813980/49],
    ![63754/121, 2920252/441, 3303551/49, 16813980/49],
    ![63754/121, 2920252/441, 3303551/49, 7996752/25],
    ![63754/121, 678193/121, 2948924/49, 13271449/64],
    ![41419/100, 678193/121, 2948924/49, 13271449/64],
    ![41419/100, 1028919/200, 48984, 37491129/196],
    ![41419/100, 6132236/1323, 10345155/242, 80906445/484],
    ![1969478/5329, 6132236/1323, 10345155/242, 80906445/484],
    ![1969478/5329, 11709335/2601, 52687615/1296, 820129320/5041],
    ![1876266/5329, 11709335/2601, 52687615/1296, 820129320/5041],
    ![1835316/5329, 11709335/2601, 52687615/1296, 820129320/5041]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 8, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 35, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 7 9 900465 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5778, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1770⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free33_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free42_1
    · exact Koala6971.Band2327.MainFree.free52_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free83_1
    · exact Koala6971.Band2327.MainFree.free83_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free124_0
    · exact Koala6971.Band2327.MainFree.free159_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free187_0
    · exact Koala6971.Band2327.MainFree.free230_0
    · exact Koala6971.Band2327.MainFree.free172_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨245605339952164774559563039/458607894577941540795056128, 703457/752329, [313036870, 312780459, 312780458, 312780463, 312780460, 312780462, 312780460, 145516653, 145516653, 145648650, 145648641, 69998704, 69998704, 82905097, 87396348, 122892878, 100705701, 130646781, 234187971], [1123301, 1124612, 1124612, 1124612, 1124612, 1124612, 1124612, 2648212, 2648212, 2645318, 2645319, 5724533, 5724533, 4808064, 4545291, 3181704, 3923716, 2974135, 1577738], ![124311658766220, 1606568181924, 210769173900, 5408896800], 171813389199862924⟩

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
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases20

namespace Koala6971.Band2327.MainCases.HigherHelperCases21
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases21.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree10_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree33_0, Koala6971.Band2327.MainFree.bankfree42_0, Koala6971.Band2327.MainFree.bankfree55_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree89_1, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree124_0, Koala6971.Band2327.MainFree.bankfree147_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree211_0, Koala6971.Band2327.MainFree.bankfree187_0, Koala6971.Band2327.MainFree.bankfree172_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1771
    historyValues := [![15818, 162017, 745303, 3333206],
    ![24861/2, 234427/2, 1068713/2, 2569609],
    ![6218, 168548/3, 1068713/2, 4524093/2],
    ![29433/8, 273831/8, 826700/3, 1116252],
    ![65616/25, 582752/25, 203904, 891136],
    ![73478/49, 665116/49, 2997374/25, 4752400/9],
    ![22791/25, 389769/50, 182091/2, 369054],
    ![22791/25, 389769/50, 84508, 326041],
    ![53313/64, 389769/50, 9427252/121, 326041],
    ![83994/121, 658753/121, 2862416/49, 9934461/49],
    ![66872/121, 658753/121, 2862416/49, 9934461/49],
    ![66872/121, 658753/121, 2862416/49, 20412324/121],
    ![41419/100, 658753/121, 2862416/49, 20412324/121],
    ![41419/100, 1002639/200, 341214/7, 20412324/121],
    ![41419/100, 5966348/1323, 915285/22, 87142225/529],
    ![41419/100, 23655380/5329, 106498000/2601, 40984083/250],
    ![1969478/5329, 23655380/5329, 106498000/2601, 40984083/250],
    ![1876266/5329, 23655380/5329, 106498000/2601, 40984083/250],
    ![1835316/5329, 23655380/5329, 106498000/2601, 40984083/250]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 4, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 22, 22, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 7 16 900465 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5454, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1771⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free10_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free33_0
    · exact Koala6971.Band2327.MainFree.free42_0
    · exact Koala6971.Band2327.MainFree.free55_0
    · exact Koala6971.Band2327.MainFree.free72_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free89_1
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free124_0
    · exact Koala6971.Band2327.MainFree.free147_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free211_0
    · exact Koala6971.Band2327.MainFree.free187_0
    · exact Koala6971.Band2327.MainFree.free172_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨46880791567728254336874845/87465697463093362848956416, 1625068/1738541, [310507116, 310251672, 310251669, 310251675, 310251676, 310251675, 147136167, 147136160, 147136160, 71548375, 103417224, 65089973, 61869023, 81381369, 93577248, 93577248, 100787060, 130728140, 234243409], [1136238, 1137545, 1137545, 1137545, 1137545, 1137545, 2613726, 2613726, 2613726, 5601405, 3809310, 6173272, 6503317, 4898516, 4233698, 4233698, 3920284, 2972351, 1577283], ![124341086365380, 1606508717216, 210819068100, 5038100620], 169442350272074782⟩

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
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases21

namespace Koala6971.Band2327.MainCases.HigherHelperCases22
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.HigherHelperCases22.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree11_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree33_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree45_0, Koala6971.Band2327.MainFree.bankfree61_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree89_1, Koala6971.Band2327.MainFree.bankfree103_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree140_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree122_0, Koala6971.Band2327.MainFree.bankfree159_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree172_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1772
    historyValues := [![15754, 159837, 730582, 3287780],
    ![12581, 454673/4, 521400, 2496400],
    ![6218, 488219/9, 521400, 8343111/4],
    ![29433/8, 529387/16, 2397650/9, 3087806/3],
    ![65616/25, 562352/25, 203904, 891136],
    ![17323/9, 201433/12, 2721095/16, 5144667/8],
    ![38747/32, 682243/64, 614762/5, 11702483/25],
    ![96462/121, 789199/121, 3551588/49, 12783718/49],
    ![96462/121, 789199/121, 3551588/49, 12783718/49],
    ![96462/121, 789199/121, 3551588/49, 12783718/49],
    ![66872/121, 287624/49, 2924286/49, 12783718/49],
    ![66872/121, 287624/49, 2924286/49, 11512449/49],
    ![66872/121, 633253/121, 2748941/49, 18320647/98],
    ![66872/121, 633253/121, 2748941/49, 18320647/98],
    ![66872/121, 633253/121, 2748941/49, 20412324/121],
    ![82583/200, 633253/121, 2748941/49, 20412324/121],
    ![82583/200, 963007/200, 34678768/729, 20412324/121],
    ![82583/200, 5748748/1323, 21283800/529, 281674290/1849],
    ![1876266/5329, 5748748/1323, 21283800/529, 281674290/1849],
    ![1835316/5329, 5748748/1323, 21283800/529, 281674290/1849]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 23, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 7 26 900465 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 5029, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1772⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free11_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free33_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free45_0
    · exact Koala6971.Band2327.MainFree.free61_0
    · exact Koala6971.Band2327.MainFree.free72_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free89_1
    · exact Koala6971.Band2327.MainFree.free103_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free140_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free122_0
    · exact Koala6971.Band2327.MainFree.free159_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free172_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨2069602058200270884589228075/3888327107591471668849016832, 18434123/19715643, [299647680, 299366678, 299366678, 299366681, 299366682, 299366683, 299366681, 107111453, 101254559, 98605925, 102371117, 102204296, 103691739, 103691739, 64599118, 67236324, 94029996, 109067791, 129486978, 233295626], [1191777, 1193214, 1193214, 1193214, 1193214, 1193214, 1193214, 3677213, 3900559, 4012312, 3853448, 3860486, 3797727, 3797727, 6223569, 5973239, 4210874, 3609320, 2999556, 1585073], ![123837984193320, 1607531285644, 209966063400, 4295091480], 163347438336073938⟩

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
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 16 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.HigherHelperCases22

namespace Koala6971.Band2327.MainCases.MarkedExitCandidates1
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.MarkedExitCandidates1.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree11_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree33_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree45_0, Koala6971.Band2327.MainFree.bankfree55_0, Koala6971.Band2327.MainFree.bankfree72_0, Koala6971.Band2327.MainFree.bankfree65_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree168_0, Koala6971.Band2327.MainFree.bankfree136_0, Koala6971.Band2327.MainFree.bankfree159_0, Koala6971.Band2327.MainFree.bankfree199_0, Koala6971.Band2327.MainFree.bankfree167_0, Koala6971.Band2327.MainFree.bankfree230_0, Koala6971.Band2327.MainFree.bankfree172_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1766
    historyValues := [![15982, 158710, 726695, 3173867],
    ![12581, 219511/2, 521400, 2496400],
    ![6218, 470876/9, 521400, 3820677/2],
    ![29433/8, 255599/8, 2315588/9, 2828084/3],
    ![65616/25, 542048/25, 203904, 891136],
    ![17323/9, 97121/6, 1312537/8, 2355969/4],
    ![38747/32, 164533/16, 2966368/25, 10718162/25],
    ![22791/25, 361361/50, 1628893/18, 935018/3],
    ![22791/25, 361361/50, 84508, 935018/3],
    ![53313/64, 361361/50, 8831956/121, 935018/3],
    ![83994/121, 607873/121, 2636000/49, 171221],
    ![83994/121, 607873/121, 2636000/49, 15607431/100],
    ![86507/200, 607873/121, 2636000/49, 15607431/100],
    ![86507/200, 925783/200, 33352240/729, 15607431/100],
    ![86507/200, 5532172/1323, 21283800/529, 438745/3],
    ![505124/1323, 5532172/1323, 21283800/529, 438745/3],
    ![505124/1323, 10557845/2601, 12426847/324, 50367409/361],
    ![1876266/5329, 10557845/2601, 12426847/324, 50367409/361],
    ![1835316/5329, 10557845/2601, 12426847/324, 50367409/361]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 8, 8, 0, 0, 0, 11, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 24, 3, 0, 0, 0, 0, 4, 35, 37, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 6 41 771827 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 4606, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1766⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free11_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free33_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free45_0
    · exact Koala6971.Band2327.MainFree.free55_0
    · exact Koala6971.Band2327.MainFree.free72_0
    · exact Koala6971.Band2327.MainFree.free65_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free168_0
    · exact Koala6971.Band2327.MainFree.free136_0
    · exact Koala6971.Band2327.MainFree.free159_0
    · exact Koala6971.Band2327.MainFree.free199_0
    · exact Koala6971.Band2327.MainFree.free167_0
    · exact Koala6971.Band2327.MainFree.free230_0
    · exact Koala6971.Band2327.MainFree.free172_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨6074146828492302812829579241/11545700073555176676283908096, 27573289/29421873, [292694662, 292453087, 292453094, 292453087, 292453094, 292453093, 292453094, 127648162, 127648153, 127648158, 97484361, 61467701, 56647425, 75338864, 72880497, 118347785, 97206985, 126044726, 230664508], [1227336, 1228572, 1228572, 1228572, 1228572, 1228572, 1228572, 3048813, 3048814, 3048814, 4059634, 6548119, 7125836, 5306246, 5495563, 3308721, 4071337, 3093623, 1606699], ![122441334136560, 1610370207452, 207598057200, 5624825700], 159030756394912577⟩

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
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 18 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 19 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.MarkedExitCandidates1

namespace Koala6971.Band2327.MainCases.MarkedExitCandidates2
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Lower6960
open _root_.Research6969

def plan : Plan :=
  { Plan.fromStock _root_.Lower6960.Prefix6969MainCases.MarkedExitCandidates2.plan with
    bank := fun i => ![Koala6971.Band2327.MainFree.bankfree3_0, Koala6971.Band2327.MainFree.bankfree11_0, Koala6971.Band2327.MainFree.bankfree19_0, Koala6971.Band2327.MainFree.bankfree24_0, Koala6971.Band2327.MainFree.bankfree37_0, Koala6971.Band2327.MainFree.bankfree50_0, Koala6971.Band2327.MainFree.bankfree63_0, Koala6971.Band2327.MainFree.bankfree89_0, Koala6971.Band2327.MainFree.bankfree123_0, Koala6971.Band2327.MainFree.bankfree167_0, Koala6971.Band2327.MainFree.bankfree215_0, Koala6971.Band2327.MainFree.bankfree171_0] i
    head := Koala6971.Band2327.MainHeads.src1773
    historyValues := [![16003, 159046, 727327, 3211809],
    ![12581, 434841/4, 521400, 2496400],
    ![6218, 466243/9, 521400, 7453887/4],
    ![29433/8, 506339/16, 2293666/9, 2758702/3],
    ![17323/9, 64107/4, 2599423/16, 4596339/8],
    ![81850/81, 76250/9, 3100789/36, 6007401/16],
    ![81850/81, 76250/9, 3100789/36, 8462281/25],
    ![250848/361, 2102392/361, 441664/7, 2107217/9],
    ![83994/121, 601093/121, 2605829/49, 16367999/98],
    ![505124/1323, 601093/121, 2605829/49, 16367999/98],
    ![505124/1323, 21655410/5329, 97480761/2500, 6591231/49],
    ![1835316/5329, 21655410/5329, 97480761/2500, 6591231/49]] }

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
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 4, 0, 0, 6, 7, 0, 0, 8, 8, 3, 0, 0, 0, 0, 3, 26, 27, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2326 (Band.near).last Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 7 41 900465 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 4493, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨_, Koala6971.Band2327.MainHeads.coversrc1773⟩⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.MainFree.free3_0
    · exact Koala6971.Band2327.MainFree.free11_0
    · exact Koala6971.Band2327.MainFree.free19_0
    · exact Koala6971.Band2327.MainFree.free24_0
    · exact Koala6971.Band2327.MainFree.free37_0
    · exact Koala6971.Band2327.MainFree.free50_0
    · exact Koala6971.Band2327.MainFree.free63_0
    · exact Koala6971.Band2327.MainFree.free89_0
    · exact Koala6971.Band2327.MainFree.free123_0
    · exact Koala6971.Band2327.MainFree.free167_0
    · exact Koala6971.Band2327.MainFree.free215_0
    · exact Koala6971.Band2327.MainFree.free171_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨5480491487269706269079384795/10495496578283952072431763456, 33026830/35628831, [291292761, 291072938, 291072943, 291072942, 291072944, 152076781, 152076790, 152076786, 90900467, 96226406, 132165213, 231253481], [1234506, 1235630, 1235630, 1235630, 1235630, 2531606, 2531606, 2531606, 4368641, 4112710, 2940853, 1601858], ![122753972784420, 1609734695164, 208128132900, 4894124900], 160208533360267919⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 4 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.MainCases.MarkedExitCandidates2
