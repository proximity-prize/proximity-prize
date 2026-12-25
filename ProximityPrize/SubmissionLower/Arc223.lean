import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
theorem sail6_12_LM : Page .u6LinMix 12 6 10000 4014 60000 110 80003010909475172 := by
  refine run_page (i:=181) (x:=606413) (xs:=[
    ⟨196,607495⟩,
    ⟨241,619414⟩,
    ⟨316,652985⟩,
    ⟨422,712599⟩,
    ⟨558,799416⟩,
    ⟨724,915213⟩,
    ⟨920,1061694⟩,
    ⟨1146,1239967⟩,
    ⟨1403,1451238⟩,
    ⟨1690,1694533⟩,
    ⟨2007,1969352⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_12_LMblk0 : Coverage 12 6 10000 4014 60000 110 80003010909475172 1572852 2854632 :=
  agree (xs:=[
    ⟨9150,175,1791014,214289761735226⟩,
    ⟨9217,170,1914679,221093421812194⟩,
    ⟨9308,170,2009633,226485255490634⟩,
    ⟨9342,165,2108137,231846673309561⟩,
    ⟨9362,160,2197243,236736715387537⟩,
    ⟨9441,160,2284797,241651168521054⟩,
    ⟨9501,159,2366284,246232503731238⟩,
    ⟨9536,156,2452182,250936859905879⟩,
    ⟨9592,155,2532257,255446182113619⟩,
    ⟨9604,151,2614229,259926720260054⟩,
    ⟨9687,152,2693628,264418655335581⟩,
    ⟨9677,147,2774173,268803259733322⟩,
    ⟨9760,148,2854631,273338928761632⟩]) sail6_12_LM (by decide +kernel)
theorem sail6_12_LMblk13 : Coverage 12 6 10000 4014 60000 110 80003010909475172 2854632 3211759 :=
  agree (xs:=[
    ⟨9762,144,2937147,277837957361671⟩,
    ⟨9827,144,3017134,282346056143950⟩,
    ⟨9822,140,3097742,286762541779404⟩,
    ⟨9885,140,3177467,291236176230933⟩,
    ⟨9365,110,3211758,292661911471473⟩]) sail6_12_LM (by decide +kernel)
theorem sail6_12_LMPlan : ModePlan .u6LinMix 12 6 :=
  assemble sail6_12_LM (Coverage.join sail6_12_LMblk0 sail6_12_LMblk13)
end Aster71.Swell
end
