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
theorem sail9_16 : Page .std 16 9 7000 2669 31500 62 69187955764672465 := by
  refine run_page (i:=317) (x:=1022837) (xs:=[
    ⟨347,1025288⟩,
    ⟨438,1051469⟩,
    ⟨591,1123949⟩,
    ⟨804,1249192⟩,
    ⟨1078,1431549⟩,
    ⟨1413,1726852⟩,
    ⟨1809,2090895⟩,
    ⟨2266,2512181⟩,
    ⟨2784,2990370⟩,
    ⟨3363,3525275⟩,
    ⟨4003,4116791⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_16blk0 : Coverage 16 9 7000 2669 31500 62 69187955764672465 2097136 4067028 :=
  agree (xs:=[
    ⟨6354,81,2616031,68477192147755⟩,
    ⟨6401,78,2823327,70837762309413⟩,
    ⟨6422,75,2985947,72690903306775⟩,
    ⟨6483,75,3129161,74383314775020⟩,
    ⟨6501,73,3258416,75869564694891⟩,
    ⟨6531,72,3377028,77249803432013⟩,
    ⟨6558,71,3491501,78578575278032⟩,
    ⟨6601,71,3598063,79834021809457⟩,
    ⟨6622,70,3702183,81039267262230⟩,
    ⟨6639,69,3799081,82168843256096⟩,
    ⟨6653,68,3891030,83239726917170⟩,
    ⟨6710,69,3980061,84300230953734⟩,
    ⟨6698,67,4067027,85292711891142⟩]) sail9_16 (by decide +kernel)
theorem sail9_16blk13 : Coverage 16 9 7000 2669 31500 62 69187955764672465 4067028 4460776 :=
  agree (xs:=[
    ⟨6731,67,4153618,86309180616890⟩,
    ⟨6739,66,4237625,87282714199849⟩,
    ⟨6745,65,4318770,88225436901868⟩,
    ⟨6775,65,4399875,89174983118368⟩,
    ⟨6722,62,4460775,89873948093780⟩]) sail9_16 (by decide +kernel)
theorem sail9_16Plan : ModePlan .std 16 9 :=
  assemble sail9_16 (Coverage.join sail9_16blk0 sail9_16blk13)
end Aster71.Swell
end
