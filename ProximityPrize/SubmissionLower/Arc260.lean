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
theorem sail8_6 : Page .std 6 8 7000 2589 31500 77 37237458196408697 := by
  refine run_page (i:=203) (x:=674929) (xs:=[
    ⟨229,677670⟩,
    ⟨310,705720⟩,
    ⟨444,776612⟩,
    ⟨632,895716⟩,
    ⟨874,1067113⟩,
    ⟨1169,1293641⟩,
    ⟨1518,1577754⟩,
    ⟨1921,1926897⟩,
    ⟨2377,2348541⟩,
    ⟨2888,2821112⟩,
    ⟨3452,3342740⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_6blk0 : Coverage 6 8 7000 2589 31500 77 37237458196408697 786426 2498035 :=
  agree (xs:=[
    ⟨5899,101,1285005,46281439194164⟩,
    ⟨5992,98,1492996,48504311555208⟩,
    ⟨6047,95,1643359,50099766618698⟩,
    ⟨6096,93,1772343,51476280207325⟩,
    ⟨6134,91,1885602,52684105762094⟩,
    ⟨6186,91,1986454,53782983888771⟩,
    ⟨6211,89,2081214,54786339521435⟩,
    ⟨6254,89,2166465,55716764284726⟩,
    ⟨6270,87,2249221,56589793530991⟩,
    ⟨6307,87,2324243,57407020254341⟩,
    ⟨6316,85,2398070,58187251090603⟩,
    ⟨6349,85,2466537,58929738041146⟩,
    ⟨6251,77,2498034,59246023532871⟩]) sail8_6 (by decide +kernel)
theorem sail8_6Plan : ModePlan .std 6 8 :=
  assemble sail8_6 sail8_6blk0
end Aster71.Swell
end
