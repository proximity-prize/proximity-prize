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
theorem sail10_13 : Page .std 13 10 7000 2622 31500 62 74595395147652180 := by
  refine run_page (i:=335) (x:=1078907) (xs:=[
    ⟨368,1081709⟩,
    ⟨468,1111195⟩,
    ⟨635,1191448⟩,
    ⟨868,1329808⟩,
    ⟨1168,1550536⟩,
    ⟨1535,1885950⟩,
    ⟨1969,2284951⟩,
    ⟨2469,2745893⟩,
    ⟨3036,3269324⟩,
    ⟨3669,3854122⟩,
    ⟨4370,4502020⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail10_13blk0 : Coverage 13 10 7000 2622 31500 62 74595395147652180 1703923 4019719 :=
  agree (xs:=[
    ⟨6168,78,2291612,66688058163780⟩,
    ⟨6222,73,2580369,69726437894601⟩,
    ⟨6277,71,2789663,72041191776903⟩,
    ⟨6331,70,2965329,73998205996557⟩,
    ⟨6375,69,3120524,75722372093757⟩,
    ⟨6392,67,3258305,77232440528747⟩,
    ⟨6441,67,3386880,78674658864372⟩,
    ⟨6467,66,3507379,80010134895973⟩,
    ⟨6489,65,3620716,81265600014165⟩,
    ⟨6507,64,3726560,82438813096238⟩,
    ⟨6544,64,3828128,83576390091121⟩,
    ⟨6557,63,3924926,84646820187273⟩,
    ⟨6591,63,4019718,85709809778040⟩]) sail10_13 (by decide +kernel)
theorem sail10_13blk13 : Coverage 13 10 7000 2622 31500 62 74595395147652180 4019719 4103914 :=
  agree (xs:=[
    ⟨6598,62,4103913,86640628676522⟩]) sail10_13 (by decide +kernel)
theorem sail10_13Plan : ModePlan .std 13 10 :=
  assemble sail10_13 (Coverage.join sail10_13blk0 sail10_13blk13)
end Aster71.Swell
end
