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
theorem sail7_14 : Page 14 7 6485 2570 24000 67 30782256539250621 := by
  refine run_page (i:=187) (x:=586724) (xs:=[
    ⟨211,589021⟩,
    ⟨280,610875⟩,
    ⟨397,668273⟩,
    ⟨559,764320⟩,
    ⟨768,903306⟩,
    ⟨1024,1088294⟩,
    ⟨1326,1320104⟩,
    ⟨1674,1599676⟩,
    ⟨2069,1946674⟩,
    ⟨2511,2335048⟩,
    ⟨2998,2763018⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_14blk0 : Coverage 14 7 6485 2570 24000 67 30782256539250621 1834994 3488909 :=
  agree (xs:=[
    ⟨5976,97,2180214,43880645804851⟩,
    ⟨6012,93,2343348,45388225324782⟩,
    ⟨6055,91,2478726,46671708847706⟩,
    ⟨6087,89,2598310,47804727708146⟩,
    ⟨6127,88,2708239,48854309227557⟩,
    ⟨6148,86,2814661,49856748276548⟩,
    ⟨6181,85,2916416,50828046477922⟩,
    ⟨6212,84,3016366,51778309038378⟩,
    ⟨6241,83,3114447,52712723917802⟩,
    ⟨6267,82,3208441,53607231326944⟩,
    ⟨6292,81,3302551,54501060582542⟩,
    ⟨6335,81,3396129,55400945611985⟩,
    ⟨6338,79,3488908,56271303868266⟩]) sail7_14 (by decide +kernel)
theorem sail7_14blk13 : Coverage 14 7 6485 2570 24000 67 30782256539250621 3488909 3747451 :=
  agree (xs:=[
    ⟨6358,78,3578849,57131711265281⟩,
    ⟨6377,77,3668808,57983004583030⟩,
    ⟨6412,77,3747450,58754419022797⟩]) sail7_14 (by decide +kernel)
theorem sailPlan7_14 : Plan 14 7 :=
  assemble sail7_14 (Coverage.join sail7_14blk0 sail7_14blk13)
end Aster71.Swell
end
