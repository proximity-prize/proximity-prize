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
theorem sail7_19 : Page 19 7 6485 2918 24000 67 51815563708596037 := by
  refine run_page (i:=222) (x:=687467) (xs:=[
    ⟨239,688505⟩,
    ⟨287,699432⟩,
    ⟨369,731986⟩,
    ⟨482,789618⟩,
    ⟨628,875043⟩,
    ⟨807,990117⟩,
    ⟨1018,1135923⟩,
    ⟨1262,1314394⟩,
    ⟨1538,1525362⟩,
    ⟨1846,1786784⟩,
    ⟨2187,2084201⟩,
    ⟨2560,2409624⟩,
    ⟨2966,2763904⟩,
    ⟨3404,3146156⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_19blk0 : Coverage 19 7 6485 2918 24000 67 51815563708596037 2490349 4639441 :=
  agree (xs:=[
    ⟨6403,96,2994833,67662168210286⟩,
    ⟨6432,89,3288946,71399153828233⟩,
    ⟨6528,87,3559433,75030101866789⟩,
    ⟨6570,83,3820405,78445571322872⟩,
    ⟨6621,80,4076007,81828443735815⟩,
    ⟨6663,77,4330682,85185349291354⟩,
    ⟨6749,76,4586836,88631450579969⟩,
    ⟨6720,74,4639440,89301384001596⟩]) sail7_19 (by decide +kernel)
theorem sailPlan7_19 : Plan 19 7 :=
  assemble sail7_19 sail7_19blk0
end Aster71.Swell
end
