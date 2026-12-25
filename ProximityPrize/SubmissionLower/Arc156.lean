import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem sail7_16 : Page 16 7 6485 2695 24000 67 42144249974826225 := by
  refine run_page (i:=242) (x:=782974) (xs:=[
    ⟨247,783068⟩,
    ⟨261,784270⟩,
    ⟨284,788620⟩,
    ⟨317,798488⟩,
    ⟨359,815096⟩,
    ⟨410,839171⟩,
    ⟨470,871088⟩,
    ⟨540,911694⟩,
    ⟨619,960698⟩,
    ⟨707,1018339⟩,
    ⟨804,1084878⟩,
    ⟨911,1161295⟩,
    ⟨1027,1247139⟩,
    ⟨1153,1343357⟩,
    ⟨1287,1448540⟩,
    ⟨1431,1564319⟩,
    ⟨1584,1703690⟩,
    ⟨1747,1855611⟩,
    ⟨1919,2015989⟩,
    ⟨2100,2184816⟩,
    ⟨2290,2362082⟩,
    ⟨2490,2548715⟩,
    ⟨2699,2743777⟩,
    ⟨2917,2947263⟩,
    ⟨3144,3159172⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail7_16blk0 : Coverage 16 7 6485 2695 24000 67 42144249974826225 2097136 3697332 :=
  agree (xs:=[
    ⟨6049,96,2338399,49963404031806⟩,
    ⟨6097,94,2478775,51478386636998⟩,
    ⟨6122,91,2609632,52867957652531⟩,
    ⟨6185,91,2731812,54210482776291⟩,
    ⟨6217,89,2857010,55548287920418⟩,
    ⟨6245,87,2979788,56866466936943⟩,
    ⟨6268,85,3097904,58136024429560⟩,
    ⟨6326,85,3218234,59446566844136⟩,
    ⟨6346,83,3338468,60734598257675⟩,
    ⟨6382,82,3456648,62018683305930⟩,
    ⟨6418,81,3577711,63323892572765⟩,
    ⟨6431,79,3697331,64603895979662⟩]) sail7_16 (by decide +kernel)

theorem sail7_16blk12 : Coverage 16 7 6485 2695 24000 67 42144249974826225 3697332 4103684 :=
  agree (xs:=[
    ⟨6463,78,3817004,65901345753422⟩,
    ⟨6494,77,3937458,67203911932489⟩,
    ⟨6525,76,4061040,68533999978974⟩,
    ⟨6544,76,4103683,69017097496948⟩]) sail7_16 (by decide +kernel)

theorem sailPlan7_16 : Plan 16 7 :=
  assemble sail7_16 (Coverage.join sail7_16blk0 sail7_16blk12)

end Aster71.Swell
end
