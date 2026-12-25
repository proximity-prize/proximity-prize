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

theorem sail5_14 : Page 14 5 23898 10800 159084 354 3275541032126513593 := by
  refine run_page (i:=497) (x:=1676234) (xs:=[
    ⟨504,1676314⟩,
    ⟨525,1677631⟩,
    ⟨560,1682822⟩,
    ⟨609,1694847⟩,
    ⟨671,1715685⟩,
    ⟨748,1747518⟩,
    ⟨838,1790376⟩,
    ⟨942,1845112⟩,
    ⟨1060,1912045⟩,
    ⟨1192,1991465⟩,
    ⟨1338,2083691⟩,
    ⟨1498,2189077⟩,
    ⟨1672,2307998⟩,
    ⟨1860,2440825⟩,
    ⟨2061,2587164⟩,
    ⟨2277,2748771⟩,
    ⟨2506,2924394⟩,
    ⟨2749,3114952⟩,
    ⟨3006,3320567⟩,
    ⟨3277,3541299⟩,
    ⟨3562,3777163⟩,
    ⟨3861,4028128⟩,
    ⟨4174,4294136⟩,
    ⟨4500,4574240⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel

theorem sail5_14blk0 : Coverage 14 5 23898 10800 159084 354 3275541032126513593 1834994 3390000 :=
  agree (xs:=[
    ⟨22923,491,1902837,8432140514407413⟩,
    ⟨23132,493,1970427,8603511707113715⟩,
    ⟨23228,474,2087198,8886594879620294⟩,
    ⟨23553,476,2199814,9173396243635772⟩,
    ⟨23698,460,2333926,9499586414054356⟩,
    ⟨23835,444,2474474,9842664978233845⟩,
    ⟨23967,429,2617216,10192499726115677⟩,
    ⟨24094,415,2761359,10546680368386555⟩,
    ⟨24511,419,2911756,10927807087841880⟩,
    ⟨24653,406,3068523,11311701462202972⟩,
    ⟨24803,394,3230937,11710494178679681⟩,
    ⟨24924,382,3389999,12100606032871170⟩]) sail5_14 (by decide +kernel)

theorem sailPlan5_14 : Plan 14 5 :=
  assemble sail5_14 sail5_14blk0

end Aster71.Swell
end
