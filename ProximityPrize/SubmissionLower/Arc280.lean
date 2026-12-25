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
theorem sail9_6 : Page .std 6 9 7000 2577 31500 62 48026148493606339 := by
  refine run_page (i:=252) (x:=831369) (xs:=[
    ⟨281,834172⟩,
    ⟨371,863528⟩,
    ⟨520,939628⟩,
    ⟨729,1068793⟩,
    ⟨998,1255270⟩,
    ⟨1326,1508809⟩,
    ⟨1715,1867660⟩,
    ⟨2163,2281469⟩,
    ⟨2670,2750063⟩,
    ⟨3237,3274281⟩,
    ⟨3865,3855000⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_6blk0 : Coverage 6 9 7000 2577 31500 62 48026148493606339 786426 2676466 :=
  agree (xs:=[
    ⟨5911,91,1453101,51698405336450⟩,
    ⟨5986,86,1693154,54155472487532⟩,
    ⟨6053,84,1874753,56077859481009⟩,
    ⟨6103,82,2028557,57699773350985⟩,
    ⟨6154,81,2164849,59146152226465⟩,
    ⟨6184,79,2287066,60432859850718⟩,
    ⟨6221,78,2400184,61630992263018⟩,
    ⟨6268,78,2506339,62768000757519⟩,
    ⟨6281,76,2602794,63781115271931⟩,
    ⟨6100,62,2676465,64499579673409⟩]) sail9_6 (by decide +kernel)
theorem sail9_6Plan : ModePlan .std 6 9 :=
  assemble sail9_6 sail9_6blk0
end Aster71.Swell
end
