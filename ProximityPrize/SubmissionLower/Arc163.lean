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

theorem sail7_18 : Page 18 7 6485 2839 24000 67 52617966554439637 := by
  refine run_page (i:=263) (x:=848723) (xs:=[
    ⟨268,848798⟩,
    ⟨283,850006⟩,
    ⟨307,854384⟩,
    ⟨342,864587⟩,
    ⟨385,881239⟩,
    ⟨439,906305⟩,
    ⟨503,939947⟩,
    ⟨576,981892⟩,
    ⟨659,1032941⟩,
    ⟨751,1092736⟩,
    ⟨854,1162894⟩,
    ⟨966,1242362⟩,
    ⟨1088,1332086⟩,
    ⟨1220,1432292⟩,
    ⟨1361,1542358⟩,
    ⟨1512,1675308⟩,
    ⟨1673,1825199⟩,
    ⟨1844,1984510⟩,
    ⟨2025,2153224⟩,
    ⟨2215,2330398⟩,
    ⟨2415,2516953⟩,
    ⟨2625,2712882⟩,
    ⟨2844,2917246⟩,
    ⟨3073,3130973⟩,
    ⟨3312,3354060⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail7_18blk0 : Coverage 18 7 6485 2839 24000 67 52617966554439637 2359278 4460526 :=
  agree (xs:=[
    ⟨6261,97,2702701,60165432776283⟩,
    ⟨6294,92,2913864,62693316040495⟩,
    ⟨6359,90,3106389,65084672285846⟩,
    ⟨6399,87,3295004,67394839401004⟩,
    ⟨6451,85,3480615,69690792738209⟩,
    ⟨6499,83,3666569,71989775024783⟩,
    ⟨6543,81,3852891,74291784556172⟩,
    ⟨6561,78,4041654,76596819618237⟩,
    ⟨6621,77,4231324,78962445725378⟩,
    ⟨6655,75,4423741,81333541752775⟩,
    ⟨6671,75,4460525,81804433129465⟩]) sail7_18 (by decide +kernel)

theorem sailPlan7_18 : Plan 18 7 :=
  assemble sail7_18 sail7_18blk0

end Aster71.Swell
end
