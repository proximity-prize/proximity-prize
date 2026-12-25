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
theorem sail8_10 : Page 10 8 5404 2000 16000 60 13329167326081769 := by
  refine run_page (i:=142) (x:=446017) (xs:=[
    ⟨163,448362⟩,
    ⟨226,470255⟩,
    ⟨330,524123⟩,
    ⟨476,614194⟩,
    ⟨664,743736⟩,
    ⟨893,914446⟩,
    ⟨1165,1128629⟩,
    ⟨1478,1384274⟩,
    ⟨1832,1693112⟩,
    ⟨2228,2041122⟩,
    ⟨2666,2426070⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_10blk0 : Coverage 10 8 5404 2000 16000 60 13329167326081769 1310710 3042076 :=
  agree (xs:=[
    ⟨4760,74,1852253,18628697552653⟩,
    ⟨4791,70,2037189,19298785346634⟩,
    ⟨4822,68,2177784,19830908171284⟩,
    ⟨4857,67,2302357,20305856483129⟩,
    ⟨4884,66,2409340,20715689902734⟩,
    ⟨4906,65,2506046,21084951931488⟩,
    ⟨4925,64,2597492,21432585027267⟩,
    ⟨4956,64,2682599,21761735567687⟩,
    ⟨4970,63,2764291,22071725057852⟩,
    ⟨4997,63,2839574,22362260099450⟩,
    ⟨5006,62,2910892,22634371179096⟩,
    ⟨5030,62,2978873,22896976239150⟩,
    ⟨5035,61,3042075,23136833926819⟩]) sail8_10 (by decide +kernel)
theorem sail8_10blk13 : Coverage 10 8 5404 2000 16000 60 13329167326081769 3042076 3212101 :=
  agree (xs:=[
    ⟨5039,60,3104423,23374106955565⟩,
    ⟨5059,60,3162931,23598941185005⟩,
    ⟨5076,60,3212100,23790786681307⟩]) sail8_10 (by decide +kernel)
theorem sailPlan8_10 : Plan 10 8 :=
  assemble sail8_10 (Coverage.join sail8_10blk0 sail8_10blk13)
end Aster71.Swell
end
