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

theorem sail8_21 : Page 21 8 5404 2415 16000 60 35537380786222351 := by
  refine run_page (i:=256) (x:=810117) (xs:=[
    ⟨261,810200⟩,
    ⟨275,811323⟩,
    ⟨299,815682⟩,
    ⟨332,825257⟩,
    ⟨375,841866⟩,
    ⟨427,866014⟩,
    ⟨489,898638⟩,
    ⟨560,939527⟩,
    ⟨641,989527⟩,
    ⟨731,1048301⟩,
    ⟨830,1116087⟩,
    ⟨939,1193846⟩,
    ⟨1058,1281859⟩,
    ⟨1186,1379578⟩,
    ⟨1324,1499819⟩,
    ⟨1471,1636444⟩,
    ⟨1627,1781590⟩,
    ⟨1793,1936164⟩,
    ⟨1969,2100150⟩,
    ⟨2153,2271668⟩,
    ⟨2348,2453506⟩,
    ⟨2552,2643790⟩,
    ⟨2765,2842513⟩,
    ⟨2988,3050603⟩,
    ⟨3220,3267122⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail8_21blk0 : Coverage 21 8 5404 2415 16000 60 35537380786222351 2752491 5174210 :=
  agree (xs:=[
    ⟨5287,71,3255483,35624784242683⟩,
    ⟨5304,66,3547234,37373388626463⟩,
    ⟨5363,64,3819788,39089257700246⟩,
    ⟨5412,62,4081326,40733215775630⟩,
    ⟨5455,60,4342464,42370209316246⟩,
    ⟨5538,60,4585234,43951800207454⟩,
    ⟨5609,60,4792904,45324508814600⟩,
    ⟨5666,60,4959626,46438731397066⟩,
    ⟨5708,60,5082473,47272254977009⟩,
    ⟨5739,60,5173146,47890625255351⟩,
    ⟨5740,60,5174209,47910616529742⟩]) sail8_21 (by decide +kernel)

theorem sailPlan8_21 : Plan 21 8 :=
  assemble sail8_21 sail8_21blk0

end Aster71.Swell
end
