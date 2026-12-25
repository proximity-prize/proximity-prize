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
theorem sail8_13 : Page 13 8 5404 2074 16000 60 15873497164368628 := by
  refine run_page (i:=153) (x:=476566) (xs:=[
    ⟨167,477514⟩,
    ⟨207,487686⟩,
    ⟨273,515826⟩,
    ⟨367,566185⟩,
    ⟨487,639331⟩,
    ⟨633,736718⟩,
    ⟨806,860366⟩,
    ⟨1006,1011099⟩,
    ⟨1233,1189095⟩,
    ⟨1486,1393280⟩,
    ⟨1766,1635722⟩,
    ⟨2073,1903643⟩,
    ⟨2406,2194283⟩,
    ⟨2765,2507637⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_13blk0 : Coverage 13 8 5404 2074 16000 60 15873497164368628 1703923 3560542 :=
  agree (xs:=[
    ⟨4873,72,2185257,21348877632119⟩,
    ⟨4914,69,2385456,22171602507371⟩,
    ⟨4945,67,2538357,22810506738018⟩,
    ⟨4983,66,2678155,23398910489746⟩,
    ⟨5012,65,2797856,23905177667121⟩,
    ⟨5037,64,2910260,24378433133197⟩,
    ⟨5059,63,3017811,24829485649511⟩,
    ⟨5078,62,3120280,25260233904878⟩,
    ⟨5112,62,3216581,25670439207047⟩,
    ⟨5126,61,3309518,26061487040123⟩,
    ⟨5137,60,3396727,26428135807481⟩,
    ⟨5166,60,3481559,26789444289127⟩,
    ⟨5193,60,3560541,27127685590889⟩]) sail8_13 (by decide +kernel)
theorem sail8_13blk13 : Coverage 13 8 5404 2074 16000 60 15873497164368628 3560542 3747241 :=
  agree (xs:=[
    ⟨5218,60,3633672,27442441508716⟩,
    ⟨5240,60,3698027,27720658797167⟩,
    ⟨5257,60,3747240,27937589177980⟩]) sail8_13 (by decide +kernel)
theorem sailPlan8_13 : Plan 13 8 :=
  assemble sail8_13 (Coverage.join sail8_13blk0 sail8_13blk13)
end Aster71.Swell
end
