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
theorem sail8_16 : Page .std 16 8 7000 2801 31500 77 62138011974820521 := by
  refine run_page (i:=270) (x:=881198) (xs:=[
    ⟨298,883687⟩,
    ⟨384,910002⟩,
    ⟨527,980280⟩,
    ⟨728,1101346⟩,
    ⟨985,1275726⟩,
    ⟨1300,1508552⟩,
    ⟨1672,1801731⟩,
    ⟨2102,2195763⟩,
    ⟨2588,2644860⟩,
    ⟨3132,3147748⟩,
    ⟨3734,3704375⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_16blk0 : Coverage 16 8 7000 2801 31500 77 62138011974820521 2097136 4132025 :=
  agree (xs:=[
    ⟨6477,92,2536995,69923251031078⟩,
    ⟨6520,88,2739354,72533403610779⟩,
    ⟨6571,86,2908014,74761431339287⟩,
    ⟨6610,84,3059421,76756515173757⟩,
    ⟨6640,82,3198776,78592399149849⟩,
    ⟨6684,81,3334107,80387582120205⟩,
    ⟨6723,80,3461764,82086548543293⟩,
    ⟨6760,79,3588153,83760331841330⟩,
    ⟨6772,77,3708822,85347762727200⟩,
    ⟨6824,77,3827776,86941808586918⟩,
    ⟨6873,77,3939867,88454802766084⟩,
    ⟨6918,77,4042808,89853442511796⟩,
    ⟨6957,77,4132024,91072560764772⟩]) sail8_16 (by decide +kernel)
theorem sail8_16blk13 : Coverage 16 8 7000 2801 31500 77 62138011974820521 4132025 4282345 :=
  agree (xs:=[
    ⟨6990,77,4207514,92117150471647⟩,
    ⟨7016,77,4266991,92943709624443⟩,
    ⟨7023,77,4282344,93166723552217⟩]) sail8_16 (by decide +kernel)
theorem sail8_16Plan : ModePlan .std 16 8 :=
  assemble sail8_16 (Coverage.join sail8_16blk0 sail8_16blk13)
end Aster71.Swell
end
