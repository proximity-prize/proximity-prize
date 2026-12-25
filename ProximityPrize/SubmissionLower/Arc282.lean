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
theorem sail9_8 : Page .std 8 9 7000 2612 31500 62 52319437023363837 := by
  refine run_page (i:=260) (x:=854519) (xs:=[
    ⟨290,857423⟩,
    ⟨380,886492⟩,
    ⟨532,963629⟩,
    ⟨743,1093546⟩,
    ⟨1015,1281517⟩,
    ⟨1348,1544083⟩,
    ⟨1741,1906515⟩,
    ⟨2194,2324870⟩,
    ⟨2708,2799884⟩,
    ⟨3283,3331463⟩,
    ⟨3918,3918629⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_8blk0 : Coverage 8 9 7000 2612 31500 62 52319437023363837 1048568 3033328 :=
  agree (xs:=[
    ⟨6014,91,1655715,55253095639142⟩,
    ⟨6073,85,1896946,57751568103477⟩,
    ⟨6137,83,2079187,59750301225714⟩,
    ⟨6184,81,2233325,61433833113106⟩,
    ⟨6233,80,2369422,62933356314321⟩,
    ⟨6260,78,2491589,64265564566742⟩,
    ⟨6297,77,2608780,65550627808567⟩,
    ⟨6344,77,2716296,66748545232064⟩,
    ⟨6372,76,2817071,67853183247922⟩,
    ⟨6380,74,2912489,68891018406188⟩,
    ⟨6419,74,3005273,69918502513191⟩,
    ⟨6224,62,3033327,70156579353764⟩]) sail9_8 (by decide +kernel)
theorem sail9_8Plan : ModePlan .std 8 9 :=
  assemble sail9_8 sail9_8blk0
end Aster71.Swell
end
