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
theorem sail8_21 : Page .std 21 8 7000 3070 31500 77 94639496433257679 := by
  refine run_page (i:=322) (x:=1045609) (xs:=[
    ⟨353,1048085⟩,
    ⟨446,1074875⟩,
    ⟨602,1148846⟩,
    ⟨820,1277051⟩,
    ⟨1101,1464045⟩,
    ⟨1443,1712506⟩,
    ⟨1849,2063261⟩,
    ⟨2316,2494083⟩,
    ⟨2846,2983565⟩,
    ⟨3438,3530633⟩,
    ⟨4093,4136125⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_21blk0 : Coverage 21 8 7000 3070 31500 77 94639496433257679 2752491 5174500 :=
  agree (xs:=[
    ⟨6836,90,3304916,97216534990779⟩,
    ⟨6867,84,3606622,102114664556803⟩,
    ⟨6931,81,3879568,106696849948108⟩,
    ⟨6980,78,4139364,111044930847619⟩,
    ⟨7069,77,4396634,115428339709629⟩,
    ⟨7171,77,4629967,119508149828335⟩,
    ⟨7257,77,4826699,122988095308699⟩,
    ⟨7325,77,4982254,125777271372681⟩,
    ⟨7375,77,5096633,127851290977456⟩,
    ⟨7410,77,5174499,129309897202940⟩]) sail8_21 (by decide +kernel)
theorem sail8_21Plan : ModePlan .std 21 8 :=
  assemble sail8_21 sail8_21blk0
end Aster71.Swell
end
