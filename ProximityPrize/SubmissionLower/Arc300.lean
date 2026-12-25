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
theorem sail10_10 : Page .std 10 10 7000 2632 31500 62 70596487026861707 := by
  refine run_page (i:=322) (x:=1045802) (xs:=[
    ⟨355,1048599⟩,
    ⟨456,1079043⟩,
    ⟨624,1161034⟩,
    ⟨859,1302034⟩,
    ⟨1161,1517711⟩,
    ⟨1531,1856448⟩,
    ⟨1967,2257664⟩,
    ⟨2471,2722548⟩,
    ⟨3042,3249851⟩,
    ⟨3680,3839396⟩,
    ⟨4386,4492011⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail10_10blk0 : Coverage 10 10 7000 2632 31500 62 70596487026861707 1310710 3568621 :=
  agree (xs:=[
    ⟨6050,79,1994747,63776843318472⟩,
    ⟨6138,76,2278231,66927601046193⟩,
    ⟨6186,73,2488251,69246208756233⟩,
    ⟨6247,72,2672085,71316714300031⟩,
    ⟨6296,71,2831287,73110269769911⟩,
    ⟨6320,69,2974711,74702945984296⟩,
    ⟨6373,69,3109809,76236699159539⟩,
    ⟨6405,68,3238315,77674987199624⟩,
    ⟨6433,67,3360106,79036176945179⟩,
    ⟨6457,66,3474879,80324614718567⟩,
    ⟨6412,62,3568620,81379160991449⟩]) sail10_10 (by decide +kernel)
theorem sail10_10Plan : ModePlan .std 10 10 :=
  assemble sail10_10 sail10_10blk0
end Aster71.Swell
end
