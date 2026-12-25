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
theorem sail5_15 : Page .std 15 5 9000 4260 58500 108 72042636288341882 := by
  refine run_page (i:=163) (x:=547011) (xs:=[
    ⟨176,547962⟩,
    ⟨216,558484⟩,
    ⟨282,587851⟩,
    ⟨376,640461⟩,
    ⟨496,716724⟩,
    ⟨642,818091⟩,
    ⟨815,946782⟩,
    ⟨1015,1103891⟩,
    ⟨1242,1289843⟩,
    ⟨1495,1503687⟩,
    ⟨1775,1745854⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_15blk0 : Coverage 15 5 9000 4260 58500 108 72042636288341882 1966065 3568621 :=
  agree (xs:=[
    ⟨8963,186,2207460,204350825888568⟩,
    ⟨9023,175,2409215,215351544590624⟩,
    ⟨9131,169,2609274,226564279779241⟩,
    ⟨9228,163,2812003,237906911309672⟩,
    ⟨9301,156,3022456,249580480504726⟩,
    ⟨9416,152,3236827,261676928738885⟩,
    ⟨9525,148,3455523,274019619572431⟩,
    ⟨8809,108,3568620,279405604328766⟩]) sail5_15 (by decide +kernel)
theorem sail5_15Plan : ModePlan .std 15 5 :=
  assemble sail5_15 sail5_15blk0
end Aster71.Swell
end
