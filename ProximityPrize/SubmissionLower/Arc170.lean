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
theorem sail6_20 : Page 20 6 8376 4306 31000 118 195524215922499868 := by
  refine run_page (i:=300) (x:=988178) (xs:=[
    ⟨550,1080806⟩,
    ⟨800,1231624⟩,
    ⟨1051,1403545⟩,
    ⟨1301,1587911⟩,
    ⟨1551,1781912⟩,
    ⟨1802,1984093⟩,
    ⟨2052,2191194⟩,
    ⟨2303,2403634⟩,
    ⟨2553,2618793⟩,
    ⟨2803,2839756⟩,
    ⟨3054,3075565⟩,
    ⟨3304,3310459⟩,
    ⟨3554,3545369⟩,
    ⟨3805,3781234⟩,
    ⟨4055,4016169⟩,
    ⟨4306,4252053⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_20blk0 : Coverage 20 6 8376 4306 31000 118 195524215922499868 2621420 4639961 :=
  agree (xs:=[
    ⟨8702,141,3176392,246689445899635⟩,
    ⟨8862,133,3581944,267719176854216⟩,
    ⟨8850,119,3987520,287624961762224⟩,
    ⟨9100,118,4396343,309642347807872⟩,
    ⟨9335,118,4748764,329335487067228⟩]) sail6_20 (by decide +kernel)
theorem sailPlan6_20 : Plan 20 6 :=
  assemble sail6_20 sail6_20blk0
end Aster71.Swell
end
