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
theorem sail8_3 : Page 3 8 5404 1860 16000 60 9184942026982938 := by
  refine run_page (i:=128) (x:=404237) (xs:=[
    ⟨148,406548⟩,
    ⟨206,427047⟩,
    ⟨303,477706⟩,
    ⟨440,562776⟩,
    ⟨614,683324⟩,
    ⟨828,843567⟩,
    ⟨1081,1043505⟩,
    ⟨1373,1282642⟩,
    ⟨1703,1565236⟩,
    ⟨2072,1889532⟩,
    ⟨2480,2248124⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_3blk0 : Coverage 3 8 5404 1860 16000 60 9184942026982938 393213 1962951 :=
  agree (xs:=[
    ⟨4447,78,1037431,13690249000294⟩,
    ⟨4503,73,1245773,14300498771824⟩,
    ⟨4550,71,1398182,14774365875548⟩,
    ⟨4583,69,1523610,15163398357402⟩,
    ⟨4624,69,1628131,15496439472402⟩,
    ⟨4640,67,1719399,15779672911811⟩,
    ⟨4671,67,1800751,16037615528170⟩,
    ⟨4689,66,1876277,16272390032519⟩,
    ⟨4714,66,1942862,16484273970075⟩,
    ⟨4722,66,1962950,16552356315871⟩]) sail8_3 (by decide +kernel)
theorem sailPlan8_3 : Plan 3 8 :=
  assemble sail8_3 sail8_3blk0
end Aster71.Swell
end
