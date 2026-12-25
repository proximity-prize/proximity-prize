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

theorem sail5_15 : Page 15 5 9464 4424 63000 140 92516485011580603 := by
  refine run_page (i:=204) (x:=687414) (xs:=[
    ⟨207,687468⟩,
    ⟨215,687999⟩,
    ⟨228,689880⟩,
    ⟨246,694096⟩,
    ⟨270,701827⟩,
    ⟨299,713405⟩,
    ⟨333,729116⟩,
    ⟨372,749111⟩,
    ⟨417,774057⟩,
    ⟨467,803531⟩,
    ⟨522,837614⟩,
    ⟨582,876407⟩,
    ⟨648,920708⟩,
    ⟨718,969293⟩,
    ⟨795,1024388⟩,
    ⟨876,1083982⟩,
    ⟨962,1148866⟩,
    ⟨1054,1219886⟩,
    ⟨1151,1296343⟩,
    ⟨1253,1378260⟩,
    ⟨1361,1466468⟩,
    ⟨1474,1560160⟩,
    ⟨1592,1659315⟩,
    ⟨1715,1763899⟩,
    ⟨1843,1873877⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel

theorem sail5_15blk0 : Coverage 15 5 9464 4424 63000 140 92516485011580603 1966065 3568421 :=
  agree (xs:=[
    ⟨9364,192,2192503,242046129658111⟩,
    ⟨9474,185,2382316,254593692208252⟩,
    ⟨9581,179,2569367,267003914204838⟩,
    ⟨9676,173,2757012,279438893944632⟩,
    ⟨9778,168,2947667,292118072898798⟩,
    ⟨9873,163,3142332,305061959392933⟩,
    ⟨9849,152,3343668,317980083185094⟩,
    ⟨9947,148,3552053,331837106460047⟩,
    ⟨9981,149,3568420,333028331907550⟩]) sail5_15 (by decide +kernel)

theorem sailPlan5_15 : Plan 15 5 :=
  assemble sail5_15 sail5_15blk0

end Aster71.Swell
end
