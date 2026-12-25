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

theorem sail8_3 : Page 3 8 5404 1860 16000 60 10157137925678467 := by
  refine run_page (i:=151) (x:=495415) (xs:=[
    ⟨155,495507⟩,
    ⟨166,496663⟩,
    ⟨185,500982⟩,
    ⟨211,509998⟩,
    ⟨245,525080⟩,
    ⟨286,546287⟩,
    ⟨334,573803⟩,
    ⟨390,608439⟩,
    ⟨453,649833⟩,
    ⟨524,698906⟩,
    ⟨602,755223⟩,
    ⟨688,819718⟩,
    ⟨781,891805⟩,
    ⟨882,972358⟩,
    ⟨990,1060625⟩,
    ⟨1105,1156578⟩,
    ⟨1228,1261015⟩,
    ⟨1359,1373896⟩,
    ⟨1497,1499276⟩,
    ⟨1642,1634637⟩,
    ⟨1795,1777482⟩,
    ⟨1955,1926872⟩,
    ⟨2123,2083741⟩,
    ⟨2298,2247155⟩,
    ⟨2480,2417110⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail8_3blk0 : Coverage 3 8 5404 1860 16000 60 10157137925678467 393213 1914222 :=
  agree (xs:=[
    ⟨4424,78,983882,13516474128875⟩,
    ⟨4479,74,1169723,14068115596291⟩,
    ⟨4520,72,1303277,14482123709524⟩,
    ⟨4547,70,1409173,14810543393798⟩,
    ⟨4575,69,1501349,15098936403557⟩,
    ⟨4607,69,1582913,15357648658555⟩,
    ⟨4624,68,1650499,15570165715232⟩,
    ⟨4638,67,1712201,15763101769361⟩,
    ⟨4659,67,1767301,15937524509950⟩,
    ⟨4668,66,1818353,16096142575376⟩,
    ⟨4687,66,1868950,16255521320864⟩,
    ⟨4704,66,1914221,16399361207290⟩]) sail8_3 (by decide +kernel)

theorem sail8_3blk12 : Coverage 3 8 5404 1860 16000 60 10157137925678467 1914222 1962632 :=
  agree (xs:=[
    ⟨4652,60,1955065,16518298271837⟩,
    ⟨4655,60,1962631,16543838644631⟩]) sail8_3 (by decide +kernel)

theorem sailPlan8_3 : Plan 3 8 :=
  assemble sail8_3 (Coverage.join sail8_3blk0 sail8_3blk12)

end Aster71.Swell
end
