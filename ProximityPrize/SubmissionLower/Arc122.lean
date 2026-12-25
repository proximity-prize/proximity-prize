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
theorem sail7_3 : Page 3 7 6485 2189 24000 67 13942989844395077 := by
  refine run_page (i:=130) (x:=416288) (xs:=[
    ⟨151,418695⟩,
    ⟨211,440082⟩,
    ⟨311,492483⟩,
    ⟨451,579409⟩,
    ⟨631,703980⟩,
    ⟨851,868536⟩,
    ⟨1112,1074606⟩,
    ⟨1412,1320119⟩,
    ⟨1753,1606507⟩,
    ⟨2133,1940484⟩,
    ⟨2553,2309634⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_3blk0 : Coverage 3 7 6485 2189 24000 67 13942989844395077 393213 1658317 :=
  agree (xs:=[
    ⟨5314,104,892892,23910594472193⟩,
    ⟨5368,98,1047214,24804039481069⟩,
    ⟨5414,96,1154409,25464517179345⟩,
    ⟨5454,95,1241282,26000944317515⟩,
    ⟨5479,93,1316160,26457491292509⟩,
    ⟨5513,93,1380706,26858928241928⟩,
    ⟨5524,91,1433087,27180924558038⟩,
    ⟨5549,91,1481579,27480766003096⟩,
    ⟨5571,91,1524252,27745966287808⟩,
    ⟨5582,90,1563094,27985748555576⟩,
    ⟨5590,89,1596850,28193289587104⟩,
    ⟨5606,89,1628574,28389308909302⟩,
    ⟨5621,89,1658316,28573678683866⟩]) sail7_3 (by decide +kernel)
theorem sail7_3blk13 : Coverage 3 7 6485 2189 24000 67 13942989844395077 1658317 1784501 :=
  agree (xs:=[
    ⟨5635,89,1686075,28746279924588⟩,
    ⟨5638,88,1711567,28902217486402⟩,
    ⟨5650,88,1735628,29051655281834⟩,
    ⟨5449,67,1758785,29163979581422⟩,
    ⟨5459,67,1784500,29289030798802⟩]) sail7_3 (by decide +kernel)
theorem sailPlan7_3 : Plan 3 7 :=
  assemble sail7_3 (Coverage.join sail7_3blk0 sail7_3blk13)
end Aster71.Swell
end
