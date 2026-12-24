import ProximityPrize.SubmissionLower.Arc229
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.GrovePole
open Finset
open scoped Classical
theorem sail5_13 : Page 13 5 10701 4670 70666 157 104839179650308533 := by
  refine run_page (i:=194) (x:=632858) (xs:=[
    ⟨303,664160⟩,
    ⟨412,719341⟩,
    ⟨522,783687⟩,
    ⟨631,852678⟩,
    ⟨741,926243⟩,
    ⟨850,1002294⟩,
    ⟨960,1081690⟩,
    ⟨1069,1162580⟩,
    ⟨1178,1245343⟩,
    ⟨1288,1330486⟩,
    ⟨1397,1416233⟩,
    ⟨1507,1503961⟩,
    ⟨1616,1591914⟩,
    ⟨1726,1681569⟩,
    ⟨1835,1771180⟩,
    ⟨1945,1862293⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_13blk0 : Coverage 13 5 10701 4670 70666 157 104839179650308533 1703923 2995857 :=
  agree (xs:=[
    ⟨10107,224,1738123,300454518461052⟩,
    ⟨10011,214,1746674,300748953805688⟩,
    ⟨10100,215,1811900,306592427861478⟩,
    ⟨10250,216,1926691,317092882220957⟩,
    ⟨10282,208,2029578,326315303899112⟩,
    ⟨10429,209,2144610,336937354981968⟩,
    ⟨10476,202,2261514,347412707743385⟩,
    ⟨10603,202,2373162,357792449215191⟩,
    ⟨10656,196,2494896,368675336153937⟩,
    ⟨10689,189,2619555,379826060681271⟩,
    ⟨10772,186,2741550,391012399570124⟩,
    ⟨10838,182,2866873,402348630374641⟩,
    ⟨10885,177,2995856,413959394647134⟩]) sail5_13 (by decide +kernel)
theorem sail5_13blk13 : Coverage 13 5 10701 4670 70666 157 104839179650308533 2995857 3212281 :=
  agree (xs:=[
    ⟨10928,172,3128168,425885192148364⟩,
    ⟨11057,172,3261239,438189158715880⟩]) sail5_13 (by decide +kernel)
theorem sailPlan5_13 : Plan 13 5 :=
  assemble sail5_13 (Coverage.join sail5_13blk0 sail5_13blk13)
end Aster71.GrovePole
end
