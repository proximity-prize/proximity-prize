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
theorem sail8_7 : Page .std 7 8 7000 2609 31500 77 39046072300450787 := by
  refine run_page (i:=206) (x:=685058) (xs:=[
    ⟨233,687884⟩,
    ⟨314,715844⟩,
    ⟨449,787045⟩,
    ⟨638,906536⟩,
    ⟨882,1079062⟩,
    ⟨1179,1306813⟩,
    ⟨1531,1593053⟩,
    ⟨1936,1945074⟩,
    ⟨2396,2370406⟩,
    ⟨2910,2845744⟩,
    ⟨3478,3371066⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_7blk0 : Coverage 7 8 7000 2609 31500 77 39046072300450787 917497 2632004 :=
  agree (xs:=[
    ⟨5967,103,1377281,48025219388419⟩,
    ⟨6041,98,1582635,50193394152653⟩,
    ⟨6087,94,1737664,51847464514518⟩,
    ⟨6143,93,1862953,53232025514508⟩,
    ⟨6179,91,1974303,54441539071926⟩,
    ⟨6207,89,2074740,55534398524114⟩,
    ⟨6254,89,2167921,56566630697628⟩,
    ⟨6272,87,2254766,57508597762136⟩,
    ⟨6312,87,2335871,58406116141806⟩,
    ⟨6337,86,2414537,59264681111250⟩,
    ⟨6359,85,2488809,60079653157197⟩,
    ⟨6379,84,2560630,60862294541733⟩,
    ⟨6413,84,2632003,61649472862057⟩]) sail8_7 (by decide +kernel)
theorem sail8_7blk13 : Coverage 7 8 7000 2609 31500 77 39046072300450787 2632004 2676466 :=
  agree (xs:=[
    ⟨6328,77,2676465,62116402926821⟩]) sail8_7 (by decide +kernel)
theorem sail8_7Plan : ModePlan .std 7 8 :=
  assemble sail8_7 (Coverage.join sail8_7blk0 sail8_7blk13)
end Aster71.Swell
end
