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
theorem sail6_15 : Page 15 6 8376 3700 31000 118 102875646836377578 := by
  refine run_page (i:=241) (x:=798480) (xs:=[
    ⟨457,881058⟩,
    ⟨673,1013686⟩,
    ⟨889,1163784⟩,
    ⟨1105,1325179⟩,
    ⟨1321,1494828⟩,
    ⟨1538,1671540⟩,
    ⟨1754,1852231⟩,
    ⟨1970,2036636⟩,
    ⟨2186,2223960⟩,
    ⟨2402,2413605⟩,
    ⟨2619,2606008⟩,
    ⟨2835,2799195⟩,
    ⟨3051,3002185⟩,
    ⟨3267,3205183⟩,
    ⟨3483,3408186⟩,
    ⟨3700,3612135⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_15blk0 : Coverage 15 6 8376 3700 31000 118 102875646836377578 1966065 3747661 :=
  agree (xs:=[
    ⟨7949,147,2133295,139850767572665⟩,
    ⟨8002,142,2275685,144810030601301⟩,
    ⟨8071,139,2413421,149670201296318⟩,
    ⟨8170,138,2558229,154826079928346⟩,
    ⟨8241,135,2708872,160119395831697⟩,
    ⟨8294,131,2864050,165534009998263⟩,
    ⟨8342,127,3021955,171048152997734⟩,
    ⟨8382,123,3178534,176530436108120⟩,
    ⟨8474,122,3338243,182219658697617⟩,
    ⟨8546,120,3500395,187958812524481⟩,
    ⟨8635,119,3662318,193743103951036⟩,
    ⟨8716,118,3814964,199254877377385⟩]) sail6_15 (by decide +kernel)
theorem sailPlan6_15 : Plan 15 6 :=
  assemble sail6_15 sail6_15blk0
end Aster71.Swell
end
