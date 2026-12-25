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

theorem sail5_16 : Page 16 5 9464 4571 63000 140 105920706791341792 := by
  refine run_page (i:=211) (x:=710784) (xs:=[
    ⟨214,710836⟩,
    ⟨222,711352⟩,
    ⟨236,713367⟩,
    ⟨255,717851⟩,
    ⟨279,725597⟩,
    ⟨309,737557⟩,
    ⟨344,753712⟩,
    ⟨385,774728⟩,
    ⟨431,800230⟩,
    ⟨482,830275⟩,
    ⟨539,865573⟩,
    ⟨602,906297⟩,
    ⟨669,951259⟩,
    ⟨742,1001910⟩,
    ⟨821,1058422⟩,
    ⟨905,1120206⟩,
    ⟨994,1187340⟩,
    ⟨1089,1260665⟩,
    ⟨1189,1339472⟩,
    ⟨1295,1424590⟩,
    ⟨1406,1515238⟩,
    ⟨1523,1612235⟩,
    ⟨1644,1713894⟩,
    ⟨1772,1822715⟩,
    ⟨1904,1936119⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel

theorem sail5_16blk0 : Coverage 16 5 9464 4571 63000 140 105920706791341792 2097136 3746842 :=
  agree (xs:=[
    ⟨9553,188,2419022,276022044895656⟩,
    ⟨9720,182,2662708,293818794233352⟩,
    ⟨9772,170,2907144,310957867500435⟩,
    ⟨9918,165,3153059,328853773650210⟩,
    ⟨9938,154,3403207,346449186843828⟩,
    ⟨10100,151,3661470,365331069428026⟩,
    ⟨10067,146,3746841,371265277434237⟩]) sail5_16 (by decide +kernel)

theorem sailPlan5_16 : Plan 16 5 :=
  assemble sail5_16 sail5_16blk0

end Aster71.Swell
end
