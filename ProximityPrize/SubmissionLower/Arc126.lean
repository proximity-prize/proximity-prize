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
theorem sail8_4 : Page 4 8 5404 1880 16000 60 10794155485469220 := by
  refine run_page (i:=153) (x:=505129) (xs:=[
    ⟨300,562483⟩,
    ⟨447,654261⟩,
    ⟨594,758056⟩,
    ⟨741,869589⟩,
    ⟨888,986690⟩,
    ⟨1035,1107926⟩,
    ⟨1182,1232281⟩,
    ⟨1329,1359025⟩,
    ⟨1476,1492272⟩,
    ⟨1623,1630376⟩,
    ⟨1770,1768494⟩,
    ⟨1917,1906624⟩,
    ⟨2064,2044762⟩,
    ⟨2211,2182906⟩,
    ⟨2358,2321055⟩,
    ⟨2506,2460148⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_4blk0 : Coverage 4 8 5404 1880 16000 60 10794155485469220 524284 2141521 :=
  agree (xs:=[
    ⟨4479,77,1126794,14217838021776⟩,
    ⟨4534,73,1322903,14822104698060⟩,
    ⟨4576,71,1465068,15277443890372⟩,
    ⟨4603,69,1577116,15636367657100⟩,
    ⟨4632,68,1675664,15953471299169⟩,
    ⟨4666,68,1763601,16240917122921⟩,
    ⟨4694,68,1836020,16479523306653⟩,
    ⟨4710,67,1905707,16702594643677⟩,
    ⟨4723,66,1969485,16907592786536⟩,
    ⟨4733,65,2027083,17092016718148⟩,
    ⟨4763,66,2076028,17257158461861⟩,
    ⟨4745,63,2125371,17409598655116⟩,
    ⟨4730,60,2188345,17596140263164⟩]) sail8_4 (by decide +kernel)
theorem sailPlan8_4 : Plan 4 8 :=
  assemble sail8_4 sail8_4blk0
end Aster71.Swell
end
