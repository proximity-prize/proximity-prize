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
theorem sail8_4 : Page .std 4 8 7000 2555 31500 77 34037251494990472 := by
  refine run_page (i:=196) (x:=654985) (xs:=[
    ⟨222,657730⟩,
    ⟨302,685742⟩,
    ⟨434,755998⟩,
    ⟨620,874313⟩,
    ⟨859,1044170⟩,
    ⟨1151,1269081⟩,
    ⟨1495,1549826⟩,
    ⟨1893,1892715⟩,
    ⟨2344,2309756⟩,
    ⟨2848,2775867⟩,
    ⟨3406,3291956⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_4blk0 : Coverage 4 8 7000 2555 31500 77 34037251494990472 524284 2141173 :=
  agree (xs:=[
    ⟨5774,103,1042401,42684365874753⟩,
    ⟨5874,99,1264423,44960542896958⟩,
    ⟨5937,96,1420882,46573692609930⟩,
    ⟨5990,94,1551338,47920269289906⟩,
    ⟨6050,94,1664031,49106480895366⟩,
    ⟨6085,92,1767987,50170683462948⟩,
    ⟨6113,90,1862786,51144200023420⟩,
    ⟨6157,90,1949061,52048369387091⟩,
    ⟨6175,88,2030011,52877434412086⟩,
    ⟨6213,88,2106195,53674378666414⟩,
    ⟨6096,77,2141172,53990780437668⟩]) sail8_4 (by decide +kernel)
theorem sail8_4Plan : ModePlan .std 4 8 :=
  assemble sail8_4 sail8_4blk0
end Aster71.Swell
end
