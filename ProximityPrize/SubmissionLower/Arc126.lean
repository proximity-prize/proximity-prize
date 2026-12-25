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
theorem sail8_4 : Page 4 8 5404 1880 16000 60 9533914735199506 := by
  refine run_page (i:=125) (x:=392270) (xs:=[
    ⟨138,393370⟩,
    ⟨174,403378⟩,
    ⟨235,430703⟩,
    ⟨320,477697⟩,
    ⟨429,545742⟩,
    ⟨563,637032⟩,
    ⟨721,752119⟩,
    ⟨903,891517⟩,
    ⟨1109,1055180⟩,
    ⟨1340,1243561⟩,
    ⟨1595,1456903⟩,
    ⟨1875,1701298⟩,
    ⟨2179,1966655⟩,
    ⟨2506,2252100⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_4blk0 : Coverage 4 8 5404 1880 16000 60 9533914735199506 524284 2141281 :=
  agree (xs:=[
    ⟨4488,77,1146255,14288220424405⟩,
    ⟨4546,73,1350633,14918454907023⟩,
    ⟨4590,71,1498513,15392133440060⟩,
    ⟨4619,69,1616607,15769467557126⟩,
    ⟨4650,68,1720891,16105333927221⟩,
    ⟨4674,67,1809874,16394112508294⟩,
    ⟨4704,67,1888597,16650988539333⟩,
    ⟨4720,66,1960105,16881513272166⟩,
    ⟨4733,65,2025668,17092016718148⟩,
    ⟨4756,65,2087852,17294593652864⟩,
    ⟨4739,62,2141280,17462800181688⟩]) sail8_4 (by decide +kernel)
theorem sailPlan8_4 : Plan 4 8 :=
  assemble sail8_4 sail8_4blk0
end Aster71.Swell
end
