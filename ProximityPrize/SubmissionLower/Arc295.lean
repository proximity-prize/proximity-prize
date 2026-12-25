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
theorem sail9_21 : Page .std 21 9 7000 2903 31500 62 102829216481838948 := by
  refine run_page (i:=377) (x:=1205690) (xs:=[
    ⟨409,1207998⟩,
    ⟨508,1234629⟩,
    ⟨672,1309272⟩,
    ⟨902,1440968⟩,
    ⟨1198,1693298⟩,
    ⟨1560,2022131⟩,
    ⟨1987,2413404⟩,
    ⟨2480,2867031⟩,
    ⟨3039,3382482⟩,
    ⟨3663,3958540⟩,
    ⟨4354,4596882⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_21blk0 : Coverage 21 9 7000 2903 31500 62 102829216481838948 2752491 5352931 :=
  agree (xs:=[
    ⟨6668,81,3307283,91110159938527⟩,
    ⟨6691,76,3578414,94869898203247⟩,
    ⟨6725,73,3807387,98160198255150⟩,
    ⟨6793,72,4026402,101366865909055⟩,
    ⟨6830,70,4234141,104374403506928⟩,
    ⟨6885,69,4435501,107320781525921⟩,
    ⟨6909,67,4630325,110137915109459⟩,
    ⟨6955,66,4822646,112944877179307⟩,
    ⟨6998,65,5012685,115719160775886⟩,
    ⟨7038,64,5200335,118458731750159⟩,
    ⟨7034,62,5352930,120706947809383⟩]) sail9_21 (by decide +kernel)
theorem sail9_21Plan : ModePlan .std 21 9 :=
  assemble sail9_21 sail9_21blk0
end Aster71.Swell
end
