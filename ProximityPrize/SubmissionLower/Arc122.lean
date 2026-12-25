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
theorem sail7_3 : Page 3 7 6485 2189 24000 67 13704853489913705 := by
  refine run_page (i:=125) (x:=397311) (xs:=[
    ⟨138,398381⟩,
    ⟨175,408733⟩,
    ⟨237,436676⟩,
    ⟨324,484920⟩,
    ⟨435,554301⟩,
    ⟨571,646975⟩,
    ⟨732,764229⟩,
    ⟨918,906672⟩,
    ⟨1129,1074306⟩,
    ⟨1364,1265952⟩,
    ⟨1624,1481926⟩,
    ⟨1909,1726454⟩,
    ⟨2219,1997059⟩,
    ⟨2553,2288622⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_3blk0 : Coverage 3 7 6485 2189 24000 67 13704853489913705 393213 1639858 :=
  agree (xs:=[
    ⟨5311,104,887297,23877406380157⟩,
    ⟨5364,98,1039472,24758802618931⟩,
    ⟨5409,96,1144663,25407067545278⟩,
    ⟨5448,95,1229571,25931060317042⟩,
    ⟨5472,93,1302299,26375254266871⟩,
    ⟨5506,93,1366841,26775883496833⟩,
    ⟨5525,92,1418503,27097260755128⟩,
    ⟨5541,91,1465469,27384639988048⟩,
    ⟨5563,91,1508140,27649385268848⟩,
    ⟨5582,91,1544992,27879034003045⟩,
    ⟨5581,89,1578395,28083321060481⟩,
    ⟨5597,89,1610117,28278966319343⟩,
    ⟨5612,89,1639857,28462987111985⟩]) sail7_3 (by decide +kernel)
theorem sail7_3blk13 : Coverage 3 7 6485 2189 24000 67 13704853489913705 1639858 1784401 :=
  agree (xs:=[
    ⟨5625,89,1665632,28622941925506⟩,
    ⟨5628,88,1690894,28777973207198⟩,
    ⟨5639,88,1712949,28914656291362⟩,
    ⟨5649,88,1732998,29039187802442⟩,
    ⟨5608,83,1751877,29151488714972⟩,
    ⟨5460,67,1784400,29301550157194⟩]) sail7_3 (by decide +kernel)
theorem sailPlan7_3 : Plan 3 7 :=
  assemble sail7_3 (Coverage.join sail7_3blk0 sail7_3blk13)
end Aster71.Swell
end
