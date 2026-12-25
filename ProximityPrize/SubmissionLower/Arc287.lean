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
theorem sail9_13 : Page .std 13 9 7000 2655 31500 62 61940726428744065 := by
  refine run_page (i:=283) (x:=923103) (xs:=[
    ⟨313,925687⟩,
    ⟨405,953945⟩,
    ⟨558,1029519⟩,
    ⟨772,1158973⟩,
    ⟨1047,1346356⟩,
    ⟨1383,1623224⟩,
    ⟨1780,1988925⟩,
    ⟨2239,2412543⟩,
    ⟨2759,2892913⟩,
    ⟨3340,3429903⟩,
    ⟨3982,4023441⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_13blk0 : Coverage 13 9 7000 2655 31500 62 61940726428744065 1703923 3760327 :=
  agree (xs:=[
    ⟨6197,83,2214439,63136972372830⟩,
    ⟨6281,81,2452388,65879235728614⟩,
    ⟨6319,78,2633143,67917686238943⟩,
    ⟨6371,77,2786462,69688425748595⟩,
    ⟨6414,76,2922909,71258945093086⟩,
    ⟨6451,75,3048859,72702648190883⟩,
    ⟨6483,74,3166272,74051660133613⟩,
    ⟨6491,72,3273871,75274889776339⟩,
    ⟨6534,72,3378974,76490878402967⟩,
    ⟨6556,71,3481083,77658331381135⟩,
    ⟨6595,71,3577733,78781347047048⟩,
    ⟨6612,70,3671514,79854764733601⟩,
    ⟨6626,69,3760326,80874580021893⟩]) sail9_13 (by decide +kernel)
theorem sail9_13blk13 : Coverage 13 9 7000 2655 31500 62 61940726428744065 3760327 3925483 :=
  agree (xs:=[
    ⟨6637,68,3843956,81834322175744⟩,
    ⟨6669,68,3925482,82789696808568⟩]) sail9_13 (by decide +kernel)
theorem sail9_13Plan : ModePlan .std 13 9 :=
  assemble sail9_13 (Coverage.join sail9_13blk0 sail9_13blk13)
end Aster71.Swell
end
