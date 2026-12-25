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
theorem sail9_18 : Page .std 18 9 7000 2731 31500 62 78576566905484583 := by
  refine run_page (i:=340) (x:=1092256) (xs:=[
    ⟨371,1094694⟩,
    ⟨464,1120701⟩,
    ⟨619,1192703⟩,
    ⟨836,1318573⟩,
    ⟨1116,1514084⟩,
    ⟨1457,1824925⟩,
    ⟨1861,2195822⟩,
    ⟨2326,2624151⟩,
    ⟨2854,3111341⟩,
    ⟨3444,3656243⟩,
    ⟨4096,4258729⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_18blk0 : Coverage 18 9 7000 2731 31500 62 78576566905484583 2359278 4515843 :=
  agree (xs:=[
    ⟨6463,81,2856410,74686023913609⟩,
    ⟨6474,76,3070457,77196109158333⟩,
    ⟨6535,75,3254695,79484545513349⟩,
    ⟨6563,73,3411454,81413610063045⟩,
    ⟨6604,72,3559050,83240759513250⟩,
    ⟨6640,71,3698354,84964225189959⟩,
    ⟨6671,70,3829018,86585977745067⟩,
    ⟨6698,69,3953218,88124589981727⟩,
    ⟨6721,68,4070674,89577345050289⟩,
    ⟨6742,67,4186337,91006924014529⟩,
    ⟨6785,67,4299169,92416724372049⟩,
    ⟨6802,66,4409316,93775228536754⟩,
    ⟨6842,66,4515842,95111776862014⟩]) sail9_18 (by decide +kernel)
theorem sail9_18blk13 : Coverage 18 9 7000 2731 31500 62 78576566905484583 4515843 4817638 :=
  agree (xs:=[
    ⟨6856,65,4622830,96428527138941⟩,
    ⟨6868,64,4727620,97721394097909⟩,
    ⟨6847,62,4817637,98855840225444⟩]) sail9_18 (by decide +kernel)
theorem sail9_18Plan : ModePlan .std 18 9 :=
  assemble sail9_18 (Coverage.join sail9_18blk0 sail9_18blk13)
end Aster71.Swell
end
