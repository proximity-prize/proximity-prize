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

theorem sail7_5 : Page 5 7 7972 3090 33929 71 52832484037748497 := by
  refine run_page (i:=185) (x:=613346) (xs:=[
    ⟨195,613873⟩,
    ⟨223,619336⟩,
    ⟨271,636727⟩,
    ⟨337,668930⟩,
    ⟨422,717601⟩,
    ⟨527,784261⟩,
    ⟨650,868564⟩,
    ⟨792,972051⟩,
    ⟨953,1095472⟩,
    ⟨1133,1239284⟩,
    ⟨1332,1403648⟩,
    ⟨1550,1588499⟩,
    ⟨1787,1801978⟩,
    ⟨2042,2040044⟩,
    ⟨2317,2296812⟩,
    ⟨2611,2571343⟩,
    ⟨2923,2862699⟩,
    ⟨3255,3172745⟩,
    ⟨3605,3499610⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail7_5blk0 : Coverage 5 7 7972 3090 33929 71 52832484037748497 655355 1806112 :=
  agree (xs:=[
    ⟨6690,141,1005052,71957140668762⟩,
    ⟨6748,137,1110545,74065417051686⟩,
    ⟨6794,133,1206358,75985981673755⟩,
    ⟨6823,129,1284735,77572452832132⟩,
    ⟨6879,129,1361594,79154880724207⟩,
    ⟨6929,129,1430217,80581486607082⟩,
    ⟨6953,126,1498838,81962621171306⟩,
    ⟨7000,126,1564868,83325846234964⟩,
    ⟨7006,122,1626001,84556091813442⟩,
    ⟨7049,122,1688376,85835780088739⟩,
    ⟨7090,122,1747849,87066475579885⟩,
    ⟨7099,119,1806111,88244691967819⟩]) sail7_5 (by decide +kernel)

theorem sail7_5blk12 : Coverage 5 7 7972 3090 33929 71 52832484037748497 1806112 2141053 :=
  agree (xs:=[
    ⟨7139,119,1865585,89461015423652⟩,
    ⟨7177,119,1922085,90631909769274⟩,
    ⟨7180,116,1977158,91747553427576⟩,
    ⟨7217,116,2033582,92900569845551⟩,
    ⟨7253,116,2088480,94034973876850⟩,
    ⟨6748,72,2141052,94764601671297⟩]) sail7_5 (by decide +kernel)

theorem sailPlan7_5 : Plan 5 7 :=
  assemble sail7_5 (Coverage.join sail7_5blk0 sail7_5blk12)

end Aster71.Swell
end
