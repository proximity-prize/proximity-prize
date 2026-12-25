import ProximityPrize.SubmissionLower.RowSeries
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem leadClip15 : PageC 15 6 19698 8400 1487 106686 266 2684049681087468810 := by
  refine pageGroupedC (i:=565) (x:=1861871) (xs:=[
    ⟨585,1862519⟩,
    ⟨644,1870859⟩,
    ⟨742,1899045⟩,
    ⟨879,1955786⟩,
    ⟨1055,2045088⟩,
    ⟨1271,2169341⟩,
    ⟨1525,2328765⟩,
    ⟨1819,2526125⟩,
    ⟨2152,2762400⟩,
    ⟨2524,3039014⟩,
    ⟨2936,3357829⟩,
    ⟨3386,3717943⟩,
    ⟨3876,4121190⟩,
    ⟨4405,4566689⟩,
    ⟨4973,5054122⟩,
    ⟨5580,5583041⟩,
    ⟨6226,6152942⟩,
    ⟨6912,6786619⟩,
    ⟨7637,7464339⟩,
    ⟨8400,8177615⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

theorem fundClip15At0 : CoverageC 15 6 19698 8400 1487 106686 266 2684049681087468810 1966065 3029924 :=
  agreeC (xs:=[
    ⟨18440,312,2221272,3859742453907252⟩,
    ⟨18625,304,2388993,4005878866652439⟩,
    ⟨18783,296,2549530,4145391096916063⟩,
    ⟨18927,288,2710313,4284890458657394⟩,
    ⟨19071,281,2869869,4423885158541532⟩,
    ⟨19186,273,3029923,4562645357828600⟩]) leadClip15 (by decide +kernel)

theorem fundClip15At6 : CoverageC 15 6 19698 8400 1487 106686 266 2684049681087468810 3029924 3746632 :=
  agreeC (xs:=[
    ⟨19326,267,3192017,4704024452419587⟩,
    ⟨19542,266,3348482,4843592073855572⟩,
    ⟨19756,266,3491478,4972794751785337⟩,
    ⟨19941,266,3615096,5085518333389179⟩,
    ⟨20094,266,3717332,5179447409301928⟩,
    ⟨20138,266,3746631,5206844532695060⟩]) leadClip15 (by decide +kernel)

theorem sailClip15 : PlanC 15 6 :=
  assembleC leadClip15 (CoverageC.join fundClip15At0 fundClip15At6)

end Aster71.Swell
end
