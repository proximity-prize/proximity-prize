import ProximityPrize.SubmissionLower.PeakLane
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem peak850_37000_2312 : AxisSums850 37000 12145 2312 10968520796047008 10966325534584247736 15649288550176359387492 :=
  part850_37000_2277.append 35 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_37000_2568 : AxisSums850 37000 12145 2568 11690381174459040 12726324534258024120 19944357441988534633188 :=
  part850_37000_2549.append 19 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_37000_2775 : AxisSums850 37000 12145 2775 12217465880039790 14133849756552694296 23704889073026053668156 :=
  part850_37000_2675.append 100 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_37000_3114 : AxisSums850 37000 12145 3114 12979051199527284 16373278384396448400 30297172373419359074868 :=
  part850_37000_2890.append 224 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_37000_3239 : AxisSums850 37000 12145 3239 13229992283128758 17170356971548259784 32829305549819182320852 :=
  peak850_37000_3114.append 125 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_37000_3943 : AxisSums850 37000 12145 3943 14375399214655638 21258685407621223944 47468749999466102562036 :=
  part850_37000_3374.append 569 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Iris71.Geo.Radial.Quintic.Catalog
end
