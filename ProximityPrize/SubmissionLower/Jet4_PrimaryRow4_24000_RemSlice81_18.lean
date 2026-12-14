import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemSlice81_15
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Koala6978.Jet4.Row4Bank24000.Rem

open Finset
open K1_13_2 (denominator cumulative cappedCount Flag oldCount targetCount kernelLower residualFlag)
open K1_13_2_3 (Powers)
open Wide50EulerPrimary (cappedCountI oldCountI targetCountI kernelLowerI
  cumulative_eq cappedCount_eq oldCount_eq targetCount_eq)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

theorem headpiece18 : (∑ q ∈ Ico 8640 9120, spv (headGradeSP q)) = 11190136434068076672 := by
  have hv : spv (sumSP_rem headGradeSP 8640 480) = 11190136434068076672 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece19 : (∑ q ∈ Ico 9120 9600, spv (headGradeSP q)) = 11302591330662713472 := by
  have hv : spv (sumSP_rem headGradeSP 9120 480) = 11302591330662713472 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece20 : (∑ q ∈ Ico 9600 10080, spv (headGradeSP q)) = 11298636626778118272 := by
  have hv : spv (sumSP_rem headGradeSP 9600 480) = 11298636626778118272 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
