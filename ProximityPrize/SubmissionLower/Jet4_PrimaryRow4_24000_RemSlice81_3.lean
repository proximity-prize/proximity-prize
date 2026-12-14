import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemSlice81_0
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

theorem headpiece3 : (∑ q ∈ Ico 1440 1920, spv (headGradeSP q)) = 207585804830517504 := by
  have hv : spv (sumSP_rem headGradeSP 1440 480) = 207585804830517504 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece4 : (∑ q ∈ Ico 1920 2400, spv (headGradeSP q)) = 428179478449768704 := by
  have hv : spv (sumSP_rem headGradeSP 1920 480) = 428179478449768704 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece5 : (∑ q ∈ Ico 2400 2880, spv (headGradeSP q)) = 761367200814491904 := by
  have hv : spv (sumSP_rem headGradeSP 2400 480) = 761367200814491904 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
