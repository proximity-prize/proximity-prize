import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemSlice81_3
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

theorem headpiece6 : (∑ q ∈ Ico 2880 3360, spv (headGradeSP q)) = 1225489761541327104 := by
  have hv : spv (sumSP_rem headGradeSP 2880 480) = 1225489761541327104 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece7 : (∑ q ∈ Ico 3360 3840, spv (headGradeSP q)) = 1836441832154114304 := by
  have hv : spv (sumSP_rem headGradeSP 3360 480) = 1836441832154114304 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece8 : (∑ q ∈ Ico 3840 4320, spv (headGradeSP q)) = 2607671966083893504 := by
  have hv : spv (sumSP_rem headGradeSP 3840 480) = 2607671966083893504 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
