import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemTail81_18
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

theorem tailpiece21 : (∑ q ∈ Ico 31320 31440, spv (tailGradeSP q)) = 7177367977539840 := by
  have hv : spv (sumSP_rem tailGradeSP 31320 120) = 7177367977539840 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece22 : (∑ q ∈ Ico 31440 31560, spv (tailGradeSP q)) = 5263299928493064 := by
  have hv : spv (sumSP_rem tailGradeSP 31440 120) = 5263299928493064 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece23 : (∑ q ∈ Ico 31560 31680, spv (tailGradeSP q)) = 3625051066839528 := by
  have hv : spv (sumSP_rem tailGradeSP 31560 120) = 3625051066839528 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
