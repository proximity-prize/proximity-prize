import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemTail81_9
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

theorem tailpiece12 : (∑ q ∈ Ico 30240 30360, spv (tailGradeSP q)) = 35065871009006856 := by
  have hv : spv (sumSP_rem tailGradeSP 30240 120) = 35065871009006856 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece13 : (∑ q ∈ Ico 30360 30480, spv (tailGradeSP q)) = 31128801526253928 := by
  have hv : spv (sumSP_rem tailGradeSP 30360 120) = 31128801526253928 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece14 : (∑ q ∈ Ico 30480 30600, spv (tailGradeSP q)) = 27382515365624424 := by
  have hv : spv (sumSP_rem tailGradeSP 30480 120) = 27382515365624424 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
