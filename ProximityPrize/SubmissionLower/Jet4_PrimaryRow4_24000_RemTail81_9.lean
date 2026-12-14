import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemTail81_6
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

theorem tailpiece9 : (∑ q ∈ Ico 29880 30000, spv (tailGradeSP q)) = 47956985194740120 := by
  have hv : spv (sumSP_rem tailGradeSP 29880 120) = 47956985194740120 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece10 : (∑ q ∈ Ico 30000 30120, spv (tailGradeSP q)) = 43485880363283952 := by
  have hv : spv (sumSP_rem tailGradeSP 30000 120) = 43485880363283952 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece11 : (∑ q ∈ Ico 30120 30240, spv (tailGradeSP q)) = 39187003157261760 := by
  have hv : spv (sumSP_rem tailGradeSP 30120 120) = 39187003157261760 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
