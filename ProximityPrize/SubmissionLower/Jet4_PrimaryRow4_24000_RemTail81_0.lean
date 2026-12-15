import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemTailDef81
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

theorem tailpiece0 : (∑ q ∈ Ico 28800 28920, spv (tailGradeSP q)) = 95207268392243448 := by
  have hv : spv (sumSP_rem tailGradeSP 28800 120) = 95207268392243448 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece1 : (∑ q ∈ Ico 28920 29040, spv (tailGradeSP q)) = 89371994060545944 := by
  have hv : spv (sumSP_rem tailGradeSP 28920 120) = 89371994060545944 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece2 : (∑ q ∈ Ico 29040 29160, spv (tailGradeSP q)) = 83677881293086632 := by
  have hv : spv (sumSP_rem tailGradeSP 29040 120) = 83677881293086632 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
