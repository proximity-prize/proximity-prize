import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemTail81_12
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

theorem tailpiece15 : (∑ q ∈ Ico 30600 30720, spv (tailGradeSP q)) = 23834146715469792 := by
  have hv : spv (sumSP_rem tailGradeSP 30600 120) = 23834146715469792 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece16 : (∑ q ∈ Ico 30720 30840, spv (tailGradeSP q)) = 20492039303943360 := by
  have hv : spv (sumSP_rem tailGradeSP 30720 120) = 20492039303943360 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece17 : (∑ q ∈ Ico 30840 30960, spv (tailGradeSP q)) = 17364121051318800 := by
  have hv : spv (sumSP_rem tailGradeSP 30840 120) = 17364121051318800 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
