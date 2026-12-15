import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemTail81_0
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

theorem tailpiece3 : (∑ q ∈ Ico 29160 29280, spv (tailGradeSP q)) = 78126431958245568 := by
  have hv : spv (sumSP_rem tailGradeSP 29160 120) = 78126431958245568 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece4 : (∑ q ∈ Ico 29280 29400, spv (tailGradeSP q)) = 72719548233399816 := by
  have hv : spv (sumSP_rem tailGradeSP 29280 120) = 72719548233399816 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece5 : (∑ q ∈ Ico 29400 29520, spv (tailGradeSP q)) = 67459518167395464 := by
  have hv : spv (sumSP_rem tailGradeSP 29400 120) = 67459518167395464 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
