import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemTail81_21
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

theorem tailpiece24 : (∑ q ∈ Ico 31680 31800, spv (tailGradeSP q)) = 2275170227676552 := by
  have hv : spv (sumSP_rem tailGradeSP 31680 120) = 2275170227676552 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece25 : (∑ q ∈ Ico 31800 31920, spv (tailGradeSP q)) = 1226904669165288 := by
  have hv : spv (sumSP_rem tailGradeSP 31800 120) = 1226904669165288 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece26 : (∑ q ∈ Ico 31920 32040, spv (tailGradeSP q)) = 494404315628256 := by
  have hv : spv (sumSP_rem tailGradeSP 31920 120) = 494404315628256 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
