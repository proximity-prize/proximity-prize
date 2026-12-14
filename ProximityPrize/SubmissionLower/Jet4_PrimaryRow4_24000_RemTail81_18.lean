import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemTail81_15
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

theorem tailpiece18 : (∑ q ∈ Ico 30960 31080, spv (tailGradeSP q)) = 14459133974142840 := by
  have hv : spv (sumSP_rem tailGradeSP 30960 120) = 14459133974142840 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece19 : (∑ q ∈ Ico 31080 31200, spv (tailGradeSP q)) = 11786277700813080 := by
  have hv : spv (sumSP_rem tailGradeSP 31080 120) = 11786277700813080 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece20 : (∑ q ∈ Ico 31200 31320, spv (tailGradeSP q)) = 9355345157408952 := by
  have hv : spv (sumSP_rem tailGradeSP 31200 120) = 9355345157408952 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
