import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemTail81_3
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

theorem tailpiece6 : (∑ q ∈ Ico 29520 29640, spv (tailGradeSP q)) = 62349760764498048 := by
  have hv : spv (sumSP_rem tailGradeSP 29520 120) = 62349760764498048 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece7 : (∑ q ∈ Ico 29640 29760, spv (tailGradeSP q)) = 57393422471775000 := by
  have hv : spv (sumSP_rem tailGradeSP 29640 120) = 57393422471775000 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece8 : (∑ q ∈ Ico 29760 29880, spv (tailGradeSP q)) = 52594397853204144 := by
  have hv : spv (sumSP_rem tailGradeSP 29760 120) = 52594397853204144 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
