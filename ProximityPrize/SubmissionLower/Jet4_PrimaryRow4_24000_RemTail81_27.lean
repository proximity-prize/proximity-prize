import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemTail81_24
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

theorem tailpiece27 : (∑ q ∈ Ico 32040 32160, spv (tailGradeSP q)) = 92102352148440 := by
  have hv : spv (sumSP_rem tailGradeSP 32040 120) = 92102352148440 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem tailpiece28 : (∑ q ∈ Ico 32160 32161, spv (tailGradeSP q)) = 37714025904 := by
  have hv : spv (sumSP_rem tailGradeSP 32160 1) = 37714025904 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
