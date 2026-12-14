import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemSlice81_18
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

theorem headpiece21 : (∑ q ∈ Ico 10080 10560, spv (headGradeSP q)) = 11195705890496440896 := by
  have hv : spv (sumSP_rem headGradeSP 10080 480) = 11195705890496440896 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece22 : (∑ q ∈ Ico 10560 11040, spv (headGradeSP q)) = 11010032417321042496 := by
  have hv : spv (sumSP_rem headGradeSP 10560 480) = 11010032417321042496 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece23 : (∑ q ∈ Ico 11040 11520, spv (headGradeSP q)) = 10756705286865132096 := by
  have hv : spv (sumSP_rem headGradeSP 11040 480) = 10756705286865132096 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
