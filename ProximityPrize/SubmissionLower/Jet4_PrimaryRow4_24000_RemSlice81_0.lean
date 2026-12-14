import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemBase81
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

theorem headpiece0 : (∑ q ∈ Ico 0 480, spv (headGradeSP q)) = 1269408887195904 := by
  have hv : spv (sumSP_rem headGradeSP 0 480) = 1269408887195904 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece1 : (∑ q ∈ Ico 480 960, spv (headGradeSP q)) = 18586854897871104 := by
  have hv : spv (sumSP_rem headGradeSP 480 480) = 18586854897871104 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece2 : (∑ q ∈ Ico 960 1440, spv (headGradeSP q)) = 78799272247298304 := by
  have hv : spv (sumSP_rem headGradeSP 960 480) = 78799272247298304 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
