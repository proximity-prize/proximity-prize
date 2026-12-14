import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemSlice81_9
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

theorem headpiece12 : (∑ q ∈ Ico 5760 6240, spv (headGradeSP q)) = 7070931226970097216 := by
  have hv : spv (sumSP_rem headGradeSP 5760 480) = 7070931226970097216 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece13 : (∑ q ∈ Ico 6240 6720, spv (headGradeSP q)) = 8204691720820670016 := by
  have hv : spv (sumSP_rem headGradeSP 6240 480) = 8204691720820670016 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece14 : (∑ q ∈ Ico 6720 7200, spv (headGradeSP q)) = 9184988779282242120 := by
  have hv : spv (sumSP_rem headGradeSP 6720 480) = 9184988779282242120 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
