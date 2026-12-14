import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemSlice81_12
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

theorem headpiece15 : (∑ q ∈ Ico 7200 7680, spv (headGradeSP q)) = 9961640935955974272 := by
  have hv : spv (sumSP_rem headGradeSP 7200 480) = 9961640935955974272 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece16 : (∑ q ∈ Ico 7680 8160, spv (headGradeSP q)) = 10540151616306387072 := by
  have hv : spv (sumSP_rem headGradeSP 7680 480) = 10540151616306387072 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece17 : (∑ q ∈ Ico 8160 8640, spv (headGradeSP q)) = 10942616145972127872 := by
  have hv : spv (sumSP_rem headGradeSP 8160 480) = 10942616145972127872 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
