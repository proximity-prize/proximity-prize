import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemSlice81_21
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

theorem headpiece24 : (∑ q ∈ Ico 11520 12000, spv (headGradeSP q)) = 10449688621193042616 := by
  have hv : spv (sumSP_rem headGradeSP 11520 480) = 10449688621193042616 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece25 : (∑ q ∈ Ico 12000 12480, spv (headGradeSP q)) = 10101819831938828256 := by
  have hv : spv (sumSP_rem headGradeSP 12000 480) = 10101819831938828256 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece26 : (∑ q ∈ Ico 12480 12960, spv (headGradeSP q)) = 9724793071588261656 := by
  have hv : spv (sumSP_rem headGradeSP 12480 480) = 9724793071588261656 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
