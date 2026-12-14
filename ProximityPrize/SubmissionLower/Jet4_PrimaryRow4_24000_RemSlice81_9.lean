import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemSlice81_6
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

theorem headpiece9 : (∑ q ∈ Ico 4320 4800, spv (headGradeSP q)) = 3549156804555227856 := by
  have hv : spv (sumSP_rem headGradeSP 4320 480) = 3549156804555227856 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece10 : (∑ q ∈ Ico 4800 5280, spv (headGradeSP q)) = 4653498946239206928 := by
  have hv : spv (sumSP_rem headGradeSP 4800 480) = 4653498946239206928 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece11 : (∑ q ∈ Ico 5280 5760, spv (headGradeSP q)) = 5859007135838002080 := by
  have hv : spv (sumSP_rem headGradeSP 5280 480) = 5859007135838002080 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
