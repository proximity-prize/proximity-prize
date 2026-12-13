import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemSlice81_24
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

theorem headpiece27 : (∑ q ∈ Ico 12960 13440, spv (headGradeSP q)) = 9329162426166377088 := by
  have hv : spv (sumSP_rem headGradeSP 12960 480) = 9329162426166377088 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

theorem headpiece28 : (∑ q ∈ Ico 13440 13920, spv (headGradeSP q)) = 8924347398496072896 := by
  have hv : spv (sumSP_rem headGradeSP 13440 480) = 8924347398496072896 := by decide +kernel
  rw [spv_sumSP_rem] at hv
  exact hv

end Koala6978.Jet4.Row4Bank24000.Rem
