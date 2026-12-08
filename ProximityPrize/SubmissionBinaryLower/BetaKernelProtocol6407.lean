import ProximityPrize.SubmissionBinaryLower.NativeCorrectedAfterAlphaTerminal6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveHigher
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open BetaKernel.NativeTypes B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option maxHeartbeats 2800000
set_option maxRecDepth 6700

theorem native_positive_beta_coverage : CorrectedCoverageAfterAlphaTerminal := by
  intro u₀ u₁ q hq f window gates gate S P Az native gap density z hz d low s R T normal
    wronskians den red stable clean middle unpaid
  intro p0 bn p Q r qn p2 q2 r2 data diff tangent alphabet _ _
  obtain ⟨F⟩ := native_root_level_exists data
  have pos := F.positive_of_flat diff
  let G : PlaceInputs d.D p Q r := ⟨bn,qn,p2,q2,r2⟩
  by_cases j : F.j=1
  · exact Or.inl (native_level_one_payment hq f window gates gate S P Az native gap
      d low s p0 data G F j den red (stable z hz d) tangent alphabet)
  · exact Or.inl (native_higher_levels_payment hq f window gates gate S P Az native gap
      d low s p0 data G F (by omega) den red (stable z hz d) tangent alphabet)

theorem native_jet_pricing : JetStabilizedPricing :=
  pricing_after_jet_payment (coverage_after_zero_middle (coverage_after_field_split
    (coverage_after_level_zero (coverage_after_first_discriminant_and_level_zero
      (coverage_after_second_companion (coverage_after_alpha_terminal native_positive_beta_coverage))))))

theorem native_protocol_6407 : B6407LabelAlphabet.RemainingLabels :=
  protocol_of_corrected_after_alpha_terminal native_positive_beta_coverage


end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
