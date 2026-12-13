import ProximityPrize.SubmissionBinaryLower.NativeCorrectedAfterAlphaTerminal6407
import ProximityPrize.SubmissionBinaryLower.BetaDirectPayers6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open BetaKernel.NativeTypes B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option maxHeartbeats 2800000
set_option maxRecDepth 6700

theorem native_positive_beta_coverage : CorrectedCoverageAfterAlphaTerminal := by
  intro u₀ u₁ q hq f window gates gate plane6410 S P Az native gap density z hz d low s R T normal
    wronskians den red stable clean middle unpaid unpaid6410
  intro p0 bn p Q r qn p2 q2 r2 data _diff tangent alphabet _unpaidLong
  let G : PlaceInputs d.D p Q r := ⟨bn,qn,p2,q2,r2⟩
  exact Or.inl (BetaDirect6430.beta_direct_payment_6419_of_tangent_alphabet hq f window gates S P Az native gap
    d low s p0 data G den red (stable z hz d) tangent alphabet)

theorem native_jet_pricing : JetStabilizedPricing :=
  pricing_after_jet_payment (coverage_after_zero_middle (coverage_after_field_split
    (coverage_after_level_zero (coverage_after_first_discriminant_and_level_zero
      (coverage_after_second_companion (coverage_after_alpha_terminal native_positive_beta_coverage))))))

theorem native_protocol_6410 : RemainingLabels6410 :=
  labels_6410_of_jet_stabilized native_jet_pricing

theorem native_protocol_6407 : B6407LabelAlphabet.RemainingLabels :=
  protocol_of_corrected_after_alpha_terminal native_positive_beta_coverage


end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
