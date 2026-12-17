import ProximityPrize.SubmissionLower.Anchor25Q
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.MiddleWindow7000
import ProximityPrize.SubmissionLower.Far7000Geometry
import ProximityPrize.SubmissionLower.IsolatedJet22J7000

namespace Koala7000.Closing

/-- Combine the three geometric bands at agreement 179400, using the certified
quotient witnesses for the terminal step in the middle band. -/
theorem protocol_of_quotient_checks (checks : Anchor25QCert.GroupChecks) :
    ProximityPrize.Benchmark.ProtocolClaim 7004 1517 4806 := by
  have partners : Anchor25Q.QuotientPartner7004 := by
    intro u del M Γ F hlo hhi θ hθ1 hprim hirr hd hr hhpos hh hapos ha hH
    exact Anchor25Q.anchor_25q_7000 checks M F hlo hhi hθ1 hprim hirr hd hr hhpos hh hapos ha hH
  exact protocol_of_three_bands low_window_7000
    (MiddleWindow7000.middle_window_3215 partners IsolatedJet22J.isolated_jet_22J_7000)
    far_window_7000

end Koala7000.Closing
