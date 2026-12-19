import ProximityPrize.SubmissionLower.MiddleBanks7000
import ProximityPrize.SubmissionLower.MiddleClose7029

set_option autoImplicit false

namespace Koala7000.MiddleWindow7000
open Koala7000.MiddleBanks
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.Closing (MiddleWindow3215)

/-- The middle range includes both endpoints, 901 and 3726. -/
theorem middle_window_3215 (cov : Koala7000.Anchor25QCert.Coverage)
    (h22J : IsolatedJet22JSpec7014) : MiddleWindow3215 := by
  intro u D M Γ hFam hlo hhi
  obtain ⟨banks⟩ := middle_banks_7000 M hFam hlo hhi
  exact middle_from_banks cov h22J M hFam hlo hhi banks

end Koala7000.MiddleWindow7000
