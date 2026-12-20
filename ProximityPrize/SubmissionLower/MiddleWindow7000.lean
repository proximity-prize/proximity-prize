import ProximityPrize.SubmissionLower.RegularTable7039
import ProximityPrize.SubmissionLower.Prices7034
import ProximityPrize.SubmissionLower.FundedCover7039
import ProximityPrize.SubmissionLower.TriBounds7039

set_option autoImplicit false

namespace Koala7000.MiddleWindow7000
open Koala7000.MiddleBanks Koala7000.Anchor25QCert Koala7039
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.Closing (MiddleWindow3215)

/-- The weighted rectangular argument covers 391 through 3349.
The planar argument with contact orders covers 3350 through 3934. -/
theorem middle_window_3215 (h22J : IsolatedJet22JSpec7014) : MiddleWindow3215 := by
  have cov : Coverage := ⟨@lookupProfileLo_ok,@lookupProfileHi_ok⟩
  intro u D M Γ hFam hlo hhi
  by_cases hc : M.overhead ≤ 3349
  · obtain ⟨W,hl,hh,hwin,hfund⟩ := funded_cover triBounds M.overhead.toNat (by omega) (by omega)
    obtain ⟨banks⟩ := middle_banks_of_checks W hwin M hFam hlo hc hl hh
    exact middle_from_banks cov h22J M hFam hlo hc W banks hfund
  have hm : 3350 ≤ M.overhead := by omega
  exact (Koala7034.last_bound M hFam hm hhi).trans (by decide)

end Koala7000.MiddleWindow7000
