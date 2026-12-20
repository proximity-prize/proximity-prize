import ProximityPrize.SubmissionLower.Anchor25Q
import ProximityPrize.SubmissionLower.FirstRated7040TailLow

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.TailLow7040

theorem cheap_quote {m d r h : ℕ} (hLo : 391 ≤ m) (hHi : m ≤ 2600)
    (hProfile : CheapProfile d r h) : Quote false m d r h (323, 109, 54, 4200000) := by
  obtain ⟨count, book, ivs, hda, hchecked⟩ := rated_book hProfile
  exact quote_book (hi := false) hda hLo hHi (by decide) hchecked

#print axioms cheap_quote

end Koala7000.Anchor25QCert.TailLow7040
