import ProximityPrize.SubmissionLower.Anchor25Q
import ProximityPrize.SubmissionLower.FirstRated7040RegularTail

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.RegularTail7040

theorem regular_quote_within {m d r h H : ℕ}
    (hLo : 2031 ≤ m) (hHi : m ≤ 2600) (hH : H ≤ 5573316) (hRegular : Regular d r h) :
    QuoteWithin false m d r h H (323, 109, 54, 4200000) := by
  intro hh hh1 hr0 hr1 hd0 hd1 _
  change h ≤ 6 at hh1
  change r ≤ 13 at hr1
  change d ≤ 41 at hd1
  have hLive : lamStartExact d r 2031 2600 ≤ 5573316 := by
    unfold lamStartExact b7014
    split <;> omega
  obtain ⟨count, book, ivs, hda, hchecked⟩ := rated_book hh hh1 hr0 hr1 hd0 hd1 hLive hRegular
  refine ⟨2031, 2600, 5573316, hLo, hHi, by decide, hH, by decide, hLive, ?_⟩
  intro a lam ha1 ha2 hlam1 hlam2
  exact covers_book hda hchecked ha1 ha2 hlam1 hlam2

#print axioms regular_quote_within

end Koala7000.Anchor25QCert.RegularTail7040
