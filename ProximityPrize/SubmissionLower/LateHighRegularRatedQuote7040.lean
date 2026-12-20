import ProximityPrize.SubmissionLower.Anchor25Q
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegular

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.LateHighRegular7040

theorem regular_quote_within {m d r h H : ℕ}
    (hLo : 3101 ≤ m) (hHi : m ≤ 3349) (hH : H ≤ 6084920)
    (hDegree : d ≤ 44) (hLayer : h ≤ 6) (hRegular : Regular d r h) :
    QuoteWithin true m d r h H (384, 129, 62, 4200000) := by
  intro hh _ hr0 hr1 hd0 _ _
  have hLive : lamStartExact d r 3101 3349 ≤ 6084920 := by
    unfold lamStartExact b7014
    split <;> omega
  obtain ⟨count, book, ivs, hda, hchecked⟩ := rated_book hh hLayer hr0 hr1 hd0 hDegree hLive hRegular
  refine ⟨3101, 3349, 6084920, hLo, hHi, by decide, hH, by decide, hLive, ?_⟩
  intro a lam ha1 ha2 hlam1 hlam2
  exact covers_book hda hchecked ha1 ha2 hlam1 hlam2

#print axioms regular_quote_within

end Koala7000.Anchor25QCert.LateHighRegular7040
