import ProximityPrize.SubmissionLower.Anchor25Q
import ProximityPrize.SubmissionLower.FirstRated7040W11Route

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.W11Route7040

theorem cheap_quote_within {m d r h H : ℕ} (hLo : 2601 ≤ m) (hHi : m ≤ 2900)
    (hH : H ≤ 5601749) (hProfile : CheapProfile d r h) :
    QuoteWithin true m d r h H (384, 128, 62, 4200000) := by
  intro _ _ _ _ _ _ _
  have hd : d ≤ 11 := by unfold CheapProfile at hProfile; omega
  have hLive : lamStartExact d r 2601 2900 ≤ 5601749 := by
    unfold lamStartExact b7014
    split <;> omega
  obtain ⟨count, book, ivs, hda, hchecked⟩ := rated_book hProfile
  refine ⟨2601, 2900, 5601749, hLo, hHi, by decide, hH, by decide, hLive, ?_⟩
  intro a lam ha1 ha2 hlam1 hlam2
  exact covers_book hda hchecked ha1 ha2 hlam1 hlam2

#print axioms cheap_quote_within

end Koala7000.Anchor25QCert.W11Route7040
