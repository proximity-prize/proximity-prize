import ProximityPrize.SubmissionLower.Anchor25Q
import ProximityPrize.SubmissionLower.FirstRated7040MidLow

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.MidLow7040

theorem quote_within {m d r h H : ℕ}
    (hLo : 876 ≤ m) (hHi : m ≤ 1480) (hH : H ≤ 3309790) (hRank : r ≤ 8) (hLayer : h ≤ 3) :
    QuoteWithin false m d r h H (323, 109, 54, 4200000) := by
  intro hh _ hr0 _ hd _ hWeight
  have hBase : (131071 : ℤ) ≤ ((b7000 + m : ℕ) : ℤ) := by
    unfold b7000
    omega
  have hWeightBase : (131071 : ℤ) * d - r ≤ H :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hBase (by positivity : 0 ≤ (d : ℤ))) _).trans hWeight
  have hLive : lamStartExact d r 876 1480 ≤ 3309790 := by
    unfold lamStartExact b7014
    split <;> omega
  have hdHi : d ≤ 25 := by omega
  obtain ⟨count, book, ivs, hda, hchecked⟩ := rated_book hh hLayer hr0 hRank hd hdHi hLive
  refine ⟨876, 1480, 3309790, hLo, hHi, by decide, hH, by decide, hLive, ?_⟩
  intro a lam ha1 ha2 hlam1 hlam2
  exact covers_book hda hchecked ha1 ha2 hlam1 hlam2

#print axioms quote_within

end Koala7000.Anchor25QCert.MidLow7040
