import ProximityPrize.SubmissionLower.Anchor25Q
import ProximityPrize.SubmissionLower.FirstRated7040UpperLow

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.UpperLow7040

theorem quote_within {m d r h H : ℕ}
    (hLo : 1481 ≤ m) (hHi : m ≤ 2030) (hH : H ≤ 4434613) (hRank : r ≤ 10) (hLayer : h ≤ 4) :
    QuoteWithin false m d r h H (323, 109, 54, 4200000) := by
  intro hh _ hr0 _ hd _ hWeight
  have hBase : (131071 : ℤ) ≤ ((b7000 + m : ℕ) : ℤ) := by
    unfold b7000
    omega
  have hWeightBase : (131071 : ℤ) * d - r ≤ H :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hBase (by positivity : 0 ≤ (d : ℤ))) _).trans hWeight
  have hLive : lamStartExact d r 1481 2030 ≤ 4434613 := by
    unfold lamStartExact b7014
    split <;> omega
  have hdHi : d ≤ 33 := by omega
  obtain ⟨count, book, ivs, hda, hchecked⟩ := rated_book hh hLayer hr0 hRank hd hdHi hLive
  refine ⟨1481, 2030, 4434613, hLo, hHi, by decide, hH, by decide, hLive, ?_⟩
  intro a lam ha1 ha2 hlam1 hlam2
  exact covers_book hda hchecked ha1 ha2 hlam1 hlam2

#print axioms quote_within

end Koala7000.Anchor25QCert.UpperLow7040
