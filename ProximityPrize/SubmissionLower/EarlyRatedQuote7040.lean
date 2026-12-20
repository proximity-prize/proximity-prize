import ProximityPrize.SubmissionLower.Anchor25Q
import ProximityPrize.SubmissionLower.FirstRated7040EarlyBundle000

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.Early7040

theorem early_quote_within {m d r h H : ℕ}
    (hLo : 349 ≤ m) (hHi : m ≤ 875) (hH : H ≤ 1892681) (hRank : r ≤ 4) :
    QuoteWithin false m d r h H (323, 109, 54, 4200000) := by
  intro hh _ hr0 _ hd _ hWeight
  have hBase : (131071 : ℤ) ≤ ((b7000 + m : ℕ) : ℤ) := by
    unfold b7000
    omega
  have hWeightBase : (131071 : ℤ) * d - r ≤ H :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hBase (by positivity : 0 ≤ (d : ℤ))) _).trans hWeight
  have hLive : lamStartExact d r 349 875 ≤ 1892681 := by
    unfold lamStartExact b7014
    split <;> omega
  have hdHi : d ≤ 14 := by omega
  have getBook : HasBook d r h := by
    match h, r with
    | 0, _ | _ + 3, _ | _, _ + 5 => omega
    | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 2, 3 => omega
    | 1, 2 => exact R2H1.choose d hd hdHi hLive
    | 1, 3 => exact R3H1.choose d hd hdHi hLive
    | 1, 4 => exact R4H1.choose d hd hdHi hLive
    | 2, 4 => exact R4H2.choose d hd hdHi hLive
  obtain ⟨count, book, ivs, hda, hchecked⟩ := getBook
  refine ⟨349, 875, 1892681, hLo, hHi, by decide, hH, by decide, hLive, ?_⟩
  intro a lam ha1 ha2 hlam1 hlam2
  exact covers_book hda hchecked ha1 ha2 hlam1 hlam2

#print axioms early_quote_within

end Koala7000.Anchor25QCert.Early7040
