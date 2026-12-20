import ProximityPrize.SubmissionLower.LateHighBaseRouteRatedQuote7040
import ProximityPrize.SubmissionLower.W14RouteRatedQuote7040
import ProximityPrize.SubmissionLower.RatedQuoteCap7040

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.LateCheap7040

def Cheap (m d r h : ℕ) : Prop :=
  h = 1 ∧ (r = 2 ∧ 9 ≤ d ∧ d ≤ 11 ∨
    r = 3 ∧ (d = 5 ∨ m ≤ 3200 ∧ (d = 6 ∨ d = 10)))

theorem cheap_quote_wide {m d r h H : ℕ}
    (hLo : 3101 ≤ m) (hHi : m ≤ 3349) (hH : H ≤ 6084920) (hCheap : Cheap m d r h) :
    QuoteWithin true m d r h H (390,132,64,4500000) := by
  apply quoteWithin_capMono (small := (384,129,62,4200000)) (by decide)
  have hLimit : H ≤ 6201544 := hH.trans (by decide)
  rcases hCheap with ⟨hh,h2 | ⟨hr,h5 | ⟨hm,hd⟩⟩⟩
  · exact LateHighBaseRoute7040.cheap_quote_within hLo hHi hLimit ⟨hh,Or.inl h2⟩
  · exact LateHighBaseRoute7040.cheap_quote_within hLo hHi hLimit ⟨hh,Or.inr ⟨hr,h5⟩⟩
  · exact W14Route7040.cheap_quote_within hLo hm hLimit ⟨hh,Or.inr ⟨hr,Or.inr hd⟩⟩

#print axioms cheap_quote_wide

end Koala7000.Anchor25QCert.LateCheap7040
