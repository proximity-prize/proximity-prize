import ProximityPrize.SubmissionLower.Width129RatedQuote7040
import ProximityPrize.SubmissionLower.W11RegularRatedQuote7040

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.W10Regular7040

/-- The narrower tested W11 family includes the W10 support and rank bounds. -/
theorem regular_quote_within {m d r h H : ℕ}
    (hLo : 2601 ≤ m) (hHi : m ≤ 2750) (hH : H ≤ 5446454)
    (hDegree : d ≤ 40) (hRank : r ≤ 13) (hLayer : h ≤ 5)
    (hRegular : W11Regular7040.Regular d r h) :
    QuoteWithin true m d r h H (384,129,62,4200000) :=
  quoteWithin_widen129 (W11Regular7040.regular_quote_within hLo (hHi.trans (by decide))
    (hH.trans (by decide)) (hDegree.trans (by decide)) hRank (hLayer.trans (by decide)) hRegular)

#print axioms regular_quote_within

end Koala7000.Anchor25QCert.W10Regular7040
