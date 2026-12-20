import ProximityPrize.SubmissionLower.LateHighRegularRatedQuote7040
import ProximityPrize.SubmissionLower.LateRank4RatedQuote7040
import ProximityPrize.SubmissionLower.RatedQuoteCap7040

set_option autoImplicit false

namespace Koala7000.Anchor25QCert

namespace LateRegular7040

def Ordinary (d r h : ℕ) : Prop :=
  ¬(h = 1 ∧ (r = 2 ∧ d ≤ 11 ∨ r = 3 ∧ 5 ≤ d ∧ d ≤ 11))

/-- Only the two degree-eleven rank-four profiles need the narrow height charts. -/
theorem regular_quote_within {m d r h H : ℕ} {cap : Ceiling}
    (hLo : 3101 ≤ m) (hHi : m ≤ 3349) (hH : H ≤ 6084920)
    (hDegree : d ≤ 44) (hLayer : h ≤ 6)
    (hReg : Ordinary d r h) (hCap : CeilingLE (384,129,62,4200000) cap)
    (w16 : 3281 ≤ m → d = 11 → r = 4 → 1 ≤ h → h ≤ 2 → QuoteWithin true m d r h H cap) :
    QuoteWithin true m d r h H cap := by
  by_cases hx : d = 11 ∧ r = 4
  · obtain ⟨rfl,rfl⟩ := hx
    intro hh hhMax hr hrMax hd hdMax hTail
    have hh2 : h ≤ 2 := by omega
    have hs : h = 1 ∨ h = 2 := by omega
    have offer : QuoteWithin true m 11 4 h H cap := by
      by_cases hm : m ≤ 3200
      · apply quoteWithin_capMono hCap
        rcases hs with rfl | rfl
        · exact LateRank4.quote_3101_3200_1 hLo hm hH
        · exact LateRank4.quote_3101_3200_2 hLo hm hH
      by_cases hm' : m ≤ 3280
      · apply quoteWithin_capMono hCap
        rcases hs with rfl | rfl
        · exact LateRank4.quote_3201_3280_1 (by omega) hm' hH
        · exact LateRank4.quote_3201_3280_2 (by omega) hm' hH
      exact w16 (by omega) rfl rfl hh hh2
    exact offer hh hhMax hr hrMax hd hdMax hTail
  · apply quoteWithin_capMono hCap
    exact LateHighRegular7040.regular_quote_within hLo hHi hH hDegree hLayer ⟨hReg,hx⟩

theorem regular_quote_complete {m d r h H : ℕ} {cap : Ceiling}
    (hLo : 3101 ≤ m) (hHi : m ≤ 3349) (hH : H ≤ 6084920)
    (hDegree : d ≤ 44) (hLayer : h ≤ 6) (hReg : Ordinary d r h)
    (hCap : CeilingLE (384,129,62,4200000) cap)
    (hLateCap : 3281 ≤ m → CeilingLE (390,132,64,4500000) cap) :
    QuoteWithin true m d r h H cap := by
  apply regular_quote_within hLo hHi hH hDegree hLayer hReg hCap
  intro hm hd hr hh hhMax
  subst d
  subst r
  have shape : h = 1 ∨ h = 2 := by omega
  rcases shape with rfl | rfl
  · exact quoteWithin_capMono (hLateCap hm) (LateRank4.quote_3281_3349_1 hm hHi hH)
  · exact quoteWithin_capMono (hLateCap hm) (LateRank4.quote_3281_3349_2 hm hHi hH)

theorem regular_quote_wide {m d r h H : ℕ}
    (hLo : 3101 ≤ m) (hHi : m ≤ 3349) (hH : H ≤ 6084920)
    (hDegree : d ≤ 44) (hLayer : h ≤ 6) (hReg : Ordinary d r h) :
    QuoteWithin true m d r h H (390,132,64,4500000) :=
  regular_quote_complete hLo hHi hH hDegree hLayer hReg (by decide) (fun _ => by decide)

#print axioms regular_quote_within
#print axioms regular_quote_complete
#print axioms regular_quote_wide

end LateRegular7040
end Koala7000.Anchor25QCert
