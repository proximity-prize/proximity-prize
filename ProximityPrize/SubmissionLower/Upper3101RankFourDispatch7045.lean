import ProximityPrize.SubmissionLower.Upper3101DirectRankFour7045
import ProximityPrize.SubmissionLower.Packed7045Independent_38d210e68eeaeebc_0Bundle000

set_option autoImplicit false
set_option Elab.async false

namespace Koala7000.Anchor25QCert.Upper3101RankFourDispatch7045

private theorem widen {m d r h : ℕ}
    (q : Quote true m d r h (466,148,74,2350000)) :
    Quote true m d r h (480,154,75,2350000) := by
  intro hh₀ hh₁ hr₀ hr₁ hd₀ hd₁
  obtain ⟨lo, hi, hm₀, hm₁, hhi, hc⟩ := q hh₀ hh₁ hr₀ hr₁ hd₀ hd₁
  refine ⟨lo, hi, hm₀, hm₁, hhi, ?_⟩
  intro a lam ha₀ ha₁ hl₀ hl₁
  obtain ⟨bk, directPole, s, c, mode, mc, p2, p3, hD, hw, hu, hA, hrest⟩ := hc ha₀ ha₁ hl₀ hl₁
  exact ⟨bk, directPole, s, c, mode, mc, p2, p3, hD.trans (by decide),
    hw.trans (by decide), hu.trans (by decide), hA, hrest⟩

theorem quote {m d h : ℕ} (hl : 3101 ≤ m) (hh : m ≤ 3200)
    (shape : (h = 1 ∧ 11 ≤ d ∧ d ≤ 12) ∨ (h = 2 ∧ 10 ≤ d ∧ d ≤ 12)) :
    Quote true m d 4 h (480,154,75,2350000) := by
  rcases shape with ⟨rfl, dl, dh⟩ | ⟨rfl, dl, dh⟩
  · interval_cases d
    · exact widen (Upper3101DirectRankFour7045.d11r4h1At3101To3200.quote hl hh)
    · exact Upper3101DirectRankFour7045.d12r4h1At3101To3200.quote hl hh
  · interval_cases d
    · exact widen (Upper3101RankFour7045.d10r4h2Quote hl hh)
    · exact widen (Upper3101DirectRankFour7045.d11r4h2At3101To3200.quote hl hh)
    · exact Upper3101DirectRankFour7045.d12r4h2At3101To3200.quote hl hh

#print axioms quote

end Koala7000.Anchor25QCert.Upper3101RankFourDispatch7045
