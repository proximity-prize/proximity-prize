import ProximityPrize.SubmissionLower.Upper3201NarrowRankFour7045Dispatch
import ProximityPrize.SubmissionLower.Packed7045Independent_38d210e68eeaeebc_0Bundle000

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.W22RatedRankFour7045

private theorem widen {m d h : ℕ} (hq : Quote true m d 4 h (505,162,78,2350000)) :
    Quote true m d 4 h (518,166,81,3200000) := by
  intro h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨lo,hi,hlo,hhi,hmax,hw⟩ := hq h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨lo,hi,hlo,hhi,hmax,?_⟩
  intro a lam ha haMax hStart hLimit
  obtain ⟨bank,direct,s,c,mode,mc,pair,tri,hD,hw,hu,hA,hTail⟩ := hw ha haMax hStart hLimit
  exact ⟨bank,direct,s,c,mode,mc,pair,tri,hD.trans (by decide),hw.trans (by decide),
    hu.trans (by decide),hA.trans (by decide),hTail⟩

theorem quote {m d h : ℕ} (hLo : 3281 ≤ m) (hHi : m ≤ 3349)
    (patch : (d = 11 ∨ d = 12) ∧ h = 1 ∨ (d = 10 ∨ d = 11 ∨ d = 12) ∧ h = 2) :
    Quote true m d 4 h (518,166,81,3200000) := by
  rcases patch with ⟨hd,rfl⟩ | ⟨hd,rfl⟩
  · rcases hd with rfl | rfl
    · exact widen (W22ScopedRankFour7045.D11H1.quote hLo hHi)
    · exact W22ScopedRankFour7045.D12H1.quote hLo hHi
  · rcases hd with rfl | rfl | rfl
    · exact widen (W22ScopedRankFour7045.D10H2.quote hLo hHi)
    · exact widen (W22ScopedRankFour7045.D11H2.quote hLo hHi)
    · exact W22ScopedRankFour7045.D12H2.quote hLo hHi

#print axioms quote

end Koala7000.Anchor25QCert.W22RatedRankFour7045
