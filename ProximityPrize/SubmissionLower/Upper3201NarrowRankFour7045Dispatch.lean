import ProximityPrize.SubmissionLower.Upper3201NarrowRankFour7045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Dispatch

theorem quote {m d h : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3280)
    (shape : (h = 1 ∧ 11 ≤ d ∧ d ≤ 12) ∨ (h = 2 ∧ 10 ≤ d ∧ d ≤ 12)) :
    Quote true m d 4 h (505,160,78,2350000) := by
  rcases shape with ⟨rfl, dl, dh⟩ | ⟨rfl, dl, dh⟩
  · interval_cases d
    · exact Upper3201NarrowRankFour7045.d11r4h1At3201To3280.quote hl hh
    · exact Upper3201NarrowRankFour7045.d12r4h1At3201To3280.quote hl hh
  · interval_cases d
    · exact Upper3201NarrowRankFour7045.d10r4h2At3201To3280.quote hl hh
    · exact Upper3201NarrowRankFour7045.d11r4h2At3201To3280.quote hl hh
    · exact Upper3201NarrowRankFour7045.d12r4h2At3201To3280.quote hl hh

#print axioms quote

end Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Dispatch
