import ProximityPrize.SubmissionLower.Packed7045Independent_38d210e68eeaeebc_0Bundle000

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.W16Rated7045

theorem exceptional {m d r : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750)
    (shape : (r = 2 ∧ (d = 1 ∨ d = 9 ∨ d = 10 ∨ d = 11)) ∨
      (r = 3 ∧ (d = 10 ∨ d = 11))) :
    Quote true m d r 1 (466,148,74,2350000) := by
  rcases shape with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact D1R2H1.quote hl hh
  · exact D9R2H1.quote hl hh
  · exact D10R2H1.quote hl hh
  · exact D11R2H1.quote hl hh
  · exact D10R3H1.quote hl hh
  · exact D11R3H1.quote hl hh

theorem extra {m d r h : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750)
    (shape : r = 4 ∧ ((h = 1 ∧ 11 ≤ d ∧ d ≤ 12) ∨ (h = 2 ∧ 10 ≤ d ∧ d ≤ 12))) :
    Quote true m d r h (466,148,74,2350000) := by
  rcases shape with ⟨rfl, ⟨rfl, hdl, hdh⟩ | ⟨rfl, hdl, hdh⟩⟩
  · interval_cases d
    · exact D11R4H1.quote hl hh
    · exact D12R4H1.quote hl hh
  · interval_cases d
    · exact D10R4H2.quote hl hh
    · exact D11R4H2.quote hl hh
    · exact D12R4H2.quote hl hh

#print axioms exceptional
#print axioms extra

end Koala7000.Anchor25QCert.W16Rated7045
