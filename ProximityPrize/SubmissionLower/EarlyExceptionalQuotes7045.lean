import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.Packed7045Independent_317c0e185d455fb3_0Bundle000

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.EarlyExceptional7045

theorem agreement : T7014 = 179002 := by decide

theorem rankTwo {m d : ℕ} (hlo : 122 ≤ m) (hhi : m ≤ 1760)
    (hdlo : 1 ≤ d) (hdhi : d ≤ 11) : Quote false m d 2 1 (383,122,58,2350000) := by
  interval_cases d
  · exact quote_book D1R2.valid hlo hhi (by decide) D1R2.tested
  · exact quote_book D2R2.valid hlo hhi (by decide) D2R2.tested
  · exact quote_book D3R2.valid hlo hhi (by decide) D3R2.tested
  · exact quote_book D4R2.valid hlo hhi (by decide) D4R2.tested
  · exact quote_book D5R2.valid hlo hhi (by decide) D5R2.tested
  · exact quote_book D6R2.valid hlo hhi (by decide) D6R2.tested
  · exact quote_book D7R2.valid hlo hhi (by decide) D7R2.tested
  · exact quote_book D8R2.valid hlo hhi (by decide) D8R2.tested
  · exact quote_book D9R2.valid hlo hhi (by decide) D9R2.tested
  · exact quote_book D10R2.valid hlo hhi (by decide) D10R2.tested
  · exact quote_book D11R2.valid hlo hhi (by decide) D11R2.tested

theorem rankThree {m d : ℕ} (hlo : 122 ≤ m) (hhi : m ≤ 1760)
    (hdlo : 5 ≤ d) (hdhi : d ≤ 11) : Quote false m d 3 1 (383,122,58,2350000) := by
  interval_cases d
  · exact quote_book D5R3.valid hlo hhi (by decide) D5R3.tested
  · exact quote_book D6R3.valid hlo hhi (by decide) D6R3.tested
  · exact quote_book D7R3.valid hlo hhi (by decide) D7R3.tested
  · exact quote_book D8R3.valid hlo hhi (by decide) D8R3.tested
  · exact quote_book D9R3.valid hlo hhi (by decide) D9R3.tested
  · exact quote_book D10R3.valid hlo hhi (by decide) D10R3.tested
  · exact quote_book D11R3.valid hlo hhi (by decide) D11R3.tested

theorem quote {m d r : ℕ} (hlo : 122 ≤ m) (hhi : m ≤ 1760)
    (hshape : (r = 2 ∧ 1 ≤ d ∧ d ≤ 11) ∨ (r = 3 ∧ 5 ≤ d ∧ d ≤ 11)) :
    Quote false m d r 1 (383,122,58,2350000) := by
  rcases hshape with ⟨rfl, hdlo, hdhi⟩ | ⟨rfl, hdlo, hdhi⟩
  · exact rankTwo hlo hhi hdlo hdhi
  · exact rankThree hlo hhi hdlo hdhi

#print axioms quote
end Koala7000.Anchor25QCert.EarlyExceptional7045
