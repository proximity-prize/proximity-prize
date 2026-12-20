import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.Packed7045Independent_317c0e185d455fb3_0Bundle000
import ProximityPrize.SubmissionLower.PencilQuote7045D10R3H1761To2030
import ProximityPrize.SubmissionLower.PencilQuote7045D11R3H1761To2030
import ProximityPrize.SubmissionLower.PencilQuote7045D1R2H1761To2030
import ProximityPrize.SubmissionLower.PencilQuote7045D2R2H1761To2030
import ProximityPrize.SubmissionLower.PencilQuote7045D3R2H1761To2030
import ProximityPrize.SubmissionLower.PencilQuote7045D5R3H1761To2030
import ProximityPrize.SubmissionLower.PencilQuote7045D6R3H1761To2030
import ProximityPrize.SubmissionLower.PencilQuote7045D7R3H1761To2030
import ProximityPrize.SubmissionLower.PencilQuote7045D8R2H1761To2030
import ProximityPrize.SubmissionLower.PencilQuote7045D8R3H1761To2030
import ProximityPrize.SubmissionLower.PencilQuote7045D9R2H1761To2030
import ProximityPrize.SubmissionLower.PencilQuote7045D9R3H1761To2030

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.PencilQuotes7045

private theorem quoteDegreeMono {m d r h D D' w u A : ℕ} (hD : D ≤ D')
    (q : Quote false m d r h (D,w,u,A)) : Quote false m d r h (D',w,u,A) := by
  intro hh0 hh1 hr0 hr1 hd0 hd1
  obtain ⟨lo, hi, hlo, hhi, htop, bound⟩ := q hh0 hh1 hr0 hr1 hd0 hd1
  refine ⟨lo, hi, hlo, hhi, htop, ?_⟩
  intro a lam ha0 ha1 hl0 hl1
  obtain ⟨bk, pole, s, c, bm, mc, p2, p3, hbD, more⟩ := bound ha0 ha1 hl0 hl1
  exact ⟨bk, pole, s, c, bm, mc, p2, p3, hbD.trans hD, more⟩

private theorem quoteD1R2 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 1 2 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D1R2H1761To2030.valid (by omega) hhi (by decide) D1R2H1761To2030.tested)

private theorem quoteD2R2 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 2 2 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D2R2H1761To2030.valid (by omega) hhi (by decide) D2R2H1761To2030.tested)

private theorem quoteD3R2 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 3 2 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D3R2H1761To2030.valid (by omega) hhi (by decide) D3R2H1761To2030.tested)

private theorem quoteD5R3 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 5 3 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D5R3H1761To2030.valid (by omega) hhi (by decide) D5R3H1761To2030.tested)

private theorem quoteD6R3 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 6 3 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D6R3H1761To2030.valid (by omega) hhi (by decide) D6R3H1761To2030.tested)

private theorem quoteD7R3 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 7 3 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D7R3H1761To2030.valid (by omega) hhi (by decide) D7R3H1761To2030.tested)

private theorem quoteD8R2 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 8 2 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D8R2H1761To2030.valid (by omega) hhi (by decide) D8R2H1761To2030.tested)

private theorem quoteD8R3 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 8 3 1 (388,122,58,2350000) := by
  exact quote_book D8R3H1761To2030.valid (by omega) hhi (by decide) D8R3H1761To2030.tested

private theorem quoteD9R2 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 9 2 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D9R2H1761To2030.valid (by omega) hhi (by decide) D9R2H1761To2030.tested)

private theorem quoteD9R3 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 9 3 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D9R3H1761To2030.valid (by omega) hhi (by decide) D9R3H1761To2030.tested)

private theorem quoteD10R2 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 10 2 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D10R2H1761To2030.valid (by omega) hhi (by decide) D10R2H1761To2030.tested)

private theorem quoteD10R3 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 10 3 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D10R3H1761To2030.valid (by omega) hhi (by decide) D10R3H1761To2030.tested)

private theorem quoteD11R2 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 11 2 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D11R2H1761To2030.valid (by omega) hhi (by decide) D11R2H1761To2030.tested)

private theorem quoteD11R3 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 11 3 1 (388,122,58,2350000) := by
  exact quoteDegreeMono (show 383 ≤ 388 by decide) (quote_book D11R3H1761To2030.valid (by omega) hhi (by decide) D11R3H1761To2030.tested)

end Koala7000.Anchor25QCert.PencilQuotes7045

namespace Koala7039

open Koala7000.Anchor25QCert
open Koala7000.Anchor25QCert.PencilQuotes7045

theorem pencilWindowQuotesWidened7045
    {m d r : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030)
    (hshape : (r = 2 ∧ 1 ≤ d ∧ d ≤ 11 ∧ ¬(4 ≤ d ∧ d ≤ 7)) ∨
      (r = 3 ∧ 5 ≤ d ∧ d ≤ 11)) : Quote false m d r 1 (388,122,58,2350000) := by
  rcases hshape with ⟨rfl, hdlo, hdhi, hskip⟩ | ⟨rfl, hdlo, hdhi⟩
  · interval_cases d
    all_goals first
      | exact quoteD1R2 hlo hhi
      | exact quoteD2R2 hlo hhi
      | exact quoteD3R2 hlo hhi
      | exact quoteD8R2 hlo hhi
      | exact quoteD9R2 hlo hhi
      | exact quoteD10R2 hlo hhi
      | exact quoteD11R2 hlo hhi
      | omega
  · interval_cases d
    · exact quoteD5R3 hlo hhi
    · exact quoteD6R3 hlo hhi
    · exact quoteD7R3 hlo hhi
    · exact quoteD8R3 hlo hhi
    · exact quoteD9R3 hlo hhi
    · exact quoteD10R3 hlo hhi
    · exact quoteD11R3 hlo hhi

theorem pencilWindowD8Widened7045 {m : ℕ} (hlo : 1761 ≤ m) (hhi : m ≤ 2030) :
    Quote false m 8 3 1 (388,122,58,2350000) := quoteD8R3 hlo hhi

#print axioms pencilWindowQuotesWidened7045

end Koala7039
