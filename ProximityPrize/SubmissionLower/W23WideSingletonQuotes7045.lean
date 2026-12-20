import ProximityPrize.SubmissionLower.W23ScopedD10H27045
import ProximityPrize.SubmissionLower.W23ScopedD11H17045
import ProximityPrize.SubmissionLower.W23ScopedD11H27045
import ProximityPrize.SubmissionLower.W23ScopedD12H17045
import ProximityPrize.SubmissionLower.W23ScopedD12H27045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7000.Anchor25QCert.W23WideSingletonQuotes7045

def wideCap : Ceiling := (560, 179, 88, 6000000)

theorem quote_le {hi : Bool} {m d r h : ℕ} {small large : Ceiling}
    (hD : small.1 ≤ large.1) (hw : small.2.1 ≤ large.2.1)
    (hu : small.2.2.1 ≤ large.2.2.1) (hA : small.2.2.2 ≤ large.2.2.2)
    (smallQuote : Quote hi m d r h small) : Quote hi m d r h large := by
  rcases small with ⟨D, w, u, A⟩
  rcases large with ⟨D', w', u', A'⟩
  intro h1 h2 h3 h4 h5 h6
  obtain ⟨lo, high, hmlo, hmhi, hmax, offered⟩ := smallQuote h1 h2 h3 h4 h5 h6
  refine ⟨lo, high, hmlo, hmhi, hmax, ?_⟩
  intro a lam ha1 ha2 hl hh
  obtain ⟨bank, pole, s, c, bonus, mc, p2, p3, hbD, hbw, hbu, hbA, rest⟩ := offered ha1 ha2 hl hh
  exact ⟨bank, pole, s, c, bonus, mc, p2, p3,
    hbD.trans hD, hbw.trans hw, hbu.trans hu, hbA.trans hA, rest⟩

theorem quote {m d h : ℕ} (ml : 3350 ≤ m) (mh : m ≤ 3439)
    (dl : 11 ≤ d) (dh : d ≤ 12) (hl : 1 ≤ h) (hh : h ≤ 2) : Quote true m d 4 h wideCap := by
  interval_cases d <;> interval_cases h
  · exact quote_le (by decide) (by decide) (by decide) (by decide) (W23ScopedD11H17045.quote ml mh)
  · exact quote_le (by decide) (by decide) (by decide) (by decide) (W23ScopedD11H27045.quote ml mh)
  · exact quote_le (by decide) (by decide) (by decide) (by decide) (W23ScopedD12H17045.quote ml mh)
  · exact quote_le (by decide) (by decide) (by decide) (by decide) (W23ScopedD12H27045.quote ml mh)

theorem narrow_d10 {m : ℕ} (ml : 3350 ≤ m) (mh : m ≤ 3439) :
    Quote true m 10 4 2 (505, 163, 81, 3500000) :=
  quote_le (by decide) (by decide) (by decide) (by decide) (W23ScopedD10H27045.quote ml mh)

#print axioms quote
#print axioms narrow_d10

end Koala7000.Anchor25QCert.W23WideSingletonQuotes7045
