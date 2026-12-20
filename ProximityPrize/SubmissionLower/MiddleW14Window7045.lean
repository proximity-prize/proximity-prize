import ProximityPrize.SubmissionLower.MiddleWindow7045W141
import ProximityPrize.SubmissionLower.MiddleWindow7045W142
import ProximityPrize.SubmissionLower.MiddleWindow7045W143
import ProximityPrize.SubmissionLower.MiddleWindow7045W144

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Cascade26A Koala7000.Closing
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.Anchor25QCert

def W14DirectQuotes : Prop :=
  ∀ {m d r : ℕ}, 2031 ≤ m → m ≤ 2340 →
    (r = 2 ∧ 9 ≤ d ∧ d ≤ 11 ∨ r = 3 ∧ 10 ≤ d ∧ d ≤ 11) →
    Quote false m d r 1 (383, 122, 58, 2350000)

theorem window_2031_2340_7045
    (coverage : ∀ m : ℕ, 2031 ≤ m → m ≤ 2340 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) (quotes : W14DirectQuotes) :
    WindowBound 2031 2340 272878210606244935 := by
  intro u d M Γ F hlo hhi
  by_cases h1 : M.overhead ≤ 2100
  · have q : W141DirectQuotes := fun hl hh route => quotes hl (by omega) route
    exact window_2031_2100_7045 (fun m hl hh => coverage m hl (by omega))
      h22J q u d M Γ F hlo h1
  by_cases h2 : M.overhead ≤ 2170
  · have q : W142DirectQuotes := fun hl hh route => quotes (by omega) (by omega) route
    exact window_2101_2170_7045 (fun m hl hh => coverage m (by omega) (by omega))
      h22J q u d M Γ F (by omega) h2
  by_cases h3 : M.overhead ≤ 2250
  · have q : W143DirectQuotes := fun hl hh route => quotes (by omega) (by omega) route
    exact window_2171_2250_7045 (fun m hl hh => coverage m (by omega) (by omega))
      h22J q u d M Γ F (by omega) h3
  have q : W144DirectQuotes := fun hl hh route => quotes (by omega) hh route
  exact window_2251_2340_7045 (fun m hl hh => coverage m (by omega) hh)
    h22J q u d M Γ F (by omega) hhi

#print axioms window_2031_2340_7045

end Koala7039
