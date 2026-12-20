import ProximityPrize.SubmissionLower.MiddleUpperBudget7045
import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.BankWitness7039
import ProximityPrize.SubmissionLower.MiddleFunding7045W19

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.MiddleBanks Koala7000.Cascade26A Koala7000.Closing
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

abbrev W19DirectQuotes7045 : Prop := UpperDirectQuotes7045 3001 3100

theorem window_3001_3100_of_projections_7045
    (coverage : ∀ m : ℕ, 3001 ≤ m → m ≤ 3100 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) (quotes : W19DirectQuotes7045)
    (pencil : TwoBound 2901 3100 8 20500000000000000)
    (triad : TriBound 2901 3100 11 36500000000000000) :
    WindowBound 3001 3100 272878210606244935 := by
  intro u d M Γ F hlo hhi
  have h122 : (122 : ℤ) ≤ M.overhead := (by decide : (122 : ℤ) ≤ 3001).trans hlo
  have hm : M.overhead ≤ 3439 := by omega
  have low : win704519.lo ≤ M.overhead.toNat := by change 3001 ≤ M.overhead.toNat; omega
  have high : M.overhead.toNat ≤ win704519.hi := by change M.overhead.toNat ≤ 3100; omega
  obtain ⟨banks⟩ := middle_banks_of_checks win704519 w19_7045_window_dimensions M F h122 hm low high
  refine Koala7000.MiddleWindow7000.middle_from_banks h22J M F (coverage _ low high)
    h122 hm win704519 banks ?_
  exact upper_budget_7045 (by decide) (by decide) w19_7045_sizes (by decide +kernel)
    w19_7045_plain w19_7045_pair w19_7045_triad (by decide) (by decide) pencil triad quotes

#print axioms window_3001_3100_of_projections_7045

end Koala7039
