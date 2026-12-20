import ProximityPrize.SubmissionLower.MiddleScopedUpperBudget7045
import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.BankWitness7039
import ProximityPrize.SubmissionLower.MiddleFunding7045W20

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.MiddleBanks Koala7000.Cascade26A Koala7000.Closing
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

abbrev W20DirectQuotes7045 : Prop := UpperDirectQuotes7045 3101 3200

theorem window_3101_3200_of_projections_7045
    (coverage : ∀ m : ℕ, 3101 ≤ m → m ≤ 3200 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) (quotes : W20DirectQuotes7045)
    (pencil : TwoBound 3101 3200 8 23500000000000000)
    (triad : TriBound 3101 3200 11 36500000000000000) :
    WindowBound 3101 3200 272878210606244935 := by
  intro u d M Γ F hlo hhi
  have h122 : (122 : ℤ) ≤ M.overhead := (by decide : (122 : ℤ) ≤ 3101).trans hlo
  have hm : M.overhead ≤ 3439 := by omega
  have low : win704520.lo ≤ M.overhead.toNat := by change 3101 ≤ M.overhead.toNat; omega
  have high : M.overhead.toNat ≤ win704520.hi := by change M.overhead.toNat ≤ 3200; omega
  obtain ⟨banks⟩ := middle_banks_of_checks win704520 w20_7045_window_dimensions M F h122 hm low high
  refine Koala7000.MiddleWindow7000.middle_from_banks h22J M F (coverage _ low high)
    h122 hm win704520 banks ?_
  exact scoped_upper_budget_7045 (by decide) (by decide) (by decide) (by decide) w20_7045_sizes (by decide +kernel)
    w20_7045_plain w20_7045_pair w20_7045_triad (by decide) (by decide) pencil triad quotes

#print axioms window_3101_3200_of_projections_7045

end Koala7039
