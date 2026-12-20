import ProximityPrize.SubmissionLower.MiddleEarlyPairBudget7045
import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.BankWitness7039

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Cascade26A Koala7000.Closing Koala7000.MiddleBanks
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

theorem window_1761_2030_7045
    (coverage : ∀ m : ℕ, 1761 ≤ m → m ≤ 2030 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) (quotes : PencilWindowQuotes7045) :
    WindowBound 1761 2030 272878210606244935 := by
  intro u d M Γ F hlo hhi
  have h122 : (122 : ℤ) ≤ M.overhead := (by decide : (122 : ℤ) ≤ 1761).trans hlo
  have hm : M.overhead ≤ 3439 := by omega
  have low : win704631.lo ≤ M.overhead.toNat := by change 1761 ≤ M.overhead.toNat; omega
  have high : M.overhead.toNat ≤ win704631.hi := by change M.overhead.toNat ≤ 2030; omega
  obtain ⟨banks⟩ := middle_banks_of_checks win704631 w131_7045_window_dimensions M F
    h122 hm low high
  exact Koala7000.MiddleWindow7000.middle_from_banks h22J M F (coverage _ low high)
    h122 hm win704631 banks (w13_budget_narrow_7045 quotes)

#print axioms window_1761_2030_7045

end Koala7039
