import ProximityPrize.SubmissionLower.Cover6982
import ProximityPrize.SubmissionLower.ScalarBound6978
namespace Koala6978.Closing
open Koala6978Front ProximityPrize.Benchmark
theorem protocol_of_positive_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
      AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 33989 →
      ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w) :
    ProtocolClaim 6982 295 937 :=
  protocol_from_list Koala6978.ProfileList.scalar_list hPos
#print axioms protocol_of_positive_cover
end Koala6978.Closing
