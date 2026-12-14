import ProximityPrize.SubmissionLower.Cover6982
import ProximityPrize.SubmissionLower.Band78A1_Count
namespace Koala6978.Closing
open Koala6978Front ProximityPrize.Benchmark

def UpperCover6982 : Prop :=
  ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
    AnchoredFamily M Γ → 2512 ≤ M.overhead → M.overhead ≤ 33989 →
    ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w

theorem join6982 (ls : CJ0.ScalarList 179613 listCap)
    (low : WindowBound 1 2367 lowBudget78) (high : UpperCover6982) :
    ProtocolClaim 6982 295 937 := by
  apply protocol_from_list ls
  intro u D M Γ F lo hi
  by_cases h : M.overhead ≤ 2367
  · exact ⟨1, lo, (low u D M Γ F lo h).trans (le_of_eq windowBudget_1_eq.symm)⟩
  have hM : M.overhead = P1.ModelAt.overhead M := rfl
  by_cases h' : M.overhead ≤ 2511
  · exact ⟨2368, by omega, (Koala6978.Band78A1.count_window M Γ F (by omega) h').trans (by
      unfold windowBudget anchorReserve
      decide)⟩
  exact high u D M Γ F (by omega) hi

#print axioms join6982
end Koala6978.Closing
