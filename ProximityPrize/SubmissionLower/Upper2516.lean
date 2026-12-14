import ProximityPrize.SubmissionLower.Band2429_Count
import ProximityPrize.SubmissionLower.UpperCover82

set_option autoImplicit false
set_option Elab.async false
namespace Koala6978.Closing
open Koala6978Front

theorem cover2516 {u : Words} {D : Finset I} (M : AnchorModel u D)
    {Γ : Finset K} (F : AnchoredFamily M Γ)
    (lo : 2516 ≤ M.overhead) (hi : M.overhead ≤ 33989) :
    ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w := by
  have hM : M.overhead = P1.ModelAt.overhead M := rfl
  by_cases h : M.overhead ≤ 2668
  · exact ⟨2516, lo, (Band2429.count_window M Γ F lo h).trans (by
      unfold windowBudget anchorReserve
      decide)⟩
  · exact upperCover82 M F (by omega) hi
end Koala6978.Closing
