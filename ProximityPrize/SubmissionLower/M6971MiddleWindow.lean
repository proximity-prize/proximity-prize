import ProximityPrize.SubmissionLower.R6970Height2313Count
import ProximityPrize.SubmissionLower.Z6970HeightJoin

set_option Elab.async false
set_option autoImplicit false

namespace Koala6971.MiddleWindow

theorem MiddleWindow2579 :
    ∀ u deleted (M : P1.ModelAt 33775 u deleted) Γ,
      P1.FamilyAt 179720 M Γ →
      2330 ≤ M.overhead → M.overhead ≤ 2579 →
      Γ.card ≤ 274817704529640950 := by
  intro u deleted M Γ F lo hi
  by_cases hEdge : M.overhead ≤ 2335
  · exact Research6970.Height2313.count M F lo hEdge
  · exact Research6969.Completed.count M F (by omega) hi

end Koala6971.MiddleWindow
