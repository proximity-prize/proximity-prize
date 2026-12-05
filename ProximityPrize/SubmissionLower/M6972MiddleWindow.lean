import ProximityPrize.SubmissionLower.R6970Height2313Count
import ProximityPrize.SubmissionLower.Z6970HeightJoin

set_option Elab.async false
set_option autoImplicit false

namespace Koala6972.MiddleWindow

theorem MiddleWindow2600 :
    ∀ u deleted (M : P1.ModelAt 33793 u deleted) Γ,
      P1.FamilyAt 179711 M Γ →
      2351 ≤ M.overhead → M.overhead ≤ 2600 →
      Γ.card ≤ 274812292605508766 := by
  intro u deleted M Γ F lo hi
  by_cases hEdge : M.overhead ≤ 2356
  · exact Research6970.Height2313.count M F lo hEdge
  · exact Research6969.Completed.count M F (by omega) hi

end Koala6972.MiddleWindow
