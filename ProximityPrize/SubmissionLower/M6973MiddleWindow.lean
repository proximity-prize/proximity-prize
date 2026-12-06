import ProximityPrize.SubmissionLower.R6970Height2313Count_73
import ProximityPrize.SubmissionLower.Z6970HeightJoin_73

set_option Elab.async false
set_option autoImplicit false

/-!
# Middle window of the 69.73 proof (`A = 179,701`, `H = 33,813`)

Heights `2372 ≤ M.overhead ≤ 2622`, budget `274,812,146,568,280,398 = windowBudget 2372`.
The window is the 69.72 middle window (`M6972MiddleWindow`, `[2351, 2600]` at `A = 179,711`) shifted by
`+21` heights, with the top band one height longer (`[2476, 2622]`): edge band `[2372, 2377]`
(`Research6970.Height2313.count`), then `[2378, 2622]` (`Research6969.Completed.count`).
All `*_73` modules are retuned siblings of the 69.72 modules of the same name.
-/

namespace Koala6973.MiddleWindow

theorem MiddleWindow2622 :
    ∀ u deleted (M : P1.ModelAt 33813 u deleted) Γ,
      P1.FamilyAt 179701 M Γ →
      2372 ≤ M.overhead → M.overhead ≤ 2622 →
      Γ.card ≤ 274812146568280398 := by
  intro u deleted M Γ F lo hi
  by_cases hEdge : M.overhead ≤ 2377
  · exact Research6970.Height2313.count M F lo hEdge
  · exact Research6969.Completed.count M F (by omega) hi

end Koala6973.MiddleWindow
