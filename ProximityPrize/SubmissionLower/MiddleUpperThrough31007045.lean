import ProximityPrize.SubmissionLower.MiddleHighW18Rated7045
import ProximityPrize.SubmissionLower.W19Middle7045
import ProximityPrize.SubmissionLower.MiddleUpperRegularQuotes7045
import ProximityPrize.SubmissionLower.Packed7045Independent_38d210e68eeaeebc_0Bundle000

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Anchor25QCert Koala7000.Cascade26A Koala7000.Closing

private theorem regularCoverage_2901_3100_7045 {m : ℕ}
    (ml : 2901 ≤ m) (mh : m ≤ 3100) : Coverage44 m := by
  refine ⟨?_, ?_, ?_⟩
  · intro d r h hlo hhi
    omega
  · intro d r h hlo hhi regular _
    exact UpperRegular7045.quote ml (by omega) regular
  · intro d r h hlo hhi hp
    rcases (show r = 4 ∧ _ from hp) with ⟨rfl, shape⟩
    simpa only [patchBank, if_pos (show m ≤ 3100 by omega)] using Upper2901RankFour7045.quote ml mh shape

theorem middle_2901_3100_7045 : WindowBound 2901 3100 272878210606244935 := by
  intro u d M Γ F hlo hhi
  by_cases early : M.overhead ≤ 3000
  · exact window_2901_3000_regular_7045
      (fun _ lo hi => regularCoverage_2901_3100_7045 lo (by omega)) u d M Γ F hlo early
  exact window_3001_3100_regular_7045
    (fun _ lo hi => regularCoverage_2901_3100_7045 (by omega) hi) u d M Γ F (by omega) hhi

#print axioms middle_2901_3100_7045

end Koala7039
