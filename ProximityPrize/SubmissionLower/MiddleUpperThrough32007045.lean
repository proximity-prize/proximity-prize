import ProximityPrize.SubmissionLower.MiddleUpperThrough31007045
import ProximityPrize.SubmissionLower.W20Middle7045
import ProximityPrize.SubmissionLower.Upper3101RankFourDispatch7045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Anchor25QCert Koala7000.Cascade26A Koala7000.Closing

private theorem regularCoverage_3101_3200_7045 {m : ℕ}
    (ml : 3101 ≤ m) (mh : m ≤ 3200) : Coverage44 m := by
  refine ⟨?_, ?_, ?_⟩
  · intro d r h hlo hhi
    omega
  · intro d r h hlo hhi regular _
    exact UpperRegular7045.quote (by omega) mh regular
  · intro d r h hlo hhi hp
    unfold patch at hp
    rcases hp with ⟨rfl, shape⟩
    simpa only [patchBank, if_neg (by omega : ¬ m ≤ 3100), if_pos mh] using
      Upper3101RankFourDispatch7045.quote ml mh shape

theorem middle_2901_3200_7045 : WindowBound 2901 3200 272878210606244935 := by
  intro u d M Γ F hlo hhi
  by_cases early : M.overhead ≤ 3100
  · exact middle_2901_3100_7045 u d M Γ F hlo early
  exact window_3101_3200_regular_7045
    (fun _ ml mh => regularCoverage_3101_3200_7045 ml mh) u d M Γ F (by omega) hhi

#print axioms middle_2901_3200_7045

end Koala7039
