import ProximityPrize.SubmissionLower.MiddlePencilWindow7045
import ProximityPrize.SubmissionLower.PencilWindowQuotesWidened7045
import ProximityPrize.SubmissionLower.MiddleRegularQuotes7045
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Anchor25QCert Koala7000.Closing
open Koala7014.Bezout4Cap (leClass4_refl)

theorem middle_1761_2030_7045 : WindowBound 1761 2030 272878210606244935 := by
  refine window_1761_2030_7045 ?_ ?_ ?_
  · intro m ml mh
    refine ⟨?_, ?_, ?_⟩
    · intro d r h hl hh regular
      exact Regular7045.quote (by omega) (by omega) regular
    · intro d r h hl
      omega
    · intro d r h hl
      omega
  · exact Koala7014.IsolatedJet22J.isolated_jet_22J_7014
  · intro m d r ml mh shape
    exact ⟨_, pencilWindowQuotesWidened7045 ml mh shape, leClass4_refl _⟩

#print axioms middle_1761_2030_7045

end Koala7039
