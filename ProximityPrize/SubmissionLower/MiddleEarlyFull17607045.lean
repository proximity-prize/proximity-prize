import ProximityPrize.SubmissionLower.MiddleEarlyCells17607045
import ProximityPrize.SubmissionLower.MiddleRegularQuotes7045
import ProximityPrize.SubmissionLower.EarlyExceptionalQuotes7045
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Anchor25QCert Koala7000.Closing

theorem middle_122_1760_7045 : WindowBound 122 1760 272878210606244935 := by
  refine early_window_of_cells (limit := 1760) (by decide) ?_ ?_ ?_ early_cells_7045_1760
  · intro m ml mh
    refine ⟨?_, ?_, ?_⟩
    · intro d r h hl hh regular
      exact Regular7045.quote ml (by omega) regular
    · intro d r h hl
      omega
    · intro d r h hl
      omega
  · exact Koala7014.IsolatedJet22J.isolated_jet_22J_7014
  · intro m d r ml mh shape
    exact EarlyExceptional7045.quote ml (by omega) shape

#print axioms middle_122_1760_7045

end Koala7039
