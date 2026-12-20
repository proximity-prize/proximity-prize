import ProximityPrize.SubmissionLower.MiddleW14Window7045
import ProximityPrize.SubmissionLower.Packed7045Independent_38d210e68eeaeebc_0Bundle000
import ProximityPrize.SubmissionLower.MiddleRegularQuotes7045
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Anchor25QCert Koala7000.Closing

theorem middle_2031_2340_7045 : WindowBound 2031 2340 272878210606244935 := by
  refine window_2031_2340_7045 ?_ ?_ W14LateQuotes7045.quote
  · intro m ml mh
    refine ⟨?_, ?_, ?_⟩
    · intro d r h hlo hhi regular
      exact Regular7045.quote (by omega) (by omega) regular
    · intro d r h hlo
      omega
    · intro d r h hlo
      omega
  · exact Koala7014.IsolatedJet22J.isolated_jet_22J_7014

#print axioms middle_2031_2340_7045

end Koala7039
