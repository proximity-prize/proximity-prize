import ProximityPrize.SubmissionLower.MiddleHighW177045
import ProximityPrize.SubmissionLower.MiddleHighRegularQuotes7045
import ProximityPrize.SubmissionLower.Packed7045Independent_38d210e68eeaeebc_0Bundle000
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Anchor25QCert Koala7000.Closing
open Koala7000.Cascade26A (patch patchBank)

theorem middle_2751_2900_7045 : WindowBound 2751 2900 272878210606244935 := by
  refine window_2751_2900_7045 ?_ ?_ ?_
  · intro m ml mh
    refine ⟨?_, ?_, ?_⟩
    · intro d r h hlo hhi
      omega
    · intro d r h hlo hhi regular _
      exact HighRegular7045.quote (by omega) mh regular
    · intro d r h hlo hhi hp
      simpa only [patchBank, if_pos (show m ≤ 3100 by omega)] using W17Rated7045.extra (by omega) mh (by simpa only [patch] using hp)
  · exact Koala7014.IsolatedJet22J.isolated_jet_22J_7014
  · intro m d ml mh shape
    exact W17Rated7045.exceptional (m := m) (by omega) mh shape

#print axioms middle_2751_2900_7045

end Koala7039
