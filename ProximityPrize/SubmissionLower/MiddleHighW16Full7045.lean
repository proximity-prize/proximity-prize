import ProximityPrize.SubmissionLower.MiddleHighW167045
import ProximityPrize.SubmissionLower.MiddleHighRegularQuotes7045
import ProximityPrize.SubmissionLower.W16RatedQuotes7045
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Anchor25QCert Koala7000.Closing
open Koala7000.Cascade26A (patch patchBank)

theorem middle_2601_2750_7045 : WindowBound 2601 2750 272878210606244935 := by
  refine window_2601_2750_7045 ?_ ?_ ?_
  · intro m ml mh
    refine ⟨?_, ?_, ?_⟩
    · intro d r h hlo hhi
      omega
    · intro d r h hlo hhi regular _
      exact HighRegular7045.quote ml (by omega) regular
    · intro d r h hlo hhi hp
      simpa only [patchBank, if_pos (show m ≤ 3100 by omega)] using W16Rated7045.extra ml mh (by simpa only [patch] using hp)
  · exact Koala7014.IsolatedJet22J.isolated_jet_22J_7014
  · intro m d r ml mh shape
    exact W16Rated7045.exceptional ml mh (by omega)

#print axioms middle_2601_2750_7045

end Koala7039
