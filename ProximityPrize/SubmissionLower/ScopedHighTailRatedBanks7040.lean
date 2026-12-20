import ProximityPrize.SubmissionLower.ScopedHighTailLateBank7040
import ProximityPrize.SubmissionLower.ScopedHighTailEarlyQuotes7040
import ProximityPrize.SubmissionLower.ScopedHighTailProjections7040
import ProximityPrize.SubmissionLower.LateRegularDispatch7040
import ProximityPrize.SubmissionLower.LateCheapDispatch7040

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Anchor25QCert
open Koala7000.Closing (WindowBound)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.ReverseCheck (middleCap)
open Koala7024

theorem high_tail_late_bank_books : HighTailLateBankBooks where
  regular := by
    intro m d r h H hLo hHi hH hDegree _ hLayer hRegular
    apply LateRegular7040.regular_quote_wide hLo hHi hH hDegree hLayer
    unfold LateRegular7040.Ordinary
    unfold exceptional bonus wideCase at hRegular
    dsimp only at hRegular
    omega
  cheap := by
    intro m d r h H hLo hHi hH hCheap hOther
    apply LateCheap7040.cheap_quote_wide hLo hHi hH
    unfold LateCheap7040.Cheap
    unfold HighTailCheap at hCheap
    omega

theorem scoped_high_tail_mounted (isolated : IsolatedJet22JSpec7014) :
    WindowBound 2901 3349 middleCap :=
  high_tail_fractional_middle_late_bank high_tail_rated_early high_tail_late_bank_books
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide⟩ high_tail_projections isolated

#print axioms scoped_high_tail_mounted

end Koala7039
