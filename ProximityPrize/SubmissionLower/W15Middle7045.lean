import ProximityPrize.SubmissionLower.MiddleLowW157045
import ProximityPrize.SubmissionLower.W15ProjectionD87045
import ProximityPrize.SubmissionLower.W15ProjectionD117045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Cascade26A Koala7000.Closing
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

theorem window_2341_2600_7045
    (coverage : ∀ m : ℕ, 2341 ≤ m → m ≤ 2600 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) (quotes : W15DirectQuotes7045) :
    WindowBound 2341 2600 272878210606244935 :=
  window_2341_2600_of_projections_7045 coverage h22J quotes
    @Projection.projected2341_8_7045 @Projection.projected2341_11_7045

#print axioms window_2341_2600_7045

end Koala7039
