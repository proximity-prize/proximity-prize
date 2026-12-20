import ProximityPrize.SubmissionLower.MiddleHighW19Caps7045
import ProximityPrize.SubmissionLower.Upper2901ProjectionD87045
import ProximityPrize.SubmissionLower.Upper2901ProjectionD117045
import ProximityPrize.SubmissionLower.Packed7045Independent_38d210e68eeaeebc_0Bundle000
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Cascade26A Koala7000.Closing
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

theorem window_3001_3100_7045
    (coverage : ∀ m : ℕ, 3001 ≤ m → m ≤ 3100 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) (quotes : W19DirectQuotes7045) :
    WindowBound 3001 3100 272878210606244935 :=
  window_3001_3100_of_projections_7045 coverage h22J quotes
    @Projection.projected2901_8_7045 @Projection.projected2901_11_7045

#print axioms window_3001_3100_7045

theorem window_3001_3100_checked_7045
    (coverage : ∀ m : ℕ, 3001 ≤ m → m ≤ 3100 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) : WindowBound 3001 3100 272878210606244935 :=
  window_3001_3100_7045 coverage h22J fun hl hh dl dh =>
    Koala7000.Anchor25QCert.Upper2901DirectQuotes7045.quote (by omega) hh dl dh

#print axioms window_3001_3100_checked_7045

theorem window_3001_3100_regular_7045
    (coverage : ∀ m : ℕ, 3001 ≤ m → m ≤ 3100 → Coverage44 m) :
    WindowBound 3001 3100 272878210606244935 :=
  window_3001_3100_checked_7045 coverage Koala7014.IsolatedJet22J.isolated_jet_22J_7014

#print axioms window_3001_3100_regular_7045

end Koala7039
