import ProximityPrize.SubmissionLower.MiddleHighW20Caps7045
import ProximityPrize.SubmissionLower.Upper3101ProjectionD87045
import ProximityPrize.SubmissionLower.Upper3101ProjectionD117045
import ProximityPrize.SubmissionLower.Packed7045Independent_38d210e68eeaeebc_0Bundle000
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Cascade26A Koala7000.Closing
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

theorem window_3101_3200_7045
    (coverage : ∀ m : ℕ, 3101 ≤ m → m ≤ 3200 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) : WindowBound 3101 3200 272878210606244935 :=
  window_3101_3200_of_projections_7045 coverage h22J
    @Koala7000.Anchor25QCert.Upper3101DirectQuotes7045.quote
    @Projection.projected3101_8_7045 @Projection.projected3101_11_7045

theorem window_3101_3200_regular_7045
    (coverage : ∀ m : ℕ, 3101 ≤ m → m ≤ 3200 → Coverage44 m) :
    WindowBound 3101 3200 272878210606244935 :=
  window_3101_3200_7045 coverage Koala7014.IsolatedJet22J.isolated_jet_22J_7014

#print axioms window_3101_3200_regular_7045

end Koala7039
