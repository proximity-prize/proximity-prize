import ProximityPrize.SubmissionLower.QuinticSupply

set_option autoImplicit false
namespace Atlas71.Physical.Mixed.Numeric
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit

/-- Residual heights after applying the low, peak, corner and terrace bounds. -/
def Ridge7117 : Prop :=
  ∃ (g : Decoders) (w : K) (t : Finset K) (h m : ℕ)
    (r : I → K) (B V : Polynomial K) (f : Decoders) (a : ℕ),
    Chord r g t B V f a w ∧ 264940000000000000 = t.card ∧
    (∀ z ∈ t, 178305 ≤ (marks r (g z)).card) ∧
    h = B.natDegree+a ∧ a+1032 ≤ B.natDegree ∧ 1032 ≤ h ∧ h ≤ 1042 ∧ a ≤ 5 ∧ B.natDegree+a < 1043 ∧
    h < m+360 ∧ m ≤ h ∧
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C)

end Atlas71.Physical.Mixed.Numeric
