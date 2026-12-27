import ProximityPrize.SubmissionLower.LiftSplit
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)

def HasLift (g : Decoders) (w : K) (t : Finset K) (h τ C : ℕ) : Prop :=
  6 ≤ C ∧ C ≤ τ ∧
    ∃ D : PoleData h, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      (∀ z ∈ t, MarkResidues D (z-w) (g z)) ∧
      ∃ b, 178363+2*b+2 ≤ 131071+h+τ ∧ ∀ i, SplitAt (D.block i) C b

end Atlas71.Lift
end
