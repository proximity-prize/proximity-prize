-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart101

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
namespace Weights
variable (W : Weights c j w P L)
def total := ∑ z ∈ c, W.m z
end Weights
end Koala73.Geometry
end
end
