-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart015

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {b : ℚ} {P : Ideal (MvPolynomial σ k)} {T S : Finset (σ → k)}
  {r t N : ℕ}
theorem Concentrated.often (h : Concentrated b T P) :
    ∃ᶠ n : ℕ in atTop, rate h.p P * (n : ℚ)^dim P < (volume P (sites T P) n : ℚ) := by
  by_contra hn
  have he := not_frequently.mp hn
  apply h.chosen.heavy
  refine ⟨Polynomial.monomial (dim P) (rate h.p P),?_,?_,?_⟩
  · rw [Polynomial.natDegree_monomial]; split <;> omega
  · simp [Polynomial.coeff_monomial]
  · filter_upwards [he] with n hh
    rw [Polynomial.eval_monomial,←volume_sites]
    exact le_of_not_gt hh
end Koala73.Geometry
end
end
