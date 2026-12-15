import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof
import Mathlib.Algebra.Polynomial.Taylor

/-! The two translated-order definitions used by Proof06. Adapted
from Part09 of the independent 69.79 argument. -/
set_option autoImplicit false
namespace Koala6979.Part09
noncomputable section
variable {A : Type} [CommRing A] {n : ℕ}
/-- Translation at an arbitrary coefficient ring point. -/
def shift (y : Fin n → A) : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) A :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (y i))

/-- At y = jet S this specializes definitionally to K1_13.OrderAt. -/
def TranslatedOrder (P : MvPolynomial (Fin n) A) (y : Fin n → A) (r : ℕ) : Prop :=
  ∀ e ∈ (shift y P).support, r ≤ e.degree

end
end Koala6979.Part09
