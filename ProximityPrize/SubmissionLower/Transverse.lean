import ProximityPrize.SubmissionLower.Directions
import ProximityPrize.SubmissionLower.Local
import Mathlib.Algebra.MvPolynomial.Variables

namespace Koala6977.Shadow

open MvPolynomial

noncomputable section
set_option maxHeartbeats 1000000

variable {k : Type*} [Field k]
local notation "S" => MvPolynomial (Fin 4) k

/-- The two elimination pivots give a triangular Jacobian minor. -/
theorem minor_of_sep_pair (P : Ideal S) [P.IsPrime]
    (i : Fin 4) (f : S) (j : Fin 3) (g : MvPolynomial (Fin 3) k)
    (hf : f ∈ P) (hdf : pderiv i f ∉ P) (hg : rename i.succAbove g ∈ P)
    (hdg : rename i.succAbove (pderiv j g) ∉ P) :
    ∃ F G : S, F ∈ P ∧ G ∈ P ∧ ∃ a b : Fin 4,
      pderiv a F * pderiv b G - pderiv b F * pderiv a G ∉ P := by
  refine ⟨f, rename i.succAbove g, hf, hg, i, i.succAbove j, ?_⟩
  have hz : pderiv i (rename i.succAbove g) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp (vars_rename i.succAbove g h)
    exact Fin.succAbove_ne i l hl
  have hi : Function.Injective i.succAbove := by apply Fin.succAbove_right_injective
  rw [hz, mul_zero, sub_zero, pderiv_rename hi]
  exact fun h => hdg (((inferInstance : P.IsPrime).mem_or_mem h).resolve_left hdf)
























































end
end Koala6977.Shadow
