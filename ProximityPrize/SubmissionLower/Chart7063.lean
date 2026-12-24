import ArkLib.Data.MvPolynomial.WeightedDegree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
set_option autoImplicit false
open MvPolynomial
namespace Chart7063
theorem sharper {R : Type*} [CommSemiring R] (Q : MvPolynomial (Fin 4) R)
    (E : ℕ) (h : weightedTotalDegree ![0,1,1,1] Q ≤ E) (j : ℕ) :
    weightedTotalDegree ![0,1,1,1] ((fun G : MvPolynomial (Fin 4) R => pderiv 1 G)^[j] Q) ≤ E-j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    apply (weightedTotalDegree_pderiv_le_sub _ 1 _).trans
    change _ - 1 ≤ E - (j+1)
    omega

theorem five (E : ℕ) (h : 4 ≤ E) (x : ℚ) :
    (∑ j : Fin 5, ((E - j.val : ℕ) : ℚ)*x^2) = ((5*E-10 : ℕ) : ℚ)*x^2 := by
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  have he : (∑ j : Fin 5, (E-j.val)) = 5*E-10 := by
    simp [Fin.sum_univ_succ]
    omega
  rw [he]

theorem price (E M Z : ℕ) (h : 4 ≤ E)
    (fee : Z*47727^2 + (5*E-10)*(131073*M)^2 ≤ 264000000000000000*47727^2) :
    (Z:ℚ) + ∑ j : Fin 5, ((E-j.val:ℕ):ℚ) * ((131073/47727:ℚ)*M)^2 ≤ 264000000000000000 := by
  rw [five E h]
  have H : (Z:ℚ)*47727^2 + ((5*E-10:ℕ):ℚ)*(131073*M)^2 ≤ (264000000000000000:ℚ)*47727^2 := by
    exact_mod_cast fee
  apply (mul_le_mul_iff_left₀ (show (0:ℚ)<47727^2 by norm_num)).mp
  convert H using 1; ring
end Chart7063
