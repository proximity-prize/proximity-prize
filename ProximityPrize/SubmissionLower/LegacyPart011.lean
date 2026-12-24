-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart010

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
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
def dotC (p : Poly) : Poly := mix p.support fun a => Polynomial.derivative (p.coeff a)
theorem coeff_dotC (p : Poly) (a : σ →₀ ℕ) :
    (dotC p).coeff a = Polynomial.derivative (p.coeff a) := by
  rw [dotC,mix,coeff_sum]
  by_cases ha : a ∈ p.support
  · simp [coeff_monomial,ha]
  · have h := notMem_support_iff.mp ha
    simp [coeff_monomial,ha,h]
theorem dotC_support (p : Poly) : (dotC p).support ⊆ p.support :=
  fun _ ha => ((mix_support _ _).mp ha).1
theorem dotC_C (u : (Polynomial k)) : dotC (C u : Poly) = C (Polynomial.derivative u) := by
  ext1 a
  rw [coeff_dotC,coeff_C,coeff_C]
  split <;> simp
theorem dotC_add (p q : Poly) : dotC (p+q) = dotC p + dotC q := by
  ext1 a
  simp only [coeff_dotC,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]
theorem dotC_mul_X (p : Poly) (i : σ) : dotC (p*X i) = dotC p*X i := by
  ext1 a
  rw [coeff_dotC,coeff_mul_X',coeff_mul_X',coeff_dotC]
  split <;> simp
theorem support_var {A : Type*} [CommSemiring A] {B : Type*} [CommSemiring B]
    {p : MvPolynomial σ A} {q : MvPolynomial σ B} (hs : p.support ⊆ q.support) :
    p.vars ⊆ q.vars := by
  intro i hi
  rw [mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  intro hz
  exact hi (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun a ha =>
    (le_degreeOf_of_mem_support i (hs ha)).trans hz.le))
variable [Fintype σ]
def along (v : σ → Poly) (p : Poly) : Poly := dotC p + ∑ i, pderiv i p * v i
theorem along_add (v : σ → Poly) (p q : Poly) : along v (p+q) = along v p + along v q := by
  simp only [along,dotC_add,map_add,add_mul,sum_add_distrib]
  abel
theorem along_mul_X (v : σ → Poly) (p : Poly) (j : σ) :
    along v (p * X j) = along v p * X j + p * v j := by
  have he : ∑ i, p * pderiv i (X j) * v i = p * v j := by
    rw [sum_eq_single j]
    · simp
    · intro i _ hi; rw [pderiv_X_of_ne hi.symm]; simp
    · simp
  rw [along,along,dotC_mul_X]
  simp only [pderiv_mul,add_mul,sum_add_distrib,he,sum_mul]
  rw [← add_assoc]
  exact congrArg (· + p * v j) (congrArg (dotC p * X j + ·)
    (sum_congr rfl fun _ _ => by ring))
theorem along_eval (v : σ → Poly) (x : σ → (Polynomial k))
    (hv : ∀ j, eval x (v j) = Polynomial.derivative (x j)) (p : Poly) :
    eval x (along v p) = Polynomial.derivative (eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [along,dotC_C]
  | add p q hp hq => rw [along_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [along_mul_X,map_add,map_mul,map_mul,hp,hv,eval_X,map_mul,eval_X,Polynomial.derivative_mul]
theorem partial_along {v : σ → Poly} {p : Poly} {i j : σ} (hj : j ∉ p.vars)
    (hv : ∀ t, t ≠ i → pderiv j (v t) = 0) :
    pderiv j (along v p) = pderiv i p * pderiv j (v i) := by
  have h : j ∉ (dotC p).vars := fun he => hj (support_var (dotC_support p) he)
  rw [along,map_add,pderiv_eq_zero_of_notMem_vars h,zero_add,map_sum,sum_eq_single i]
  · rw [pderiv_mul,pderiv_comm j i,pderiv_eq_zero_of_notMem_vars hj]
    simp
  · intro t _ ht
    rw [pderiv_mul,pderiv_comm j t,pderiv_eq_zero_of_notMem_vars hj,hv t ht]
    simp
  · simp
end Koala73.Geometry
end
end
