import ProximityPrize.SubmissionBinaryLower.PrefixSylvesterTransition6407
import ProximityPrize.SubmissionBinaryLower.PrefixCRT6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
local notation (priority := high) "X" => Polynomial.X

variable {R : Type*} [CommRing R] [IsDomain R]

theorem vecPoly_coeff {d : ℕ} (v : Fin d→R) (i : Fin d) :
    (vecPoly v).coeff i.val=v i := by
  classical
  unfold vecPoly
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ not
    simp only [coeff_monomial,Finsupp.single_apply,if_neg]
    have ne : i.val ≠ j.val := fun eq => not (Fin.ext eq.symm)
    simp [ne,Ne.symm ne]
  · simp

theorem vecPoly_recover {d : ℕ} (p : R[X]) (lt : p.natDegree<d) :
    vecPoly (fun j : Fin d => p.coeff j.val)=p := by
  classical
  apply Polynomial.ext
  intro j
  by_cases small : j<d
  · exact vecPoly_coeff _ ⟨j,small⟩
  · rw [show p.coeff j=0 from coeff_eq_zero_of_natDegree_lt (by omega)]
    unfold vecPoly
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    have ne : i.val≠j := by omega
    simp [coeff_monomial,Finsupp.single_apply,ne,Ne.symm ne]

/-- Normalize the constraints below a single root of mass m.
This identity gives a polynomial inverse for the normalized quotient. -/
theorem oneRootBasis_substitution (π y : R) (m : ℕ) (v : Fin m→R) :
    (vecPoly ((oneRootBasis π y m m).mulVec v)).comp (C y+C π*X)=
      C (π^m)*vecPoly v := by
  classical
  have pol : vecPoly ((oneRootBasis π y m m).mulVec v)=
      ∑ j : Fin m,C (π^(m-j.val)*v j)*(X-C y)^j.val := by
    apply Polynomial.ext
    intro k
    by_cases lk : k<m
    · rw [show (vecPoly ((oneRootBasis π y m m).mulVec v)).coeff k=
          ((oneRootBasis π y m m).mulVec v) ⟨k,lk⟩ from vecPoly_coeff _ ⟨k,lk⟩]
      simp only [finsetSum_coeff,coeff_C_mul,Matrix.mulVec, dotProduct,oneRootBasis,Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · unfold vecPoly
      rw [finsetSum_coeff,finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro j _
      have ne : j.val≠k := by omega
      rw [coeff_monomial,Finsupp.single_apply,if_neg ne,coeff_C_mul]
      have deg : ((X-C y)^j.val : R[X]).natDegree=j.val := by simp [natDegree_pow]
      rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
  rw [pol,sum_comp]; unfold vecPoly; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have inner : (X-C y).comp (C y+C π*X)=C π*X := by
    rw [sub_comp,X_comp,C_comp]
    ring
  rw [mul_comp,C_comp,pow_comp,inner,mul_pow,←C_pow,←mul_assoc,←C_mul]
  rw [show monomial j.val (v j)=C (v j)*X^j.val from C_mul_X_pow_eq_monomial.symm,
    ←mul_assoc,←C_mul]
  congr 2
  rw [mul_right_comm,←pow_add,Nat.sub_add_cancel j.isLt.le]

/-- Span coordinates are equivalent to membership in the child conditions
after the normalized Taylor substitution. -/
theorem oneRootBasis_transfer (π y : R) (pn : π≠0) (m : ℕ) (children : R[X]→Prop)
    (p : R[X]) (degree : p.natDegree<m) :
    (∃ q : R[X],p.comp (C y+C π*X)=C (π^m)*q ∧ children q) ↔
      ∃ v : Fin m→R,
        p=vecPoly ((oneRootBasis π y m m).mulVec v) ∧ children (vecPoly v) := by
  constructor
  · rintro ⟨q,eq,child⟩
    have h : ClusterCondition π y 1 m p := by
      unfold ClusterCondition
      rw [pow_one]
      exact ⟨q,eq⟩
    obtain ⟨v,hv⟩ := oneRootBasis_span π y pn m m p degree h
    have e : p=vecPoly ((oneRootBasis π y m m).mulVec v) := by
      rw [←vecPoly_recover p degree]
      congr 1
      funext i
      exact hv i
    have qeq : q=vecPoly v := by
      have eq' := oneRootBasis_substitution π y m v
      rw [←e,eq] at eq'
      exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ pn)) eq'
    exact ⟨v,e,qeq ▸ child⟩
  · rintro ⟨v,rfl,child⟩
    exact ⟨vecPoly v,oneRootBasis_substitution π y m v,child⟩

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
