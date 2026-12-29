import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
set_option linter.all false

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1300000
noncomputable section
namespace Koala29.Cramer
open scoped Classical

/-- A linear jet with seeds S and S^p has unique highest-jet coefficients
when the first seed has degree less than p. -/
theorem linear_form {E : Type} [Field E] {p a b : ℕ} (H : MvPolynomial (Fin 5) E)
    (hap : a < p)
    (h : ∀ d ∈ H.support, d 0 + d 1 + d 2 ≤ 1 ∧ d 3 ≤ a ∧ d 4 ≤ b)
    (hw : ∃ d ∈ H.support, d 2 = 1) :
    ∃ A B C D : Polynomial E, A ≠ 0 ∧ A.natDegree ≤ a+p*b ∧
      B.natDegree ≤ a+p*b ∧ C.natDegree ≤ a+p*b ∧ D.natDegree ≤ a+p*b ∧
      ∀ x : Fin 5 → E, x 4 = (x 3)^p → MvPolynomial.aeval x H =
        A.eval (x 3) * x 2 + B.eval (x 3) * x 1 + C.eval (x 3) * x 0 + D.eval (x 3) := by
  let q (P : (Fin 5 →₀ ℕ) → Prop) [DecidablePred P] : Polynomial E :=
    ∑ d ∈ H.support.filter P, Polynomial.monomial (d 3 + p*d 4) (H.coeff d)
  have hd (P : (Fin 5 →₀ ℕ) → Prop) [DecidablePred P] : (q P).natDegree ≤ a+p*b := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    obtain ⟨_,hs,ht⟩ := h d (Finset.mem_filter.mp hd).1
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.add_le_add hs (Nat.mul_le_mul_left p ht))
  refine ⟨q (fun d => d 2 = 1), q (fun d => d 1 = 1), q (fun d => d 0 = 1),
    q (fun d => d 0 + d 1 + d 2 = 0), ?_, hd _, hd _, hd _, hd _, ?_⟩
  · obtain ⟨m,hm,hm₂⟩ := hw
    have key : (q (fun d => d 2 = 1)).coeff (m 3 + p*m 4) = H.coeff m := by
      unfold q
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
      · exact Polynomial.coeff_monomial_same _ _
      · intro d hd hne
        obtain ⟨hd,hd₂⟩ := Finset.mem_filter.mp hd
        apply Polynomial.coeff_monomial_of_ne
        intro he
        have hd' := h d hd
        have hm' := h m hm
        have hs : m 3 = d 3 := by
          have he' := congrArg (fun t => t % p) he
          rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (hm'.2.1.trans_lt hap), Nat.mod_eq_of_lt (hd'.2.1.trans_lt hap)] at he'
        rw [hs] at he
        have ht : m 4 = d 4 := Nat.mul_left_cancel (show 0 < p by omega) (Nat.add_left_cancel he)
        apply hne
        ext i
        fin_cases i
        · change d 0 = m 0
          omega
        · change d 1 = m 1
          omega
        · change d 2 = m 2
          omega
        · change d 3 = m 3
          omega
        · change d 4 = m 4
          omega
      · exact fun hn => False.elim (hn (Finset.mem_filter.mpr ⟨hm,hm₂⟩))
    intro he
    rw [he,Polynomial.coeff_zero] at key
    exact MvPolynomial.mem_support_iff.mp hm key.symm
  · intro x hx
    rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq']
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_filter,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Fin.prod_univ_five]
    have hh := (h d hd).1
    have hp : (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
        (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0) := by omega
    rcases hp with ⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩ <;>
      simp [h₀,h₁,h₂,hx,pow_add,pow_mul] <;> ring

end Koala29.Cramer
end
end
#print axioms Koala29.Cramer.linear_form
