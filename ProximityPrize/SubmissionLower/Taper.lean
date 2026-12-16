import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
A simultaneous projection for all the high-total-degree cuts on a quotient.
A leading term at maximal total degree of A*Q is enough. We impose no
tie-breaking among the top terms of A, and no lexicographic order.
-/
set_option autoImplicit false
namespace TaperProjection
open MvPolynomial
open scoped Pointwise
variable {F σ : Type*} [Field F] [DecidableEq σ]

theorem top (A Q : MvPolynomial σ F) (ha : A ≠ 0) (hq : Q ≠ 0) :
    ∃ u ∈ A.support, ∃ v ∈ Q.support,
      u + v ∈ (A*Q).support ∧ u.degree = A.totalDegree ∧ v.degree = Q.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr (mul_ne_zero ha hq))
    (fun e : σ →₀ ℕ => e.degree)
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul A Q hm)
  change (A*Q).totalDegree = (u+v).degree at he
  rw [map_add, totalDegree_mul_of_isDomain ha hq] at he
  have au : u.degree ≤ A.totalDegree := le_totalDegree hu
  have qv : v.degree ≤ Q.totalDegree := le_totalDegree hv
  exact ⟨u,hu,v,hv,hm,by omega,by omega⟩

theorem visible (w : σ → ℕ) (cap : ℕ → ℕ) (A Q : MvPolynomial σ F)
    (ha : A ≠ 0) (hq : Q ≠ 0)
    (taper : ∀ e ∈ (A*Q).support, Finsupp.weight w e ≤ cap e.degree) :
    ∃ v ∈ Q.support, Finsupp.weight w v ≤ cap (A.totalDegree + v.degree) := by
  obtain ⟨u,_,v,hv,hm,eu,_⟩ := top A Q ha hq
  have h := taper _ hm
  rw [map_add, map_add, eu] at h
  exact ⟨v,hv,(Nat.le_add_left _ _).trans h⟩

open Module
variable (w : σ → ℕ) (cap : ℕ → ℕ) (A : MvPolynomial σ F)

theorem dimension (V : Submodule F (MvPolynomial σ F)) (T : Finset (σ →₀ ℕ))
    (ha : A ≠ 0)
    (taper : ∀ Q ∈ V, ∀ e ∈ (A*Q).support, Finsupp.weight w e ≤ cap e.degree)
    (support : ∀ Q ∈ V, ∀ e ∈ Q.support,
      Finsupp.weight w e ≤ cap (A.totalDegree + e.degree) → e ∈ T) :
    finrank F V ≤ T.card := by
  let f : V →ₗ[F] (↥T → F) :=
    { toFun := fun Q e => Q.val.coeff e.val
      map_add' := by intro Q R; ext; simp
      map_smul' := by intro c Q; ext; simp }
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro Q hQ
    apply Subtype.ext
    change Q.val = 0
    by_contra hn
    obtain ⟨v,hv,he⟩ := visible w cap A Q.val ha hn (taper _ Q.property)
    have hc := congrFun hQ (⟨v,support _ Q.property v hv he⟩ : ↥T)
    exact (mem_support_iff.mp hv) hc
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end TaperProjection
