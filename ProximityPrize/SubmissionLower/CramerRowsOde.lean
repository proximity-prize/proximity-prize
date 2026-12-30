import ProximityPrize.SubmissionLower.CramerSpace
import ProximityPrize.SubmissionLower.CramerWronskian
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Polynomial Module Finset
open scoped Classical
variable {F E α : Type*} [Field F] [Field E] [Algebra F E]

/-- A specialization of the parameter gives a linear functional over the
extension with a last coordinate for the inhomogeneous term. -/
def odeAt (φ : F[X] →ₐ[F] E) (a b c d : E) : Aug F →ₗ[F] E where
  toFun t := a*φ (hasseDeriv 2 t.1.val) + b*φ t.1.val.derivative +
    c*φ t.1.val + d*algebraMap F E t.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, mul_add]
    abel
  map_smul' x t := by
    change a*φ (hasseDeriv 2 (x • t.1.val)) + b*φ (derivative (x • t.1.val)) +
      c*φ (x • t.1.val) + d*algebraMap F E (x*t.2) =
      x • (a*φ (hasseDeriv 2 t.1.val) + b*φ t.1.val.derivative +
      c*φ t.1.val + d*algebraMap F E t.2)
    simp only [map_smul, map_mul]
    simp only [Algebra.smul_def]
    ring

private theorem kernel_bound [CharP F 2130706433] (φ : F[X] →ₐ[F] E)
    (hi : Function.Injective φ) {a b c : E} (ha : a ≠ 0)
    (T : Poly F →ₗ[F] E)
    (hT : ∀ u : Poly F, T u = 0 →
      a * φ (hasseDeriv 2 u.val) + b * φ u.val.derivative + c * φ u.val = 0) :
    finrank F (LinearMap.ker T) ≤ 2 := by
  let f : LinearMap.ker T →ₗ[F] F[X] := (Poly F).subtype.comp (LinearMap.ker T).subtype
  have hf : Function.Injective f :=
    (Poly F).injective_subtype.comp (LinearMap.ker T).injective_subtype
  have eq (u : LinearMap.ker T) : f u = u.val.val := rfl
  have hd (u : LinearMap.ker T) : (f u).natDegree ≤ 132300 := by
    rw [eq]
    exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp u.val.property)
  have hs (u : LinearMap.ker T) :
      a*φ (hasseDeriv 2 (f u)) + b*φ (f u).derivative + c*φ (f u) = 0 := by
    rw [eq]
    exact hT u.val u.property
  letI : FiniteDimensional F (LinearMap.ker T) :=
    FiniteDimensional.finiteDimensional_submodule (LinearMap.ker T)
  exact ode_dim (V := LinearMap.ker T) (b := b) (c := c) φ hi ha f hf hd hs

private theorem rank_of_kernel (L : Aug F →ₗ[F] E)
    (hk : finrank F (LinearMap.ker (L.comp (LinearMap.inl F (Poly F) F))) ≤ 2) :
    finrank F (Rows F) ≤ finrank F (Submodule.span F (Set.range L.dualMap)) + 3 := by
  let T := L.comp (LinearMap.inl F (Poly F) F)
  have hm : LinearMap.range T ≤ LinearMap.range L :=
    LinearMap.range_comp_le_range (LinearMap.inl F (Poly F) F) L
  have hr := Submodule.finrank_mono hm
  have h := Nat.add_le_add hr hk
  rw [T.finrank_range_add_finrank_ker, poly_dim] at h
  rw [rows_dim, ← LinearMap.coe_range, Submodule.span_eq,
    LinearMap.finrank_range_dualMap_eq_finrank_range]
  exact Nat.succ_le_succ h

/-- The rows coming from all base-field coordinates of this equation have
codimension at most three. -/
theorem odeAt_rank [CharP F 2130706433] (φ : F[X] →ₐ[F] E)
    (hi : Function.Injective φ) {a b c d : E} (ha : a ≠ 0) :
    finrank F (Rows F) ≤
      finrank F (Submodule.span F (Set.range (odeAt φ a b c d).dualMap)) + 3 := by
  apply rank_of_kernel
  apply kernel_bound φ hi ha (b := b) (c := c)
  intro u h
  change a*φ (hasseDeriv 2 u.val) + b*φ u.val.derivative + c*φ u.val +
    d*algebraMap F E 0 = 0 at h
  simpa only [map_zero, mul_zero, add_zero] using h

def odeRows (φ : F[X] →ₐ[F] E) (A B C D : E[X]) (pt : α → F) (z : α)
    (w : Dual F E) : Rows F :=
  (odeAt φ (A.eval (algebraMap F E (pt z))) (B.eval (algebraMap F E (pt z)))
    (C.eval (algebraMap F E (pt z))) (D.eval (algebraMap F E (pt z)))).dualMap w

/-- Apply an arbitrary linear functional to the coefficients before
evaluating at a base-field parameter. -/
private lemma scalar_entry {e : ℕ} (w : Dual F E) (u : E)
    (P : E[X]) (hp : P.natDegree ≤ e) :
    ∃ Q : F[X], Q.natDegree ≤ e ∧ ∀ x : F, w (P.eval (algebraMap F E x)*u) = Q.eval x := by
  let Q := ∑ i ∈ range (e+1), C (w (P.coeff i*u)) * X^i
  refine ⟨Q, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))
  intro x
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul, map_sum]
  unfold Q
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_pow, eval_X, ← map_pow, mul_comm (P.coeff i),
    mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem odeRows_poly (φ : F[X] →ₐ[F] E) (A B C D : E[X]) (pt : α → F) {e : ℕ}
    (ha : A.natDegree ≤ e) (hb : B.natDegree ≤ e) (hc : C.natDegree ≤ e)
    (hd : D.natDegree ≤ e) (ℓ : Rows F →ₗ[F] F) (w : Dual F E) :
    ∃ P : Polynomial F, P.natDegree ≤ e ∧ ∀ z, ℓ (odeRows φ A B C D pt z w) = P.eval (pt z) := by
  let t := (Module.evalEquiv F (Aug F)).symm ℓ
  obtain ⟨P, hp, ap⟩ := scalar_entry w (φ (hasseDeriv 2 t.1.val)) A ha
  obtain ⟨Q, hq, aq⟩ := scalar_entry w (φ t.1.val.derivative) B hb
  obtain ⟨R, hr, ar⟩ := scalar_entry w (φ t.1.val) C hc
  obtain ⟨S, hs, as'⟩ := scalar_entry w (algebraMap F E t.2) D hd
  refine ⟨P+Q+R+S, ?_, ?_⟩
  · exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le ((natDegree_add_le ..).trans (max_le hp hq)) hr)) hs)
  intro z
  rw [← Module.apply_evalEquiv_symm_apply F (Aug F) (odeRows φ A B C D pt z w) ℓ]
  change w (A.eval (algebraMap F E (pt z))*φ (hasseDeriv 2 t.1.val) +
      B.eval (algebraMap F E (pt z))*φ t.1.val.derivative +
      C.eval (algebraMap F E (pt z))*φ t.1.val +
      D.eval (algebraMap F E (pt z))*algebraMap F E t.2) = _
  simp only [map_add, eval_add, ap, aq, ar, as']

end Koala29.Cramer
end
