import ProximityPrize.SubmissionLower.Fast005

/-! Project a polynomial family of linear constraints to a square minor.
One fiber supplies a fixed left inverse. -/

set_option Elab.async false
noncomputable section
namespace Lower6960.ShortOde
open Module Polynomial Finset

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F V]

theorem exceptional_polynomial (L : F → V →ₗ[F] W) (D : ℕ)
    (hp : ∀ (f : W →ₗ[F] F) (v : V), ∃ P : F[X], P.natDegree ≤ D ∧
      ∀ z, P.eval z = f (L z v)) (z₀ : F) (h₀ : (L z₀).ker = ⊥) :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ finrank F V * D ∧
      ∀ z, (∃ v, v ≠ 0 ∧ L z v = 0) → P.eval z = 0 := by
  classical
  obtain ⟨g, hg⟩ := (L z₀).exists_leftInverse_of_injective h₀
  let I := Fin (finrank F V)
  let b := finBasis F V
  choose r deg val using fun (i j : I) => hp (b.coord i ∘ₗ g) (b j)
  let M : Matrix I I F[X] := Matrix.of r
  have spec (z : F) : M.det.eval z = LinearMap.det (g ∘ₗ L z) := by
    change evalRingHom z M.det = _
    rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact val i j z
  refine ⟨M.det, ?_, ?_, ?_⟩
  · intro zero
    have h := spec z₀
    rw [zero, eval_zero, hg, LinearMap.det_id] at h
    exact zero_ne_one h
  · have h := FrobeniusLocator.natDegree_det_le_row_sum M (fun _ => D) deg
    simpa [I] using h
  · rintro z ⟨v, hv, hit⟩
    rw [spec, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro h
    exact hv ((LinearMap.ker_eq_bot'.mp h) v (by simp [hit]))

theorem polynomial_entry {E : Type} [Field E] [Algebra F E]
    (f : E →ₗ[F] F) (P : E[X]) (D : ℕ) (width : P.natDegree ≤ D) :
    ∃ Q : F[X], Q.natDegree ≤ D ∧ ∀ z, Q.eval z = f (P.eval (algebraMap F E z)) := by
  let Q := ∑ i ∈ range (D+1), C (f (P.coeff i)) * X^i
  refine ⟨Q, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))
  · intro z
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le width), map_sum]
    unfold Q
    rw [eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, eval_pow, eval_X, ← map_pow, mul_comm (P.coeff i),
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end Lower6960.ShortOde
