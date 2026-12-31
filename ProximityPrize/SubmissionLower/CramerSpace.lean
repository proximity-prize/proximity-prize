import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala29.Cramer
open Polynomial Module

abbrev Poly (F : Type*) [Field F] := Polynomial.degreeLE F (132300 : ℕ)
abbrev Aug (F : Type*) [Field F] := Poly F × F
abbrev Rows (F : Type*) [Field F] := Module.Dual F (Aug F)

private def polyEquiv (F : Type*) [Field F] : Poly F ≃ₗ[F] (Fin 132301 → F) := by
  unfold Poly
  rw [← Polynomial.degreeLT_succ_eq_degreeLE]
  exact Polynomial.degreeLTEquiv F 132301

instance finitePoly (F : Type*) [Field F] : FiniteDimensional F (Poly F) :=
  Module.Finite.of_injective (polyEquiv F).toLinearMap (polyEquiv F).injective

theorem poly_dim (F : Type*) [Field F] : Module.finrank F (Poly F) = 132301 := by
  rw [(polyEquiv F).finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem rows_dim (F : Type*) [Field F] : Module.finrank F (Rows F) = 132302 := by
  unfold Rows Aug
  rw [Subspace.dual_finrank_eq, Module.finrank_prod, poly_dim, Module.finrank_self]

end Koala29.Cramer
end
