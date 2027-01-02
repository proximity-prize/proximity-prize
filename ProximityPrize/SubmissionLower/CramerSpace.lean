import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
noncomputable section
namespace a6D.fsz
open Polynomial Module
abbrev Poly(F:Type*) [Field F]:=Polynomial.degreeLE F (132407:ℕ)
abbrev Aug(F:Type*) [Field F]:=Poly F×F
abbrev Rows(F:Type*) [Field F]:=Module.Dual F (Aug F)
private def fs9(F:Type*)[Field F]:Poly F ≃ₗ[F] (Fin 132408→F):=by
 unfold Poly
 rw[←Polynomial.degreeLT_succ_eq_degreeLE]
 exact Polynomial.degreeLTEquiv F 132408
instance fs8 (F:Type*) [Field F]:FiniteDimensional F (Poly F):=
 Module.Finite.of_injective (fs9 F).toLinearMap (fs9 F).injective
theorem fs5(F:Type*)[Field F]:Module.finrank F (Poly F)=132408:=by
 rw[(fs9 F).finrank_eq,Module.finrank_pi,Fintype.card_fin]
theorem fsK(F:Type*)[Field F]:Module.finrank F (Rows F)=132409:=by
 unfold Rows Aug
 rw[Subspace.dual_finrank_eq,Module.finrank_prod,fs5,Module.finrank_self]
end a6D.fsz
end
