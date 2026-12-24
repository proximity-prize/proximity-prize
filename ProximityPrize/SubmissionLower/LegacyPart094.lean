-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart093

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {S H : Finset F}
    {m d : ℕ} {q : Polynomial (Polynomial F)} {l U : F[X]}
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
theorem nodes_map {L : Type*} [Field L] (ι : F →+* L) :
    (nodes S).map ι = nodes (S.image ι) := by
  rw [nodes,nodes,Polynomial.map_prod,prod_image ι.injective.injOn]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.map_sub,Polynomial.map_X,map_C]
theorem fixed_lift {L : Type*} [Field L] {D : Derivation ℤ L L} {ι : F →+* L}
    (h : ∀ x, D (ι x) = 0) :
    steady D (S.image ι) (U.map ι) := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  rw [eval_map,eval₂_at_apply]
  exact ⟨h _,h _⟩
theorem fixed_desc (f : F[X]) (z : F) : (f.map C).map (evalRingHom z) = f := by
  rw [Polynomial.map_map]
  have hh : (evalRingHom z).comp C = RingHom.id F := by
    apply RingHom.ext
    exact fun a => eval_C
  rw [hh,Polynomial.map_id]
theorem constant_height (f : F[X]) : (Size.deg F).lift.ok (f.map C) 0 := by
  intro i
  rw [coeff_map]
  exact (natDegree_C _).le
theorem has_type [Fintype F] : Algebra.EssFiniteType ℤ (Polynomial F) := by
  have : Module.Finite ℤ F := Module.Finite.of_finite
  exact Algebra.EssFiniteType.comp ℤ F F[X]
theorem has_type_generic [Fintype F] :
    Algebra.EssFiniteType ℤ (Polynomial (FractionRing F[X])) := by
  have := has_type (F:=F)
  have : Algebra.EssFiniteType ℤ (FractionRing F[X]) := by
    have : Algebra.EssFiniteType F[X] (FractionRing F[X]) :=
      .of_isLocalization _ (nonZeroDivisors F[X])
    exact Algebra.EssFiniteType.comp ℤ F[X] (FractionRing F[X])
  exact Algebra.EssFiniteType.comp ℤ (FractionRing F[X]) _
end Koala73.Polar
end
end
