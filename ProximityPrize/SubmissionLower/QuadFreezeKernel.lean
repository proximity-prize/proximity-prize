import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
set_option linter.all false

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1250000
set_option Elab.async false

namespace Aster71.Plane.Freeze
open Polynomial
private theorem exists_kernel_field {α ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (Λ : Finset α) (M : α → ι → K)
    (h : ∀ a : ι → α, (∀ i, a i ∈ Λ) → (Matrix.of fun i j => M (a i) j).det = 0) :
    ∃ q : ι → K, q ≠ 0 ∧ ∀ z ∈ Λ, ∑ i, q i * M z i = 0 := by
  classical
  let S := M '' (Λ : Set α)
  let W := Submodule.span K S
  let I := Pi.basisFun K ι
  have hw : W ≠ ⊤ := by
    intro he
    obtain ⟨b,hb,hspan,hli⟩ := exists_linearIndependent K S
    have hspan' : Submodule.span K (Set.range ((↑) : b → ι → K)) = ⊤ := by
      simpa using hspan.trans he
    let B : Module.Basis b K (ι → K) := Module.Basis.mk hli hspan'.ge
    let _ : Fintype b := ((Λ.finite_toSet.image M).subset hb).fintype
    let e : ι ≃ b := Fintype.equivOfCardEq
      ((Module.finrank_eq_card_basis I).symm.trans (Module.finrank_eq_card_basis B))
    let B' := B.reindex e.symm
    have hv (i : ι) : ∃ z ∈ Λ, M z = B' i := by
      have hi := hb (e i).property
      obtain ⟨z,hz,hz'⟩ := hi
      exact ⟨z,hz,by simpa [B',B] using hz'⟩
    choose a ha ha' using hv
    have hdet : I.det B' = (Matrix.of fun i j => M (a i) j).det := by
      rw [Module.Basis.det_apply,← Matrix.det_transpose]
      congr 1
      ext i j
      simp [I,Module.Basis.toMatrix_apply,ha']
    exact (I.isUnit_det B').ne_zero (hdet.trans (h a ha))
  obtain ⟨f,hf,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hw.lt_top inferInstance
  let q (i : ι) := f (I i)
  have hq (x : ι → K) : f x = ∑ i, q i * x i := by
    calc
      f x = f (∑ i, I.repr x i • I i) := by rw [I.sum_repr]
      _ = _ := by simp [I,q,mul_comm]
  refine ⟨q,fun hzero => hf (LinearMap.ext fun x => ?_),fun z hz => ?_⟩
  · rw [hq,hzero]
    simp
  · have hx : M z ∈ W := Submodule.subset_span ⟨z,hz,rfl⟩
    have hx' : f (M z) ∈ W.map f := ⟨_,hx,rfl⟩
    rw [hmap] at hx'
    exact (hq _).symm.trans (by simpa using hx')

/-- Samples whose square row selections have zero determinant admit a common nonzero polynomial
annihilator. -/
theorem exists_kernel {α ι k : Type} [Field k] [Fintype ι] [DecidableEq ι]
    (Λ : Finset α) (M : α → ι → k[X])
    (h : ∀ a : ι → α, (∀ i, a i ∈ Λ) → (Matrix.of fun i j => M (a i) j).det = 0) :
    ∃ Q : ι → k[X], Q ≠ 0 ∧ ∀ z ∈ Λ, ∑ i, Q i * M z i = 0 := by
  classical
  let K := FractionRing k[X]
  let e : k[X] →+* K := algebraMap k[X] K
  have he : Function.Injective e := IsFractionRing.injective ..
  obtain ⟨q,hq,hzero⟩ := exists_kernel_field Λ (fun z i => e (M z i)) (by
    intro a ha
    change (e.mapMatrix (Matrix.of fun i j => M (a i) j)).det = 0
    rw [← RingHom.map_det,h a ha,map_zero])
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X]) q
  change ∀ i, ∃ p : k[X], e p = (b : k[X]) • q i at hb
  choose Q hQ using hb
  have hbn : e (b : k[X]) ≠ 0 := by
    intro hz
    exact (mem_nonZeroDivisors_iff_ne_zero.mp b.property) (he (hz.trans (map_zero e).symm))
  refine ⟨Q,fun hzeroQ => hq (funext fun i => ?_),fun z hz => ?_⟩
  · have hi := hQ i
    rw [hzeroQ,Pi.zero_apply,map_zero,Algebra.smul_def] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hbn
  · apply he
    rw [map_sum,map_zero]
    simp_rw [map_mul,hQ,Algebra.smul_def,mul_assoc,← Finset.mul_sum,hzero z hz,mul_zero]

end Aster71.Plane.Freeze
