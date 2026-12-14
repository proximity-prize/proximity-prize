import ProximityPrize.Benchmark.TargetLower
-- Adapted from ArkLib/ToMathlib/LinearAlgebra/FiniteDimensional.lean
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
theorem LinearMap.finrank_range_comp_le_left {K V V₂ V₃ : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] (g : V₂ →ₗ[K] V₃) (f : V →ₗ[K] V₂)
    [FiniteDimensional K (LinearMap.range g)] :
    Module.finrank K (LinearMap.range (g ∘ₗ f)) ≤ Module.finrank K (LinearMap.range g) :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range f g)
theorem LinearMap.ker_ne_bot_of_finrank_range_lt {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {f : V →ₗ[K] W}
    (h : Module.finrank K (LinearMap.range f) < Module.finrank K V) :
    LinearMap.ker f ≠ ⊥ := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hnull := f.finrank_range_add_finrank_ker
  intro hker
  rw [hker, finrank_bot] at hnull
  omega

/-- If the rank of `f` is below the dimension of its source, some nonzero `v` satisfies
`f v = 0`. This is `LinearMap.ker_ne_bot_of_finrank_range_lt` as an existence statement. -/
theorem LinearMap.exists_ne_zero_map_eq_zero_of_finrank_range_lt {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {f : V →ₗ[K] W}
    (h : Module.finrank K (LinearMap.range f) < Module.finrank K V) :
    ∃ v, v ≠ 0 ∧ f v = 0 := by
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (ker_ne_bot_of_finrank_range_lt h)
  exact ⟨v, hv0, hv⟩

/-- The rank of a map into a finite product is at most the sum of the ranks of its components:
`finrank (range (pi φ)) ≤ ∑ i, finrank (range (φ i))`. The inequality can be strict: for
two copies of the identity of `K` the left side is `1` and the right side is `2`.
No finiteness hypothesis is needed: if `range (pi φ)` is infinite-dimensional the left side is
`0`, and otherwise each `range (φ i)` is its image under a projection, hence finite-dimensional. -/
theorem LinearMap.finrank_range_pi_le_sum {K V ι : Type*} [DivisionRing K] [Fintype ι]
    [AddCommGroup V] [Module K V] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module K (W i)] (φ : ∀ i, V →ₗ[K] W i) :
    Module.finrank K (LinearMap.range (LinearMap.pi φ)) ≤
      ∑ i, Module.finrank K (LinearMap.range (φ i)) := by
  by_cases hfin : FiniteDimensional K (LinearMap.range (LinearMap.pi φ))
  · have hφ : ∀ i, FiniteDimensional K (LinearMap.range (φ i)) := fun i => by
      rw [← LinearMap.proj_pi φ i, LinearMap.range_comp]
      infer_instance
    let g : V →ₗ[K] ∀ i, LinearMap.range (φ i) := LinearMap.pi fun i => (φ i).rangeRestrict
    let h : (∀ i, LinearMap.range (φ i)) →ₗ[K] ∀ i, W i :=
      LinearMap.pi fun i => (LinearMap.range (φ i)).subtype ∘ₗ LinearMap.proj i
    have hcomp : LinearMap.pi φ = h ∘ₗ g := rfl
    calc Module.finrank K (LinearMap.range (LinearMap.pi φ))
        ≤ Module.finrank K (LinearMap.range h) := by
          rw [hcomp]
          exact LinearMap.finrank_range_comp_le_left h g
      _ ≤ Module.finrank K (∀ i, LinearMap.range (φ i)) := LinearMap.finrank_range_le h
      _ = _ := Module.finrank_pi_fintype K
  · rw [Module.finrank_of_not_finite hfin]
    exact Nat.zero_le _

/-- If the dimension of `V` exceeds the sum of the ranks of a finite family of linear maps on `V`,
then some nonzero vector lies in the kernel of every map of the family. This is rank–nullity for
the joint map `LinearMap.pi φ`, whose rank is at most the sum
(`LinearMap.finrank_range_pi_le_sum`). No finiteness assumption on `V` is needed: the surplus
makes `finrank K V` positive, hence `V` finite-dimensional. The inequality must be strict: the
identity map of `K` has rank `1 = finrank K K` and trivial kernel. -/
theorem LinearMap.exists_ne_zero_of_sum_finrank_range_lt {K V ι : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Fintype ι]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (φ : ∀ i, V →ₗ[K] W i)
    (hsurplus : ∑ i, Module.finrank K (LinearMap.range (φ i)) < Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, φ i v = 0 := by
  obtain ⟨v, hv0, hv⟩ := LinearMap.exists_ne_zero_map_eq_zero_of_finrank_range_lt
    ((LinearMap.finrank_range_pi_le_sum φ).trans_lt hsurplus)
  exact ⟨v, hv0, fun i => congrFun hv i⟩
