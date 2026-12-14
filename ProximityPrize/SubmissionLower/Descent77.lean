import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
open Polynomial
namespace Descent77
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem conjugate [Normal k K] {x y : K} (hy : aeval y (minpoly k x) = 0) :
    ∃ σ : K ≃ₐ[k] K, σ x = y := by
  obtain ⟨σ,hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (normal_iff.mp inferInstance) hy
  exact ⟨AlgEquiv.ofBijective σ (σ.normal_bijective _ _ _),hσ⟩

theorem fixed [IsGalois k K] (x : K) (h : ∀ σ : K ≃ₐ[k] K, σ x = x) :
    x ∈ Set.range (algebraMap k K) := by
  obtain ⟨hi,hs⟩ := normal_iff.mp (inferInstance : Normal k K) x
  have hsep : (minpoly k x).Separable := Algebra.IsSeparable.isSeparable k x
  have hnodup : ((minpoly k x).aroots K).Nodup := nodup_roots hsep.map
  have he : (minpoly k x).aroots K = {x} := by
    refine (Multiset.Nodup.ext hnodup (by simp)).mpr fun y => ?_
    rw [mem_aroots, Multiset.mem_singleton]
    constructor
    · rintro ⟨_,hy⟩
      obtain ⟨σ,rfl⟩ := conjugate hy
      exact h σ
    · rintro rfl
      exact ⟨minpoly.ne_zero hi,minpoly.aeval _ _⟩
  apply (minpoly.natDegree_eq_one_iff (A := k) (x := x)).mp
  rw [← natDegree_map (algebraMap k K),hs.natDegree_eq_card_roots]
  change ((minpoly k x).aroots K).card = 1
  rw [he,Multiset.card_singleton]
end Descent77
