import Mathlib

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

namespace Koala7054.Layer.Persistent.Shell
noncomputable section

open scoped BigOperators Classical
open Finset Module

/-- Choose as many tests as are needed to separate a subspace modulo a
    prescribed kernel. Each new test decreases the residual dimension. -/
theorem coordinates {E R I : Type} [Field R] [AddCommGroup E] [Module R E]
    (V : Submodule R E) (c : I → E →ₗ[R] R)
    (hv : ∀ x ∈ V, ∀ j, c j x = 0) (hs : ∀ x, (∀ j, c j x = 0) → x ∈ V)
    (U : Submodule R E) [Module.Finite R U] :
    ∃ s : Finset I, s.card + finrank R ↥(U ⊓ V) ≤ finrank R U ∧
      ∀ x ∈ U, (∀ j ∈ s, c j x = 0) → x ∈ V := by
  suffices h : ∀ n : ℕ, ∀ (W : Submodule R E) [Module.Finite R W], finrank R W ≤ n →
      ∃ s : Finset I, s.card + finrank R ↥(W ⊓ V) ≤ finrank R W ∧
        ∀ x ∈ W, (∀ j ∈ s, c j x = 0) → x ∈ V from h _ U le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W inst hW
    by_cases h : W ≤ V
    · exact ⟨∅,by rw [card_empty,zero_add]; exact Submodule.finrank_mono inf_le_left,fun _ hx _ => h hx⟩
    obtain ⟨x,hx,hv'⟩ := Set.not_subset.mp h
    obtain ⟨j,hj⟩ : ∃ j, c j x ≠ 0 := not_forall.mp (mt (hs x) hv')
    let B := W ⊓ LinearMap.ker (c j)
    have hb : B < W := lt_of_le_not_ge inf_le_left fun hle =>
      hj (LinearMap.mem_ker.mp (hle hx).2)
    haveI : Module.Finite R B := Submodule.finiteDimensional_of_le hb.le
    have ht := Submodule.finrank_lt_finrank_of_lt hb
    obtain ⟨s,hs',hsx⟩ := ih _ (ht.trans_le hW) B le_rfl
    have he : B ⊓ V = W ⊓ V := by
      apply le_antisymm (inf_le_inf_right _ hb.le)
      intro y hy
      exact ⟨⟨hy.1,LinearMap.mem_ker.mpr (hv y hy.2 j)⟩,hy.2⟩
    rw [he] at hs'
    refine ⟨insert j s,?_,?_⟩
    · have := card_insert_le j s
      omega
    · intro y hy h₀
      exact hsx y ⟨hy,LinearMap.mem_ker.mpr (h₀ j (mem_insert_self ..))⟩
        fun i hi => h₀ i (mem_insert_of_mem hi)

open Polynomial

lemma degree_space (K : Type) [Field K] (n : ℕ) : finrank K (degreeLT K n) = n := by
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    using (degreeLTEquiv K n).finrank_eq

/-- Multiply each row by coefficients of degree less than k. If the resulting
    combinations never enter the kernel nontrivially, the k free coefficients
    of each row fit in the k+w coefficient slots of the selected tests. -/
theorem polynomial_rank {E K I ι : Type} [Field K] [AddCommGroup E]
    [Module (FractionRing K[X]) E] [Fintype ι]
    (U V : Submodule (FractionRing K[X]) E) [Module.Finite (FractionRing K[X]) U]
    (c : I → E →ₗ[FractionRing K[X]] FractionRing K[X])
    (hv : ∀ x ∈ V, ∀ j, c j x = 0) (hs : ∀ x, (∀ j, c j x = 0) → x ∈ V)
    (g : ι → E) (hu : ∀ i, g i ∈ U) {w k : ℕ} (hk : 0 < k)
    (hp : ∀ i j, ∃ p : K[X], p.natDegree ≤ w ∧
      c j (g i) = algebraMap K[X] (FractionRing K[X]) p)
    (hf : ∀ b : ι → K[X], (∀ i, (b i).natDegree < k) →
      (∑ i, (algebraMap K[X] (FractionRing K[X]) (b i)) • g i) ∈ V → ∀ i, b i = 0) :
    Fintype.card ι * k + finrank (FractionRing K[X]) ↥(U ⊓ V) * (w+k) ≤
      finrank (FractionRing K[X]) U * (w+k) := by
  obtain ⟨s,hc,hsep⟩ := coordinates V c hv hs U
  choose p hd he using hp
  letI : Module.Finite K (degreeLT K k) := Module.Finite.of_basis (degreeLT.basis K k)
  letI : Module.Finite K (degreeLT K (w+k)) := Module.Finite.of_basis (degreeLT.basis K (w+k))
  have hdeg (b : ι → degreeLT K k) (i : ι) : (b i).val.natDegree < k :=
    by
      by_cases he : (b i).val = 0
      · simpa [he] using hk
      exact (natDegree_lt_iff_degree_lt he).mpr (mem_degreeLT.mp (b i).property)
  have hsum (b : ι → degreeLT K k) (j : I) :
      (∑ i, (b i).val * p i j) ∈ degreeLT K (w+k) := by
    apply mem_degreeLT.mpr
    apply degree_le_natDegree.trans_lt
    suffices h : (∑ i, (b i).val * p i j).natDegree ≤ w+k-1 by
      have h' : (∑ i, (b i).val * p i j).natDegree < w+k := by omega
      exact_mod_cast h'
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (by have := hd i j; have := hdeg b i; omega)
  let L : (ι → degreeLT K k) →ₗ[K] (s → degreeLT K (w+k)) :=
    { toFun := fun b j => ⟨_,hsum b j⟩
      map_add' := by
        intro a b
        funext j
        apply Subtype.ext
        change (∑ i, ((a i).val + (b i).val) * p i j) = _
        simp only [add_mul,sum_add_distrib]
        rfl
      map_smul' := by
        intro a b
        funext j
        apply Subtype.ext
        change (∑ i, (a • (b i).val) * p i j) = a • ∑ i, (b i).val * p i j
        simp only [smul_mul_assoc,smul_sum] }
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro b hb
    have hv' := hf (fun i => (b i).val) (hdeg b)
    funext i
    apply Subtype.ext
    refine hv' ?_ i
    apply hsep
    · exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hu t)
    intro j hj
    have hz : ∑ i, (b i).val * p i j = 0 :=
      congrArg (fun f : s → degreeLT K (w+k) => (f ⟨j,hj⟩).val) hb
    rw [map_sum]
    simp only [map_smul,he,smul_eq_mul,←map_mul,←map_sum,hz,map_zero]
  have hsize := LinearMap.finrank_le_finrank_of_injective hL
  simp only [Module.finrank_pi_fintype,degree_space,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Fintype.card_coe] at hsize
  have hbound := Nat.mul_le_mul_right (w+k) hc
  rw [Nat.add_mul] at hbound
  omega

end
end Koala7054.Layer.Persistent.Shell
