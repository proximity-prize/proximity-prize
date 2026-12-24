import ProximityPrize.SubmissionLower.BookShellEliminate7065

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

namespace Koala7054.Layer.Persistent.Shell
noncomputable section

open scoped BigOperators Classical
open Finset Module

open Polynomial

/-- A separating test at coordinate j needs only k+w(j) slots. Retaining
    the individual degree bounds lets the projection use its actual support. -/
theorem sliced_rank {E K I ι : Type} [Field K] [AddCommGroup E]
    [Module (FractionRing K[X]) E] [Fintype ι]
    (U V : Submodule (FractionRing K[X]) E) [Module.Finite (FractionRing K[X]) U]
    (c : I → E →ₗ[FractionRing K[X]] FractionRing K[X])
    (hv : ∀ x ∈ V, ∀ j, c j x = 0) (hs : ∀ x, (∀ j, c j x = 0) → x ∈ V)
    (g : ι → E) (hu : ∀ i, g i ∈ U) (w : I → ℕ) {k : ℕ} (hk : 0 < k)
    (hp : ∀ i j, ∃ p : K[X], p.natDegree ≤ w j ∧
      c j (g i) = algebraMap K[X] (FractionRing K[X]) p)
    (hf : ∀ b : ι → K[X], (∀ i, (b i).natDegree < k) →
      (∑ i, (algebraMap K[X] (FractionRing K[X]) (b i)) • g i) ∈ V → ∀ i, b i = 0) :
    ∃ s : Finset I, s.card + finrank (FractionRing K[X]) ↥(U ⊓ V) ≤
      finrank (FractionRing K[X]) U ∧ Fintype.card ι * k ≤ ∑ j ∈ s, (w j + k) := by
  obtain ⟨s,hc,hsep⟩ := coordinates V c hv hs U
  choose p hd he using hp
  letI : Module.Finite K (degreeLT K k) := Module.Finite.of_basis (degreeLT.basis K k)
  letI df (j : ↥s) : Module.Finite K (degreeLT K (w j+k)) :=
    Module.Finite.of_basis (degreeLT.basis K (w j+k))
  have hdeg (b : ι → degreeLT K k) (i : ι) : (b i).val.natDegree < k :=
    by
      by_cases he : (b i).val = 0
      · simpa [he] using hk
      exact (natDegree_lt_iff_degree_lt he).mpr (mem_degreeLT.mp (b i).property)
  have hsum (b : ι → degreeLT K k) (j : I) :
      (∑ i, (b i).val * p i j) ∈ degreeLT K (w j+k) := by
    apply mem_degreeLT.mpr
    apply degree_le_natDegree.trans_lt
    suffices h : (∑ i, (b i).val * p i j).natDegree ≤ w j+k-1 by
      have h' : (∑ i, (b i).val * p i j).natDegree < w j+k := by omega
      exact_mod_cast h'
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (by have := hd i j; have := hdeg b i; omega)
  let L : (ι → degreeLT K k) →ₗ[K] ((j : ↥s) → degreeLT K (w j+k)) :=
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
      congrArg (fun f : (j : ↥s) → degreeLT K (w j+k) => (f ⟨j,hj⟩).val) hb
    rw [map_sum]
    simp only [map_smul,he,smul_eq_mul,←map_mul,←map_sum,hz,map_zero]
  have hsize := LinearMap.finrank_le_finrank_of_injective hL
  simp only [Module.finrank_pi_fintype,degree_space,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Fintype.card_coe] at hsize
  refine ⟨s,hc,?_⟩
  rw [Finset.univ_eq_attach,Finset.sum_attach s (fun j => w j + k)] at hsize
  exact hsize

end
end Koala7054.Layer.Persistent.Shell
