import ProximityPrize.SubmissionLower.Jet4_BinaryLocal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

namespace Koala6977.BinaryLayers
open MvPolynomial Module
open Koala6978.Jet4.Subcase2bCore
noncomputable section

variable {k ι : Type*} [Field k] [Infinite k]
local notation "A" => MvPolynomial (Fin 4) k
local notation "Der" => Derivation k A A

def directions (k : Type*) [Field k] :
    Submodule k (Derivation k (MvPolynomial (Fin 4) k) (MvPolynomial (Fin 4) k)) :=
  Submodule.span k (Set.range fun i : Fin 4 => pderiv i)

theorem inDirs (i : Fin 4) : (pderiv i : Der) ∈ directions k :=
  Submodule.subset_span ⟨i,rfl⟩

theorem closed {V : Submodule k A}
    (h : ∀ i x, x ∈ V → pderiv i x ∈ V)
    {D : Der} (hd : D ∈ directions k) {x : A} (hx : x ∈ V) : D x ∈ V := by
  induction hd using Submodule.span_induction with
  | mem D hD => obtain ⟨i,rfl⟩ := hD; exact h i x hx
  | zero => exact V.zero_mem
  | add _ _ _ _ h1 h2 => exact V.add_mem h1 h2
  | smul a _ _ ha => exact V.smul_mem a ha

private theorem comm_aux {D : Der} (hd : D ∈ directions k) (E : Der)
    (h : ∀ i : Fin 4, Function.Commute (pderiv i : Der) E) : Function.Commute D E := by
  induction hd using Submodule.span_induction with
  | mem D hD => obtain ⟨i,rfl⟩ := hD; exact h i
  | zero => intro x; exact (map_zero E).symm
  | add f g _ _ h1 h2 =>
    intro x
    change f (E x) + g (E x) = E (f x + g x)
    rw [map_add, h1 x, h2 x]
  | smul a f _ ha =>
    intro x
    change a • f (E x) = E (a • f x)
    rw [ha x]; exact (map_smul E.toLinearMap a (f x)).symm

theorem comm {D E : Der} (hd : D ∈ directions k) (he : E ∈ directions k) :
    Function.Commute D E := by
  apply comm_aux hd
  intro i
  apply Function.Commute.symm
  apply comm_aux he
  intro j x
  exact MvPolynomial.pderiv_comm _ _ _

/-- Two generic directions suffice simultaneously on all primes of a finite family. -/
theorem pair (T : Finset ι) (P : ι → Ideal A)
    (sep : ∀ i ∈ T, ∃ (f g : A) (j l : Fin 4), f ∈ P i ∧ g ∈ P i ∧
      det (pderiv j) (pderiv l) f g ∉ P i) :
    ∃ D ∈ directions k, ∃ E ∈ directions k, ∀ i ∈ T, ∃ f ∈ P i, ∃ g ∈ P i,
      det D E f g ∉ P i := by
  classical
  let B (i : ι) (D : Der) (E : Der) := ∀ f ∈ P i, ∀ g ∈ P i, det D E f g ∈ P i
  let W (i : ι) (D : Der) : Submodule k (directions k) := {
    carrier := {E | B i D E}
    zero_mem' := fun f _ g _ => by change D f * 0 - D g * 0 ∈ P i; simp
    add_mem' := by
      intro E F hE hF f hf g hg
      change D f * ((E.val g) + (F.val g)) - D g * ((E.val f) + (F.val f)) ∈ P i
      convert (P i).add_mem (hE f hf g hg) (hF f hf g hg) using 1
      unfold det
      ring
    smul_mem' := by
      intro a E hE f hf g hg
      change D f * (a • E.val g) - D g * (a • E.val f) ∈ P i
      rw [mul_smul_comm, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_of_tower_mem (P i) a (hE f hf g hg)
  }
  let U (i : ι) := ⨅ E : directions k, W i E
  have proper (i : ι) (hi : i ∈ T) : U i ≠ ⊤ := by
    obtain ⟨f,g,j,l,hf,hg,h⟩ := sep i hi
    intro top
    have h' : (⟨pderiv l,inDirs l⟩ : directions k) ∈ U i := top ▸ Submodule.mem_top
    have le : U i ≤ W i (pderiv j) := iInf_le (fun E : directions k => W i E) ⟨pderiv j,inDirs j⟩
    exact h (le h' f hf g hg)
  obtain ⟨D,hD⟩ := exists_notMem_biUnion_proper_submodules_infinite (k := k) (V := ↥(directions k)) T U proper
  have proper' (i : ι) (hi : i ∈ T) : W i D ≠ ⊤ := by
    intro top
    apply hD i hi
    suffices hle : Submodule.span k {D} ≤ U i from hle (Submodule.subset_span (Set.mem_singleton D))
    apply le_iInf
    intro E
    rw [Submodule.span_le]
    intro z hz
    have hz' : z = D := hz
    subst z
    intro f hf g hg
    have h' : E ∈ W i D := top ▸ Submodule.mem_top
    simpa only [det, neg_sub, mul_comm] using (P i).neg_mem (h' f hf g hg)
  obtain ⟨E,hE⟩ := exists_notMem_biUnion_proper_submodules_infinite (k := k) (V := ↥(directions k)) T (fun i => W i D) proper'
  refine ⟨D,D.property,E,E.property,fun i hi => ?_⟩
  by_contra! h
  exact hE i hi h

end
end Koala6977.BinaryLayers
