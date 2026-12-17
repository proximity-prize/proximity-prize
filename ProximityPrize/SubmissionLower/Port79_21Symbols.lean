import ProximityPrize.SubmissionLower.Port79_21Supply
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Koala6979.Part21
noncomputable section

open Polynomial Finset
open K1 (K I node)
open K1_13 (Geom Row embed extend jet atJet shiftJet OrderAt)
open K1_13_2 (SourceExponent Local topWeight toRow)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

section Symbols

/-- At grade t the exponent of X which remains available depends on the column. -/
def boundary (w : I → K) (t : ℕ) : bank w (t+1) →ₗ[Geom] (JetExp → Geom) where
  toFun P m := (P.val.coeff m).coeff (t - wt m)
  map_add' P Q := by ext m; simp
  map_smul' c P := by ext m; simp

private def coordinates : Jets →ₗ[GenericField] (JetExp → GenericField) where
  toFun P m := P.coeff m
  map_add' P Q := by ext m; simp
  map_smul' c P := by ext m; simp

/-- Lifts of independent graded symbols remain independent over the function field. -/
theorem independent_lifts {ι : Type} [Fintype ι] {w : I → K} {t : ℕ}
    (P : ι → bank w (t+1)) (h : LinearIndependent Geom (boundary w t ∘ P)) :
    LinearIndependent GenericField (fun i => generic (P i).val) := by
  apply LinearIndependent.of_comp coordinates
  have he : coordinates ∘ (fun i => generic (P i).val) =
      fun i m => coeffMap ((P i).val.coeff m) := by
    funext i m
    change (MvPolynomial.map coeffMap (P i).val).coeff m = _
    rw [MvPolynomial.coeff_map]
  rw [he]
  refine K1_14_1_8.independent_at_fraction (fun i m => (P i).val.coeff m)
    (fun m => t - wt m) ?_ h
  intro i m
  by_cases hm : m ∈ (P i).val.support
  · have := (P i).property.2.1 m hm
    omega
  · rw [MvPolynomial.notMem_support_iff.mp hm, Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem boundary_rank (w : I → K) (t : ℕ) :
    Module.finrank Geom (boundary w t).range ≤
      Module.finrank GenericField (spanAt w (t+1)) := by
  classical
  let f := boundary w t
  let b := Module.finBasis Geom f.range
  have hex (i : Fin (Module.finrank Geom f.range)) :
      ∃ p : bank w (t+1), f p = (b i).val := (b i).property
  choose p hp using hex
  have hi : LinearIndependent Geom (f ∘ p) := by
    rw [show f ∘ p = fun i => (b i).val from funext hp]
    exact b.linearIndependent.map' f.range.subtype f.range.ker_subtype
  let q (i : Fin (Module.finrank Geom f.range)) : spanAt w (t+1) :=
    ⟨generic (p i).val, generator_mem (p i).property⟩
  have hq : LinearIndependent GenericField q :=
    LinearIndependent.of_comp (spanAt w (t+1)).subtype (independent_lifts p hi)
  simpa only [Fintype.card_fin] using hq.fintype_card_le_finrank

/-- Killing the boundary imposes the preceding cutoff, including for t = 0. -/
theorem boundary_kernel (w : I → K) (t : ℕ) :
    Module.finrank Geom (boundary w t).ker ≤ Module.finrank Geom (bank w t) := by
  let f := boundary w t
  have hm (P : f.ker) : P.val.val ∈ bank w t := by
    have hP := P.val.property
    refine ⟨hP.1, (bounded_iff _ _).mpr ?_, hP.2.2⟩
    intro m k hk
    by_cases hs : t+1 ≤ k + wt m
    · exact (bounded_iff _ _).mp hP.2.1 m k hs
    · have hk' : k = t - wt m := by omega
      rw [hk']
      exact congrFun (LinearMap.mem_ker.mp P.property) m
  let g := ((bank w (t+1)).subtype.comp f.ker.subtype).codRestrict (bank w t) hm
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun R : bank w t => R.val) h

theorem sum_of_grades (w : I → K) (n : ℕ) :
    Module.finrank Geom (bank w n) ≤
      ∑ t ∈ Finset.range n, Module.finrank GenericField (spanAt w (t + 1)) := by
  induction n with
  | zero => rw [bank_zero w, finrank_bot, Finset.range_zero, Finset.sum_empty]
  | succ t ih =>
    let f := boundary w t
    have part := LinearMap.finrank_range_add_finrank_ker (K := Geom) (V := ↥(bank w (t + 1))) (V₂ := JetExp → Geom) f
    rw [Finset.sum_range_succ, ← part, Nat.add_comm]
    exact Nat.add_le_add ((boundary_kernel w t).trans ih) (boundary_rank w t)

private theorem shift_sum (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range n, f (k + 1)) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    have := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ h
    omega
  · intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    exact ⟨j-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

/-- A grade at weight t contributes to the band containing it. No choice of
one residue class of weights is needed, so nesting is preserved. -/
theorem bank_le_layers (w : I → K) :
    Module.finrank Geom (bank w (cutoff+1)) ≤
      width * ∑ r ∈ Finset.Icc 1 layers, Module.finrank GenericField (U w r) := by
  let d := fun r => Module.finrank GenericField (U w r)
  have h := P0_9_3.sum_by_layer cutoff width (by decide) (fun k => d (k + 1))
  rw [shift_sum d, show 1 + cutoff / width = layers by decide] at h
  refine (sum_of_grades w (cutoff+1)).trans (le_trans (Finset.sum_le_sum ?_) h)
  intro t ht
  have ht' : t ≤ cutoff := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hd := Nat.div_mul_le_self (cutoff - t) width
  have hlim : t + 1 ≤ limit ((cutoff - t) / width + 1) := by
    unfold limit
    rw [Nat.add_sub_cancel]
    omega
  exact Submodule.finrank_mono (spanAt_mono w hlim)

theorem layer_mass108 (w : I → K) :
    515300000000000000 ≤ ∑ r ∈ Finset.Icc 1 layers, Module.finrank GenericField (U w r) := by
  have h := (bank_rank w).trans (bank_le_layers w)
  have ceil (m : ℕ) (hm : 23718743699999999953972 ≤ 46029 * m) :
      515300000000000000 ≤ m := by omega
  exact ceil _ h

theorem layer_mass (w : I → K) :
    mass ≤ ∑ r ∈ Finset.Icc 1 layers, Module.finrank GenericField (U w r) := by
  have h := (bank_rank w).trans (bank_le_layers w)
  have ceil (m : ℕ) (hm : 23718743699999999953972 ≤ 46029 * m) :
      512981794743002842 ≤ m := by omega
  exact ceil _ h

/-- One can choose an entire function-field basis from the bounded generators. -/
theorem generator_basis (w : I → K) (r : ℕ) :
    ∃ P : Fin (Module.finrank GenericField (U w r)) → Row 4,
      (∀ i, P i ∈ bank w (limit r)) ∧
      LinearIndependent GenericField (fun i => generic (P i)) ∧
      Submodule.span GenericField (Set.range (fun i => generic (P i))) = U w r := by
  classical
  let v := fun P : bank w (limit r) => generic P.val
  obtain ⟨κ, a, _, hs, hi⟩ := exists_linearIndependent' GenericField v
  let W := Submodule.span GenericField (Set.range (v ∘ a))
  have hW : W = U w r := hs
  letI : Module.Finite GenericField W := by rw [hW]; infer_instance
  let b : Module.Basis κ GenericField W := Module.Basis.span hi
  letI : Module.Free GenericField W := Module.Free.of_basis b
  let e : Fin (Module.finrank GenericField W) ≃ κ :=
    (Module.finBasis GenericField W).indexEquiv b
  rw [← hW]
  refine ⟨fun i => (a (e i)).val, fun i => (a (e i)).property, hi.comp e e.injective, ?_⟩
  exact congrArg (Submodule.span GenericField) (e.surjective.range_comp (v ∘ a))

/-- A failed linear restriction always has a witness of the original bounded
weight. In particular this applies to ideal membership over the function field. -/
theorem generator_outside {w : I → K} {r : ℕ} {V : Submodule GenericField Jets}
    (h : ¬ U w r ≤ V) :
    ∃ P : Row 4, P ≠ 0 ∧ P ∈ bank w (limit r) ∧ generic P ∉ V := by
  classical
  by_contra hn
  apply h
  unfold U spanAt
  apply Submodule.span_le.mpr
  rintro _ ⟨P, rfl⟩
  change generic P.val ∈ V
  by_cases hz : P.val = 0
  · rw [hz, map_zero]
    exact V.zero_mem
  · by_contra hP
    exact hn ⟨P.val, hz, P.property, hP⟩

end Symbols

#print axioms layer_mass
end
end Koala6979.Part21
