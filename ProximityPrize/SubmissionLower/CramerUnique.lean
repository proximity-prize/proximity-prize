import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Koala29.Cramer
open Finset Polynomial
open scoped Classical

variable {F α ι : Type*} [Field F] {U : Finset α} {I : Finset ι} {hit : α → ι → Prop}

/-- Two distinct labels can share no more hits than the degree of their difference. -/
theorem unique_hits (p : α → Polynomial F) (pin msg : ι → F)
    (hdeg : ∀ z ∈ U, (p z).natDegree ≤ 132300)
    (hdist : Set.InjOn p ↑U) (hpin : Set.InjOn pin ↑I)
    (hpt : ∀ z ∈ U, ∀ i ∈ I, hit z i → (p z).eval (pin i) = msg i) :
    ∀ S ⊆ I, ∀ G ⊆ U, (∀ z ∈ G, ∀ i ∈ S, hit z i) → 1 < G.card → S.card ≤ 132300 := by
  intro S hS G hG hh hcard
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hcard
  have hx' := hG hx
  have hy' := hG hy
  have hn : p x - p y ≠ 0 := sub_ne_zero.mpr (fun he => hxy (hdist hx' hy' he))
  have hi : Set.InjOn pin ↑S := fun _ ha _ hb => hpin (hS ha) (hS hb)
  rw [← Finset.card_image_of_injOn hi]
  apply le_trans _ ((natDegree_sub_le (p x) (p y)).trans (max_le (hdeg x hx') (hdeg y hy')))
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz
  obtain ⟨i,hnode,rfl⟩ := Finset.mem_image.mp hz
  rw [mem_roots hn, IsRoot.def, eval_sub, hpt x hx' i (hS hnode) (hh x hx i hnode),
    hpt y hy' i (hS hnode) (hh y hy i hnode), sub_self]

/-- A fixed hit equation, with the last coordinate homogenizing the target. -/
def hitRow (pin msg : ι → F) (i : ι) :
    Module.Dual F (Polynomial.degreeLE F 132300 × F) where
  toFun w := (w.1.val).eval (pin i) - w.2 * msg i
  map_add' w v := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, eval_add, add_mul]
    ring
  map_smul' c w := by
    simp [eval_smul, mul_sub, mul_assoc]

@[simp] theorem hitRow_apply (pin msg : ι → F) (i : ι)
    (w : Polynomial.degreeLE F 132300 × F) :
    hitRow pin msg i w = w.1.val.eval (pin i) - w.2 * msg i := rfl

/-- Lagrange interpolants with last coordinate zero separate the hit rows. -/
theorem hitRow_independent (pin msg : ι → F) (S : Finset ι)
    (hpin : Set.InjOn pin ↑S) (hs : S.card ≤ 132301) :
    LinearIndependent F (fun i : S => hitRow pin msg i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let q : Polynomial.degreeLE F 132300 := ⟨Lagrange.basis S pin i,
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le
      (show (Lagrange.basis S pin i).natDegree ≤ 132300 by
        rw [Lagrange.natDegree_basis hpin i.property]
        omega))⟩
  have h := DFunLike.congr_fun hc (q,0)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    hitRow_apply, smul_eq_mul, zero_mul, sub_zero] at h
  rw [Finset.sum_eq_single i] at h
  · simpa only [q,Lagrange.eval_basis_self hpin i.property,mul_one] using h
  · intro j _ hji
    have hij : i.val ≠ j.val := fun e => hji (Subtype.ext e.symm)
    simp only [q,Lagrange.eval_basis_of_ne hij j.property,mul_zero]
  · simp

end Koala29.Cramer
end
