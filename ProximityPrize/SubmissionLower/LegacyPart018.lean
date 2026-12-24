-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart017

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {A B : Type*} [CommRing A] [CommRing B] {w : σ → ℕ}
  {m n r : ℕ} {p q : MvPolynomial σ A}
def WeightCap (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ A) : Prop :=
  ∀ a ∈ p.support, Finsupp.weight w a ≤ m
namespace WeightCap
theorem mono (h : WeightCap w m p) (hm : m ≤ n) : WeightCap w n p :=
  fun a ha => (h a ha).trans hm
theorem via (h : WeightCap w m p) {q : MvPolynomial σ B} (hq : q.support ⊆ p.support) :
    WeightCap w m q := fun a ha => h a (hq ha)
theorem mapped (h : WeightCap w m p) (φ : A →+* B) :
    WeightCap w m (map φ p) := h.via (support_map_subset _ _)
theorem var [Nontrivial A] (i : σ) : WeightCap w (w i) (X i : MvPolynomial σ A) := by
  intro a ha
  rw [support_X,mem_singleton] at ha
  simp [ha,Finsupp.weight_single]
theorem const (c : A) : WeightCap w 0 (C c : MvPolynomial σ A) := by
  intro a ha
  by_cases hz : a = 0
  · rw [hz,map_zero]
  rw [mem_support_iff,coeff_C] at ha
  simp [Ne.symm hz] at ha
theorem zero : WeightCap w m (0 : MvPolynomial σ A) := by
  intro a ha; simp at ha
theorem one : WeightCap w 0 (1 : MvPolynomial σ A) := by
  simpa only [map_one] using (const (w := w) (1 : A))
theorem add (h : WeightCap w m p) (hq : WeightCap w m q) : WeightCap w m (p+q) := by
  intro a ha
  exact (mem_union.mp (support_add ha)).elim (h a) (hq a)
theorem sub (h : WeightCap w m p) (hq : WeightCap w m q) : WeightCap w m (p-q) := by
  intro a ha
  exact (mem_union.mp (support_sub _ _ _ ha)).elim (h a) (hq a)
theorem neg (h : WeightCap w m p) : WeightCap w m (-p) := h.via (support_neg σ).le
theorem sum {ι : Type*} {S : Finset ι} {f : ι → MvPolynomial σ A}
    (h : ∀ i ∈ S, WeightCap w m (f i)) : WeightCap w m (∑ i ∈ S, f i) := by
  intro a ha
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp (support_sum ha)
  exact h i hi a he
theorem mul (h : WeightCap w m p) (hq : WeightCap w n q) : WeightCap w (m+n) (p*q) := by
  intro a ha
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp (MvPolynomial.support_mul _ _ ha)
  rw [map_add]; exact Nat.add_le_add (h _ hu) (hq _ hv)
theorem scal (h : WeightCap w m p) (c : A) : WeightCap w m (C c*p) := by
  simpa only [zero_add] using (const c).mul h
theorem pow (h : WeightCap w m p) (j : ℕ) : WeightCap w (j*m) (p^j) := by
  induction j with
  | zero => rw [pow_zero,zero_mul]; exact one
  | succ j ih => rw [pow_succ,Nat.succ_mul j]; exact ih.mul h
theorem pd (h : WeightCap w m p) (i : σ) : WeightCap w (m-w i) (pderiv i p) := by
  intro a ha
  have hx : a + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact mem_support_iff.mp ha)
  have he := h _ hx
  rw [map_add,Finsupp.weight_single,one_smul] at he
  omega
theorem pd_mul (h : WeightCap w m p) (i : σ) (hq : WeightCap w (w i+n) q) :
    WeightCap w (m+n) (pderiv i p * q) := by
  by_cases he : w i ≤ m
  · exact ((h.pd i).mul hq).mono (by omega)
  have hh : pderiv i p = 0 := by
    by_contra! hn
    obtain ⟨a,ha⟩ := support_nonempty.mpr hn
    have hx : a + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff]
      exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact mem_support_iff.mp ha)
    have hu := h _ hx
    rw [map_add,Finsupp.weight_single,one_smul] at hu
    omega
  rw [hh,zero_mul]
  exact zero
theorem fee [Fintype σ] {p : R} (h : WeightCap w m p) (c : σ → k) :
    (pull w c p).totalDegree ≤ m := by
  rw [as_sum p,map_sum]
  exact totalDegree_finsetSum_le fun a ha => (fee_term _ _ _ _).trans (h _ ha)
end WeightCap
end Koala73.Geometry
end
end
