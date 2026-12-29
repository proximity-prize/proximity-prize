import ProximityPrize.SubmissionLower.SectionAxis
import ProximityPrize.SubmissionLower.SectionTheorem
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace Koala29.Sections
open Module Finset MvPolynomial Atlas71 Atlas71.Multi
open scoped Classical Pointwise
universe u
variable {σ ν K : Type u} {ι : Type*} [Field K]
variable (E : (Fin 3 ⊕ ν) ≃ σ)

def multiplicity (s : Finset ι) (j : ι → σ) (x : σ) : ℕ :=
  (s.filter fun i => j i = x).card

def exponents (s : Finset ι) (j : ι → σ) : σ →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single (j i) 1

theorem exponents_apply (s : Finset ι) (j : ι → σ) (x : σ) :
    exponents s j x = multiplicity s j x := by
  simp [exponents, Finsupp.finsetSum_apply, Finsupp.single_apply, multiplicity]

private theorem factor_box (j : σ) (c : K) :
    two K (factor j c) ≤ boxSpace E K (jetF E (Finsupp.single j 1))
      (idxF E (Finsupp.single j 1)) (fun x => seedF E x (Finsupp.single j 1)) := by
  let B := boxSpace E K (jetF E (Finsupp.single j 1))
    (idxF E (Finsupp.single j 1)) (fun x => seedF E x (Finsupp.single j 1))
  have h : (1 : Submodule K (MvPolynomial σ K)) ≤ B := Submodule.one_le.mpr (box_one E)
  have hx : «X» j ∈ B := (monomial_mem_restrictSupport K).mpr
    (.inl ⟨le_rfl, le_rfl, fun _ => le_rfl⟩)
  have hc : C c ∈ B := h (Submodule.mem_one.mpr ⟨c,rfl⟩)
  exact sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr (B.sub_mem hx hc))

theorem product_box [Fintype σ] (s : Finset ι) (j : ι → σ) (c : ι → K) :
    (∏ i ∈ s, two K (factor (j i) (c i))) ≤
      boxSpace E K (jetF E (exponents s j)) (idxF E (exponents s j))
        (fun x => seedF E x (exponents s j)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact Submodule.one_le.mpr (box_one E)
  | @insert i s hi ih =>
    have he : exponents (insert i s) j = Finsupp.single (j i) 1 + exponents s j := by
      rw [exponents,sum_insert hi,exponents]
    rw [prod_insert hi,he,jetF_add,idxF_add]
    simp only [seedF_add]
    exact Submodule.mul_le.mpr fun _ hx _ hy => box_mul E (factor_box E (j i) (c i) hx) (ih hy)

/-- A capacity inequality for each of the two jet weights and each seed
coordinate guarantees the required power inclusion. -/
theorem balanced [Fintype σ] (A : ν → ℕ) (s : Finset ι) (j : ι → σ) (c : ι → K)
    {a b : ℕ}
    (hj : a*(multiplicity s j (xSlot E 0) + multiplicity s j (xSlot E 1) +
      multiplicity s j (xSlot E 2)) ≤ b*88024)
    (hw : a*(multiplicity s j (xSlot E 1) + 2*multiplicity s j (xSlot E 2)) ≤ b*28896)
    (hs : ∀ x, a*multiplicity s j (seedSlot E x) ≤ b*(A x + 1)) :
    (∏ i ∈ s, two K (factor (j i) (c i)))^a ≤ (paddedBox E K A)^b := by
  rw [paddedBox,box_power_eq E (m:=14448) (D:=88024) (by decide)]
  have hl := pow_le_pow_left' (product_box E s j c) a
  intro p hp
  have h := box_pow E (hl hp)
  simp only [jetF,idxF,seedF,exponents_apply] at h
  exact box_incl E hj hw hs h

theorem balanced_69200 [Fintype σ] (A : ν → ℕ) (s : Finset ι) (j : ι → σ) (c : ι → K)
    (hx : multiplicity s j (xSlot E 0) = 88)
    (hy : multiplicity s j (xSlot E 1) = 43)
    (hz : multiplicity s j (xSlot E 2) = 0)
    (hs : ∀ x, 69200*multiplicity s j (seedSlot E x) ≤ 103*(A x + 1)) :
    (∏ i ∈ s, two K (factor (j i) (c i)))^(69200:ℕ) ≤ (paddedBox E K A)^(103:ℕ) := by
  have hj : 69200*(multiplicity s j (xSlot E 0) + multiplicity s j (xSlot E 1) +
      multiplicity s j (xSlot E 2)) ≤ 103*88024 := by rw [hx,hy,hz]; decide
  have hw : 69200*(multiplicity s j (xSlot E 1) +
      2*multiplicity s j (xSlot E 2)) ≤ 103*28896 := by rw [hy,hz]; decide
  have hh := balanced E A s j c (a:=69200) (b:=103) hj hw hs
  exact hh

end Koala29.Sections
end
