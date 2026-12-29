import ProximityPrize.SubmissionLower.SectionBalanced
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace Koala29.Sections
open Module Finset MvPolynomial Atlas71.Multi
open scoped Classical
universe u
variable {σ τ ν K : Type u} [Field K]

/-- At each coordinate a proper ideal rules out at most one constant. -/
theorem avoid_axis [Infinite K] (x : σ) (P : Finset (Ideal (MvPolynomial σ K)))
    (hp : ∀ p ∈ P, p.IsPrime) :
    ∃ b : ℕ ↪ K, ∀ n, ∀ p ∈ P, factor x (b n) ∉ p := by
  let bad (p : Ideal (MvPolynomial σ K)) := {c : K | factor x c ∈ p}
  have h (p : Ideal (MvPolynomial σ K)) (pP : p ∈ P) : (bad p).Finite := by
    apply Set.Subsingleton.finite
    intro c hc d hd
    by_contra hn
    have he : C (c-d) ∈ p := by
      rw [show (C (c-d) : MvPolynomial σ K) = factor x d - factor x c by
        rw [map_sub,factor,factor]; ring]
      exact p.sub_mem hd hc
    have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map
      (C : K →+* MvPolynomial σ K)
    exact (hp p pP).ne_top (p.eq_top_of_isUnit_mem he hu)
  have hf : (⋃ p ∈ (P : Set _), bad p).Finite := P.finite_toSet.biUnion h
  let b := hf.infinite_compl.natEmbedding _
  refine ⟨b.trans (Function.Embedding.subtype _),?_⟩
  intro n p hp' hm
  exact (b n).property (Set.mem_iUnion₂.mpr ⟨p,hp',hm⟩)

theorem weight_factor (j : σ) (c : K) (w : (σ →₀ ℕ) → ℕ)
    (hw : ∀ a b, w (a+b) = w a + w b) :
    wt w (factor j c) = w (Finsupp.single j 1) := by
  have hw0 : w 0 = 0 := by have := hw 0 0; rw [add_zero] at this; omega
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    by_cases h : x = 0
    · rw [h, hw0]; exact Nat.zero_le _
    have he : Finsupp.single j 1 = x := by
      by_contra hc
      exact MvPolynomial.mem_support_iff.mp hx (by
        rw [factor,coeff_sub,coeff_C_of_ne_zero h,coeff_X,if_neg hc,sub_zero])
    rw [he]
  · apply Finset.le_sup (f:=w)
    rw [MvPolynomial.mem_support_iff, factor, coeff_sub, coeff_X_same,
      coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero]
    exact one_ne_zero

theorem weight_factors {ι : Type*} (s : Finset ι) (j : ι → σ) (c : ι → K)
    (w : (σ →₀ ℕ) → ℕ) (hw : ∀ a b, w (a+b) = w a + w b) :
    wt w (∏ i ∈ s, factor (j i) (c i)) = ∑ i ∈ s, w (Finsupp.single (j i) 1) := by
  induction s using Finset.induction_on with
  | empty =>
    have hw0 : w 0 = 0 := by have := hw 0 0; rw [add_zero] at this; omega
    simp [wt,hw0]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,← ih,← weight_factor (j i) (c i) w hw]
    exact sup_weight_mul_field w hw (factor_ne _ _) (factors_ne s j c)

theorem multiplicity_fst [Fintype τ] (r : τ → ℕ) (x : τ) :
    multiplicity (univ : Finset (Σ y, Fin (r y))) Sigma.fst x = r x := by
  rw [← exponents_apply,exponents,Finsupp.finsetSum_apply,Fintype.sum_sigma]
  simp [Finsupp.single_apply]

theorem choose_sections [Infinite K] [Fintype τ]
    (e : (τ ⊕ ν) ≃ σ) (r : τ → ℕ) (P : Finset (Ideal (MvPolynomial σ K)))
    (hp : ∀ p ∈ P, p.IsPrime) :
    ∃ (s : Finset (Σ x, Fin (r x))) (j : (Σ x, Fin (r x)) → τ)
      (c : (Σ x, Fin (r x)) → K),
      Set.InjOn (fun i => (j i,c i)) ↑s ∧ (∀ x, multiplicity s j x = r x) ∧
      (∏ i ∈ s, factor (e (.inl (j i))) (c i)) ≠ 0 ∧
      (∀ p ∈ P, (∏ i ∈ s, factor (e (.inl (j i))) (c i)) ∉ p) ∧
      ∀ w : (σ →₀ ℕ) → ℕ, (∀ a b, w (a+b) = w a + w b) →
        wt w (∏ i ∈ s, factor (e (.inl (j i))) (c i)) =
          ∑ x, r x * w (Finsupp.single (e (.inl x)) 1) := by
  choose b hb using fun x => avoid_axis (e (.inl x)) P hp
  let c (i : Σ x, Fin (r x)) := b i.1 i.2.val
  refine ⟨univ,Sigma.fst,c,?_,multiplicity_fst r,
    factors_ne univ (fun i : Σ y, Fin (r y) => e (.inl i.1)) c,?_,?_⟩
  · rintro ⟨x,i⟩ _ ⟨y,j⟩ _ h
    have eq : x = y := congrArg Prod.fst h
    subst y
    have he : b x i.val = b x j.val := congrArg Prod.snd h
    have hij : i = j := Fin.ext ((b x).injective he)
    rw [hij]
  · intro p pP h
    letI : p.IsPrime := hp p pP
    obtain ⟨i,_,hi⟩ := (Ideal.IsPrime.prod_mem_iff (s:=univ)
      (x:=fun i : Σ y, Fin (r y) => factor (e (.inl i.1)) (c i)) (p:=p)).mp h
    exact hb i.1 i.2.val p pP hi
  intro w hw
  rw [weight_factors univ (fun i : Σ y, Fin (r y) => e (.inl i.1)) c w hw,Fintype.sum_sigma]
  simp
end Koala29.Sections
end
