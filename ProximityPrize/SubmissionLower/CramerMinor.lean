import ProximityPrize.SubmissionLower.Rows
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Cramer
open Finset
open scoped Classical
section Minor

private theorem coordinateFamily {F V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    [DecidableEq T] {v : T → V} (h : LinearIndependent F v) :
    ∃ a : T → V →ₗ[F] F, ∀ i j, a i (v j) = if i = j then 1 else 0 := by
  let b := Module.Basis.span h
  choose a ha using fun i => (b.coord i).exists_extend
  refine ⟨a,fun i j => ?_⟩
  have hx := DFunLike.congr_fun (ha i) (b j)
  simpa [b,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm] using hx

/-- A polynomial family of vectors, independent at one point, can lose
independence at no more points than the sum of its individual degrees. -/
private theorem dependent_count {F α V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype T] {A : α → T → V} {pt : α → F} {U : Finset α} {z : α} (hz : z ∈ U)
    (hpt : Set.InjOn pt (U : Set α)) (h : LinearIndependent F (A z)) (b : T → ℕ)
    (hpol : ∀ ℓ : V →ₗ[F] F, ∀ j, ∃ p : Polynomial F,
      p.natDegree ≤ b j ∧ ∀ x ∈ U, ℓ (A x j) = p.eval (pt x))
    {B : Finset α} (hb : B ⊆ U) (hdep : ∀ x ∈ B, ¬ LinearIndependent F (A x)) :
    B.card ≤ ∑ j, b j := by
  classical
  obtain ⟨a,ha⟩ := coordinateFamily h
  choose p hd hp using fun i j => hpol (a i) j
  let M : Matrix T T (Polynomial F) := Matrix.of p
  have hbound : M.det.natDegree ≤ ∑ j, b j := by
    rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    have hprod : (∏ i, M (σ i) i).natDegree ≤ ∑ j, b j :=
      (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun i _ => hd (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
      simpa [hs,Units.smul_def] using hprod
  have heval (x : α) (hx : x ∈ U) :
      M.det.eval (pt x) = (Matrix.of fun i j => a i (A x j)).det := by
    change Polynomial.evalRingHom (pt x) M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact (hp i j x hx).symm
  have hz' : M.det.eval (pt z) = 1 := by
    rw [heval z hz]
    have hm : (Matrix.of fun i j => a i (A z j)) = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact ha i j
    rw [hm,Matrix.det_one]
  have hzero (x : α) (hx : x ∈ B) : M.det.eval (pt x) = 0 := by
    rw [heval x (hb hx)]
    by_contra hn
    apply hdep x hx
    apply LinearIndependent.of_comp (LinearMap.pi a)
    exact (Matrix.nonsingular_iff_det_ne_zero.mpr hn).linearIndependent_col
  apply le_trans _ hbound
  by_contra! hlt
  have hh : Function.Injective (fun i : B => pt i) :=
    fun i j hij => Subtype.ext (hpt (hb i.2) (hb j.2) hij)
  have hz0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero M.det hh
    (fun i => hzero i i.2) (by simpa using hlt)
  simp [hz0] at hz'

/-- Retaining all constant hit rows in the chosen basis saves one column
of degree at most e per hit. -/
theorem rowRank_minor (F : Type*) [Field F] {V α κ ι : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (original : α → κ → V) (hitRow : ι → V)
    (pt : α → F) (U : Finset α) (e : ℕ) (hpt : Set.InjOn pt (U : Set α))
    (hpol : ∀ ℓ : V →ₗ[F] F, ∀ w, ∃ p : Polynomial F,
      p.natDegree ≤ e ∧ ∀ x ∈ U, ℓ (original x w) = p.eval (pt x))
    (S : Finset ι) (hli : LinearIndependent F (fun i : S => hitRow i))
    (z : α) (hz : z ∈ U) (B : Finset α) (hb : B ⊆ U)
    (hdrop : ∀ x ∈ B, rowRank F original hitRow S x < rowRank F original hitRow S z) :
    B.card ≤ (Module.finrank F V - S.card)*e := by
  classical
  let C := hitRow '' (S : Set ι)
  let W (x : α) := Set.range (original x) ∪ C
  have hC : LinearIndepOn F id C :=
    (show LinearIndepOn F hitRow (S : Set ι) from hli).id_image
  have hs : C ⊆ W z := Set.subset_union_right
  let R := hC.extend hs
  have hr : LinearIndependent F ((↑) : R → V) := hC.linearIndepOn_extend hs
  letI : Finite R := hr.finite
  letI : Fintype R := Fintype.ofFinite R
  have hrank : rowRank F original hitRow S z = Fintype.card R := by
    change Module.finrank F (Submodule.span F (W z)) = _
    rw [← hC.span_extend_eq_span hs,← finrank_span_eq_card hr,Subtype.range_coe]
  let b (i : R) := if i.1 ∉ C then e else 0
  have hchoose (i : R) : ∃ f : α → V, f z = i.1 ∧ (∀ x, f x ∈ W x) ∧
      ∀ ℓ : V →ₗ[F] F, ∃ p : Polynomial F, p.natDegree ≤ b i ∧
        ∀ x ∈ U, ℓ (f x) = p.eval (pt x) := by
    by_cases hi : i.1 ∈ C
    · exact ⟨fun _ => i.1,rfl,fun _ => Or.inr hi,fun ℓ =>
        ⟨Polynomial.C (ℓ i.1),by simp,by simp⟩⟩
    obtain ⟨w,hw⟩ := (hC.extend_subset hs i.2).resolve_right hi
    refine ⟨fun x => original x w,hw,fun x => Or.inl (Set.mem_range_self w),?_⟩
    intro ℓ
    simpa [b,hi] using hpol ℓ w
  choose f hf hw hp using hchoose
  let A (x : α) (i : R) := f i x
  have hi : LinearIndependent F (A z) := by
    rw [show A z = ((↑) : R → V) from funext hf]
    exact hr
  have hdep (x : α) (hx : x ∈ B) : ¬ LinearIndependent F (A x) := by
    intro h
    have hle : Set.range (A x) ⊆ W x := Set.range_subset_iff.mpr (fun i => hw i x)
    have hh := Submodule.finrank_mono (Submodule.span_mono (R:=F) hle)
    rw [finrank_span_eq_card h] at hh
    exact (hdrop x hx).not_ge (hrank.le.trans hh)
  refine (dependent_count hz hpt hi b (fun ℓ i => hp i ℓ) hb hdep).trans ?_
  let fixed : Finset R := univ.filter fun i => i.1 ∈ C
  let ιmap : S → R := fun i => ⟨hitRow i,hC.subset_extend hs ⟨i,i.2,rfl⟩⟩
  have hinj : Function.Injective ιmap :=
    fun _ _ h => hli.injective (congrArg Subtype.val h)
  have hm : univ.image ιmap ⊆ fixed := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,i,i.2,rfl⟩
  have hst : S.card ≤ fixed.card := by
    simpa [card_image_of_injective _ hinj] using card_le_card hm
  have hct : fixed.card + (univ.filter fun i : R => i.1 ∉ C).card = Fintype.card R := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not _
  have htt := hct.trans_le hr.fintype_card_le_finrank
  change (∑ i : R, if i.1 ∉ C then e else 0) ≤ _
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  apply Nat.le_sub_of_add_le
  rw [add_comm]
  exact (Nat.add_le_add_right hst _).trans htt

end Minor

end Koala29.Cramer
end
