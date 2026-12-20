import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

namespace Koala6977.Shadow

open Polynomial

private noncomputable def encode {F : Type*} [Field F] (c : Fin 4 → Fin 4 → F) :
    Polynomial F :=
  ∑ j : Fin 4, ∑ k : Fin 4, monomial (j.val + 4 * k.val) (c j k)

private theorem encode_coeff {F : Type*} [Field F] (c : Fin 4 → Fin 4 → F)
    (j k : Fin 4) : (encode c).coeff (j.val + 4 * k.val) = c j k := by
  unfold encode
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [finsetSum_coeff, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · exact coeff_monomial_same _ _
    · intro l _ hl
      apply coeff_monomial_of_ne
      omega
  · intro l _ hl
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun m _ => ?_
    apply coeff_monomial_of_ne
    omega

/-- The two directions with coordinates x^j and x^(4k) are transverse to
every prescribed independent pair of forms for some common base-field x. -/
theorem exists_directions (K : Type*) [Field K] [Infinite K]
    {ι : Type*} (L : ι → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    (t : Finset ι) (a b : ∀ i, Fin 4 → L i)
    (h : ∀ i ∈ t, ∃ j k, a i j * b i k - a i k * b i j ≠ 0) :
    ∃ x : K, ∀ i ∈ t,
      ∑ j : Fin 4, ∑ k : Fin 4, (a i j * b i k - a i k * b i j) *
        (algebraMap K (L i) x) ^ (j.val + 4 * k.val) ≠ 0 := by
  classical
  let c (i : ι) (j k : Fin 4) := a i j * b i k - a i k * b i j
  let bad (i : ι) : Set K := (algebraMap K (L i)) ⁻¹' {y | IsRoot (encode (c i)) y}
  have hf (i : ι) (hi : i ∈ t) : (bad i).Finite := by
    obtain ⟨j, k, hneq⟩ := h i hi
    have hp : encode (c i) ≠ 0 := by
      intro he
      have hc := encode_coeff (c i) j k
      rw [he, coeff_zero] at hc
      exact hneq hc.symm
    exact Set.Finite.preimage (algebraMap K (L i)).injective.injOn
      (Polynomial.finite_setOfPred_isRoot hp)
  have hu : (⋃ i ∈ (t : Set ι), bad i).Finite := t.finite_toSet.biUnion hf
  obtain ⟨x, hx⟩ := hu.exists_notMem
  refine ⟨x, fun i hi he => hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩)⟩
  change (encode (c i)).eval (algebraMap K (L i) x) = 0
  simpa only [encode, eval_finsetSum, eval_monomial, c] using he

/-- Expansion of the determinant of the two directional derivatives. -/
theorem det_eq_sum {F : Type*} [Field F] (a b : Fin 4 → F) (x : F) :
    (∑ j : Fin 4, x ^ j.val * a j) * (∑ k : Fin 4, x ^ (4 * k.val) * b k) -
      (∑ j : Fin 4, x ^ j.val * b j) * (∑ k : Fin 4, x ^ (4 * k.val) * a k) =
    ∑ j : Fin 4, ∑ k : Fin 4,
      (a j * b k - a k * b j) * x ^ (j.val + 4 * k.val) := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add]
  ring

end Koala6977.Shadow
