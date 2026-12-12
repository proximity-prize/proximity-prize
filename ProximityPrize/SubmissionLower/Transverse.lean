import ProximityPrize.SubmissionLower.Directions
import ProximityPrize.SubmissionLower.Local
import Mathlib.Algebra.MvPolynomial.Variables

namespace Koala6977.Shadow

open MvPolynomial

noncomputable section
set_option maxHeartbeats 1000000

variable {k : Type*} [Field k]
local notation "S" => MvPolynomial (Fin 4) k

/-- The two elimination pivots give a triangular Jacobian minor. -/
theorem minor_of_sep_pair (P : Ideal S) [P.IsPrime]
    (i : Fin 4) (f : S) (j : Fin 3) (g : MvPolynomial (Fin 3) k)
    (hf : f ∈ P) (hdf : pderiv i f ∉ P) (hg : rename i.succAbove g ∈ P)
    (hdg : rename i.succAbove (pderiv j g) ∉ P) :
    ∃ F G : S, F ∈ P ∧ G ∈ P ∧ ∃ a b : Fin 4,
      pderiv a F * pderiv b G - pderiv b F * pderiv a G ∉ P := by
  refine ⟨f, rename i.succAbove g, hf, hg, i, i.succAbove j, ?_⟩
  have hz : pderiv i (rename i.succAbove g) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp (vars_rename i.succAbove g h)
    exact Fin.succAbove_ne i l hl
  have hi : Function.Injective i.succAbove := by apply Fin.succAbove_right_injective
  rw [hz, mul_zero, sub_zero, pderiv_rename hi]
  exact fun h => hdg (((inferInstance : P.IsPrime).mem_or_mem h).resolve_left hdf)

/-- One pair of base-field directions works over all residue fields at once. -/
theorem exists_transverse [Infinite k] {ι : Type*} (t : Finset ι)
    (P : ι → Ideal S) (hP : ∀ i ∈ t, (P i).IsPrime)
    (h : ∀ i ∈ t, ∃ F G : S, F ∈ P i ∧ G ∈ P i ∧ ∃ j l : Fin 4,
      pderiv j F * pderiv l G - pderiv l F * pderiv j G ∉ P i) :
    ∃ a b : Fin 4 → k, ∀ i ∈ t, ∃ f g : S, f ∈ P i ∧ g ∈ P i ∧
      (∑ j, a j • pderiv j f) * (∑ j, b j • pderiv j g) -
      (∑ j, a j • pderiv j g) * (∑ j, b j • pderiv j f) ∉ P i := by
  classical
  let Q : t → Ideal S := fun i => P i.val
  have hp (i : t) : (Q i).IsPrime := hP i i.property
  let L (i : t) := IsLocalRing.ResidueField (Localization.AtPrime (Q i))
  let ev (i : t) : S →+* L i := evalAtPrime (Q i)
  let alg (i : t) : Algebra k (L i) := ((ev i).comp (algebraMap k S)).toAlgebra
  have hev (i : t) (c : k) (f : S) : ev i (c • f) = algebraMap k (L i) c * ev i f := by
    rw [Algebra.smul_def, map_mul]
    rfl
  choose f g hfg using fun i : t => h i i.property
  let u (i : t) (j : Fin 4) := ev i (pderiv j (f i))
  let v (i : t) (j : Fin 4) := ev i (pderiv j (g i))
  have minors (i : t) (_ : i ∈ Finset.univ) :
      ∃ j l, u i j * v i l - u i l * v i j ≠ 0 := by
    obtain ⟨j, l, hne⟩ := (hfg i).2.2
    refine ⟨j, l, ?_⟩
    unfold u v
    rw [← map_mul, ← map_mul, ← map_sub]
    exact fun he => hne ((evalAtPrime_zero (Q i) _).mp he)
  obtain ⟨x, hx⟩ := exists_directions k L Finset.univ u v minors
  refine ⟨fun j => x ^ j.val, fun j => x ^ (4 * j.val), ?_⟩
  intro j hj
  let i : t := ⟨j, hj⟩
  refine ⟨f i, g i, (hfg i).1, (hfg i).2.1, fun hbad => hx i (Finset.mem_univ i) ?_⟩
  rw [← det_eq_sum]
  have he := (evalAtPrime_zero (Q i) _).mpr hbad
  change ev i _ = 0 at he
  simp only [map_sub, map_mul, map_sum, hev, map_pow] at he
  exact he

/-- The same two directions detect all first partials at every prime. -/
theorem exists_detect_first [Infinite k] {ι : Type*} (t : Finset ι)
    (P : ι → Ideal S) (hP : ∀ i ∈ t, (P i).IsPrime)
    (hheight : ∀ i ∈ t, (P i).height = 2)
    (h : ∀ i ∈ t, ∃ F G : S, F ∈ P i ∧ G ∈ P i ∧ ∃ j l : Fin 4,
      pderiv j F * pderiv l G - pderiv l F * pderiv j G ∉ P i) :
    ∃ a b : Fin 4 → k, ∀ i ∈ t, ∀ x : S, x ∈ P i →
      (∑ j, a j • pderiv j x) ∈ P i → (∑ j, b j • pderiv j x) ∈ P i →
      ∀ j : Fin 4, pderiv j x ∈ P i := by
  obtain ⟨a, b, hab⟩ := exists_transverse t P hP h
  refine ⟨a, b, ?_⟩
  intro i hi x hx ha hb j
  have hp : (P i).IsPrime := hP i hi
  obtain ⟨f, g, hf, hg, hd⟩ := hab i hi
  exact derivative_of_square (P i) (pderiv j) hx
    (mem_square_of_directions (P i) (hheight i hi) a b hf hg hd x hx ha hb)

end
end Koala6977.Shadow
