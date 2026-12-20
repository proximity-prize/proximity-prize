import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace Koala6977.Shadow

open IsLocalRing

noncomputable section

set_option maxHeartbeats 1000000

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (P : Ideal R) [P.IsPrime]

/-- Derivatives of elements of the symbolic square belong to the prime. -/
theorem derivative_of_square (D : Derivation k R R) {x : R} (hx : x ∈ P)
    (h2 : algebraMap R (Localization.AtPrime P) x ∈
      (maximalIdeal (Localization.AtPrime P)) ^ 2) : D x ∈ P := by
  let L := Localization.AtPrime P
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L, ← Ideal.map_pow] at h2
  obtain ⟨s, hs, hprod⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L (P ^ 2) x).mp h2
  have hpow : ∀ z ∈ P ^ 2, D z ∈ P := by
    intro z hz
    rw [pow_two, ← smul_eq_mul] at hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro u hu v hv
      rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
      exact P.add_mem (P.mul_mem_right _ hu) (P.mul_mem_right _ hv)
    · intro u v hu hv
      rw [map_add]
      exact P.add_mem hu hv
  have hz := hpow _ hprod
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hz
  have hmul : s * D x ∈ P := by
    simpa only [add_sub_cancel_right] using P.sub_mem hz (P.mul_mem_right (D s) hx)
  exact (show P.IsPrime from inferInstance).mem_or_mem hmul |>.resolve_left hs

def evalAtPrime : R →+* ResidueField (Localization.AtPrime P) :=
  (residue (Localization.AtPrime P)).comp (algebraMap R (Localization.AtPrime P))

theorem evalAtPrime_zero (x : R) : evalAtPrime P x = 0 ↔ x ∈ P := by
  unfold evalAtPrime
  rw [RingHom.comp_apply, residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P x]

def localPoint (x : R) (hx : x ∈ P) : maximalIdeal (Localization.AtPrime P) :=
  ⟨algebraMap R (Localization.AtPrime P) x,
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P x).mpr hx⟩

def ct (x : R) (hx : x ∈ P) : CotangentSpace (Localization.AtPrime P) :=
  toCotangentSpace (Localization.AtPrime P) (localPoint P x hx)

/-- A derivation evaluated at the prime respects every residue-linear relation
in the cotangent space. Clear the denominators once for the whole family. -/
theorem differential_relation {ι : Type*} [Fintype ι] (D : Derivation k R R)
    (f : ι → R) (hf : ∀ i, f i ∈ P)
    (c : ι → ResidueField (Localization.AtPrime P))
    (h : ∑ i, c i • ct P (f i) (hf i) = 0) :
    ∑ i, c i * evalAtPrime P (D (f i)) = 0 := by
  classical
  let L := Localization.AtPrime P
  let loc := algebraMap R L
  let ev := evalAtPrime P
  choose u hu using fun i => residue_surjective (R := L) (c i)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite P.primeCompl u
  have hlift (i : ι) : ∃ v : R, loc v = loc s.val * u i := by
    obtain ⟨v, hv⟩ := hs i
    refine ⟨v, ?_⟩
    rwa [Algebra.smul_def] at hv
  choose v hv using hlift
  have hev (i : ι) : ev (v i) = ev s.val * c i := by
    change residue L (loc (v i)) = residue L (loc s.val) * c i
    rw [hv, map_mul, hu]
  let z := ∑ i, v i * f i
  have hz : z ∈ P := P.sum_mem fun i _ => P.mul_mem_left _ (hf i)
  let y : maximalIdeal L := ∑ i, loc (v i) • localPoint P (f i) (hf i)
  have hy : (y : L) = loc z := by
    simp [y, localPoint, z, smul_eq_mul]
    rfl
  have hct : toCotangentSpace L y = 0 := by
    dsimp only [y]
    rw [map_sum]
    calc
      _ = ev s.val • (∑ i, c i • ct P (f i) (hf i)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smulₛₗ]
        change ev (v i) • ct P (f i) (hf i) = _
        rw [hev, mul_smul]
      _ = 0 := by rw [h, smul_zero]
  have hsq : loc z ∈ (maximalIdeal L) ^ 2 := by
    rw [← hy]
    exact (Ideal.toCotangent_eq_zero _ y).mp hct
  have hD : ev (D z) = 0 := (evalAtPrime_zero P _).mpr (derivative_of_square P D hz hsq)
  have hDz : ev (D z) = ev s.val * (∑ i, c i * ev (D (f i))) := by
    unfold z
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ev (f i) = 0 := (evalAtPrime_zero P _).mpr (hf i)
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      hi, zero_mul, add_zero, hev, mul_assoc]
  have hs0 : ev s.val ≠ 0 := fun he => s.property ((evalAtPrime_zero P _).mp he)
  exact (mul_eq_zero.mp (hDz.symm.trans hD)).resolve_left hs0

/-- If the localized cotangent space is two-dimensional, two independent
normal derivatives detect order two. -/
theorem mem_square_of_pair_of_dim [IsNoetherianRing (Localization.AtPrime P)]
    (hdim : Module.finrank (ResidueField (Localization.AtPrime P))
      (CotangentSpace (Localization.AtPrime P)) = 2)
    (A B : Derivation k R R) {f g x : R} (hf : f ∈ P) (hg : g ∈ P)
    (hdet : A f * B g - A g * B f ∉ P) (hx : x ∈ P) (hAx : A x ∈ P) (hBx : B x ∈ P) :
    algebraMap R (Localization.AtPrime P) x ∈ (maximalIdeal (Localization.AtPrime P)) ^ 2 := by
  classical
  let L := Localization.AtPrime P
  let E := ResidueField L
  let ev := evalAtPrime P
  have hΔ : ev (A f) * ev (B g) - ev (A g) * ev (B f) ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact fun h => hdet ((evalAtPrime_zero P _).mp h)
  by_contra h2
  have hne : ct P x hx ≠ 0 := fun h =>
    h2 ((Ideal.toCotangent_eq_zero _ (localPoint P x hx)).mp h)
  let v : Fin 3 → R := ![f, g, x]
  have hv : ∀ i, v i ∈ P := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact hx
  have hlin : LinearIndependent E (fun i => ct P (v i) (hv i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvan (D : Derivation k R R) (hD : D x ∈ P) :
        c 0 * ev (D f) + c 1 * ev (D g) = 0 := by
      have hd := differential_relation P D v hv c hc
      rw [Fin.sum_univ_three] at hd
      change c 0 * ev (D f) + c 1 * ev (D g) + c 2 * ev (D x) = 0 at hd
      have hz : ev (D x) = 0 := (evalAtPrime_zero P _).mpr hD
      rwa [hz, mul_zero, add_zero] at hd
    have ha := hvan A hAx
    have hb := hvan B hBx
    have hc0 : c 0 = 0 := by
      apply (mul_eq_zero.mp (show c 0 * (ev (A f) * ev (B g) - ev (A g) * ev (B f)) = 0 from ?_)).resolve_right hΔ
      linear_combination ev (B g) * ha - ev (A g) * hb
    have hc1 : c 1 = 0 := by
      apply (mul_eq_zero.mp (show c 1 * (ev (A f) * ev (B g) - ev (A g) * ev (B f)) = 0 from ?_)).resolve_right hΔ
      linear_combination ev (A f) * hb - ev (B f) * ha
    rw [Fin.sum_univ_three, hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc
    have hc2 : c 2 = 0 := (smul_eq_zero.mp hc).resolve_right hne
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hcard := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin, hdim] at hcard
  exact (by decide : ¬(3 ≤ (2 : ℕ))) hcard

/-- The prime in the polynomial ring has a regular localization. -/
theorem mem_square_of_pair
    (Q : Ideal (MvPolynomial (Fin 4) k)) [Q.IsPrime] (hheight : Q.height = 2)
    (A B : Derivation k (MvPolynomial (Fin 4) k) (MvPolynomial (Fin 4) k))
    {f g x : MvPolynomial (Fin 4) k} (hf : f ∈ Q) (hg : g ∈ Q)
    (hdet : A f * B g - A g * B f ∉ Q) (hx : x ∈ Q) (hAx : A x ∈ Q) (hBx : B x ∈ Q) :
    algebraMap _ (Localization.AtPrime Q) x ∈ (maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
  let L := Localization.AtPrime Q
  have hd : Module.finrank (ResidueField L) (CotangentSpace L) = 2 := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace L).mp inferInstance
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q L, hheight] at h
    exact_mod_cast h
  exact mem_square_of_pair_of_dim Q hd A B hf hg hdet hx hAx hBx

section Directions

local notation "S" => MvPolynomial (Fin 4) k

def directional (a : Fin 4 → k) : Derivation k S S :=
  ∑ i : Fin 4, a i • MvPolynomial.pderiv i

theorem directional_apply (a : Fin 4 → k) (f : S) :
    directional a f = ∑ i : Fin 4, a i • MvPolynomial.pderiv i f := by
  unfold directional
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  rfl

/-- Version for the explicit sums of partial derivatives. -/
theorem mem_square_of_directions (Q : Ideal S) [Q.IsPrime] (hheight : Q.height = 2)
    (a b : Fin 4 → k) {f g : S} (hf : f ∈ Q) (hg : g ∈ Q)
    (hdet : (∑ i, a i • MvPolynomial.pderiv i f) * (∑ i, b i • MvPolynomial.pderiv i g) -
      (∑ i, a i • MvPolynomial.pderiv i g) * (∑ i, b i • MvPolynomial.pderiv i f) ∉ Q) :
    ∀ x : S, x ∈ Q → (∑ i, a i • MvPolynomial.pderiv i x) ∈ Q →
      (∑ i, b i • MvPolynomial.pderiv i x) ∈ Q →
      algebraMap S (Localization.AtPrime Q) x ∈ (maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
  intro x hx ha hb
  apply mem_square_of_pair Q hheight (directional a) (directional b) hf hg _ hx
  all_goals simp only [directional_apply]; assumption

end Directions

end
end Koala6977.Shadow

