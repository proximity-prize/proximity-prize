import ProximityPrize.SubmissionLower.HighCore82258Source
/-!
Both eliminations use the Sylvester weight bound and primitive-fraction argument
in the public Fast074 and Fast050 proofs, with arbitrary remaining coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6987
open K1_13 K1_13_4
open scoped Polynomial BigOperators

namespace Elim
open Polynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def sd (f:MvPolynomial (Option σ) GenericX) := f.degreeOf none
def asPoly (f:MvPolynomial (Option σ) GenericX) := MvPolynomial.optionEquivLeft GenericX σ f
def pt (z:GenericX) (y:σ → GenericX) (i:Option σ) := i.elim z y
def res (f g:MvPolynomial (Option σ) GenericX) :=
  Polynomial.resultant (asPoly f) (asPoly g) (sd f) (sd g)
abbrev jetWeight (w : σ → ℕ) : Option σ → ℕ :=
  fun i => i.elim 0 w
private theorem weighted_coeff_le (w : σ → ℕ) (F : (MvPolynomial (Option σ) GenericX)) (i : ℕ) :
    ((asPoly F).coeff i).weightedTotalDegree w ≤ F.weightedTotalDegree (jetWeight w) := by
  apply Finset.sup_le
  intro a ha
  have hs : a.optionElim i ∈ F.support := by
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    simpa only [asPoly, MvPolynomial.optionEquivLeft_coeff_coeff] using ha
  have h := MvPolynomial.le_weightedTotalDegree (jetWeight w) hs
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul] at h
  simpa only [jetWeight, Option.elim_none, Option.elim_some, smul_zero, zero_add,
    Finsupp.some_optionElim, Finsupp.weight_apply] using h
theorem weighted_resultant_le (w : σ → ℕ) (F G : (MvPolynomial (Option σ) GenericX)) (m n : ℕ) :
    ((asPoly F).resultant (asPoly G) m n).weightedTotalDegree w ≤
      n * F.weightedTotalDegree (jetWeight w) + m * G.weightedTotalDegree (jetWeight w) := by
  classical
  let A := (asPoly F).sylvester (asPoly G) m n
  let B := F.weightedTotalDegree (jetWeight w)
  let D := G.weightedTotalDegree (jetWeight w)
  have hleft (i : Fin (m + n)) (j : Fin m) : (A i (j.castAdd n)).weightedTotalDegree w ≤ D := by
    simp only [A, sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · exact weighted_coeff_le w G _
    · simp [MvPolynomial.weightedTotalDegree_zero]
  have hright (i : Fin (m + n)) (j : Fin n) : (A i (j.natAdd m)).weightedTotalDegree w ≤ B := by
    simp only [A, sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · exact weighted_coeff_le w F _
    · simp [MvPolynomial.weightedTotalDegree_zero]
  change A.det.weightedTotalDegree w ≤ n * B + m * D
  rw [Nat.add_comm (n * B), Matrix.det_apply]
  refine (AddMonoidAlgebra.supDegree_sum_le (D := Finsupp.weight w)).trans (Finset.sup_le ?_)
  intro π _
  have hprod : (∏ i, A (π i) i).weightedTotalDegree w ≤ m * D + n * B := by
    have hbound : (∏ i, A (π i) i).weightedTotalDegree w ≤
        ∑ i, (A (π i) i).weightedTotalDegree w :=
      AddMonoidAlgebra.supDegree_prod_le (D := Finsupp.weight w) (map_zero _) (map_add _)
    apply hbound.trans
    rw [Fin.sum_univ_add]
    have h₁ : (∑ j : Fin m, (A (π (j.castAdd n)) (j.castAdd n)).weightedTotalDegree w) ≤
        ∑ _j : Fin m, D := Finset.sum_le_sum fun j _ => hleft _ j
    have h₂ : (∑ j : Fin n, (A (π (j.natAdd m)) (j.natAdd m)).weightedTotalDegree w) ≤
        ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ => hright _ j
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      using Nat.add_le_add h₁ h₂
  change (Equiv.Perm.sign π • (∏ i, A (π i) i)).weightedTotalDegree w ≤ m * D + n * B
  have hneg (p : (MvPolynomial σ GenericX)) : (-p).weightedTotalDegree w = p.weightedTotalDegree w :=
    AddMonoidAlgebra.supDegree_neg (D := Finsupp.weight w)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;>
    simpa [hs, hneg] using hprod
theorem actual_resultant_ne_zero {F G : (MvPolynomial (Option σ) GenericX)} (hF : Irreducible F)
    (hdeg : 0 < sd F) (hrel : IsRelPrime F G) :
    res F G ≠ 0 := by
  let e := MvPolynomial.optionEquivLeft GenericX (σ)
  let φ := algebraMap (MvPolynomial σ GenericX) (FractionRing (MvPolynomial σ GenericX))
  have hinj : Function.Injective φ := IsFractionRing.injective (MvPolynomial σ GenericX) (FractionRing (MvPolynomial σ GenericX))
  have hsize (P : (MvPolynomial (Option σ) GenericX)) : (asPoly P).natDegree = sd P := by
    simp [asPoly, sd]
  have hi : Irreducible (asPoly F) := (MulEquiv.irreducible_iff e).mpr hF
  have hp : (asPoly F).IsPrimitive := hi.isPrimitive (by rw [hsize]; omega)
  have him : Irreducible ((asPoly F).map φ) :=
    hp.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hcop : IsCoprime ((asPoly F).map φ) ((asPoly G).map φ) := by
    apply him.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨a, ha⟩ := hp.dvd_of_fraction_map_dvd_fraction_map hd
    apply hF.isRelPrime_iff_not_dvd.mp hrel
    refine ⟨e.symm a, e.injective ?_⟩
    change e G = e F * a at ha
    simpa only [map_mul, e.apply_symm_apply] using ha
  have hn := Polynomial.resultant_ne_zero _ _ hcop
  intro hz
  apply hn
  rw [Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.natDegree_map_eq_of_injective hinj, hsize, hsize, Polynomial.resultant_map_map]
  change φ (res F G) = 0
  rw [hz, map_zero]
theorem actual_resultant_vanishes {F G : (MvPolynomial (Option σ) GenericX)} (hdeg : 0 < sd F)
    {z : GenericX} {y : σ → GenericX}
    (hF : MvPolynomial.eval (pt z y) F = 0)
    (hG : MvPolynomial.eval (pt z y) G = 0) :
    MvPolynomial.eval y (res F G) = 0 := by
  have hsize (P : (MvPolynomial (Option σ) GenericX)) : (asPoly P).natDegree ≤ sd P := by
    simp [asPoly, sd]
  obtain ⟨a, b, _, _, he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (asPoly F) (asPoly G) (hsize F) (hsize G) (Or.inl (Nat.ne_of_gt hdeg))
  have hEval (P : (MvPolynomial (Option σ) GenericX)) :
      Polynomial.eval₂RingHom (MvPolynomial.eval y) z (asPoly P) =
        MvPolynomial.eval (pt z y) P := by
    change (asPoly P).eval₂ (MvPolynomial.eval y) z = _
    rw [Polynomial.eval₂_eq_eval_map]
    exact (MvPolynomial.optionEquivLeft_elim_eval GenericX (σ) y z P).symm
  have h := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval y) z) he
  simp only [map_add, map_mul, hEval F, hEval G, hF, hG, zero_mul, add_zero] at h
  change 0 = (Polynomial.C (res F G)).eval₂ (MvPolynomial.eval y) z at h
  simpa only [Polynomial.eval₂_C] using h.symm
end Elim

end Koala6987
end
