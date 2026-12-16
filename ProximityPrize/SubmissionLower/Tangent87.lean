import ProximityPrize.SubmissionLower.Rise87

/-!
The derivative adds one new free jet. The chain rule and support estimate
extend the three-variable formulas in FrontBranch3, P0_9_4.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6987
open K1_13 K1_13_4
open scoped Polynomial BigOperators

open MvPolynomial
open P0_9_4 (dotted dotted_weight coefficientDerivative coeff_coefficientDerivative polynomialPoint
  eval_map_point clear_denominators inclX_injective)
private theorem coefficientDerivative_C (c : (Polynomial Geom)) :
    coefficientDerivative (C c) = C (Polynomial.derivative c) := by
  ext m
  by_cases hm : 0 = m <;> simp [coeff_C, hm]
private theorem coefficientDerivative_add (P Q : PhysicalRow) :
    coefficientDerivative (P + Q) = coefficientDerivative P + coefficientDerivative Q := by
  ext m
  simp
private theorem coefficientDerivative_mul_X (P : PhysicalRow) (j : SeedVar) :
    coefficientDerivative (P * MvPolynomial.X j) = coefficientDerivative P * MvPolynomial.X j := by
  ext m
  rw [coeff_coefficientDerivative, coeff_mul_X', coeff_mul_X']
  split_ifs <;> simp
private theorem eval_chain (P : PhysicalRow) (a : SeedVar → (Polynomial Geom)) :
    Polynomial.derivative (eval a P) = eval a (coefficientDerivative P) +
      ∑ i, Polynomial.derivative (a i) * eval a (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [coefficientDerivative_C]
  | add P Q hP hQ =>
    simp only [map_add, coefficientDerivative_add, hP, hQ, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X P j ih =>
    rw [map_mul, eval_X, Polynomial.derivative_mul, ih, coefficientDerivative_mul_X,
      map_mul, eval_X]
    simp only [pderiv_mul, map_add, map_mul, eval_X, mul_add, Finset.sum_add_distrib]
    have left : (∑ i, Polynomial.derivative (a i) * (eval a (pderiv i P) * a j)) =
        (∑ i, Polynomial.derivative (a i) * eval a (pderiv i P)) * a j := by
      simp only [Finset.sum_mul, mul_assoc]
    have right : (∑ i, Polynomial.derivative (a i) * (eval a P * eval a (pderiv i (MvPolynomial.X j)))) =
        Polynomial.derivative (a j) * eval a P := by
      simp [pderiv_X, Pi.single_apply, mul_ite]
    rw [left, right]
    ring
private theorem derivative_hasse (S : (Polynomial Geom)) (k : ℕ) :
    Polynomial.derivative (Polynomial.hasseDeriv k S) =
      Polynomial.C ((k + 1 : ℕ) : Geom) * Polynomial.hasseDeriv (k + 1) S := by
  have h := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := Geom) 1 k) S
  simpa [Polynomial.hasseDeriv_one', Nat.choose_one_right, nsmul_eq_mul,
    Polynomial.C_eq_natCast, Nat.add_comm, add_mul] using h
theorem eval_full (P : PhysicalRow) (z : Geom) (S : (Polynomial Geom))
    :
    eval (polynomialPoint z S) (dotted (coefficientDerivative P) P) + (3:Polynomial Geom) * (Polynomial.hasseDeriv 3 S * eval (polynomialPoint z S) (pderiv (some 2) P)) =
      Polynomial.derivative (eval (polynomialPoint z S) P) := by
  have h₀ : Polynomial.derivative (polynomialPoint z S (some 0)) =
      polynomialPoint z S (some 1) := by
    simp [polynomialPoint, jet]
  have h₁ : Polynomial.derivative (polynomialPoint z S (some 1)) =
      Polynomial.C (2 : Geom) * polynomialPoint z S (some 2) := by
    simpa [polynomialPoint, jet] using derivative_hasse S 1
  have h₂ : Polynomial.derivative (polynomialPoint z S (some 2)) =
      Polynomial.C (3 : Geom) * Polynomial.hasseDeriv 3 S := by
    simpa [polynomialPoint, jet] using derivative_hasse S 2
  have hz : Polynomial.derivative (polynomialPoint z S none) = 0 :=
    Polynomial.derivative_C
  rw [eval_chain, Fintype.sum_option, Fin.sum_univ_three]
  simp only [dotted, map_add, map_mul, eval_X, eval_C, h₀, h₁, h₂, hz, map_zero, mul_zero,
    add_zero, zero_mul]
  simp only [map_ofNat]
  ring

def v3 (S:Polynomial Geom) : SeedVar → GenericX :=
  Elim.pt (inclX (Polynomial.hasseDeriv 3 S)) (trajectory S)
def v4 (z:Geom) (S:Polynomial Geom) : V → GenericX := Elim.pt (inclConst z) (v3 S)
theorem eval_up (F:GenericRow) (z:Geom) (S:Polynomial Geom) :
    eval (v4 z S) (up F) = eval (atPoint (inclConst z) (trajectory S)) F := by
  rw [eval_rename]
  have hv : v4 z S ∘ ρ = atPoint (inclConst z) (trajectory S) := by
    funext j
    cases j <;> rfl
  rw [hv]

theorem eval_diff (P:PhysicalRow) (z:Geom) (S:Polynomial Geom) :
    eval (v4 z S) (diff (MvPolynomial.map inclX (coefficientDerivative P)) (MvPolynomial.map inclX P)) =
      inclX (Polynomial.derivative (eval (polynomialPoint z S) P)) := by
  have hmap : dotted (MvPolynomial.map inclX (coefficientDerivative P)) (MvPolynomial.map inclX P) =
      MvPolynomial.map inclX (dotted (coefficientDerivative P) P) := by
    simp only [dotted,map_add,map_mul,map_X,pderiv_map,map_ofNat]
  have hv : v4 z S y = inclX (Polynomial.hasseDeriv 3 S) := rfl
  rw [diff,hmap,pderiv_rename inj,pderiv_map,map_add,eval_up,eval_map_point,
    map_mul,eval_C,map_mul,eval_X,hv,eval_up,eval_map_point,← eval_full,map_add,map_mul,map_mul]
  simp only [map_ofNat]
private theorem moved_weight (w : V → ℕ) (i j : V) (P : R) (d : ℕ)
    (h : w j ≤ w i + d) :
    (MvPolynomial.X j * pderiv i P).weightedTotalDegree w ≤ P.weightedTotalDegree w + d := by
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_X_mul'] at hm
  split_ifs at hm with hj
  · have hn : m - Finsupp.single j 1 + Finsupp.single i 1 ∈ P.support := by
      rw [coeff_pderiv] at hm
      exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have hw := le_weightedTotalDegree w hn
    have he := Finsupp.weight_sub_single_add (w := w) (Finsupp.mem_support_iff.mp hj)
    rw [map_add, Finsupp.weight_single, one_smul] at hw
    omega
  · exact (hm rfl).elim

theorem diff_weight (w:V → ℕ) (r A:GenericRow) (d:ℕ)
    (hr : r.support ⊆ A.support)
    (h₀ : w (ρ (some 1)) ≤ w (ρ (some 0)) + d)
    (h₁ : w (ρ (some 2)) ≤ w (ρ (some 1)) + d)
    (h₂ : w y ≤ w (ρ (some 2)) + d) :
    (diff r A).weightedTotalDegree w ≤ (up A).weightedTotalDegree w + d := by
  have left : (up (dotted r A)).weightedTotalDegree w ≤ (up A).weightedTotalDegree w + d := by
    rw [weightedTotalDegree_rename_of_injective inj,weightedTotalDegree_rename_of_injective inj]
    exact dotted_weight _ r A d hr h₀ h₁
  have right := moved_weight w _ _ (up A) d h₂
  rw [← mem_restrictWeightedDegree_iff_weightedTotalDegree_le]
  unfold diff
  rw [MvPolynomial.C_mul']
  exact (restrictWeightedDegree w _).add_mem
    (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr left)
    ((restrictWeightedDegree w _).smul_mem (3:GenericX)
      (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr right))

end Koala6987
end
