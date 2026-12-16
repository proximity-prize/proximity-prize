import ProximityPrize.SubmissionLower.Link24Curve

/-! Weight of a cleared Taylor numerator, using just the row operations
and jets in the base library. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Jets87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Link24
noncomputable section

open MvPolynomial
open K1_13 (Geom Row)
open K1_13_6 (separant partialFlow flowNumerator jetNumerator clearedStep)
open Koala6978.Jet4.AlgGeo (coeffDerivRow coeff_coeffDerivRow)

variable {g x y:Row 4} {d B:ℕ}

private theorem const_mul (w:Fin 4 → ℕ) (a:Polynomial Geom) (z:Row 4) :
    weightedTotalDegree w (C a*z) ≤ weightedTotalDegree w z:=
  (weightedTotalDegree_mul_le w _ _).trans (by rw [weightedTotalDegree_C,zero_add])

/-- Truncation in a derivative bound can be avoided by treating the
case where the derivative is zero before adding the multiplier. -/
private theorem deriv_product (w:Fin 4 → ℕ) (i:Fin 4)
    (hx:weightedTotalDegree w x ≤ d) (hy:weightedTotalDegree w y ≤ B) :
    weightedTotalDegree w (y * pderiv i x) ≤ B+d-w i:=by
  by_cases h:w i ≤ d
  · have hp:= (weightedTotalDegree_pderiv_le_sub w i x).trans (Nat.sub_le_sub_right hx _)
    exact (weightedTotalDegree_mul_le w _ _).trans ((Nat.add_le_add hy hp).trans (by omega))
  have zero:pderiv i x = 0:=by
    apply MvPolynomial.ext
    intro m
    have hm:x.coeff (m + Finsupp.single i 1) = 0:=by
      by_contra nonzero
      have l:= (le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr nonzero)).trans hx
      rw [map_add,Finsupp.weight_single,one_smul] at l
      omega
    simp [coeff_pderiv,hm]
  rw [zero,mul_zero,weightedTotalDegree_zero]
  exact Nat.zero_le _

private theorem partial_bound (w:Fin 4 → ℕ) (s:ℕ)
    (shift: ∀ i:Fin 3,w i.succ ≤ w i.castSucc + s)
    (hx:weightedTotalDegree w x ≤ d) :
    weightedTotalDegree w (partialFlow x) ≤ d+s:=by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  unfold partialFlow
  apply Submodule.add_mem
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    change weightedTotalDegree w (coeffDerivRow x) ≤ _
    refine le_trans ?_ (hx.trans (Nat.le_add_right _ _))
    unfold weightedTotalDegree
    apply Finset.sup_mono
    intro m hm
    by_contra no
    apply MvPolynomial.mem_support_iff.mp hm
    rw [coeff_coeffDerivRow,MvPolynomial.notMem_support_iff.mp no,Polynomial.derivative_zero]
  apply Submodule.sum_mem
  intro i _
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  rw [mul_assoc]
  have hi:weightedTotalDegree w (MvPolynomial.X i.succ:Row 4) ≤ w i.castSucc+s:=
    mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      (X_mem_restrictWeightedDegree _ _ _ (shift i))
  exact (const_mul _ _ _).trans ((deriv_product w i.castSucc hx hi).trans (by omega))

private theorem flow_bound (w:Fin 4 → ℕ) (s:ℕ)
    (shift: ∀ i:Fin 3,w i.succ ≤ w i.castSucc + s)
    (cost:w 3 ≤ B) (hg:weightedTotalDegree w g ≤ B) (hx:weightedTotalDegree w x ≤ d) :
    weightedTotalDegree w (flowNumerator g x) ≤ d+(B-w 3)+s:=by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  unfold flowNumerator
  apply Submodule.sub_mem
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    rw [mul_comm]
    exact (deriv_product w 3 hg (partial_bound w s shift hx)).trans (by omega)
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  exact (deriv_product w 3 hx (partial_bound w s shift hg)).trans (by omega)

theorem jet_bound (w:Fin 4 → ℕ) (s:ℕ)
    (shift: ∀ i:Fin 3,w i.succ ≤ w i.castSucc + s)
    (cost:w 3 ≤ B) (hg:weightedTotalDegree w g ≤ B) (n:ℕ) :
    weightedTotalDegree w (jetNumerator g n) ≤ w 0+n*(2*(B-w 3)+s):=by
  induction n with
  | zero =>
    rw [zero_mul,add_zero]
    exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      (X_mem_restrictWeightedDegree _ _ _ le_rfl)
  | succ n ih =>
    have sep:weightedTotalDegree w (separant g) ≤ B-w 3:=
      (weightedTotalDegree_pderiv_le_sub _ _ _).trans (Nat.sub_le_sub_right hg _)
    have u:=flow_bound w s shift cost hg ih
    have v:=flow_bound w s shift cost hg sep
    rw [jetNumerator,clearedStep,Nat.succ_mul n]
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.sub_mem
    · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      exact (weightedTotalDegree_mul_le _ _ _).trans
        ((Nat.add_le_add sep u).trans (by omega))
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    rw [← map_natCast (C:Polynomial Geom →+* Row 4)]
    exact (weightedTotalDegree_mul_le _ _ _).trans
      ((Nat.add_le_add ((const_mul _ _ _).trans v) ih).trans (by omega))


end
end Koala6979.Link24
