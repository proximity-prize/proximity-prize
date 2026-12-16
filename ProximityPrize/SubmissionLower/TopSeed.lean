import ProximityPrize.SubmissionLower.Oct86Aux
import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 210000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

namespace Research6966.TopSlope
open Polynomial Finset
open K1_14 (Jet L Shape FX)
open K1_14_1 (SeedPoly SeedField Source RawSource PoleData CRTLift centerEval jetConstant
  atPhysical rawBlock forward poleProduct nodeL seedWeight coeffAt)
open K1_14_1_4 (doubleMap evalRaw centerBase)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (rectEvaluated rectComplete)
open scoped Polynomial
noncomputable section

open K1_14_1_8 (sourceCoord coords_center jetCoords)
open K1_14_2_2_2_1 (seedDegree_mul seedDegree_le)
open PadeNativeQuotient (axis axis_mul axis_le)

private theorem seed_visible (Q : Source) (j i a : ℕ) (e : Fin 2 →₀ ℕ)
    (nz : coeffAt Q j i a e ≠ 0) :
    e ∈ (((centerEval Q).coeff j).coeff i).support := by
  apply MvPolynomial.mem_support_iff.mpr
  change jetCoords (centerEval Q) (j,i,e) ≠ 0
  rw [coords_center]
  apply (map_ne_zero_iff _ (IsFractionRing.injective L[X] FX)).mpr
  intro eq
  apply nz
  change (sourceCoord Q (j,i,e)).coeff a = 0
  rw [eq,coeff_zero]

private theorem seed_product {Q : Source} {e : Fin 2 →₀ ℕ}
    (z : ∀ j i a, coeffAt Q j i a e = 0)
    (R : L[X][X]) (j i a : ℕ) :
    coeffAt (C (R.map (mapRingHom MvPolynomial.C)) * Q) j i a e = 0 := by
  rw [coeffAt,coeff_C_mul,coeff_mul,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro d _
  rw [coeff_map,coe_mapRingHom,coeff_mul,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro n _
  rw [coeff_map,MvPolynomial.coeff_C_mul]
  exact mul_eq_zero_of_right _ (z j d.2 n.2)

/-- Removing a factor preserves every seed bound. Multiplication by a
polynomial in the base and ordinate alone cannot introduce new seed indices. -/
theorem preserve_seed {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L}
    {s : Shape} {W : ℕ} {u : Fin 2 → ℕ} {F Q : Source} (hn : F*Q ≠ 0)
    (inside : F*Q ∈ rectComplete Crt word s W u) (R : L[X][X]) :
    let V := Polynomial.C (R.map (Polynomial.mapRingHom MvPolynomial.C)) * Q
    ∀ j i a e, coeffAt V j i a e ≠ 0 → seedWeight e ≤ s.U ∧ ∀ z, e z ≤ u z := by
  have inj : Function.Injective centerEval :=
    map_injective _ (map_injective _ PadeRawField.center_injective)
  have nz := (map_ne_zero_iff _ inj).mpr hn
  rw [map_mul] at nz
  have sn := left_ne_zero_of_mul nz
  have qn := right_ne_zero_of_mul nz
  have mem : centerEval (F*Q) ∈ rectEvaluated Crt word s W u :=
    Submodule.subset_span ⟨_,inside,rfl⟩
  have ev := KoalaRect.rectEvaluated_le Crt word s W u mem
  have sd : seedDegree (centerEval (F*Q)) ≤ s.U := by
    apply (seedDegree_le _ _).mpr
    intro j i
    by_cases hji : ((centerEval (F*Q)).coeff j).coeff i = 0
    · rw [hji]; simp
    · exact (K1_14_1.evaluated_shape Crt word ev j i hji).2.2
  rw [map_mul,seedDegree_mul sn qn] at sd
  have sq := (seedDegree_le (centerEval Q) s.U).mp ((Nat.le_add_left _ _).trans sd)
  have axisQ (z : Fin 2) : axis (centerEval Q) z ≤ u z := by
    have both : axis (centerEval (F*Q)) z ≤ u z :=
      (axis_le _ _ _).mpr fun j i => KoalaRect.rectEvaluated_axis Crt word mem j i z
    rw [map_mul,axis_mul sn qn] at both
    exact (Nat.le_add_left _ _).trans both
  intro V j i a e ne
  by_contra bad
  apply ne
  apply seed_product
  intro j' i' a'
  by_contra nonzero
  have present := seed_visible Q j' i' a' e nonzero
  exact bad ⟨(MvPolynomial.le_totalDegree present).trans (sq j' i'),
    fun z => MvPolynomial.degreeOf_le_iff.mp ((axis_le _ _ _).mp (axisQ z) j' i') e present⟩

end
end Research6966.TopSlope
