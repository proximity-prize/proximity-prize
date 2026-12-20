import ProximityPrize.SubmissionLower.SpecialCount7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7014.CascadePair

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_4_1 (Grade)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous diagonal_hilbert)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7014.IsolatedJet22J (T7014 H7014 n7014 b7014 lamMode1 Kcost1
  IsolatedCurve22J_7014 IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4
  zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 J0Class4 Y0Class4 ray1 ray2 ray3 ray4
  leCap4 leClass4 maxCap4 maxClass4 env4 J4 M4 M4Z cap4Z I4
  chamber4_zero chamber4_unit chamber4_U chamber4_J0 chamber4_Y0
  chamber4_ray1 chamber4_ray2 chamber4_ray3 chamber4_ray4
  chamber4_add chamber4_scale chamber4_max chamber4_env4 env4_ge
  leCap4_refl leCap4_trans leClass4_refl leClass4_trans
  leClass4_max_left leClass4_max_right M4_diag M4_symm12 M4_symm23 M4_add_left M4_scale_left
  M4Z_axis_nonneg M4_nonneg M4_mono_right M4_mono J4_nonneg J4_mono I4_nonneg I4_symm01 I4_symm12
  I4_symm23 I4_add_left I4_scale_left I4_mono_left I4_mono
  Support4Cap5 family4 family4_castSucc family4_last zero_mem_family4
  CoversCoords4 coversCoords4_of_unit mixedDeg4 HasCap4 hasCap4_mono hasCap4_pow
  sumClass4 chamber4_sumClass4 mixedDeg4_bot_eq_I4 mixedDeg4_nonneg
  properCut4_poly4 cycleComparison4_poly4 divisorBound4_poly4
  mixedDeg4_pointKer4 curveDeg4 mixedDeg4_curve_eq_curveDeg4
  curveDeg4_add curveDeg4_zero curveDeg4_scale curveDeg4_mono deg4Cap_eq_curveDeg4)
open Koala7000.Bezout3Cap (ext5 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section
  one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7000.StaticDiff (T7000 n7000 b7000 Cstat csConst cpConst Cstat_le_cpConst
  jetPoint_injOn mixedDeg4_comp_equiv
  vertical_prime_count constY_prime_count dimLE4_iff_hilbert_le natDegree_ext5_principalCut
  one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ
  one_le_mixedDeg4_J0J0_of_vertical_surf zCoeff IsProductZ product_1D_surface_count
  algY_surface_count)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 Z0Class4 K0Class4 chamber4_Z0 chamber4_K0
  emb34 hasseZ4 hasseZ5 hasseDeriv_C_mul_poly5 specFrob swapZVConj hasseDeriv_swapZVConj
  aeval_jetPoint_specFrob_swapZVConj IsResidualSurf IsTypeI select_typeI_typeII
  not_dimLE4_zero_of_domZ isolatedCurve22J_of_minimalPrime exists_combined_H0_cut
  surface_proper_cut FiveSliceData exists_five_slice_data CurveFull CurveGood
  hasCap4_specFrob surface_cycle_mult_gen surface_25V_exc_gen surface_26F_good_gen
  curve_nonfull_count)
open scoped Polynomial BigOperators Pointwise

noncomputable local instance : CommRing Poly4 := inferInstance

open scoped Classical
noncomputable section

/-- Contribution of one residual surface, before multiplying by its length. -/
def rawCost (k : ℕ) (xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 g1 : ℕ) (S : Ideal Poly4) : ℚ :=
  let L0 : Cap4 := pairL0 xbar.1 ybar.1 C0
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, 25000)
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let a1 : Class4 := (C0, B0 + (B0 - 1) * p7000)
  let A1 : Class4 := (C1, 25000 + B1 * p7000)
  let r0 : ℕ := g0 + 1
  let r1 : ℕ := g1 + 1
  let Dcl : Class4 := pairDcl C0 B0 g0 C1 B1
  let N : Cap4 := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat : Class4 := pairA1hat C1 B1 g1
  let beta0 : ℚ := max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ))
  let beta1 : ℚ := max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ))
  let K : ℕ := Kcost1 T7014 k L0
  mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
  mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
  ((Dcl.2 : ℚ) * mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
    ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, A0, unitClass4, unitClass4] S {0, 1} +
    ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, A0, unitClass4, unitClass4] S {0, 1} +
    ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
    ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, A0, unitClass4, unitClass4] S {0, 1}) / (r0 : ℚ) +
  (1 / 10000 : ℚ) * (
    ((N.1 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
      ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
    ((N.2.2.2 - 2 * N.2.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
      ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
    ((N.2.2.2 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
      ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
    ((N.2.1 + N.2.2.1 - N.2.2.2 : ℕ) : ℚ) * (mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
      ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1})) +
  ((K : ℚ) / 10000) * (
    beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1}) +
    beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1}))

def surfaceCost (k : ℕ) (xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 g1 : ℕ) (S : Ideal Poly4) : ℚ :=
  let L0 : Cap4 := pairL0 xbar.1 ybar.1 C0
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, 25000)
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let a1 : Class4 := (C0, B0 + (B0 - 1) * p7000)
  let A1 : Class4 := (C1, 25000 + B1 * p7000)
  let r0 : ℕ := g0 + 1
  let r1 : ℕ := g1 + 1
  let Dcl : Class4 := pairDcl C0 B0 g0 C1 B1
  let N : Cap4 := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat : Class4 := pairA1hat C1 B1 g1
  let beta0 : ℚ := max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ))
  let beta1 : ℚ := (max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ)) + 20)
  let K : ℕ := Kcost1 T7014 k L0
  mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
  mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
  ((Dcl.2 : ℚ) * mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
    ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, A0, unitClass4, unitClass4] S {0, 1} +
    ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, A0, unitClass4, unitClass4] S {0, 1} +
    ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
    ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, A0, unitClass4, unitClass4] S {0, 1}) / (r0 : ℚ) +
  (1 / 10000 : ℚ) * (
    ((N.1 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
      ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
    ((N.2.2.2 - 2 * N.2.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
      ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
    ((N.2.2.2 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
      ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
    ((N.2.1 + N.2.2.1 - N.2.2.2 : ℕ) : ℚ) * (mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
      ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1})) +
  ((K : ℚ) / 10000) * (
    beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1}) +
    beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
      ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1}))


lemma sum_surfaceCost {ι : Type*} (T : Finset ι) (idx : ι → Ideal Poly4)
    (k : ℕ) (x y xbar ybar : Class4)
    {C0 C1 : Cap4} (B0 g0 B1 g1 : ℕ) (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    (hsum_I4 : ∀ E0 E1 : Class4, Chamber4 E0.1 → Chamber4 E1.1 →
      ∑ a ∈ T, mixedDeg4 ![E0, E1, unitClass4, unitClass4] (idx a) {0, 1} ≤ (I4 x y E0 E1 : ℚ)) :
    specialCost k x y xbar + (∑ a ∈ T, surfaceCost k xbar ybar C0 B0 g0 C1 B1 g1 (idx a)) ≤
      pairCostQ k x y xbar ybar C0 B0 g0 C1 B1 g1 := by
  classical
  let L0 : Cap4 := pairL0 xbar.1 ybar.1 C0
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, 25000)
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let a1 : Class4 := (C0, B0 + (B0 - 1) * p7000)
  let A1 : Class4 := (C1, 25000 + B1 * p7000)
  let r0 : ℕ := g0 + 1
  let r1 : ℕ := g1 + 1
  let Dcl : Class4 := pairDcl C0 B0 g0 C1 B1
  let N : Cap4 := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat : Class4 := pairA1hat C1 B1 g1
  have hL0_ch : Chamber4 L0 := chamber4_env4 _ _ _ _
  have hDcl_ch : Chamber4 Dcl.1 := chamber4_max (chamber4_scale hC0 r0) hC1
  have hN_ch : Chamber4 N := chamber4_env4 _ _ _ _
  let beta0 : ℚ := max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ))
  let beta1 : ℚ := (max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ)) + 20)
  let K : ℕ := Kcost1 T7014 k L0
  have hres_card : (∑ a ∈ T, surfaceCost k xbar ybar C0 B0 g0 C1 B1 g1 (idx a)) ≤
      (I4 x y J0Class4 A0 : ℚ) + (I4 x y UClass4 A0 : ℚ) +
      (I4 x y Dcl A0 : ℚ) / (r0 : ℚ) +
      (I4 x y (N, 0) A1hat : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
      ((K : ℚ) / 10000) * (beta0 * (I4 x y (L0, 0) R0 : ℚ) + beta1 * (I4 x y (L0, 0) R1 : ℚ)) := by
    unfold surfaceCost
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have s_JA0 := hsum_I4 J0Class4 A0 chamber4_J0 hC0
    have s_UA0 := hsum_I4 UClass4 A0 chamber4_U hC0
    have s_YA0 := hsum_I4 Y0Class4 A0 chamber4_Y0 hC0
    have s_ZA0 := hsum_I4 Z0Class4 A0 chamber4_Z0 hC0
    have s_KA0 := hsum_I4 K0Class4 A0 chamber4_K0 hC0
    have s_YR1 := hsum_I4 Y0Class4 R1 chamber4_Y0 hC1
    have s_ZR1 := hsum_I4 Z0Class4 R1 chamber4_Z0 hC1
    have s_JR1 := hsum_I4 J0Class4 R1 chamber4_J0 hC1
    have s_KR1 := hsum_I4 K0Class4 R1 chamber4_K0 hC1
    have s_YU := hsum_I4 Y0Class4 UClass4 chamber4_Y0 chamber4_U
    have s_ZU := hsum_I4 Z0Class4 UClass4 chamber4_Z0 chamber4_U
    have s_JU := hsum_I4 J0Class4 UClass4 chamber4_J0 chamber4_U
    have s_KU := hsum_I4 K0Class4 UClass4 chamber4_K0 chamber4_U
    have s_YR0 := hsum_I4 Y0Class4 R0 chamber4_Y0 hC0
    have s_ZR0 := hsum_I4 Z0Class4 R0 chamber4_Z0 hC0
    have s_JR0 := hsum_I4 J0Class4 R0 chamber4_J0 hC0
    have s_KR0 := hsum_I4 K0Class4 R0 chamber4_K0 hC0
    have hD_dec := I4_decomp_slot2 x y Dcl A0 hDcl_ch
    have hN_dec := I4_decomp_slot2 x y (N, 0) A1hat hN_ch
    have hL0_R0 := I4_decomp_slot2 x y (L0, 0) R0 hL0_ch
    have hL0_R1 := I4_decomp_slot2 x y (L0, 0) R1 hL0_ch
    have hA1Y := I4_A1hat_decomp x y Y0Class4 C1 B1 g1
    have hA1Z := I4_A1hat_decomp x y Z0Class4 C1 B1 g1
    have hA1J := I4_A1hat_decomp x y J0Class4 C1 B1 g1
    have hA1K := I4_A1hat_decomp x y K0Class4 C1 B1 g1
    have hbeta0_nn : 0 ≤ beta0 := le_trans (by norm_num) (le_max_left _ _)
    have hbeta1_nn : 0 ≤ beta1 := by unfold beta1;linarith [le_max_left (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ))]
    have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
    have hr1_pos : (0 : ℚ) < (r1 : ℚ) := by positivity
    have htermD : ((Dcl.2 : ℚ) * ∑ S ∈ T, mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] (idx S) {0, 1} +
        ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Y0Class4, A0, unitClass4, unitClass4] (idx S) {0, 1} +
        ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Z0Class4, A0, unitClass4, unitClass4] (idx S) {0, 1} +
        ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] (idx S) {0, 1} +
        ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![K0Class4, A0, unitClass4, unitClass4] (idx S) {0, 1}) / (r0 : ℚ) ≤
        (I4 x y Dcl A0 : ℚ) / (r0 : ℚ) := by
      apply div_le_div_of_nonneg_right _ hr0_pos.le
      rw [hD_dec]
      exact add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left s_UA0 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left s_YA0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_ZA0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_JA0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_KA0 (Nat.cast_nonneg _))
    have htermN : (1 / 10000 : ℚ) * (
        ((N.1 - N.2.1 : ℕ) : ℚ) * ((∑ S ∈ T, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] (idx S) {0, 1}) +
        ((N.2.2.2 - 2 * N.2.2.1 : ℕ) : ℚ) * ((∑ S ∈ T, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] (idx S) {0, 1}) +
        ((N.2.2.2 - N.2.1 : ℕ) : ℚ) * ((∑ S ∈ T, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] (idx S) {0, 1}) +
        ((N.2.1 + N.2.2.1 - N.2.2.2 : ℕ) : ℚ) * ((∑ S ∈ T, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] (idx S) {0, 1})) ≤
        (I4 x y (N, 0) A1hat : ℚ) / ((r1 * 10000 : ℕ) : ℚ) := by
      have hY1 : (∑ S ∈ T, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] (idx S) {0, 1} ≤
          (I4 x y Y0Class4 A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1Y]; exact add_le_add (div_le_div_of_nonneg_right s_YR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_YU (Nat.cast_nonneg _))
      have hZ1 : (∑ S ∈ T, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] (idx S) {0, 1} ≤
          (I4 x y Z0Class4 A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1Z]; exact add_le_add (div_le_div_of_nonneg_right s_ZR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_ZU (Nat.cast_nonneg _))
      have hJ1 : (∑ S ∈ T, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] (idx S) {0, 1} ≤
          (I4 x y J0Class4 A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1J]; exact add_le_add (div_le_div_of_nonneg_right s_JR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_JU (Nat.cast_nonneg _))
      have hK1 : (∑ S ∈ T, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] (idx S) {0, 1} ≤
          (I4 x y K0Class4 A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1K]; exact add_le_add (div_le_div_of_nonneg_right s_KR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_KU (Nat.cast_nonneg _))
      have hsum4 := add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hY1 (Nat.cast_nonneg (N.1 - N.2.1)))
        (mul_le_mul_of_nonneg_left hZ1 (Nat.cast_nonneg (N.2.2.2 - 2 * N.2.2.1))))
        (mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg (N.2.2.2 - N.2.1))))
        (mul_le_mul_of_nonneg_left hK1 (Nat.cast_nonneg (N.2.1 + N.2.2.1 - N.2.2.2)))
      have hscaled := mul_le_mul_of_nonneg_left hsum4 (by norm_num : (0 : ℚ) ≤ 1 / 10000)
      refine hscaled.trans_eq ?_
      rw [hN_dec]; simp only [Nat.cast_zero, zero_mul, zero_add]
      push_cast; field_simp [hr1_pos.ne']
    have htermR0 : ((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] (idx S) {0, 1} +
        ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] (idx S) {0, 1} +
        ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] (idx S) {0, 1} +
        ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] (idx S) {0, 1} ≤
        (I4 x y (L0, 0) R0 : ℚ) := by
      rw [hL0_R0]; simp only [Nat.cast_zero, zero_mul, zero_add]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left s_YR0 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left s_ZR0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_JR0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_KR0 (Nat.cast_nonneg _))
    have htermR1 : ((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1} +
        ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1} +
        ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1} +
        ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1} ≤
        (I4 x y (L0, 0) R1 : ℚ) := by
      rw [hL0_R1]; simp only [Nat.cast_zero, zero_mul, zero_add]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left s_YR1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left s_ZR1 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_JR1 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_KR1 (Nat.cast_nonneg _))
    have htermK : ((K : ℚ) / 10000) * (beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] (idx S) {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] (idx S) {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] (idx S) {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] (idx S) {0, 1}) +
        beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ T, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] (idx S) {0, 1})) ≤
        ((K : ℚ) / 10000) * (beta0 * (I4 x y (L0, 0) R0 : ℚ) + beta1 * (I4 x y (L0, 0) R1 : ℚ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left htermR0 hbeta0_nn)
        (mul_le_mul_of_nonneg_left htermR1 hbeta1_nn)) (by positivity)
    linarith [s_JA0, s_UA0, htermD, htermN, htermK]
  have hsym34 : ∀ c3 c4 : Class4, (I4 x y c4 c3 : ℚ) = (I4 x y c3 c4 : ℚ) := fun c3 c4 => by
    exact_mod_cast I4_symm23 x y c4 c3
  refine (add_le_add (le_refl (specialCost k x y xbar)) hres_card).trans_eq ?_
  unfold specialCost
  unfold pairCostQ
  dsimp only [r0, r1, K, beta0, beta1, L0, A0, R0, R1, Dcl, N, A1hat]
  rw [hsym34 (C0, B0 * (p7000 + 1)) J0Class4, hsym34 (C0, B0 * (p7000 + 1)) UClass4,
    hsym34 (C0, B0 * (p7000 + 1)) (pairDcl C0 B0 g0 C1 B1),
    hsym34 (pairA1hat C1 B1 g1) (pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1, 0),
    hsym34 (C0, B0) (pairL0 xbar.1 ybar.1 C0, 0),
    hsym34 (C1, 25000) (pairL0 xbar.1 ybar.1 C0, 0)]
  ring

end

end Koala7014.CascadePair
