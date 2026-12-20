import ProximityPrize.SubmissionLower.ZeroSection7044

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

noncomputable local instance ringFull7044 : CommRing Poly4 := inferInstance

open Koala7024.Contact
open scoped Classical
noncomputable section

open Koala7014.CascadePair.Surface (md nn md_scale md_add md_rays swap md_mono)

open Koala7000.FloorBeforeFrob (curveFull_iff_forall_hasseDeriv_mem)

def allOrders (F : Poly5) (g : ℕ) (C : Ideal Poly4) : Prop :=
  ∀ j ≤ g, specFrob (Polynomial.hasseDeriv j F) ∈ C

def coeffFull (B g : ℕ) : ℚ :=
  max 1 ((2 * (B : ℚ) - 2) / g) + 1 / ((g + 1 : ℕ) : ℚ)

lemma full_bound {S : Ideal Poly4} [S.IsPrime] (hRes : IsResidualSurf S)
    {Curves : Finset (Ideal Poly4)} (data : FiveSliceData S Curves)
    (hdim : ∀ C ∈ Curves, DimLE4 C 1)
    {R : Class4} (hR : Chamber4 R.1) {B g : ℕ} (hBp : B < p7000) (hg : 1 ≤ g)
    {F : Poly5} (hF : ∃ j, F.coeff j ∉ S) (hdeg : F.natDegree ≤ B)
    (hcap : ∀ j, HasCap4 (F.coeff j) R) (hprop : specFrob F ∉ S)
    {G : Finset (Ideal Poly4)} (hsub : G ⊆ Curves) (hfull : ∀ C ∈ G, allOrders F g C)
    {L0 : Cap4} (hL0_ch : Chamber4 L0) :
    ∑ C ∈ G, curveDeg4 C (L0,0) ≤ coeffFull B g * md S R (L0,0) +
      ((B / (g + 1) * p7000 : ℕ) : ℚ) * md S UClass4 (L0,0) := by
  classical
  let P (C : Ideal Poly4) := if h : C ∈ Curves then CurveGood data F g C h else False
  have hgen_e : ∀ idx : Fin 5,
      ∑ C ∈ G, curveDeg4 C (data.gen idx) ≤ coeffFull B g * md S R (data.gen idx) +
        ((B / (g + 1) * p7000 : ℕ) : ℚ) * md S UClass4 (data.gen idx) := by
    intro idx
    have hbad := surface_25V_exc_gen hRes data idx hR hBp hg hF hdeg hcap
      ((Finset.filter_subset (fun C => ¬ P C) G).trans hsub) (fun C hc => by
        obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hc
        dsimp only [P] at hn
        rw [dif_pos (hsub hm)] at hn
        exact ⟨(curveFull_iff_forall_hasseDeriv_mem data F g C _).mpr (hfull C hm), hn⟩)
    have hgood := surface_26F_good_gen hRes data idx hR (g := g) hF hdeg hcap hprop
      ((Finset.filter_subset P G).trans hsub) (fun C hc => by
        obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hc
        dsimp only [P] at hn
        rw [dif_pos (hsub hm)] at hn
        exact hn)
    rw [← Finset.sum_filter_add_sum_filter_not G P, swap S R, swap S UClass4]
    refine (add_le_add hgood hbad).trans_eq ?_
    unfold coeffFull Surface.md
    ring
  have h1 := hgen_e 1; have h2 := hgen_e 2; have h3 := hgen_e 3; have h4 := hgen_e 4
  simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
  rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hdim C (hsub hC)) hL0_ch]
  simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (L0.1 - L0.2.1)))
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (L0.2.2.2 - 2 * L0.2.2.1))))
    (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (L0.2.2.2 - L0.2.1))))
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (L0.2.1 + L0.2.2.1 - L0.2.2.2)))
  rw [← md_rays hRes.dim2 hR hL0_ch, ← md_rays hRes.dim2 chamber4_U hL0_ch]
  unfold Surface.raySum
  exact hsum.trans_eq (by ring)

end
end Koala7014.CascadePair
