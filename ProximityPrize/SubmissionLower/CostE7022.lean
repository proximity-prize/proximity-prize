import ProximityPrize.SubmissionLower.CascadePairE7022

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-! Bilinear and linear ceilings for the shared surface estimate. -/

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
  hasCap4_specFrob curveFull_iff_forall_hasseDeriv_mem surface_cycle_mult_gen surface_25V_exc_gen surface_26F_good_gen
  curve_nonfull_count)
open scoped Polynomial BigOperators Pointwise

noncomputable local instance : CommRing Poly4 := inferInstance

def pairMatEInt (k : ℕ) (xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 g1 Az BX : ℕ) :
    Fin 5 → Fin 5 → ℤ :=
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, Az)
  let Dcl := pairDclI C0 B0 g0 C1 B1 Az
  let N := pairNI k xbar.1 ybar.1 C0 B0 g0 C1 B1 Az
  let A1hat := pairA1hatI C1 BX g1 Az
  let b0n := if g0 = 0 then 1 else max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2)
  let den := r0 * r1 * (max g0 1) * g1 * 10000
  fun i j =>
    let xi := eAxis i
    let yj := eAxis j
    let off : ℤ := I4 xi yj J0Class4 J0Class4 + I4 xi yj J0Class4 Y0Class4 +
      (p7000 : ℤ) * I4 xi yj J0Class4 UClass4 + (Cstat k : ℤ) * I4 xi yj UClass4 (xbar.1, 0) +
      I4 xi yj A0 J0Class4 + I4 xi yj A0 UClass4
    let num : ℤ := I4 xi yj A0 Dcl * ((r1 * (max g0 1) * g1 * 10000 : ℕ) : ℤ) +
      I4 xi yj A1hat (N, 0) * ((r0 * (max g0 1) * g1 : ℕ) : ℤ) +
      (((b0n * g1 : ℕ) : ℤ) * I4 xi yj R0 (L0, 0) + ((b1n * (max g0 1) : ℕ) : ℤ) * I4 xi yj R1 (L0, 0)) *
        ((K * r0 * r1 : ℕ) : ℤ)
    off + ceilDivInt num den

private lemma beta_eq_div {B g : ℕ} (hg : 1 ≤ g) (hB : 1 ≤ B) :
    max (1 : ℚ) (((2 * B : ℚ) - 2) / (g : ℚ)) = ((max g (2 * B - 2) : ℕ) : ℚ) / (g : ℚ) := by
  have hgQ : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg
  rcases le_total g (2 * B - 2) with hle | hle
  · rw [max_eq_right hle, max_eq_right]
    · push_cast [show 2 ≤ 2 * B by omega]; ring
    · rw [le_div_iff₀ hgQ, one_mul]
      have : (g : ℚ) ≤ ((2 * B - 2 : ℕ) : ℚ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
  · rw [max_eq_left hle, div_self hgQ.ne', max_eq_left]
    rw [div_le_iff₀ hgQ, one_mul]
    have : ((2 * B - 2 : ℕ) : ℚ) ≤ (g : ℚ) := by exact_mod_cast hle
    rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith

theorem pairCostEQ_le_matInt {k : ℕ} {x y xbar ybar : Class4} {C0 C1 : Cap4} {B0 g0 B1 g1 Az BX : ℕ}
    (hg0 : 1 ≤ max g0 1) (hg1 : 1 ≤ g1) (hB0 : 1 ≤ B0) (hB1 : 1 ≤ B1) :
    pairCostEQ k x y xbar ybar C0 B0 g0 C1 B1 g1 Az BX ≤
      ∑ i : Fin 5, (∑ j : Fin 5, (pairMatEInt k xbar ybar C0 B0 g0 C1 B1 g1 Az BX i j : ℚ) * (coord5 y j : ℚ)) *
        (coord5 x i : ℚ) := by
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, Az)
  let Dcl := pairDclI C0 B0 g0 C1 B1 Az
  let N := pairNI k xbar.1 ybar.1 C0 B0 g0 C1 B1 Az
  let A1hat := pairA1hatI C1 BX g1 Az
  let b0n := if g0 = 0 then 1 else max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2)
  let den := r0 * r1 * (max g0 1) * g1 * 10000
  have hden_pos : 0 < den := by dsimp only [den, r0, r1]; positivity
  have hb0 : max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ)) =
      (b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) := by
    by_cases h : g0 = 0
    · simp [b0n, h]
    · have h1 : 1 ≤ g0 := by omega
      simpa [b0n, h, max_eq_left h1] using beta_eq_div h1 hB0
  have hb1 := beta_eq_div hg1 hB1
  let exactEntry (i j : Fin 5) : ℚ :=
    let xi := eAxis i; let yj := eAxis j
    (I4 xi yj J0Class4 J0Class4 : ℚ) + (I4 xi yj J0Class4 Y0Class4 : ℚ) +
      (p7000 : ℚ) * (I4 xi yj J0Class4 UClass4 : ℚ) +
      (Cstat k : ℚ) * (I4 xi yj UClass4 (xbar.1, 0) : ℚ) +
      (I4 xi yj A0 J0Class4 : ℚ) + (I4 xi yj A0 UClass4 : ℚ) +
      (I4 xi yj A0 Dcl : ℚ) / (r0 : ℚ) +
      (I4 xi yj A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
      (K : ℚ) / 10000 * ((b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) * (I4 xi yj R0 (L0, 0) : ℚ) +
        (b1n : ℚ) / (g1 : ℚ) * (I4 xi yj R1 (L0, 0) : ℚ))
  have hentry_le : ∀ i j : Fin 5,
      exactEntry i j ≤ (pairMatEInt k xbar ybar C0 B0 g0 C1 B1 g1 Az BX i j : ℚ) := fun i j => by
    let xi := eAxis i; let yj := eAxis j
    let off : ℤ := I4 xi yj J0Class4 J0Class4 + I4 xi yj J0Class4 Y0Class4 +
      (p7000 : ℤ) * I4 xi yj J0Class4 UClass4 + (Cstat k : ℤ) * I4 xi yj UClass4 (xbar.1, 0) +
      I4 xi yj A0 J0Class4 + I4 xi yj A0 UClass4
    let num : ℤ := I4 xi yj A0 Dcl * ((r1 * (max g0 1) * g1 * 10000 : ℕ) : ℤ) +
      I4 xi yj A1hat (N, 0) * ((r0 * (max g0 1) * g1 : ℕ) : ℤ) +
      (((b0n * g1 : ℕ) : ℤ) * I4 xi yj R0 (L0, 0) + ((b1n * (max g0 1) : ℕ) : ℤ) * I4 xi yj R1 (L0, 0)) *
        ((K * r0 * r1 : ℕ) : ℤ)
    have hfrac : (I4 xi yj A0 Dcl : ℚ) / (r0 : ℚ) +
        (I4 xi yj A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
        (K : ℚ) / 10000 * ((b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) * (I4 xi yj R0 (L0, 0) : ℚ) +
          (b1n : ℚ) / (g1 : ℚ) * (I4 xi yj R1 (L0, 0) : ℚ)) = (num : ℚ) / (den : ℚ) := by
      have hr0 : (r0 : ℚ) ≠ 0 := by positivity
      have hr1 : (r1 : ℚ) ≠ 0 := by positivity
      have hg0' : (max (g0 : ℚ) 1) ≠ 0 := by positivity
      have hg1' : (g1 : ℚ) ≠ 0 := by positivity
      dsimp only [num, den]; push_cast; field_simp [hr0, hr1, hg0', hg1']
    have hceil := div_le_ceilDivInt num hden_pos
    have hm_eq : (pairMatEInt k xbar ybar C0 B0 g0 C1 B1 g1 Az BX i j : ℚ) = (off : ℚ) + (ceilDivInt num den : ℚ) := by
      change ((off + ceilDivInt num den : ℤ) : ℚ) = _; push_cast; rfl
    have he_eq : exactEntry i j = (off : ℚ) + (num : ℚ) / (den : ℚ) := by
      dsimp only [exactEntry, off, xi, yj] at hfrac ⊢; push_cast at hfrac ⊢; linarith
    rw [hm_eq, he_eq]; linarith
  have hdecomp : pairCostEQ k x y xbar ybar C0 B0 g0 C1 B1 g1 Az BX =
      ∑ i : Fin 5, (∑ j : Fin 5, exactEntry i j * (coord5 y j : ℚ)) * (coord5 x i : ℚ) := by
    have hI : ∀ c3 c4 : Class4, (I4 x y c3 c4 : ℚ) =
        ∑ i : Fin 5, (∑ j : Fin 5, (I4 (eAxis i) (eAxis j) c3 c4 : ℚ) * (coord5 y j : ℚ)) * (coord5 x i : ℚ) := fun c3 c4 => by
      rw [I4_decomp_bilinear]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    unfold pairCostEQ
    dsimp only
    rw [hb0, hb1]
    rw [hI J0Class4 J0Class4, hI J0Class4 Y0Class4, hI J0Class4 UClass4, hI UClass4 (xbar.1, 0),
      hI A0 J0Class4, hI A0 UClass4, hI A0 Dcl, hI A1hat (N, 0), hI R0 (L0, 0), hI R1 (L0, 0)]
    simp only [exactEntry, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdecomp]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hentry_le i j) (Nat.cast_nonneg _)

def extraRateEInt (k : ℕ) (q xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 Az BX : ℕ) (i : Fin 5) : ℤ :=
  let N := pairNI k xbar.1 ybar.1 C0 B0 g0 C1 B1 Az
  let r1 := g1 + 1
  ceilDivInt (((((B1 / r1 - BX / r1) * p7000 : ℕ) : ℤ)) * I4 (eAxis i) q (N, 0) UClass4) 10000

theorem extraCostEQ_le_rates (k : ℕ) (x q xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 Az BX : ℕ) :
    extraCostEQ k x q xbar ybar C0 B0 g0 C1 B1 g1 Az BX ≤
      ∑ i : Fin 5, (extraRateEInt k q xbar ybar C0 B0 g0 C1 B1 g1 Az BX i : ℚ) * (coord5 x i : ℚ) := by
  let N := pairNI k xbar.1 ybar.1 C0 B0 g0 C1 B1 Az
  let r1 := g1 + 1
  let gain : ℕ := (B1 / r1 - BX / r1) * p7000
  have hdecomp : extraCostEQ k x q xbar ybar C0 B0 g0 C1 B1 g1 Az BX =
      ∑ i : Fin 5, ((gain : ℚ) / 10000 * (I4 (eAxis i) q (N, 0) UClass4 : ℚ)) * (coord5 x i : ℚ) := by
    change (gain : ℚ) / 10000 * (I4 x q (N, 0) UClass4 : ℚ) = _
    rw [Fin.sum_univ_five, I4_decomp_left]
    simp only [coord5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring
  rw [hdecomp]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h := div_le_ceilDivInt ((gain : ℤ) * I4 (eAxis i) q (N, 0) UClass4) (by decide : 0 < 10000)
  refine le_trans (le_of_eq ?_) h
  push_cast
  ring

end Koala7014.CascadePair
