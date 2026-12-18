import ProximityPrize.SubmissionLower.CascadePair7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-! Pair counting when the second polynomial has distinct bounds on
its two seed degrees. The nonvanishing coefficient condition is local
to the marks assigned to this pair. -/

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

noncomputable section

private theorem chamber_pairDclI {C0 C1 : Cap4} {B0 g0 B1 Az : ℕ}
    (hC0 : Chamber4 C0) (hC1 : Chamber4 C1) :
    Chamber4 (pairDclI C0 B0 g0 C1 B1 Az).1 := by
  unfold pairDclI
  dsimp only
  split
  · exact hC1
  · exact chamber4_max (chamber4_scale hC0 (g0 + 1)) hC1

private theorem surface_cycle_first20 {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    {Curves : Finset (Ideal Poly4)} (data : FiveSliceData S Curves) (idx : Fin 5)
    {R_F : Class4} (hR_ch : Chamber4 R_F.1) {B g : ℕ} {F5 : Poly5}
    (hdeg : F5.natDegree ≤ B) (hcap : ∀ j, HasCap4 (F5.coeff j) R_F) (hprop : specFrob F5 ∉ S)
    {C_non C_good : Finset (Ideal Poly4)} (hsub_non : C_non ⊆ Curves) (hsub_good : C_good ⊆ Curves)
    (hdisj : Disjoint C_non C_good)
    (hnon : ∀ C ∈ C_non, specFrob F5 ∈ C)
    (hvan : ∀ C ∈ C_good, specFrob F5 ∈ C)
    (hgood : ∀ C (hC : C ∈ C_good), g = 0 ∨ CurveGood data F5 g C (hsub_good hC)) :
    ∑ C ∈ C_non, curveDeg4 C (data.gen idx) + ((g + 1 : ℕ) : ℚ) * ∑ C ∈ C_good, curveDeg4 C (data.gen idx) ≤
      mixedDeg4 ![data.gen idx, addClass4 R_F (scaleClass4 (B * p7000) UClass4), unitClass4, unitClass4] S {0, 1} := by
  classical
  by_cases hg : g = 0
  · have h := surface_cycle_mult_gen (g := 0) hS data idx hR_ch hdeg hcap hprop
      (Finset.union_subset hsub_non hsub_good) (Finset.empty_subset Curves)
      (by simp) (fun C hC => (Finset.mem_union.mp hC).elim (hnon C) (hvan C))
      (by simp)
    simpa only [hg, Finset.sum_union hdisj, Finset.sum_empty, mul_zero,
      add_zero, Nat.cast_one, one_mul, Nat.zero_add] using h
  · exact surface_cycle_mult_gen hS data idx hR_ch hdeg hcap hprop
      hsub_non hsub_good hdisj hnon (fun C hC => (hgood C hC).resolve_left hg)

private theorem surface_exc_first20 {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    {Curves : Finset (Ideal Poly4)} (data : FiveSliceData S Curves) (idx : Fin 5)
    {R_F : Class4} (hR_ch : Chamber4 R_F.1) {B g : ℕ} (hBp : B < p7000)
    {F5 : Poly5} (hF_nz : ∃ j, F5.coeff j ∉ S) (hdeg : F5.natDegree ≤ B) (hcap : ∀ j, HasCap4 (F5.coeff j) R_F)
    {C_exc : Finset (Ideal Poly4)} (hsub_exc : C_exc ⊆ Curves)
    (hexc : ∀ C (hC : C ∈ C_exc), CurveFull data F5 g C (hsub_exc hC) ∧ ¬ (g = 0 ∨ CurveGood data F5 g C (hsub_exc hC))) :
    ∑ C ∈ C_exc, curveDeg4 C (data.gen idx) ≤
      max (1 : ℚ) (((2 * B : ℚ) - 2) / (g : ℚ)) *
        mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1} := by
  classical
  by_cases hg : g = 0
  · have hem : C_exc = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun C hC => (hexc C hC).2 (.inl hg)
    rw [hem, Finset.sum_empty]
    exact mul_nonneg (le_trans (by norm_num : (0 : ℚ) ≤ 1) (le_max_left _ _))
      (mixedDeg4_nonneg _ S {0, 1} (by simpa using hS.dim2))
  · exact surface_25V_exc_gen hS data idx hR_ch hBp (by omega) hF_nz hdeg hcap hsub_exc
      (fun C hC => ⟨(hexc C hC).1, fun hc => (hexc C hC).2 (.inr hc)⟩)

noncomputable def pairCostIQ (k : ℕ) (x y xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 Az : ℕ) : ℚ :=
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, Az)
  let Dcl := pairDclI C0 B0 g0 C1 B1 Az
  let N := pairNI k xbar.1 ybar.1 C0 B0 g0 C1 B1 Az
  let A1hat := pairA1hatI C1 B1 g1 Az
  let beta0 : ℚ := max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ))
  let beta1 : ℚ := max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ))
  (I4 x y J0Class4 J0Class4 : ℚ) + (I4 x y J0Class4 Y0Class4 : ℚ) +
    (p7000 : ℚ) * (I4 x y J0Class4 UClass4 : ℚ) +
    (Cstat k : ℚ) * (I4 x y UClass4 (xbar.1, 0) : ℚ) +
    (I4 x y A0 J0Class4 : ℚ) + (I4 x y A0 UClass4 : ℚ) +
    (I4 x y A0 Dcl : ℚ) / (r0 : ℚ) +
    (I4 x y A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
    (K : ℚ) / 10000 * (beta0 * (I4 x y R0 (L0, 0) : ℚ) + beta1 * (I4 x y R1 (L0, 0) : ℚ))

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

theorem pairCostIQ_mono_y {k : ℕ} {x y ybar xbar : Class4} {C0 C1 : Cap4} {B0 g0 B1 g1 Az : ℕ}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hybar : Chamber4 ybar.1) (hxbar : Chamber4 xbar.1)
    (hC0 : Chamber4 C0) (hC1 : Chamber4 C1) (hle_y : leClass4 y ybar) :
    pairCostIQ k x y xbar ybar C0 B0 g0 C1 B1 g1 Az ≤
      pairCostIQ k x ybar xbar ybar C0 B0 g0 C1 B1 g1 Az := by
  unfold pairCostIQ
  dsimp only
  have hL0 : Chamber4 (pairL0 xbar.1 ybar.1 C0) := chamber4_env4 _ _ _ _
  have hDcl : Chamber4 (pairDclI C0 B0 g0 C1 B1 Az).1 := chamber_pairDclI hC0 hC1
  have hN : Chamber4 (pairNI k xbar.1 ybar.1 C0 B0 g0 C1 B1 Az) := chamber4_env4 _ _ _ _
  have hI : ∀ c3 c4 : Class4, Chamber4 c3.1 → Chamber4 c4.1 →
      (I4 x y c3 c4 : ℚ) ≤ (I4 x ybar c3 c4 : ℚ) := fun c3 c4 h3 h4 => by
    have := I4_mono hx hy hybar h3 h3 h4 (leClass4_refl x) hle_y (leClass4_refl c3) (leClass4_refl c4)
    exact_mod_cast this
  have h1 := hI J0Class4 J0Class4 chamber4_J0 chamber4_J0
  have h2 := hI J0Class4 Y0Class4 chamber4_J0 chamber4_Y0
  have h3 := hI J0Class4 UClass4 chamber4_J0 chamber4_U
  have h4 := hI UClass4 (xbar.1, 0) chamber4_U hxbar
  have h5 := hI (C0, B0 * (p7000 + 1)) J0Class4 hC0 chamber4_J0
  have h6 := hI (C0, B0 * (p7000 + 1)) UClass4 hC0 chamber4_U
  have h7 := hI (C0, B0 * (p7000 + 1)) (pairDclI C0 B0 g0 C1 B1 Az) hC0 hDcl
  have h8 := hI (pairA1hatI C1 B1 g1 Az) (pairNI k xbar.1 ybar.1 C0 B0 g0 C1 B1 Az, 0) hC1 hN
  have h9 := hI (C0, B0) (pairL0 xbar.1 ybar.1 C0, 0) hC0 hL0
  have h10 := hI (C1, Az) (pairL0 xbar.1 ybar.1 C0, 0) hC1 hL0
  have hb0_nn : 0 ≤ max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ)) := le_trans (by norm_num) (le_max_left _ _)
  have hb1_nn : 0 ≤ max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ)) := le_trans (by norm_num) (le_max_left _ _)
  have hK_nn : (0 : ℚ) ≤ (Kcost1 T7014 k (pairL0 xbar.1 ybar.1 C0) : ℚ) / 10000 := by positivity
  have hr0_nn : (0 : ℚ) ≤ ((g0 + 1 : ℕ) : ℚ) := by positivity
  have hr1_nn : (0 : ℚ) ≤ (((g1 + 1) * 10000 : ℕ) : ℚ) := by positivity
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2)
    (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))) h5) h6)
    (div_le_div_of_nonneg_right h7 hr0_nn))
    (div_le_div_of_nonneg_right h8 hr1_nn))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h9 hb0_nn)
      (mul_le_mul_of_nonneg_left h10 hb1_nn)) hK_nn)

theorem pairCostIQ_le_ratesNat {k : ℕ} {x xbar ybar : Class4} {C0 C1 : Cap4} {B0 g0 B1 g1 Az : ℕ}
    (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1) (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    (hg0 : 1 ≤ max g0 1) (hg1 : 1 ≤ g1) (hB0 : 1 ≤ B0) (hB1 : 1 ≤ B1) :
    pairCostIQ k x ybar xbar ybar C0 B0 g0 C1 B1 g1 Az ≤
      ∑ i : Fin 5, (pairRatesINat k xbar ybar C0 B0 g0 C1 B1 g1 Az i : ℚ) * (coord5 x i : ℚ) := by
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, Az)
  let Dcl := pairDclI C0 B0 g0 C1 B1 Az
  let N := pairNI k xbar.1 ybar.1 C0 B0 g0 C1 B1 Az
  let A1hat := pairA1hatI C1 B1 g1 Az
  let b0n := if g0 = 0 then 1 else max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2)
  let den := r0 * r1 * (max g0 1) * g1 * 10000
  have hden_pos : 0 < den := by dsimp only [den, r0, r1]; positivity
  have hL0_ch : Chamber4 L0 := chamber4_env4 _ _ _ _
  have hDcl_ch : Chamber4 Dcl.1 := chamber_pairDclI hC0 hC1
  have hN_ch : Chamber4 N := chamber4_env4 _ _ _ _
  have hb0 : max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ)) =
      (b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) := by
    by_cases h : g0 = 0
    · simp [b0n, h]
    · have h1 : 1 ≤ g0 := by omega
      simpa [b0n, h, max_eq_left h1] using beta_eq_div h1 hB0
  have hb1 := beta_eq_div hg1 hB1
  have hterm : ∀ i : Fin 5,
      let z := eAxis i
      (I4 z ybar J0Class4 J0Class4 : ℚ) + (I4 z ybar J0Class4 Y0Class4 : ℚ) +
        (p7000 : ℚ) * (I4 z ybar J0Class4 UClass4 : ℚ) +
        (Cstat k : ℚ) * (I4 z ybar UClass4 (xbar.1, 0) : ℚ) +
        (I4 z ybar A0 J0Class4 : ℚ) + (I4 z ybar A0 UClass4 : ℚ) +
        (I4 z ybar A0 Dcl : ℚ) / (r0 : ℚ) +
        (I4 z ybar A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
        (K : ℚ) / 10000 * ((b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) * (I4 z ybar R0 (L0, 0) : ℚ) +
          (b1n : ℚ) / (g1 : ℚ) * (I4 z ybar R1 (L0, 0) : ℚ)) ≤
      (pairRatesINat k xbar ybar C0 B0 g0 C1 B1 g1 Az i : ℚ) := fun i => by
    let z := eAxis i
    have hnn1 : 0 ≤ I4 z ybar J0Class4 J0Class4 := I4_axis_nonneg i hybar chamber4_J0 chamber4_J0
    have hnn2 : 0 ≤ I4 z ybar J0Class4 Y0Class4 := I4_axis_nonneg i hybar chamber4_J0 chamber4_Y0
    have hnn3 : 0 ≤ I4 z ybar J0Class4 UClass4 := I4_axis_nonneg i hybar chamber4_J0 chamber4_U
    have hnn4 : 0 ≤ I4 z ybar UClass4 (xbar.1, 0) := I4_axis_nonneg i hybar chamber4_U hxbar
    have hnn5 : 0 ≤ I4 z ybar A0 J0Class4 := I4_axis_nonneg i hybar hC0 chamber4_J0
    have hnn6 : 0 ≤ I4 z ybar A0 UClass4 := I4_axis_nonneg i hybar hC0 chamber4_U
    have hnn7 : 0 ≤ I4 z ybar A0 Dcl := I4_axis_nonneg i hybar hC0 hDcl_ch
    have hnn8 : 0 ≤ I4 z ybar A1hat (N, 0) := I4_axis_nonneg i hybar hC1 hN_ch
    have hnn9 : 0 ≤ I4 z ybar R0 (L0, 0) := I4_axis_nonneg i hybar hC0 hL0_ch
    have hnn10 : 0 ≤ I4 z ybar R1 (L0, 0) := I4_axis_nonneg i hybar hC1 hL0_ch
    have hcastZ : ∀ t : ℤ, 0 ≤ t → ((t.toNat : ℕ) : ℚ) = (t : ℚ) := fun t ht => by
      have : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht
      exact_mod_cast this
    have hoff_nn : 0 ≤ I4 z ybar J0Class4 J0Class4 + I4 z ybar J0Class4 Y0Class4 +
        (p7000 : ℤ) * I4 z ybar J0Class4 UClass4 + (Cstat k : ℤ) * I4 z ybar UClass4 (xbar.1, 0) +
        I4 z ybar A0 J0Class4 + I4 z ybar A0 UClass4 := by positivity
    let off := (I4 z ybar J0Class4 J0Class4 + I4 z ybar J0Class4 Y0Class4 +
      (p7000 : ℤ) * I4 z ybar J0Class4 UClass4 + (Cstat k : ℤ) * I4 z ybar UClass4 (xbar.1, 0) +
      I4 z ybar A0 J0Class4 + I4 z ybar A0 UClass4).toNat
    let num := (I4 z ybar A0 Dcl).toNat * (r1 * (max g0 1) * g1 * 10000) +
      (I4 z ybar A1hat (N, 0)).toNat * (r0 * (max g0 1) * g1) +
      ((b0n * g1 * (I4 z ybar R0 (L0, 0)).toNat + b1n * (max g0 1) * (I4 z ybar R1 (L0, 0)).toNat) * K) * (r0 * r1)
    have hoff_eq : (off : ℚ) = (I4 z ybar J0Class4 J0Class4 : ℚ) + (I4 z ybar J0Class4 Y0Class4 : ℚ) +
        (p7000 : ℚ) * (I4 z ybar J0Class4 UClass4 : ℚ) +
        (Cstat k : ℚ) * (I4 z ybar UClass4 (xbar.1, 0) : ℚ) +
        (I4 z ybar A0 J0Class4 : ℚ) + (I4 z ybar A0 UClass4 : ℚ) := by
      dsimp only [off]; rw [hcastZ _ hoff_nn]; push_cast; ring
    have hfrac_eq : (I4 z ybar A0 Dcl : ℚ) / (r0 : ℚ) +
        (I4 z ybar A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
        (K : ℚ) / 10000 * ((b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) * (I4 z ybar R0 (L0, 0) : ℚ) +
          (b1n : ℚ) / (g1 : ℚ) * (I4 z ybar R1 (L0, 0) : ℚ)) = (num : ℚ) / (den : ℚ) := by
      dsimp only [num, den]
      rw [← hcastZ _ hnn7, ← hcastZ _ hnn8, ← hcastZ _ hnn9, ← hcastZ _ hnn10]
      have hr0 : (r0 : ℚ) ≠ 0 := by positivity
      have hr1 : (r1 : ℚ) ≠ 0 := by positivity
      have hg0' : (max (g0 : ℚ) 1) ≠ 0 := by positivity
      have hg1' : (g1 : ℚ) ≠ 0 := by positivity
      push_cast; field_simp [hr0, hr1, hg0', hg1']
    have hceil : (num : ℚ) / (den : ℚ) ≤ (((num + den - 1) / den : ℕ) : ℚ) := by
      rw [div_le_iff₀ (by exact_mod_cast hden_pos : (0 : ℚ) < (den : ℚ))]
      have hnat : num ≤ ((num + den - 1) / den) * den := by
        have h1 := Nat.div_add_mod (num + den - 1) den
        have h2 := Nat.mod_lt (num + den - 1) hden_pos
        rw [mul_comm] at h1; omega
      exact_mod_cast hnat
    have hr_eq : (pairRatesINat k xbar ybar C0 B0 g0 C1 B1 g1 Az i : ℚ) =
        (off : ℚ) + (((num + den - 1) / den : ℕ) : ℚ) := by
      change ((off + (num + den - 1) / den : ℕ) : ℚ) = _
      push_cast; rfl
    rw [hr_eq, hoff_eq]
    linarith [hfrac_eq, hceil]
  have hdecomp : pairCostIQ k x ybar xbar ybar C0 B0 g0 C1 B1 g1 Az =
      ∑ i : Fin 5,
        (let z := eAxis i
         (I4 z ybar J0Class4 J0Class4 : ℚ) + (I4 z ybar J0Class4 Y0Class4 : ℚ) +
           (p7000 : ℚ) * (I4 z ybar J0Class4 UClass4 : ℚ) +
           (Cstat k : ℚ) * (I4 z ybar UClass4 (xbar.1, 0) : ℚ) +
           (I4 z ybar A0 J0Class4 : ℚ) + (I4 z ybar A0 UClass4 : ℚ) +
           (I4 z ybar A0 Dcl : ℚ) / (r0 : ℚ) +
           (I4 z ybar A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
           (K : ℚ) / 10000 * ((b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) * (I4 z ybar R0 (L0, 0) : ℚ) +
             (b1n : ℚ) / (g1 : ℚ) * (I4 z ybar R1 (L0, 0) : ℚ))) * (coord5 x i : ℚ) := by
    unfold pairCostIQ
    dsimp only
    rw [hb0, hb1, Fin.sum_univ_five]
    simp only [coord5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hI : ∀ c3 c4 : Class4, (I4 x ybar c3 c4 : ℚ) =
        (x.1.1 : ℚ) * (I4 (eAxis 0) ybar c3 c4 : ℚ) +
        (x.1.2.1 : ℚ) * (I4 (eAxis 1) ybar c3 c4 : ℚ) +
        (x.1.2.2.1 : ℚ) * (I4 (eAxis 2) ybar c3 c4 : ℚ) +
        (x.1.2.2.2 : ℚ) * (I4 (eAxis 3) ybar c3 c4 : ℚ) +
        (x.2 : ℚ) * (I4 (eAxis 4) ybar c3 c4 : ℚ) := fun c3 c4 => by
      rw [I4_decomp_left]; push_cast; ring
    rw [hI J0Class4 J0Class4, hI J0Class4 Y0Class4, hI J0Class4 UClass4, hI UClass4 (xbar.1, 0),
      hI A0 J0Class4, hI A0 UClass4, hI A0 Dcl, hI A1hat (N, 0), hI R0 (L0, 0), hI R1 (L0, 0)]
    ring
  rw [hdecomp]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hterm i) (Nat.cast_nonneg _)

theorem curveDeg4_envelope_I26C {C : Ideal Poly4} (hdim : DimLE4 C 1)
    {k : ℕ} {p q C0 C1 : Cap4} {B0 g0 B1 Az : ℕ}
    (hC0 : Chamber4 C0) (hC1 : Chamber4 C1) :
    ((Kcost1 T7014 k (pairL0 p q C0) : ℚ) / 10000) * curveDeg4 C (pairL0 p q C0, 0) ≤
      curveDeg4 C (pairDclI C0 B0 g0 C1 B1 Az) +
        (1 / 10000 : ℚ) * curveDeg4 C (pairNI k p q C0 B0 g0 C1 B1 Az, 0) := by
  let L0 := pairL0 p q C0
  let K := Kcost1 T7014 k L0
  let Dcl := pairDclI C0 B0 g0 C1 B1 Az
  let N := pairNI k p q C0 B0 g0 C1 B1 Az
  have hL0 : Chamber4 L0 := chamber4_env4 _ _ _ _
  have hD_ch : Chamber4 Dcl.1 := chamber_pairDclI hC0 hC1
  have hN_ch : Chamber4 N := chamber4_env4 _ _ _ _
  have hU_nn : 0 ≤ curveDeg4 C UClass4 := mixedDeg4_nonneg _ C {0} (by simpa using hdim)
  have hY_nn : 0 ≤ curveDeg4 C Y0Class4 := mixedDeg4_nonneg _ C {0} (by simpa using hdim)
  -- Nonnegativity of all 4 ordinary-coordinate slopes `(y1, y4 - y1 - y3, y4 - 2*y2, y2 + y3 - y4)`:
  have h13_le_4 : curveDeg4 C Y0Class4 + curveDeg4 C J0Class4 ≤ curveDeg4 C K0Class4 := by
    rw [← curveDeg4_add hdim chamber4_Y0 chamber4_J0]
    exact curveDeg4_mono hdim (chamber4_add chamber4_Y0 chamber4_J0) chamber4_K0
      ⟨⟨by decide, by decide, by decide, by decide⟩, le_rfl⟩
  have h2_le_4 : 2 * curveDeg4 C Z0Class4 ≤ curveDeg4 C K0Class4 := by
    have hsc := curveDeg4_scale hdim chamber4_Z0 2
    rw [Nat.cast_ofNat] at hsc; rw [← hsc]
    exact curveDeg4_mono hdim (chamber4_scale chamber4_Z0 2) chamber4_K0
      ⟨⟨by decide, by decide, by decide, by decide⟩, le_rfl⟩
  have h4_le_23 : curveDeg4 C K0Class4 ≤ curveDeg4 C Z0Class4 + curveDeg4 C J0Class4 := by
    rw [← curveDeg4_add hdim chamber4_Z0 chamber4_J0]
    exact curveDeg4_mono hdim chamber4_K0 (chamber4_add chamber4_Z0 chamber4_J0)
      ⟨⟨by decide, by decide, by decide, by decide⟩, le_rfl⟩
  have hN_ge := env4_ge ((K : ℤ) * L0.1 - 10000 * Dcl.1.1)
    ((K : ℤ) * L0.2.1 - 10000 * Dcl.1.2.1)
    ((K : ℤ) * L0.2.2.1 - 10000 * Dcl.1.2.2.1)
    ((K : ℤ) * L0.2.2.2 - 10000 * Dcl.1.2.2.2)
  have h1 : (K : ℚ) * L0.1 ≤ 10000 * Dcl.1.1 + N.1 := by
    have hZ : (K : ℤ) * L0.1 - 10000 * Dcl.1.1 ≤ N.1 := hN_ge.1
    exact_mod_cast (show (K : ℤ) * L0.1 ≤ 10000 * Dcl.1.1 + N.1 by omega)
  have h2 : (K : ℚ) * L0.2.1 ≤ 10000 * Dcl.1.2.1 + N.2.1 := by
    have hZ : (K : ℤ) * L0.2.1 - 10000 * Dcl.1.2.1 ≤ N.2.1 := hN_ge.2.1
    exact_mod_cast (show (K : ℤ) * L0.2.1 ≤ 10000 * Dcl.1.2.1 + N.2.1 by omega)
  have h3 : (K : ℚ) * L0.2.2.1 ≤ 10000 * Dcl.1.2.2.1 + N.2.2.1 := by
    have hZ : (K : ℤ) * L0.2.2.1 - 10000 * Dcl.1.2.2.1 ≤ N.2.2.1 := hN_ge.2.2.1
    exact_mod_cast (show (K : ℤ) * L0.2.2.1 ≤ 10000 * Dcl.1.2.2.1 + N.2.2.1 by omega)
  have h4 : (K : ℚ) * L0.2.2.2 ≤ 10000 * Dcl.1.2.2.2 + N.2.2.2 := by
    have hZ : (K : ℤ) * L0.2.2.2 - 10000 * Dcl.1.2.2.2 ≤ N.2.2.2 := hN_ge.2.2.2
    exact_mod_cast (show (K : ℤ) * L0.2.2.2 ≤ 10000 * Dcl.1.2.2.2 + N.2.2.2 by omega)
  have hlin_cap : ∀ (c : Class4) (hc : Chamber4 c.1),
      curveDeg4 C c = (c.2 : ℚ) * curveDeg4 C UClass4 +
        (c.1.1 : ℚ) * curveDeg4 C Y0Class4 +
        (c.1.2.1 : ℚ) * (curveDeg4 C K0Class4 - curveDeg4 C Y0Class4 - curveDeg4 C J0Class4) +
        (c.1.2.2.1 : ℚ) * (curveDeg4 C K0Class4 - 2 * curveDeg4 C Z0Class4) +
        (c.1.2.2.2 : ℚ) * (curveDeg4 C Z0Class4 + curveDeg4 C J0Class4 - curveDeg4 C K0Class4) := fun c hc => by
    rw [curveDeg4_decomp hdim hc]
    have hs1 : ((c.1.1 - c.1.2.1 : ℕ) : ℚ) = (c.1.1 : ℚ) - c.1.2.1 := Nat.cast_sub hc.2.1
    have hs2 : ((c.1.2.2.2 - 2 * c.1.2.2.1 : ℕ) : ℚ) = (c.1.2.2.2 : ℚ) - 2 * c.1.2.2.1 := by
      rw [Nat.cast_sub (le_trans (le_max_right _ _) hc.2.2.1)]; push_cast; ring
    have hs3 : ((c.1.2.2.2 - c.1.2.1 : ℕ) : ℚ) = (c.1.2.2.2 : ℚ) - c.1.2.1 :=
      Nat.cast_sub (le_trans (le_max_left _ _) hc.2.2.1)
    have hs4 : ((c.1.2.1 + c.1.2.2.1 - c.1.2.2.2 : ℕ) : ℚ) = (c.1.2.1 : ℚ) + c.1.2.2.1 - c.1.2.2.2 := by
      rw [Nat.cast_sub hc.2.2.2]; push_cast; ring
    rw [hs1, hs2, hs3, hs4]; ring
  change ((K : ℚ) / 10000) * curveDeg4 C (L0, 0) ≤ curveDeg4 C Dcl + (1 / 10000 : ℚ) * curveDeg4 C (N, 0)
  rw [hlin_cap (L0, 0) hL0, hlin_cap Dcl hD_ch, hlin_cap (N, 0) hN_ch]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hD2_nn : (0 : ℚ) ≤ (Dcl.2 : ℚ) * curveDeg4 C UClass4 := mul_nonneg (Nat.cast_nonneg _) hU_nn
  nlinarith

lemma I4_A1hatI_decomp (p1 p2 c : Class4) (C1 : Cap4) (B1 g1 Az : ℕ) :
    (I4 p1 p2 c (C1, Az) : ℚ) / ((g1 + 1 : ℕ) : ℚ) +
      ((B1 / (g1 + 1) * p7000 : ℕ) : ℚ) * (I4 p1 p2 c UClass4 : ℚ) =
    (I4 p1 p2 c (pairA1hatI C1 B1 g1 Az) : ℚ) / ((g1 + 1 : ℕ) : ℚ) := by
  have hr : ((g1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  unfold pairA1hatI
  dsimp only
  set q := B1 / (g1 + 1)
  unfold I4 M4 M4Z cap4Z UClass4
  push_cast; field_simp [hr]; ring

theorem cascade_pair_bound_IQ {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1058 ≤ M.overhead) (hhi : M.overhead ≤ 3600)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    {C0 C1 : Cap4} {B0 g0 B1 g1 Az : ℕ} (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    {H0' H1' : Poly5} (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (C0, B0))
    (hH1'_deg : H1'.natDegree ≤ B1) (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (C1, Az))
    (hguards : pairGuardsIBool k xbar ybar C0 B0 g0 C1 B1 g1 Az = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hQ_nonvan : ∀ γ ∈ Γ_pair, ∃ j, MvPolynomial.eval (jetPoint M F γ) (H1'.coeff j) ≠ 0)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : ∀ γ ∈ Γ_pair, ∀ r1 ≤ g1,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 H1')) = 0) :
    (Γ_pair.card : ℚ) ≤ pairCostIQ k x y xbar ybar C0 B0 g0 C1 B1 g1 Az := by
  classical
  unfold pairGuardsIBool at hguards
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg0, hg1⟩, hB0_pos⟩, hB0_lt⟩, hB1_pos⟩, hB1_lt⟩,
    hxbar_u⟩, hxbar_lt⟩, hL0_pos⟩, heps_k⟩, hg_ray4⟩, hg_Y0J0⟩, hg_C0⟩, hg_R0Y0⟩, hg_R1Y0⟩
  let kM : ℕ := b7000 + M.overhead.toNat
  let L0 : Cap4 := pairL0 xbar.1 ybar.1 C0
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, Az)
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let a1 : Class4 := (C0, B0 + (B0 - 1) * p7000)
  let A1 : Class4 := (C1, Az + B1 * p7000)
  let r0 : ℕ := g0 + 1
  let r1 : ℕ := g1 + 1
  let Dcl : Class4 := pairDclI C0 B0 g0 C1 B1 Az
  let N : Cap4 := pairNI k xbar.1 ybar.1 C0 B0 g0 C1 B1 Az
  let A1hat : Class4 := pairA1hatI C1 B1 g1 Az
  have hL0_ch : Chamber4 L0 := chamber4_env4 _ _ _ _
  have hDcl_ch : Chamber4 Dcl.1 := chamber_pairDclI hC0 hC1
  have hN_ch : Chamber4 N := chamber4_env4 _ _ _ _
  have hK_le : Kcost1 T7014 kM L0 ≤ Kcost1 T7014 k L0 := Kcost1_mono_k hk heps_k
  have hCstat_le : Cstat kM ≤ Cstat k :=
    Cstat_mono_mid (by dsimp only [kM, b7000]; omega) (by dsimp only [kM, b7000]; omega) hk
  -- Step 1: Decompose `AllMin := (Ideal.span {P1, P2}).minimalPrimesFinset` into special + residual surfaces!
  let J12 : Ideal Poly4 := Ideal.span {P1, P2}
  let AllMin : Finset (Ideal Poly4) := J12.minimalPrimesFinset
  have hAll_min : ∀ S ∈ AllMin, J12.IsMinimalPrime S := fun S hS => Ideal.mem_minimalPrimesFinset.mp hS
  have hAll_dim : ∀ S ∈ AllMin, DimLE4 S 2 ∧ ¬ DimLE4 S 1 := fun S hS =>
    minimalPrime_pair_dim2 hP1_irr hndvd (hAll_min S hS)
  have hAll_cov : ∀ γ ∈ Γ_pair, ∃ S ∈ AllMin, S ≤ pointKer4 (jetPoint M F γ) := fun γ hγ => by
    have hle : J12 ≤ pointKer4 (jetPoint M F γ) := by
      rw [Ideal.span_le]; rintro f (rfl | rfl)
      · exact RingHom.mem_ker.mpr (hvan1 γ hγ)
      · exact RingHom.mem_ker.mpr (hvan2 γ hγ)
    have : (pointKer4 (jetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨S, hS, hSle⟩ := Ideal.exists_minimalPrimes_le hle
    exact ⟨S, Ideal.mem_minimalPrimesFinset.mpr hS, hSle⟩
  let isVert (S : Ideal Poly4) : Prop :=
    ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 3) f ∈ S
  let isAlgY (S : Ideal Poly4) : Prop :=
    ∃ R : Poly4, R ≠ 0 ∧ R ∈ S ∧ R.degreeOf 1 = 0 ∧ R.degreeOf 2 = 0
  let VertS := AllMin.filter fun S => isVert S
  let AlgYS := AllMin.filter fun S => ¬ isVert S ∧ isAlgY S
  let ProdS := AllMin.filter fun S => ¬ isVert S ∧ ¬ isAlgY S ∧ IsProductZ S
  let Surfs := AllMin.filter fun S => ¬ isVert S ∧ ¬ isAlgY S ∧ ¬ IsProductZ S
  have hSurfs_res : ∀ S ∈ Surfs, IsResidualSurf S := fun S hS => by
    obtain ⟨hS_all, hnv, hna, hnp⟩ := Finset.mem_filter.mp hS
    have hmin := hAll_min S hS_all
    have hdim := hAll_dim S hS_all
    have hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ S :=
      fun f hf hmem => hnv ⟨f, hf, hmem⟩
    have hnotAlgY : ∀ f : Poly4, f ≠ 0 → f.degreeOf 1 = 0 → f.degreeOf 2 = 0 → f ∉ S :=
      fun f hf h1 h2 hmem => hna ⟨f, hf, hmem, h1, h2⟩
    have hdomY : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) f ∉ S := by
      intro f hf hmem
      have hne : Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) f ≠ 0 := by
        intro h0
        have hcomp := congrArg (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial BaseField), 0, 0]) h0
        rw [map_zero] at hcomp
        have heq : ∀ r : Polynomial BaseField,
            MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial BaseField), 0, 0]
              (Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) r) = r := fun r => by
          induction r using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, map_add, ha, hb]
          | monomial n c =>
            rw [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, MvPolynomial.aeval_X]
            exact Polynomial.C_mul_X_pow_eq_monomial
        exact hf ((heq f).symm.trans hcomp)
      have hdeg0 : ∀ (g : Polynomial BaseField) (j : Fin 4), j ≠ 0 →
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) g).degreeOf j = 0 := by
        intro g j hj
        induction g using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [map_add]
          exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le j _ _).trans (max_le (le_of_eq ha) (le_of_eq hb)))
        | monomial n c =>
          rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
          exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le j _ _).trans (by
            rw [MvPolynomial.degreeOf_C, zero_add]
            exact (MvPolynomial.degreeOf_pow_le j _ _).trans (by rw [MvPolynomial.degreeOf_X, ite_eq_right hj, mul_zero])))
      exact hnotAlgY _ hne (hdeg0 f 1 (by decide)) (hdeg0 f 2 (by decide)) hmem
    exact ⟨hmin.isPrime, hdim.1, hdim.2, hdomZ, hdomY, hnotAlgY, hnp⟩
  have hI4_mono_xy : ∀ c3 c4 : Class4, Chamber4 c3.1 → Chamber4 c4.1 →
      I4 x y c3 c4 ≤ I4 xbar ybar c3 c4 := fun c3 c4 hc3 hc4 =>
    I4_mono hxbar hy hybar hc3 hc3 hc4 hle_x hle_y (leClass4_refl c3) (leClass4_refl c4)
  -- Step 2: Count shifts on `SpecSurfs = VertS ∪ AlgYS ∪ ProdS`!
  let Γ_on (S : Ideal Poly4) : Finset K := Γ_pair.filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
  let Γ_vert := VertS.biUnion Γ_on
  let Γ_algY := AlgYS.biUnion Γ_on
  let Γ_prod := ProdS.biUnion Γ_on
  let Γ_spec := Γ_vert ∪ Γ_algY ∪ Γ_prod
  let Γ_res := Γ_pair \ Γ_spec
  have hvert_card : (Γ_vert.card : ℚ) ≤ (I4 x y J0Class4 J0Class4 : ℚ) := by
    have hbi : (Γ_vert.card : ℚ) ≤ ∑ S ∈ VertS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine hbi.trans ((Finset.sum_le_sum fun S hS => ?_).trans
      (sum_surfs_mixedDeg4_le_I4 hx hy chamber4_J0 chamber4_J0 hP1_irr hndvd hP1_cap hP2_cap VertS
        (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)))
    obtain ⟨hS_all, hS_vert⟩ := Finset.mem_filter.mp hS
    have hmin := hAll_min S hS_all
    have hdim := hAll_dim S hS_all
    by_cases hne : (Γ_on S).Nonempty
    · obtain ⟨γ0, hγ0⟩ := hne
      have hon0 : S ≤ pointKer4 (jetPoint M F γ0) := (Finset.mem_filter.mp hγ0).2
      have hcard1 : (Γ_on S).card ≤ 1 :=
        vertical_prime_count M F hmin.isPrime hS_vert (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      have hlin : MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3) ∈ S := by
        obtain ⟨f, hfne, hfin⟩ := hS_vert
        have hex : ∃ n, ∃ g : Polynomial BaseField, g ≠ 0 ∧ g.natDegree = n ∧ Polynomial.aeval (MvPolynomial.X 3) g ∈ S :=
          ⟨f.natDegree, f, hfne, rfl, hfin⟩
        obtain ⟨g, hgne, _, hgin⟩ := Nat.find_spec hex
        have hmin_d : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) q ∈ S →
            Nat.find hex ≤ q.natDegree := fun q hq hqin => Nat.find_min' hex ⟨q, hq, rfl, hqin⟩
        have hev0 : g.eval (jetPoint M F γ0 3) = 0 := by
          have h0 := RingHom.mem_ker.mp (hon0 hgin)
          have hcomp : ∀ q : Polynomial BaseField, MvPolynomial.eval (jetPoint M F γ0) (Polynomial.aeval (MvPolynomial.X 3) q) =
              q.eval (jetPoint M F γ0 3) := fun q => by
            induction q using Polynomial.induction_on' with
            | add a b ha hb => simp [map_add, ha, hb]
            | monomial n c => simp [Polynomial.eval_monomial]
          rwa [hcomp] at h0
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev0
        have hmul : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) g =
            (MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3)) * Polynomial.aeval (MvPolynomial.X 3) q := by
          rw [hq, map_mul]; simp
        rw [hmul] at hgin
        rcases hmin.isPrime.mem_or_mem hgin with h1 | h2
        · exact h1
        · exfalso
          have hqne : q ≠ 0 := fun h0 => hgne (by rw [hq, h0, mul_zero])
          have hdg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (jetPoint M F γ0 3)) hqne
          rw [← hq, Polynomial.natDegree_X_sub_C] at hdg
          have := hmin_d q hqne h2; omega
      have h1le := one_le_mixedDeg4_J0J0_of_vertical_surf
        (cs := ![unitClass4, unitClass4, J0Class4, J0Class4])
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4])
        rfl rfl hmin.isPrime hdim.1 hdim.2 hon0 hlin
      have hswap_J : mixedDeg4 ![J0Class4, J0Class4, unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, J0Class4, J0Class4] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_J0 chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      rw [hswap_J]; exact le_trans (by exact_mod_cast hcard1) h1le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact mixedDeg4_nonneg _ S {0, 1} (by simpa using hdim.1)
  have halgY_card : (Γ_algY.card : ℚ) ≤ (I4 x y J0Class4 Y0Class4 : ℚ) + (p7000 : ℚ) * (I4 x y J0Class4 UClass4 : ℚ) := by
    have hbi : (Γ_algY.card : ℚ) ≤ ∑ S ∈ AlgYS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum1 := sum_surfs_mixedDeg4_le_I4 hx hy chamber4_J0 chamber4_Y0 hP1_irr hndvd hP1_cap hP2_cap AlgYS
      (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hsum2 := sum_surfs_mixedDeg4_le_I4 hx hy chamber4_J0 chamber4_U hP1_irr hndvd hP1_cap hP2_cap AlgYS
      (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hper : ∀ S ∈ AlgYS, ((Γ_on S).card : ℚ) ≤
        mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} +
          (p7000 : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} := fun S hS => by
      obtain ⟨hS_all, hnv, ⟨R, hRne, hRin, hR1, hR2⟩⟩ := Finset.mem_filter.mp hS
      have hmin := hAll_min S hS_all
      have hdim := hAll_dim S hS_all
      have hdomZ : ∀ g : Polynomial BaseField, g ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) g ∉ S :=
        fun g hg hmem => hnv ⟨g, hg, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩
      have hswY : mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, J0Class4, Y0Class4] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_Y0 chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      have hswU : mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, J0Class4, UClass4] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_U chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      have hguardS : mixedDeg4 ![unitClass4, unitClass4, J0Class4, Y0Class4] S {2, 3} < (p7000 : ℚ) := by
        rw [← hswY]
        have hle1 : mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} ≤
            ∑ S' ∈ AlgYS, mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S' {0, 1} :=
          Finset.single_le_sum (fun S' hS' => mixedDeg4_nonneg _ S' {0, 1}
            (by simpa using (hAll_dim S' (Finset.mem_filter.mp hS').1).1)) hS
        have hsym : I4 xbar ybar J0Class4 Y0Class4 = I4 xbar ybar Y0Class4 J0Class4 := I4_symm23 _ _ _ _
        have hle2 : I4 x y J0Class4 Y0Class4 ≤ I4 xbar ybar J0Class4 Y0Class4 :=
          hI4_mono_xy J0Class4 Y0Class4 chamber4_J0 chamber4_Y0
        have hltQ : (I4 xbar ybar J0Class4 Y0Class4 : ℚ) < (p7000 : ℚ) := by rw [hsym]; exact_mod_cast hg_Y0J0
        linarith [hle1, hsum1, (show (I4 x y J0Class4 Y0Class4 : ℚ) ≤ (I4 xbar ybar J0Class4 Y0Class4 : ℚ) by exact_mod_cast hle2)]
      rw [hswY, hswU]
      exact algY_surface_count M F (by omega) Dpole hres
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0 | exact chamber4_Y0)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4]) rfl rfl
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0 | exact chamber4_U)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4]) rfl rfl
        hmin.isPrime hdim.1 hdim.2 hdomZ hRne hRin hR1 hR2 hguardS
        ((Finset.filter_subset _ _).trans hsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    calc (Γ_algY.card : ℚ) ≤ ∑ S ∈ AlgYS, ((Γ_on S).card : ℚ) := hbi
      _ ≤ ∑ S ∈ AlgYS, (mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} +
            (p7000 : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) :=
          Finset.sum_le_sum hper
      _ = (∑ S ∈ AlgYS, mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1}) +
            (p7000 : ℚ) * ∑ S ∈ AlgYS, mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (I4 x y J0Class4 Y0Class4 : ℚ) + (p7000 : ℚ) * (I4 x y J0Class4 UClass4 : ℚ) :=
          add_le_add hsum1 (mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg _))
  have hprod_card : (Γ_prod.card : ℚ) ≤ (Cstat k : ℚ) * (I4 x y UClass4 (xbar.1, 0) : ℚ) := by
    have hbi : (Γ_prod.card : ℚ) ≤ ∑ S ∈ ProdS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsumP := sum_surfs_mixedDeg4_le_I4 (E1 := (xbar.1, 0)) hx hy chamber4_U hxbar
      hP1_irr hndvd hP1_cap hP2_cap ProdS (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hper : ∀ S ∈ ProdS, ((Γ_on S).card : ℚ) ≤
        (Cstat kM : ℚ) * mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} := fun S hS => by
      obtain ⟨hS_all, hnv, _, hpr⟩ := Finset.mem_filter.mp hS
      have hmin := hAll_min S hS_all
      have hdim := hAll_dim S hS_all
      have hz_nS : MvPolynomial.X 3 ∉ S := fun hm =>
        hnv ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using hm⟩
      have hsw : mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, UClass4, (xbar.1, 0)] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_U hxbar chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      rw [hsw]
      exact product_1D_surface_count M F hlo hhi
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_U | exact hxbar)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, UClass4])
        hxbar hxbar_u hxbar_lt rfl rfl hmin.isPrime hdim.1 hdim.2 hz_nS hpr hP1_irr.ne_zero
        (hasCap4_mono hle_x hP1_cap) (hmin.le (Ideal.subset_span (by simp)))
        ((Finset.filter_subset _ _).trans hsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hsum_nn : 0 ≤ ∑ S ∈ ProdS, mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} :=
      Finset.sum_nonneg fun S hS => mixedDeg4_nonneg _ S {0, 1} (by simpa using (hAll_dim S (Finset.mem_filter.mp hS).1).1)
    calc (Γ_prod.card : ℚ) ≤ ∑ S ∈ ProdS, ((Γ_on S).card : ℚ) := hbi
      _ ≤ ∑ S ∈ ProdS, (Cstat kM : ℚ) * mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} :=
          Finset.sum_le_sum hper
      _ = (Cstat kM : ℚ) * ∑ S ∈ ProdS, mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} := by
          rw [← Finset.mul_sum]
      _ ≤ (Cstat k : ℚ) * (I4 x y UClass4 (xbar.1, 0) : ℚ) :=
          mul_le_mul (by exact_mod_cast hCstat_le) hsumP hsum_nn (Nat.cast_nonneg (Cstat k))
  -- Select the two ordinary cuts of the first donor.
  obtain ⟨F0_I, F0_II, c0I, c0II, hF0I_eq, hF0II_eq, hF0I_deg, hF0I_cap, hF0II_deg, hF0II_cap,
    hF0I_I, hF0I_II, hF0II_II⟩ :=
    select_typeI_typeII hH0'_ne hH0'_prim hH0'_deg hH0'_cap Surfs hSurfs_res
  obtain ⟨c_comb, F0_comb, hc_comb_ne, hF0comb_eq, hF0comb_deg, hF0comb_cap, hF0comb_nz⟩ :=
    exists_combined_H0_cut hF0I_deg hF0I_cap hF0II_deg hF0II_cap Surfs hF0I_I hF0I_II hF0II_II
  -- Guards on EVERY `S ∈ Surfs` (including the 5th ray `K0Class4`!):
  have hS_guard : ∀ S ∈ Surfs,
      mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) := fun S hS => by
    have hSurf_min : ∀ S' ∈ Surfs, J12.IsMinimalPrime S' := fun S' hS' => hAll_min S' (Finset.mem_filter.mp hS').1
    have hle_I4 : ∀ E0 E1 : Class4, Chamber4 E0.1 → Chamber4 E1.1 →
        mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ (I4 xbar ybar E0 E1 : ℚ) := fun E0 E1 h0 h1 => by
      have hsingle : mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤
          ∑ S' ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S' {0, 1} :=
        Finset.single_le_sum (fun S' hS' => mixedDeg4_nonneg _ S' {0, 1}
          (by simpa using (hAll_dim S' (Finset.mem_filter.mp hS').1).1)) hS
      have hsum := sum_surfs_mixedDeg4_le_I4 hx hy h0 h1 hP1_irr hndvd hP1_cap hP2_cap Surfs hSurf_min
      have hmono : (I4 x y E0 E1 : ℚ) ≤ (I4 xbar ybar E0 E1 : ℚ) := by exact_mod_cast hI4_mono_xy E0 E1 h0 h1
      linarith
    have hI_YU : I4 xbar ybar Y0Class4 UClass4 ≤ M4 xbar.1 ybar.1 ray4 := by
      have h1 : I4 xbar ybar Y0Class4 UClass4 = M4 xbar.1 ybar.1 Y0Class4.1 := by
        unfold I4 M4 M4Z cap4Z UClass4 Y0Class4; ring
      rw [h1]; exact M4_mono_right hxbar hybar ⟨by decide, by decide, by decide, by decide⟩
    have hI_ZU : I4 xbar ybar Z0Class4 UClass4 ≤ M4 xbar.1 ybar.1 ray4 := by
      have h1 : I4 xbar ybar Z0Class4 UClass4 = M4 xbar.1 ybar.1 Z0Class4.1 := by
        unfold I4 M4 M4Z cap4Z UClass4 Z0Class4; ring
      rw [h1]; exact M4_mono_right hxbar hybar ⟨by decide, by decide, by decide, by decide⟩
    have hI_JU : I4 xbar ybar J0Class4 UClass4 ≤ M4 xbar.1 ybar.1 ray4 := by
      have h1 : I4 xbar ybar J0Class4 UClass4 = M4 xbar.1 ybar.1 J0Class4.1 := by
        unfold I4 M4 M4Z cap4Z UClass4 J0Class4; ring
      rw [h1]; exact M4_mono_right hxbar hybar ⟨by decide, by decide, by decide, by decide⟩
    have hI_KU : I4 xbar ybar K0Class4 UClass4 = M4 xbar.1 ybar.1 ray4 := by
      unfold I4 M4 M4Z cap4Z UClass4 K0Class4; ring
    have hI_YR0 : I4 xbar ybar Y0Class4 R0 = I4 xbar ybar R0 Y0Class4 := I4_symm23 _ _ _ _
    have hI_YR1 : I4 xbar ybar Y0Class4 R1 = I4 xbar ybar R1 Y0Class4 := I4_symm23 _ _ _ _
    have hI_UA0 : I4 xbar ybar UClass4 A0 = M4 xbar.1 ybar.1 C0 := by unfold I4 M4 M4Z cap4Z UClass4 A0; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hle_I4 Y0Class4 UClass4 chamber4_Y0 chamber4_U).trans_lt (by exact_mod_cast hI_YU.trans_lt hg_ray4)
    · exact (hle_I4 Z0Class4 UClass4 chamber4_Z0 chamber4_U).trans_lt (by exact_mod_cast hI_ZU.trans_lt hg_ray4)
    · exact (hle_I4 J0Class4 UClass4 chamber4_J0 chamber4_U).trans_lt (by exact_mod_cast hI_JU.trans_lt hg_ray4)
    · exact (hle_I4 K0Class4 UClass4 chamber4_K0 chamber4_U).trans_lt (by rw [hI_KU]; exact_mod_cast hg_ray4)
    · exact (hle_I4 Y0Class4 R0 chamber4_Y0 hC0).trans_lt (by rw [hI_YR0]; exact_mod_cast hg_R0Y0)
    · exact (hle_I4 Y0Class4 R1 chamber4_Y0 hC1).trans_lt (by rw [hI_YR1]; exact_mod_cast hg_R1Y0)
    · exact (hle_I4 UClass4 A0 chamber4_U hC0).trans_lt (by rw [hI_UA0]; exact_mod_cast hg_C0)
  have hvan_FI : ∀ {H' F_I : Poly5} {g : ℕ} {cI : Fin (g + 1) → L},
      F_I = ∑ i : Fin (g + 1), Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cI i))) * hasseZ5 i.1 H' →
      (∀ γ ∈ Γ_pair, ∀ r0 ≤ g, ∀ r1 ≤ g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H'))) = 0) →
      ∀ γ ∈ Γ_pair, ∀ r ≤ g, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F_I)) = 0 := by
    intro H' F_I g cI hEq hV γ hγ r hr
    rw [hEq, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hasseDeriv_C_mul_poly5, map_mul, map_mul]
    rw [hV γ hγ i.1 (Nat.le_of_lt_succ i.2) r hr, mul_zero]
  have hvan_FII : ∀ {H' F_II : Poly5} {B g : ℕ} {cII : Fin (B + 1) → L} {S : Ideal Poly4},
      F_II = ∑ j : Fin (B + 1), Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cII j))) * swapZVConj (H'.coeff j.1) →
      ¬ IsTypeI H' g S →
      ∀ γ ∈ Γ_pair, S ≤ pointKer4 (jetPoint M F γ) →
      ∀ r ≤ g, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F_II)) = 0 := by
    intro H' F_II B g cII S hEq hII γ hγ_pair honS r hr
    rw [hEq, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hasseDeriv_C_mul_poly5, hasseDeriv_swapZVConj, map_mul, map_mul]
    have hmem : hasseZ4 r (H'.coeff j.1) ∈ S := by
      by_contra hnot; exact hII ⟨r, hr, j.1, hnot⟩
    have h0 : MvPolynomial.eval (jetPoint M F γ) (hasseZ4 r (H'.coeff j.1)) = 0 :=
      RingHom.mem_ker.mp (honS hmem)
    have hev := aeval_jetPoint_specFrob_swapZVConj M F (hsub hγ_pair) (hasseZ4 r (H'.coeff j.1))
    change MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cII j))))) *
        MvPolynomial.eval (jetPoint M F γ) (specFrob (swapZVConj (hasseZ4 r (H'.coeff j.1)))) = 0
    change MvPolynomial.eval (jetPoint M F γ) (specFrob (swapZVConj (hasseZ4 r (H'.coeff j.1)))) = _ at hev
    rw [hev, show MvPolynomial.aeval (jetPoint M F γ) (hasseZ4 r (H'.coeff j.1)) = 0 from h0, map_zero, mul_zero]
  let Surfs_II := Surfs.filter fun S => ¬ IsTypeI H0' g0 S
  let Γ_II_all := Surfs_II.biUnion fun S => Γ_res.filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
  let Γ_S_of (S : Ideal Poly4) : Finset K :=
    if IsTypeI H0' g0 S then (Γ_res \ Γ_II_all).filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
    else Γ_res.filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
  have hres_cov : Γ_res ⊆ Surfs.biUnion Γ_S_of := fun γ hγ => by
    have hγp : γ ∈ Γ_pair := (Finset.mem_sdiff.mp hγ).1
    have hγns : γ ∉ Γ_spec := (Finset.mem_sdiff.mp hγ).2
    by_cases hII : γ ∈ Γ_II_all
    · obtain ⟨S, hS_II, hγS⟩ := Finset.mem_biUnion.mp hII
      obtain ⟨hS_in, hS_notI⟩ := Finset.mem_filter.mp hS_II
      refine Finset.mem_biUnion.mpr ⟨S, hS_in, ?_⟩
      simpa [Γ_S_of, hS_notI] using hγS
    · obtain ⟨S, hS_all, hSle⟩ := hAll_cov γ hγp
      have hS_in : S ∈ Surfs := by
        refine Finset.mem_filter.mpr ⟨hS_all, ?_, ?_, ?_⟩
        · intro hv; exact hγns (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩)))
        · intro ha; apply hγns; apply Finset.mem_union_left; apply Finset.mem_union_right
          by_cases hv : isVert S
          · exfalso; exact hγns (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩)))
          · exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv, ha⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩
        · intro hp; apply hγns; apply Finset.mem_union_right
          by_cases hv : isVert S
          · exfalso; exact hγns (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩)))
          · by_cases ha : isAlgY S
            · exfalso; exact hγns (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv, ha⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩)))
            · exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv, ha, hp⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩
      have hS_I : IsTypeI H0' g0 S := by
        by_contra hnotI
        exact hII (Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_in, hnotI⟩, Finset.mem_filter.mpr ⟨hγ, hSle⟩⟩)
      refine Finset.mem_biUnion.mpr ⟨S, hS_in, ?_⟩
      simp only [Γ_S_of, ite_eq_left hS_I]
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hγ, hII⟩, hSle⟩
  -- Step 4: Per-surface bound on EVERY `S ∈ Surfs` using all 5 generators `{U, Y0, Z0, J0, K0}`!
  let beta0 : ℚ := max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ))
  let beta1 : ℚ := max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ))
  let K : ℕ := Kcost1 T7014 k L0
  let surfRHS (S : Ideal Poly4) : ℚ :=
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
  have hper_surf : ∀ S ∈ Surfs, ((Γ_S_of S).card : ℚ) ≤ surfRHS S := by
    intro S hS
    have hRes := hSurfs_res S hS
    haveI : S.IsPrime := hRes.isPrime
    obtain ⟨hgYU, hgZU, hgJU, hgKU, hgYR0, hgYR1, hgUA0⟩ := hS_guard S hS
    let F0_S : Poly5 := if IsTypeI H0' g0 S then F0_I else F0_II
    -- On unoccupied surfaces the constant unit is admissible.
    let F1_S : Poly5 := if (Γ_S_of S).Nonempty then H1' else 1
    have hF0_deg : F0_S.natDegree ≤ B0 := by dsimp only [F0_S]; split_ifs <;> assumption
    have hF0_cap : ∀ j, HasCap4 (F0_S.coeff j) R0 := fun j => by
      dsimp only [F0_S]; split_ifs
      · exact hF0I_cap j
      · exact hasCap4_mono (c1 := (C0, 0)) (c2 := R0) ⟨leCap4_refl C0, Nat.zero_le B0⟩ (hF0II_cap j)
    have hF0_nz : ∃ j, F0_S.coeff j ∉ S := by
      dsimp only [F0_S]; split_ifs with hI
      · exact hF0I_I S hS hI
      · exact hF0II_II S hS hI
    have hF0_prop : specFrob F0_S ∉ S := surface_proper_cut hRes hC0 hF0_nz hF0_cap hgYU hgYR0
    have hΓS_sub_pair : Γ_S_of S ⊆ Γ_pair := fun γ hγ => by
      dsimp only [Γ_S_of] at hγ; split_ifs at hγ
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1
    have hΓS_onS : ∀ γ ∈ Γ_S_of S, S ≤ pointKer4 (jetPoint M F γ) := fun γ hγ => by
      dsimp only [Γ_S_of] at hγ; split_ifs at hγ <;> exact (Finset.mem_filter.mp hγ).2
    have hF1_deg : F1_S.natDegree ≤ B1 := by
      dsimp only [F1_S]
      split
      · exact hH1'_deg
      · simp
    have hF1_cap : ∀ j, HasCap4 (F1_S.coeff j) R1 := by
      intro j
      dsimp only [F1_S]
      split
      · exact hH1'_cap j
      · rw [Polynomial.coeff_one]
        split
        · simpa using Koala7014.Bezout4Cap.hasCap4_C R1 1
        · exact Koala7014.Bezout4Cap.hasCap4_zero R1
    have hF1_nz : ∃ j, F1_S.coeff j ∉ S := by
      dsimp only [F1_S]
      split
      next hn =>
        obtain ⟨γ,hγ⟩ := hn
        obtain ⟨j,hj⟩ := hQ_nonvan γ (hΓS_sub_pair hγ)
        exact ⟨j, fun hm => hj (hΓS_onS γ hγ hm)⟩
      next =>
        refine ⟨0,?_⟩
        rw [Polynomial.coeff_one_zero]
        exact fun h => hRes.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
    have hF1_prop : specFrob F1_S ∉ S := surface_proper_cut hRes hC1 hF1_nz hF1_cap hgYU hgYR1
    have hΓS_vanF0 : ∀ r ≤ g0, ∀ γ ∈ Γ_S_of S,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F0_S)) = 0 := fun r hr γ hγ => by
      dsimp only [F0_S]; split_ifs with hI
      · exact hvan_FI hF0I_eq hvanH0 γ (hΓS_sub_pair hγ) r hr
      · exact hvan_FII hF0II_eq hI γ (hΓS_sub_pair hγ) (hΓS_onS γ hγ) r hr
    have hΓS_vanF1 : ∀ r ≤ g1, ∀ γ ∈ Γ_S_of S,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F1_S)) = 0 := fun r hr γ hγ => by
      have hn : (Γ_S_of S).Nonempty := ⟨γ,hγ⟩
      simpa only [F1_S, if_pos hn] using hvanH1 γ (hΓS_sub_pair hγ) r hr
    let JC := S ⊔ Ideal.span {specFrob F0_S}
    let Γ_onC (C : Ideal Poly4) : Finset K1.K := (Γ_S_of S).filter fun γ => C ≤ pointKer4 (jetPoint M F γ)
    let AllC := JC.minimalPrimesFinset.filter fun C => (Γ_onC C).Nonempty
    have hAllC_min : ∀ C ∈ AllC, JC.IsMinimalPrime C := fun C hC =>
      Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
    have hAllC_dim : ∀ C ∈ AllC, DimLE4 C 1 ∧ ¬ DimLE4 C 0 := fun C hC =>
      minimalPrime_surfCut_dim1 hRes.isPrime hRes.dim2 hRes.ndim1 hF0_prop (hAllC_min C hC)
    have hAllC_cov : Γ_S_of S ⊆ AllC.biUnion Γ_onC := fun γ hγ => by
      have hle : JC ≤ pointKer4 (jetPoint M F γ) := by
        refine sup_le (hΓS_onS γ hγ) ?_
        rw [Ideal.span_singleton_le_iff_mem]
        exact RingHom.mem_ker.mpr (by simpa [Polynomial.hasseDeriv_zero] using hΓS_vanF0 0 (Nat.zero_le g0) γ hγ)
      have : (pointKer4 (jetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
      obtain ⟨C, hCmin, hCle⟩ := Ideal.exists_minimalPrimes_le hle
      have hγC : γ ∈ Γ_onC C := Finset.mem_filter.mpr ⟨hγ, hCle⟩
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hCmin, ⟨γ, hγC⟩⟩, hγC⟩
    let isConstY (C : Ideal Poly4) : Prop :=
      ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 0) f ∈ C
    let VertC := AllC.filter fun C => isVert C
    let ConstYC := AllC.filter fun C => ¬ isVert C ∧ isConstY C
    let Curves := AllC.filter fun C => ¬ isVert C ∧ ¬ isConstY C
    have hA0_cap : HasCap4 (specFrob F0_S) A0 := by
      have h := hasCap4_specFrob hF0_deg hF0_cap
      exact hasCap4_mono (by
        simp only [A0, R0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
        exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩) h
    have hA0_div : ∀ (gen : Class4) (hgen : Chamber4 gen.1) (Sub : Finset (Ideal Poly4)),
        Sub ⊆ AllC → ∑ C ∈ Sub, curveDeg4 C gen ≤ mixedDeg4 ![gen, A0, unitClass4, unitClass4] S {0, 1} := fun gen hgen Sub hSub => by
      let cs : Fin 4 → Class4 := ![gen, A0, unitClass4, unitClass4]
      have hcov_c : CoversCoords4 cs := coversCoords4_of_unit (i := 2) (by simp [cs, leClass4, leCap4])
      have hch_c : ∀ i, Chamber4 (cs i).1 := fun i => by
        fin_cases i <;> first | exact hgen | exact hC0 | exact chamber4_unit
      have hdiv := divisorBound4_poly4 hcov_c S {0} 1 hRes.isPrime (by decide) (by simpa using hRes.dim2)
        (specFrob F0_S) (by simpa [cs] using hA0_cap) hF0_prop Sub id (fun _ => 1) (Set.injOn_id _)
        (fun C hC => ⟨hAllC_min C (hSub hC), one_le_lengthAt4 (hAllC_min C (hSub hC))⟩)
      have hsum_eq : ∑ C ∈ Sub, ((1 : ℕ) : ℚ) * mixedDeg4 cs C {0} = ∑ C ∈ Sub, curveDeg4 C gen := by
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [Nat.cast_one, one_mul]
        exact mixedDeg4_curve_eq_curveDeg4 (hAllC_dim C (hSub hC)).1 hch_c
          (by simp [cs, leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      dsimp only [id] at hdiv
      rw [hsum_eq] at hdiv
      simpa [cs, show insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0, 1} by decide] using hdiv
    have hVertC_le : ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) ≤ mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} := by
      refine (Finset.sum_le_sum fun C hC => ?_).trans (hA0_div J0Class4 chamber4_J0 VertC (Finset.filter_subset _ _))
      obtain ⟨hC_all, hCv⟩ := Finset.mem_filter.mp hC
      have hmin := hAllC_min C hC_all
      have hdim := hAllC_dim C hC_all
      obtain ⟨γ0, hγ0⟩ := (Finset.mem_filter.mp hC_all).2
      have hon0 := (Finset.mem_filter.mp hγ0).2
      have hcard1 : (Γ_onC C).card ≤ 1 :=
        vertical_prime_count M F hmin.isPrime hCv (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      have hlin : MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3) ∈ C := by
        obtain ⟨f, hfne, hfin⟩ := hCv
        have hex : ∃ n, ∃ g : Polynomial BaseField, g ≠ 0 ∧ g.natDegree = n ∧ Polynomial.aeval (MvPolynomial.X 3) g ∈ C :=
          ⟨f.natDegree, f, hfne, rfl, hfin⟩
        obtain ⟨g, hgne, _, hgin⟩ := Nat.find_spec hex
        have hmin_d : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) q ∈ C →
            Nat.find hex ≤ q.natDegree := fun q hq hqin => Nat.find_min' hex ⟨q, hq, rfl, hqin⟩
        have hev0 : g.eval (jetPoint M F γ0 3) = 0 := by
          have h0 := RingHom.mem_ker.mp (hon0 hgin)
          have hcomp : ∀ q : Polynomial BaseField, MvPolynomial.eval (jetPoint M F γ0) (Polynomial.aeval (MvPolynomial.X 3) q) =
              q.eval (jetPoint M F γ0 3) := fun q => by
            induction q using Polynomial.induction_on' with
            | add a b ha hb => simp [map_add, ha, hb]
            | monomial n c => simp [Polynomial.eval_monomial]
          rwa [hcomp] at h0
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev0
        have hmul : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) g =
            (MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3)) * Polynomial.aeval (MvPolynomial.X 3) q := by
          rw [hq, map_mul]; simp
        rw [hmul] at hgin
        rcases hmin.isPrime.mem_or_mem hgin with h1 | h2
        · exact h1
        · exfalso
          have hqne : q ≠ 0 := fun h0 => hgne (by rw [hq, h0, mul_zero])
          have hdg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (jetPoint M F γ0 3)) hqne
          rw [← hq, Polynomial.natDegree_X_sub_C] at hdg
          have := hmin_d q hqne h2; omega
      exact le_trans (by exact_mod_cast hcard1) (one_le_curveDeg4_J0_of_vertical hmin.isPrime hdim.1 hdim.2 hon0 hlin)
    have hConstYC_le : ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) ≤ mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} := by
      refine (Finset.sum_le_sum fun C hC => ?_).trans (hA0_div UClass4 chamber4_U ConstYC (Finset.filter_subset _ _))
      obtain ⟨hC_all, hCnv, hCcY⟩ := Finset.mem_filter.mp hC
      have hmin := hAllC_min C hC_all
      have hdim := hAllC_dim C hC_all
      obtain ⟨γ0, hγ0⟩ := (Finset.mem_filter.mp hC_all).2
      have hon0 := (Finset.mem_filter.mp hγ0).2
      have hcard1 : (Γ_onC C).card ≤ 1 :=
        constY_prime_count M F hmin.isPrime hCcY ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
          (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      have hdom : MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3) ∉ C := fun hm =>
        hCnv ⟨Polynomial.X - Polynomial.C (jetPoint M F γ0 3), Polynomial.X_sub_C_ne_zero _,
          by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]; exact hm⟩
      exact le_trans (by exact_mod_cast hcard1) (one_le_curveDeg4_U_of_domZ hmin.isPrime hdim.1 hon0 hdom)
    have hCurves_props : ∀ C ∈ Curves, C.IsPrime ∧ S ≤ C ∧ DimLE4 C 1 ∧
        (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q ∉ C) ∧
        (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) q ∉ C) ∧
        curveDeg4 C UClass4 < (p7000 : ℚ) := fun C hC => by
      obtain ⟨hC_all, hCnv, hCnY⟩ := Finset.mem_filter.mp hC
      have hmin := hAllC_min C hC_all
      have hdim := hAllC_dim C hC_all
      have hdegU : curveDeg4 C UClass4 < (p7000 : ℚ) := by
        have h1 := hA0_div UClass4 chamber4_U {C} (Finset.singleton_subset_iff.mpr hC_all)
        rw [Finset.sum_singleton] at h1
        exact h1.trans_lt hgUA0
      exact ⟨hmin.isPrime, le_trans le_sup_left hmin.le, hdim.1,
        fun q hq hm => hCnv ⟨q, hq, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩,
        fun q hq hm => hCnY ⟨q, hq, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩,
        hdegU⟩
    have hCurves_22J : ∀ C ∈ Curves, IsolatedCurve22J_7014 T7014 kM L0 C := fun C hC => by
      obtain ⟨hC_all, hCnv, hCnY⟩ := Finset.mem_filter.mp hC
      obtain ⟨hCP, hSC, hdimC, _, _, hdegU⟩ := hCurves_props C hC
      obtain ⟨γ0, hγ0⟩ := (Finset.mem_filter.mp hC_all).2
      have hγ0_S : γ0 ∈ Γ_S_of S := (Finset.mem_filter.mp hγ0).1
      have hγ0_C : C ≤ pointKer4 (jetPoint M F γ0) := (Finset.mem_filter.mp hγ0).2
      have hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C :=
        fun f hf hm => hCnv ⟨f, hf, hm⟩
      have hdomY : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) f ∉ C :=
        fun f hf hm => hCnY ⟨f, hf, hm⟩
      have heps_kM : 1000 * lamMode1 T7014 kM L0 < 129 * p7000 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 1000 (lamMode1_mono_k hk)) heps_k
      let P3 : Poly4 := if IsTypeI H0' g0 S then specFrob F0_I else specFrob F0_comb
      have hP3_cap : HasCap4 P3 A0 := by
        dsimp only [P3]; split_ifs
        · exact hasCap4_mono (by
            simp only [A0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
            exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩)
            (hasCap4_specFrob hF0I_deg hF0I_cap)
        · exact hasCap4_mono (by
            simp only [A0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
            exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩)
            (hasCap4_specFrob hF0comb_deg hF0comb_cap)
      have hP3_inC : P3 ∈ C := by
        have hF0S_inC : specFrob F0_S ∈ C :=
          (hAllC_min C hC_all).le (Ideal.mem_sup_right (Ideal.subset_span rfl))
        dsimp only [P3, F0_S] at hF0S_inC ⊢
        split_ifs with hI
        · rw [ite_eq_left hI] at hF0S_inC; exact hF0S_inC
        · rw [ite_eq_right hI] at hF0S_inC
          rw [hF0comb_eq, map_add, map_mul]
          have hFI_inS : specFrob F0_I ∈ S := by
            dsimp only [specFrob]; rw [Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
            exact S.sum_mem fun j _ => S.mul_mem_right _ (hF0I_II S hS hI j)
          exact C.add_mem (hSC hFI_inS) (C.mul_mem_left _ hF0S_inC)
      have hmin3 : (Ideal.span {P1, P2, P3}).IsMinimalPrime C := by
        refine ⟨⟨hCP, ?_⟩, fun Q ⟨hQP, hQ_ge⟩ hQ_le => ?_⟩
        · rw [Ideal.span_le]; rintro f (rfl | rfl | rfl)
          · exact hSC ((hAll_min S (Finset.mem_filter.mp hS).1).le (Ideal.subset_span (by simp)))
          · exact hSC ((hAll_min S (Finset.mem_filter.mp hS).1).le (Ideal.subset_span (by simp)))
          · exact hP3_inC
        · have hJ12_Q : J12 ≤ Q := by
            rw [Ideal.span_le]; rintro f (rfl | rfl)
            · exact hQ_ge (Ideal.subset_span (by simp))
            · exact hQ_ge (Ideal.subset_span (by simp))
          obtain ⟨S0, hS0_min, hS0_Q⟩ := Ideal.exists_minimalPrimes_le hJ12_Q
          have hS0_all : S0 ∈ AllMin := Ideal.mem_minimalPrimesFinset.mpr hS0_min
          have hS0_pt : S0 ≤ pointKer4 (jetPoint M F γ0) := hS0_Q.trans (hQ_le.trans hγ0_C)
          have hγ0_res : γ0 ∈ Γ_res := by
            dsimp only [Γ_S_of] at hγ0_S; split_ifs at hγ0_S
            · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ0_S).1).1
            · exact (Finset.mem_filter.mp hγ0_S).1
          have hγ0_pair : γ0 ∈ Γ_pair := (Finset.mem_sdiff.mp hγ0_res).1
          have hγ0_nspec : γ0 ∉ Γ_spec := (Finset.mem_sdiff.mp hγ0_res).2
          have hS0_Surfs : S0 ∈ Surfs := by
            refine Finset.mem_filter.mpr ⟨hS0_all, ?_, ?_, ?_⟩
            · intro hv; exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
            · intro ha
              by_cases hv : isVert S0
              · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
              · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv, ha⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
            · intro hp
              by_cases hv : isVert S0
              · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
              · by_cases ha : isAlgY S0
                · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv, ha⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
                · exact hγ0_nspec (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv, ha, hp⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩))
          have hP3_nS0 : P3 ∉ S0 := by
            have hRes0 := hSurfs_res S0 hS0_Surfs
            haveI : S0.IsPrime := hRes0.isPrime
            obtain ⟨hgYU0, _, _, _, hgYR00, _, _⟩ := hS_guard S0 hS0_Surfs
            dsimp only [P3]; split_ifs with hI
            · have hS0_I : IsTypeI H0' g0 S0 := by
                by_contra hS0_II
                dsimp only [Γ_S_of] at hγ0_S
                rw [ite_eq_left hI] at hγ0_S
                have hnotII := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ0_S).1).2
                exact hnotII (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_Surfs, hS0_II⟩,
                  Finset.mem_filter.mpr ⟨hγ0_res, hS0_pt⟩⟩)
              exact surface_proper_cut hRes0 hC0 (hF0I_I S0 hS0_Surfs hS0_I) hF0I_cap hgYU0 hgYR00
            · exact surface_proper_cut hRes0 hC0 (hF0comb_nz S0 hS0_Surfs) hF0comb_cap hgYU0 hgYR00
          have hP3_Q : P3 ∈ Q := hQ_ge (Ideal.subset_span (by simp))
          have hdimQ : DimLE4 Q 1 := by
            have hS0_dim2 := (hAll_dim S0 hS0_all).1
            have hr : IsLeftRegular (Ideal.Quotient.mk S0 P3) :=
              haveI := hS0_min.isPrime
              IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP3_nS0)
            have hle_cut : S0 ⊔ Ideal.span {P3} ≤ Q := sup_le hS0_Q ((Ideal.span_singleton_le_iff_mem Q).mpr hP3_Q)
            exact dimLE4_of_le hle_cut (dimLE4_after_section hr hS0_dim2)
          by_contra hnot_le
          obtain ⟨f, hfC, hfQ⟩ := SetLike.not_le_iff_exists.mp hnot_le
          have hr : IsLeftRegular (Ideal.Quotient.mk Q f) :=
            haveI := hQP
            IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hfQ)
          have hdim0 : DimLE4 C 0 :=
            dimLE4_of_le (sup_le hQ_le ((Ideal.span_singleton_le_iff_mem C).mpr hfC)) (dimLE4_after_section hr hdimQ)
          haveI := hCP
          exact not_dimLE4_zero_of_domZ hdomZ hdim0
      have hL0_ge := env4_ge ((xbar.1.1 + ybar.1.1 + C0.1 : ℤ) - 3)
        ((xbar.1.2.1 + ybar.1.2.1 + C0.2.1 : ℤ) - 2)
        ((xbar.1.2.2.1 + ybar.1.2.2.1 + C0.2.2.1 : ℤ) - 1)
        ((xbar.1.2.2.2 + ybar.1.2.2.2 + C0.2.2.2 : ℤ) - 3)
      have hsum1 : xbar.1.1 + ybar.1.1 + C0.1 ≤ L0.1 + 3 := by
        have := hL0_ge.1; dsimp only [L0, pairL0]; omega
      have hsum2 : xbar.1.2.1 + ybar.1.2.1 + C0.2.1 ≤ L0.2.1 + 2 := by
        have := hL0_ge.2.1; dsimp only [L0, pairL0]; omega
      have hsum3 : xbar.1.2.2.1 + ybar.1.2.2.1 + C0.2.2.1 ≤ L0.2.2.1 + 1 := by
        have := hL0_ge.2.2.1; dsimp only [L0, pairL0]; omega
      have hsum4 : xbar.1.2.2.2 + ybar.1.2.2.2 + C0.2.2.2 ≤ L0.2.2.2 + 3 := by
        have := hL0_ge.2.2.2; dsimp only [L0, pairL0]; omega
      exact isolatedCurve22J_of_minimalPrime hL0_ch hL0_pos heps_kM hCP hdimC hdomZ hdomY hdegU
        hxbar hybar hC0 hsum1 hsum2 hsum3 hsum4 (hasCap4_mono hle_x hP1_cap) (hasCap4_mono hle_y hP2_cap) hP3_cap hmin3
    -- Construct `FiveSliceData S Curves` and partition `Curves` into the 5 disjoint groups!
    obtain ⟨data⟩ := exists_five_slice_data hRes hgYU hgZU hgJU hgKU Curves hCurves_props
    let G1 := Curves.filter fun C => if h : C ∈ Curves then ¬ CurveFull data F0_S g0 C h else False
    let G2 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ ¬ (g0 = 0 ∨ CurveGood data F0_S g0 C h) else False
    let G3 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ (g0 = 0 ∨ CurveGood data F0_S g0 C h) ∧ ¬ CurveFull data F1_S g1 C h else False
    let G4 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ (g0 = 0 ∨ CurveGood data F0_S g0 C h) ∧ CurveFull data F1_S g1 C h ∧ ¬ CurveGood data F1_S g1 C h else False
    let G5 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ (g0 = 0 ∨ CurveGood data F0_S g0 C h) ∧ CurveFull data F1_S g1 C h ∧ CurveGood data F1_S g1 C h else False
    have hCurves_part : ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) ≤
        ∑ C ∈ G1, ((Γ_onC C).card : ℚ) + ∑ C ∈ G2, ((Γ_onC C).card : ℚ) +
        ∑ C ∈ G3, ((Γ_onC C).card : ℚ) + ∑ C ∈ G4, ((Γ_onC C).card : ℚ) +
        ∑ C ∈ G5, ((Γ_onC C).card : ℚ) := by
      have hsub_u : Curves ⊆ G1 ∪ G2 ∪ G3 ∪ G4 ∪ G5 := fun C hC => by
        by_cases hf0 : CurveFull data F0_S g0 C hC
        · by_cases hg0' : g0 = 0 ∨ CurveGood data F0_S g0 C hC
          · by_cases hf1 : CurveFull data F1_S g1 C hC
            · by_cases hg1' : CurveGood data F1_S g1 C hC
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0', hf1, hg1']⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0', hf1, hg1']⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0', hf1]⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0']⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0]⟩))))
      have hle_u := Finset.sum_le_sum_of_subset_of_nonneg (f := fun C => ((Γ_onC C).card : ℚ))
        hsub_u (fun _ _ _ => Nat.cast_nonneg _)
      have hunion_le : ∀ A B : Finset (Ideal Poly4),
          ∑ C ∈ A ∪ B, ((Γ_onC C).card : ℚ) ≤ ∑ C ∈ A, ((Γ_onC C).card : ℚ) + ∑ C ∈ B, ((Γ_onC C).card : ℚ) :=
        fun A B => by
          have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun C => ((Γ_onC C).card : ℚ))
          have hnn : 0 ≤ ∑ C ∈ A ∩ B, ((Γ_onC C).card : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          linarith
      linarith [hle_u, hunion_le (G1 ∪ G2 ∪ G3 ∪ G4) G5, hunion_le (G1 ∪ G2 ∪ G3) G4,
        hunion_le (G1 ∪ G2) G3, hunion_le G1 G2]
    have h22J_C : ∀ C ∈ Curves, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * curveDeg4 C (L0, 0) := fun C hC => by
      have h1 := h22J M F hlo hhi L0 C (hCurves_22J C hC) (Γ_onC C)
        ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
        (fun γ hγ f hf => RingHom.mem_ker.mp ((Finset.mem_filter.mp hγ).2 hf))
      rw [deg4Cap_eq_curveDeg4 (hCurves_props C hC).2.2.1 hL0_ch] at h1
      have hdeg_nn : 0 ≤ curveDeg4 C (L0, 0) := mixedDeg4_nonneg _ C {0} (by simpa using (hCurves_props C hC).2.2.1)
      have hK_Q : (Kcost1 T7014 kM L0 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK_le
      have h1' : (10000 : ℚ) * ((Γ_onC C).card : ℚ) ≤ (K : ℚ) * curveDeg4 C (L0, 0) := by
        have hcast : ((10000 * (Γ_onC C).card : ℕ) : ℚ) = (10000 : ℚ) * ((Γ_onC C).card : ℚ) := by push_cast; ring
        rw [← hcast]; exact h1.trans (mul_le_mul_of_nonneg_right hK_Q hdeg_nn)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 10000), mul_comm]
      exact h1'
    have hG1_le : ∑ C ∈ G1, ((Γ_onC C).card : ℚ) ≤ (1 / (r0 : ℚ)) * ∑ C ∈ G1, curveDeg4 C Dcl := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun C hC => ?_
      obtain ⟨hC_in, hcond⟩ := Finset.mem_filter.mp hC
      rw [dif_pos hC_in] at hcond
      have hC_all := (Finset.mem_filter.mp hC_in).1
      have hprops := hCurves_props C hC_in
      have hF0_inC : specFrob F0_S ∈ C := (hAllC_min C hC_all).le (Ideal.mem_sup_right (Ideal.subset_span rfl))
      have hnf := (curve_nonfull_count M F data hC_in hprops.1 hprops.2.2.1 hC0 hF0_deg hF0_cap hcond
        (jetPoint_injOn M F) ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun r hr γ hγ => hΓS_vanF0 r hr γ (Finset.mem_filter.mp hγ).1)).2 hF0_inC
      have ha1_eq : addClass4 R0 (scaleClass4 ((B0 - 1) * p7000) UClass4) = a1 := by
        simp [R0, a1, addClass4, addCap4, scaleClass4, scaleCap4, UClass4]
      rw [ha1_eq] at hnf
      have hg0n : g0 ≠ 0 := by
        intro hzero
        apply hcond
        rw [curveFull_iff_forall_hasseDeriv_mem]
        intro j hj
        have hj0 : j = 0 := by omega
        simpa [hj0] using hF0_inC
      have hr0_a1 : leClass4 (scaleClass4 r0 a1) Dcl := by
        dsimp only [Dcl, pairDclI]
        rw [if_neg hg0n]
        change leClass4 (scaleClass4 r0 a1) (maxClass4 (scaleClass4 r0 a1) A1)
        exact leClass4_max_left (scaleClass4 r0 a1) A1
      have hsc := curveDeg4_mono hprops.2.2.1 (chamber4_scale hC0 r0) hDcl_ch hr0_a1
      rw [curveDeg4_scale hprops.2.2.1 hC0 r0] at hsc
      have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
      have hdiv : curveDeg4 C a1 ≤ (1 / (r0 : ℚ)) * curveDeg4 C Dcl := by
        rw [one_div_mul_eq_div, le_div_iff₀ hr0_pos, mul_comm]; exact hsc
      exact hnf.trans hdiv
    have hG3_le : ∑ C ∈ G3, ((Γ_onC C).card : ℚ) ≤ ∑ C ∈ G3, curveDeg4 C Dcl := by
      refine Finset.sum_le_sum fun C hC => ?_
      obtain ⟨hC_in, hcond⟩ := Finset.mem_filter.mp hC
      rw [dif_pos hC_in] at hcond
      have hprops := hCurves_props C hC_in
      have hnf := curve_nonfull_count M F data hC_in hprops.1 hprops.2.2.1 hC1 hF1_deg hF1_cap hcond.2.2
        (jetPoint_injOn M F) ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun r hr γ hγ => hΓS_vanF1 r hr γ (Finset.mem_filter.mp hγ).1)
      have hA1_eq : addClass4 R1 (scaleClass4 (B1 * p7000) UClass4) = A1 := by
        simp [R1, A1, addClass4, addCap4, scaleClass4, scaleCap4, UClass4]
      have ha1'_le : leClass4 (addClass4 R1 (scaleClass4 ((B1 - 1) * p7000) UClass4)) A1 := by
        simp only [R1, A1, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
        refine ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_⟩
        have hsub1 : (B1 - 1) * p7000 ≤ B1 * p7000 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        exact Nat.add_le_add_left hsub1 _
      have hleA1 : ((Γ_onC C).card : ℚ) ≤ curveDeg4 C A1 := by
        by_cases hm : specFrob F1_S ∈ C
        · exact (hnf.2 hm).trans (curveDeg4_mono hprops.2.2.1 (chamber4_add hC1 (chamber4_scale chamber4_U _)) hC1 ha1'_le)
        · rw [hA1_eq] at hnf; exact hnf.1 hm
      exact hleA1.trans (curveDeg4_mono hprops.2.2.1 hC1 hDcl_ch (by
        dsimp only [Dcl, pairDclI]
        split
        · exact leClass4_refl A1
        change leClass4 A1 (maxClass4 (scaleClass4 r0 a1) A1)
        exact leClass4_max_right (scaleClass4 r0 a1) A1))
    have hG5_le : ∑ C ∈ G5, ((Γ_onC C).card : ℚ) ≤
        ∑ C ∈ G5, curveDeg4 C Dcl + (1 / 10000 : ℚ) * ∑ C ∈ G5, curveDeg4 C (N, 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun C hC => ?_
      have hC_in := (Finset.mem_filter.mp hC).1
      exact (h22J_C C hC_in).trans (curveDeg4_envelope_I26C (hCurves_props C hC_in).2.2.1 hC0 hC1)
    have hG1_G35_disj : Disjoint G1 (G3 ∪ G5) := by
      rw [Finset.disjoint_left]; intro C hC1 hC35
      have hC_in := (Finset.mem_filter.mp hC1).1
      have h1 := (Finset.mem_filter.mp hC1).2; rw [dif_pos hC_in] at h1
      rcases Finset.mem_union.mp hC35 with h3 | h5
      · have h := (Finset.mem_filter.mp h3).2; rw [dif_pos hC_in] at h; exact h1 h.1
      · have h := (Finset.mem_filter.mp h5).2; rw [dif_pos hC_in] at h; exact h1 h.1
    have hG3_G5_disj : Disjoint G3 G5 := by
      rw [Finset.disjoint_left]; intro C h3 h5
      have hC_in := (Finset.mem_filter.mp h3).1
      have hc3 := (Finset.mem_filter.mp h3).2; rw [dif_pos hC_in] at hc3
      have hc5 := (Finset.mem_filter.mp h5).2; rw [dif_pos hC_in] at hc5
      exact hc3.2.2 hc5.2.2.1
    -- Combine `G1` + `r0 * (G3 ∪ G5)` via `surface_cycle_mult_gen` on ALL 5 generators!
    have hmult_Dcl : (1 / (r0 : ℚ)) * ∑ C ∈ G1, curveDeg4 C Dcl +
        ∑ C ∈ G3, curveDeg4 C Dcl + ∑ C ∈ G5, curveDeg4 C Dcl ≤
        ((Dcl.2 : ℚ) * mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, A0, unitClass4, unitClass4] S {0, 1}) / (r0 : ℚ) := by
      have hgen_m : ∀ idx : Fin 5,
          ∑ C ∈ G1, curveDeg4 C (data.gen idx) + (r0 : ℚ) * (∑ C ∈ G3 ∪ G5, curveDeg4 C (data.gen idx)) ≤
            mixedDeg4 ![data.gen idx, A0, unitClass4, unitClass4] S {0, 1} := fun idx => by
        have h := surface_cycle_first20 hRes data idx hC0 hF0_deg hF0_cap hF0_prop
          (Finset.filter_subset _ _) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          hG1_G35_disj
          (fun C hC => (hAllC_min C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1).le (Ideal.mem_sup_right (Ideal.subset_span rfl)))
          (fun C hC => by
            have hC_in : C ∈ Curves := (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hC
            exact (hAllC_min C (Finset.mem_filter.mp hC_in).1).le (Ideal.mem_sup_right (Ideal.subset_span rfl)))
          (fun C hC => by
            have hC_in : C ∈ Curves := (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hC
            rcases Finset.mem_union.mp hC with h3 | h5
            · have h' := (Finset.mem_filter.mp h3).2; rw [dif_pos hC_in] at h'; exact h'.2.1
            · have h' := (Finset.mem_filter.mp h5).2; rw [dif_pos hC_in] at h'; exact h'.2.1)
        have hA0_eq : addClass4 R0 (scaleClass4 (B0 * p7000) UClass4) = A0 := by
          simp only [R0, A0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, mul_zero, add_zero, mul_one]
          exact Prod.ext rfl (by rw [Nat.mul_add, mul_one, Nat.add_comm])
        rw [hA0_eq] at h; exact h
      have h0 := hgen_m 0; have h1 := hgen_m 1; have h2 := hgen_m 2; have h3 := hgen_m 3; have h4 := hgen_m 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
      have hdecomp_sum : ∀ Sub : Finset (Ideal Poly4), Sub ⊆ Curves →
          ∑ C ∈ Sub, curveDeg4 C Dcl =
            (Dcl.2 : ℚ) * ∑ C ∈ Sub, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C K0Class4 := fun Sub hSub => by
        rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (hSub hC)).2.2.1 hDcl_ch]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hdecomp_sum G1 (Finset.filter_subset _ _), hdecomp_sum G3 (Finset.filter_subset _ _),
        hdecomp_sum G5 (Finset.filter_subset _ _)]
      have hunion_gen : ∀ g : Class4, ∑ C ∈ G3 ∪ G5, curveDeg4 C g =
          ∑ C ∈ G3, curveDeg4 C g + ∑ C ∈ G5, curveDeg4 C g := fun g => Finset.sum_union hG3_G5_disj
      rw [hunion_gen UClass4] at h0; rw [hunion_gen Y0Class4] at h1
      rw [hunion_gen Z0Class4] at h2; rw [hunion_gen J0Class4] at h3; rw [hunion_gen K0Class4] at h4
      have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
      rw [le_div_iff₀ hr0_pos]
      have hcomb := add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg Dcl.2))
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (Dcl.1.1 - Dcl.1.2.1))))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1))))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (Dcl.1.2.2.2 - Dcl.1.2.1))))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2)))
      have hlin_lhs : ((1 / (r0 : ℚ)) * ((Dcl.2 : ℚ) * ∑ C ∈ G1, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C K0Class4) +
          ((Dcl.2 : ℚ) * ∑ C ∈ G3, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C K0Class4) +
          ((Dcl.2 : ℚ) * ∑ C ∈ G5, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C K0Class4)) * (r0 : ℚ) =
          (Dcl.2 : ℚ) * (∑ C ∈ G1, curveDeg4 C UClass4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C UClass4 + ∑ C ∈ G5, curveDeg4 C UClass4)) +
          ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C Y0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C Y0Class4 + ∑ C ∈ G5, curveDeg4 C Y0Class4)) +
          ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C Z0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C Z0Class4 + ∑ C ∈ G5, curveDeg4 C Z0Class4)) +
          ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C J0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C J0Class4 + ∑ C ∈ G5, curveDeg4 C J0Class4)) +
          ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C K0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C K0Class4 + ∑ C ∈ G5, curveDeg4 C K0Class4)) := by
        field_simp [hr0_pos.ne']; ring
      rw [hlin_lhs]; exact hcomb
    -- Bound `G5` against `(N, 0)` via `surface_26F_good_gen` on generators `Y0, Z0, J0, K0`:
    have hG5_N_le : ∑ C ∈ G5, curveDeg4 C (N, 0) ≤
        ((N.1 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.2.2 - 2 * N.2.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.2.2 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.1 + N.2.2.1 - N.2.2.2 : ℕ) : ℚ) * (mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) := by
      have hgen_f : ∀ idx : Fin 5,
          ∑ C ∈ G5, curveDeg4 C (data.gen idx) ≤
            mixedDeg4 ![data.gen idx, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
              ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![data.gen idx, UClass4, unitClass4, unitClass4] S {0, 1} := fun idx =>
        surface_26F_good_gen hRes data idx hC1 hF1_nz hF1_deg hF1_cap hF1_prop (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h'.2.2.2)
      have h1 := hgen_f 1; have h2 := hgen_f 2; have h3 := hgen_f 3; have h4 := hgen_f 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hN_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
    -- Bound `G2` and `G4` via `h22J_C` + `surface_25V_exc_gen` on generators `Y0, Z0, J0, K0`:
    have hG2_le : ∑ C ∈ G2, ((Γ_onC C).card : ℚ) ≤
        ((K : ℚ) / 10000) * (beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1})) := by
      have hstep1 : ∑ C ∈ G2, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * ∑ C ∈ G2, curveDeg4 C (L0, 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun C hC => h22J_C C (Finset.mem_filter.mp hC).1
      refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hgen_e : ∀ idx : Fin 5,
          ∑ C ∈ G2, curveDeg4 C (data.gen idx) ≤
            beta0 * mixedDeg4 ![data.gen idx, R0, unitClass4, unitClass4] S {0, 1} := fun idx =>
        surface_exc_first20 hRes data idx hC0 hB0_lt hF0_nz hF0_deg hF0_cap (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h')
      have h1 := hgen_e 1; have h2 := hgen_e 2; have h3 := hgen_e 3; have h4 := hgen_e 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hL0_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum := add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (L0.1 - L0.2.1)))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (L0.2.2.2 - 2 * L0.2.2.1))))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (L0.2.2.2 - L0.2.1))))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (L0.2.1 + L0.2.2.1 - L0.2.2.2)))
      exact hsum.trans_eq (by ring)
    have hG4_le : ∑ C ∈ G4, ((Γ_onC C).card : ℚ) ≤
        ((K : ℚ) / 10000) * (beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1})) := by
      have hstep1 : ∑ C ∈ G4, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * ∑ C ∈ G4, curveDeg4 C (L0, 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun C hC => h22J_C C (Finset.mem_filter.mp hC).1
      refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hgen_e : ∀ idx : Fin 5,
          ∑ C ∈ G4, curveDeg4 C (data.gen idx) ≤
            beta1 * mixedDeg4 ![data.gen idx, R1, unitClass4, unitClass4] S {0, 1} := fun idx =>
        surface_25V_exc_gen hRes data idx hC1 hB1_lt hg1 hF1_nz hF1_deg hF1_cap (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h'.2.2)
      have h1 := hgen_e 1; have h2 := hgen_e 2; have h3 := hgen_e 3; have h4 := hgen_e 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hL0_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum := add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (L0.1 - L0.2.1)))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (L0.2.2.2 - 2 * L0.2.2.1))))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (L0.2.2.2 - L0.2.1))))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (L0.2.1 + L0.2.2.1 - L0.2.2.2)))
      exact hsum.trans_eq (by ring)
    have hAllC_part : ((Γ_S_of S).card : ℚ) ≤
        ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) + ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) +
        ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) := by
      have hbi : ((Γ_S_of S).card : ℚ) ≤ ∑ C ∈ AllC, ((Γ_onC C).card : ℚ) := by
        exact_mod_cast (Finset.card_le_card hAllC_cov).trans Finset.card_biUnion_le
      have hsub_all : AllC ⊆ VertC ∪ ConstYC ∪ Curves := fun C hC => by
        by_cases hv : isVert C
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, hv⟩))
        · by_cases hy' : isConstY C
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, hv, hy'⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, hv, hy'⟩)
      have hle_u := Finset.sum_le_sum_of_subset_of_nonneg (f := fun C => ((Γ_onC C).card : ℚ))
        hsub_all (fun _ _ _ => Nat.cast_nonneg _)
      have u1 : ∑ C ∈ (VertC ∪ ConstYC) ∪ Curves, ((Γ_onC C).card : ℚ) ≤
          ∑ C ∈ VertC ∪ ConstYC, ((Γ_onC C).card : ℚ) + ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) := by
        have := Finset.sum_union_inter (s₁ := VertC ∪ ConstYC) (s₂ := Curves) (f := fun C => ((Γ_onC C).card : ℚ))
        have hnn : 0 ≤ ∑ C ∈ (VertC ∪ ConstYC) ∩ Curves, ((Γ_onC C).card : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
      have u2 : ∑ C ∈ VertC ∪ ConstYC, ((Γ_onC C).card : ℚ) ≤
          ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) + ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) := by
        have := Finset.sum_union_inter (s₁ := VertC) (s₂ := ConstYC) (f := fun C => ((Γ_onC C).card : ℚ))
        have hnn : 0 ≤ ∑ C ∈ VertC ∩ ConstYC, ((Γ_onC C).card : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
      linarith
    have hG5_N_scaled := mul_le_mul_of_nonneg_left hG5_N_le (by norm_num : (0 : ℚ) ≤ 1 / 10000)
    have hG24 : ∑ C ∈ G2, ((Γ_onC C).card : ℚ) + ∑ C ∈ G4, ((Γ_onC C).card : ℚ) ≤
        ((K : ℚ) / 10000) * (beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1}) +
          beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1})) := by
      rw [mul_add]; exact add_le_add hG2_le hG4_le
    dsimp only [surfRHS]
    linarith [hAllC_part, hVertC_le, hConstYC_le, hCurves_part, hG1_le, hG3_le, hG5_le, hmult_Dcl,
      hG5_N_scaled, hG24]
  -- Step 5: Sum `surfRHS S` over `S ∈ Surfs` and recombine into `pairCostIQ`!
  have hSurf_min : ∀ S ∈ Surfs, J12.IsMinimalPrime S := fun S hS => hAll_min S (Finset.mem_filter.mp hS).1
  have hsum_I4 : ∀ E0 E1 : Class4, Chamber4 E0.1 → Chamber4 E1.1 →
      ∑ S ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ (I4 x y E0 E1 : ℚ) := fun E0 E1 h0 h1 =>
    sum_surfs_mixedDeg4_le_I4 hx hy h0 h1 hP1_irr hndvd hP1_cap hP2_cap Surfs hSurf_min
  have hres_card : (Γ_res.card : ℚ) ≤
      (I4 x y J0Class4 A0 : ℚ) + (I4 x y UClass4 A0 : ℚ) +
      (I4 x y Dcl A0 : ℚ) / (r0 : ℚ) +
      (I4 x y (N, 0) A1hat : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
      ((K : ℚ) / 10000) * (beta0 * (I4 x y (L0, 0) R0 : ℚ) + beta1 * (I4 x y (L0, 0) R1 : ℚ)) := by
    have hbi : (Γ_res.card : ℚ) ≤ ∑ S ∈ Surfs, ((Γ_S_of S).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hres_cov).trans Finset.card_biUnion_le
    have hsum_s : ∑ S ∈ Surfs, ((Γ_S_of S).card : ℚ) ≤ ∑ S ∈ Surfs, surfRHS S :=
      Finset.sum_le_sum hper_surf
    refine (hbi.trans hsum_s).trans ?_
    dsimp only [surfRHS]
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
    have hA1Y := I4_A1hatI_decomp x y Y0Class4 C1 B1 g1 Az
    have hA1Z := I4_A1hatI_decomp x y Z0Class4 C1 B1 g1 Az
    have hA1J := I4_A1hatI_decomp x y J0Class4 C1 B1 g1 Az
    have hA1K := I4_A1hatI_decomp x y K0Class4 C1 B1 g1 Az
    have hbeta0_nn : 0 ≤ beta0 := le_trans (by norm_num) (le_max_left _ _)
    have hbeta1_nn : 0 ≤ beta1 := le_trans (by norm_num) (le_max_left _ _)
    have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
    have hr1_pos : (0 : ℚ) < (r1 : ℚ) := by positivity
    have htermD : ((Dcl.2 : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
        ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, A0, unitClass4, unitClass4] S {0, 1} +
        ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, A0, unitClass4, unitClass4] S {0, 1} +
        ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
        ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, A0, unitClass4, unitClass4] S {0, 1}) / (r0 : ℚ) ≤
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
        ((N.1 - N.2.1 : ℕ) : ℚ) * ((∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.2.2 - 2 * N.2.2.1 : ℕ) : ℚ) * ((∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.2.2 - N.2.1 : ℕ) : ℚ) * ((∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.1 + N.2.2.1 - N.2.2.2 : ℕ) : ℚ) * ((∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1})) ≤
        (I4 x y (N, 0) A1hat : ℚ) / ((r1 * 10000 : ℕ) : ℚ) := by
      have hY1 : (∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1} ≤
          (I4 x y Y0Class4 A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1Y]; exact add_le_add (div_le_div_of_nonneg_right s_YR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_YU (Nat.cast_nonneg _))
      have hZ1 : (∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1} ≤
          (I4 x y Z0Class4 A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1Z]; exact add_le_add (div_le_div_of_nonneg_right s_ZR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_ZU (Nat.cast_nonneg _))
      have hJ1 : (∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} ≤
          (I4 x y J0Class4 A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1J]; exact add_le_add (div_le_div_of_nonneg_right s_JR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_JU (Nat.cast_nonneg _))
      have hK1 : (∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1} ≤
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
    have htermR0 : ((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1} ≤
        (I4 x y (L0, 0) R0 : ℚ) := by
      rw [hL0_R0]; simp only [Nat.cast_zero, zero_mul, zero_add]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left s_YR0 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left s_ZR0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_JR0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_KR0 (Nat.cast_nonneg _))
    have htermR1 : ((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1} ≤
        (I4 x y (L0, 0) R1 : ℚ) := by
      rw [hL0_R1]; simp only [Nat.cast_zero, zero_mul, zero_add]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left s_YR1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left s_ZR1 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_JR1 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_KR1 (Nat.cast_nonneg _))
    have htermK : ((K : ℚ) / 10000) * (beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1}) +
        beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1})) ≤
        ((K : ℚ) / 10000) * (beta0 * (I4 x y (L0, 0) R0 : ℚ) + beta1 * (I4 x y (L0, 0) R1 : ℚ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left htermR0 hbeta0_nn)
        (mul_le_mul_of_nonneg_left htermR1 hbeta1_nn)) (by positivity)
    linarith [s_JA0, s_UA0, htermD, htermN, htermK]
  -- Combine `Γ_vert ∪ Γ_algY ∪ Γ_prod ∪ Γ_res`!
  have hpair_tot : (Γ_pair.card : ℚ) ≤ (Γ_vert.card : ℚ) + (Γ_algY.card : ℚ) + (Γ_prod.card : ℚ) + (Γ_res.card : ℚ) := by
    have hcov : Γ_pair ⊆ Γ_spec ∪ Γ_res := fun γ hγ => by
      by_cases hs : γ ∈ Γ_spec
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ, hs⟩)
    have hc1 := (Finset.card_le_card hcov).trans (Finset.card_union_le Γ_spec Γ_res)
    have hc2 := Finset.card_union_le (Γ_vert ∪ Γ_algY) Γ_prod
    have hc3 := Finset.card_union_le Γ_vert Γ_algY
    dsimp only [Γ_spec] at hc1
    have hN : Γ_pair.card ≤ Γ_vert.card + Γ_algY.card + Γ_prod.card + Γ_res.card := by omega
    exact_mod_cast hN
  have hsym34 : ∀ c3 c4 : Class4, (I4 x y c4 c3 : ℚ) = (I4 x y c3 c4 : ℚ) := fun c3 c4 => by
    exact_mod_cast I4_symm23 x y c4 c3
  refine hpair_tot.trans ((add_le_add (add_le_add (add_le_add hvert_card halgY_card) hprod_card) hres_card).trans_eq ?_)
  unfold pairCostIQ
  dsimp only [r0, r1, K, beta0, beta1, L0, A0, R0, R1, Dcl, N, A1hat]
  rw [hsym34 (C0, B0 * (p7000 + 1)) J0Class4, hsym34 (C0, B0 * (p7000 + 1)) UClass4,
    hsym34 (C0, B0 * (p7000 + 1)) (pairDclI C0 B0 g0 C1 B1 Az),
    hsym34 (pairA1hatI C1 B1 g1 Az) (pairNI k xbar.1 ybar.1 C0 B0 g0 C1 B1 Az, 0),
    hsym34 (C0, B0) (pairL0 xbar.1 ybar.1 C0, 0),
    hsym34 (C1, Az) (pairL0 xbar.1 ybar.1 C0, 0)]
  ring

/-- **Standard Stage-`s` 4-Cap Mode-1 Pair Bound (`cascade_pair_bound_I`):**
Bounds `(Γ_pair.card : ℚ)` by `∑ i : Fin 5, pairRatesINat k xbar ybar ... i * coord5 x i`. -/
theorem cascade_pair_bound_I {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1058 ≤ M.overhead) (hhi : M.overhead ≤ 3600)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    {C0 C1 : Cap4} {B0 g0 B1 g1 Az : ℕ} (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    {H0' H1' : Poly5} (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (C0, B0))
    (hH1'_deg : H1'.natDegree ≤ B1) (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (C1, Az))
    (hguards : pairGuardsIBool k xbar ybar C0 B0 g0 C1 B1 g1 Az = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hQ_nonvan : ∀ γ ∈ Γ_pair, ∃ j, MvPolynomial.eval (jetPoint M F γ) (H1'.coeff j) ≠ 0)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : ∀ γ ∈ Γ_pair, ∀ r1 ≤ g1,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 H1')) = 0) :
    (Γ_pair.card : ℚ) ≤
      ∑ i : Fin 5, (pairRatesINat k xbar ybar C0 B0 g0 C1 B1 g1 Az i : ℚ) * (coord5 x i : ℚ) := by
  have hQ := cascade_pair_bound_IQ M F hlo hhi Dpole hres h22J hk hx hy hxbar hybar hle_x hle_y
    hP1_irr hndvd hP1_cap hP2_cap hC0 hC1 hH0'_ne hH1'_ne hH0'_prim hH0'_deg hH0'_cap
    hH1'_deg hH1'_cap hguards hsub hQ_nonvan hvan1 hvan2 hvanH0 hvanH1
  unfold pairGuardsIBool at hguards
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg0, hg1⟩, hB0_pos⟩, _⟩, hB1_pos⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact hQ.trans ((pairCostIQ_mono_y hx hy hybar hxbar hC0 hC1 hle_y).trans
    (pairCostIQ_le_ratesNat hxbar hybar hC0 hC1 hg0 hg1 hB0_pos hB1_pos))


end
end Koala7014.CascadePair
