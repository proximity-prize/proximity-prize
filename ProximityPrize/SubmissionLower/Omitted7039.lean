import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.ScaledFund7039
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7039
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

noncomputable section
open scoped Classical
open Koala7014.CascadePair Koala7014.CascadePair.Surface
open Koala7024 Koala7024.Contact Koala7014.ReverseCheck
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7014.Bezout4Cap
open Koala7000.Anchor25QCert
open Koala7000.Cascade26A
open Projection

def TriBound (l h d k : ℕ) : Prop :=
  ∀ {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
    {F : P1.FamilyAt 179002 M Γ} {p : Poly4} {a : ℕ},
    122 ≤ M.overhead → M.overhead ≤ 3429 →
    l ≤ M.overhead.toNat → M.overhead.toNat ≤ h →
    Triad p d a → p.degreeOf 3 = a → 1 ≤ a → a ≤ 490 →
    ∀ {Δ : Finset K}, Δ ⊆ Γ →
    (∀ γ ∈ Δ, MvPolynomial.eval (jetPoint M F γ) p = 0) → Δ.card ≤ k

def TwoBound (l h d k : ℕ) : Prop :=
  ∀ {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
    {F : P1.FamilyAt 179002 M Γ} {p : Poly4} {a : ℕ},
    122 ≤ M.overhead → M.overhead ≤ 3429 →
    l ≤ M.overhead.toNat → M.overhead.toNat ≤ h →
    Pencil p d a → p.degreeOf 3 = a → 1 ≤ a → a ≤ 490 →
    ∀ {Δ : Finset K}, Δ ⊆ Γ →
    (∀ γ ∈ Δ, MvPolynomial.eval (jetPoint M F γ) p = 0) → Δ.card ≤ k

structure TriBounds : Prop where
  earlyPair : TwoBound 1761 2030 7 43300000000000000
  lowPair : TwoBound 2031 2340 8 42700000000000000
  latePair : TwoBound 2341 2600 8 38400000000000000
  midPair : TwoBound 2601 2900 8 25700000000000000
  upperPair : TwoBound 2901 3200 8 23500000000000000
  endPair : TwoBound 3201 3429 8 16240000000000000
  lowTri : TriBound 2031 2340 9 58200000000000000
  lateTri : TriBound 2341 2600 11 57200000000000000
  midTri : TriBound 2601 2750 9 35100000000000000
  tallTri : TriBound 2751 2900 11 37200000000000000
  upperTri : TriBound 2901 3200 11 36500000000000000
  endTri : TriBound 3201 3429 8 23750000000000000
  endNine : TriBound 3201 3429 9 26700000000000000
  endLong : TriBound 3201 3429 11 29550000000000000
  block1760_4_2_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 1760 → Quote false m 4 2 1 (priceCap false)
  block1760_5_2_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 1760 → Quote false m 5 2 1 (priceCap false)
  block1760_6_2_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 1760 → Quote false m 6 2 1 (priceCap false)
  block1760_7_2_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 1760 → Quote false m 7 2 1 (priceCap false)
  block2030_2_2_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2030 → Quote false m 2 2 1 (priceCap false)
  block2030_3_2_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2030 → Quote false m 3 2 1 (priceCap false)
  block2030_8_2_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2030 → Quote false m 8 2 1 (priceCap false)
  block2030_5_3_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2030 → Quote false m 5 3 1 (priceCap false)
  block2030_6_3_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2030 → Quote false m 6 3 1 (priceCap false)
  block2030_7_3_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2030 → Quote false m 7 3 1 (priceCap false)
  block2030_8_3_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2030 → Quote false m 8 3 1 (priceCap false)
  block2030_9_3_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2030 → Quote false m 9 3 1 (priceCap false)
  block2340_10_3_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2340 → Quote false m 10 3 1 (priceCap false)
  block2340_11_3_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2340 → Quote false m 11 3 1 (priceCap false)
  block2600_1_2_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2600 → Quote false m 1 2 1 (priceCap false)
  block2600_9_2_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2600 → Quote false m 9 2 1 (priceCap false)
  block2600_10_2_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2600 → Quote false m 10 2 1 (priceCap false)
  block2600_11_2_1 : ∀ {m : ℕ}, 151 ≤ m → m ≤ 2600 → Quote false m 11 2 1 (priceCap false)
  block2750_10_3_1 : ∀ {m : ℕ}, 2601 ≤ m → m ≤ 2750 → Quote true m 10 3 1 (priceCap true)
  block2750_11_3_1 : ∀ {m : ℕ}, 2601 ≤ m → m ≤ 2750 → Quote true m 11 3 1 (priceCap true)
  block3429_1_2_1 : ∀ {m : ℕ}, 2601 ≤ m → m ≤ 3429 → Quote true m 1 2 1 (priceCap true)
  block3429_9_2_1 : ∀ {m : ℕ}, 2601 ≤ m → m ≤ 3429 → Quote true m 9 2 1 (priceCap true)
  block3429_10_2_1 : ∀ {m : ℕ}, 2601 ≤ m → m ≤ 3429 → Quote true m 10 2 1 (priceCap true)
  block3429_11_2_1 : ∀ {m : ℕ}, 2601 ≤ m → m ≤ 3429 → Quote true m 11 2 1 (priceCap true)

lemma omitted2 (bounds : TriBounds) {m d : ℕ} (hl : 151 ≤ m) (hh : m ≤ 3429)
    (hd : 1 ≤ d) (hd' : d ≤ 11)
    (he : ¬Quote (decide (2600 < m)) m d 2 1 (priceCap (decide (2600 < m)))) :
    1761 ≤ m ∧ 2 ≤ d ∧ d ≤ 8 ∧ (m ≤ 2030 → 4 ≤ d ∧ d ≤ 7) := by
  by_cases hm : m ≤ 2600
  · rw [decide_eq_false (by omega : ¬2600 < m)] at he
    have ex1760_4 (h : m ≤ 1760) : d ≠ 4 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block1760_4_2_1 (by omega) h)
    have ex1760_5 (h : m ≤ 1760) : d ≠ 5 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block1760_5_2_1 (by omega) h)
    have ex1760_6 (h : m ≤ 1760) : d ≠ 6 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block1760_6_2_1 (by omega) h)
    have ex1760_7 (h : m ≤ 1760) : d ≠ 7 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block1760_7_2_1 (by omega) h)
    have ex2030_2 (h : m ≤ 2030) : d ≠ 2 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2030_2_2_1 (by omega) h)
    have ex2030_3 (h : m ≤ 2030) : d ≠ 3 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2030_3_2_1 (by omega) h)
    have ex2030_8 (h : m ≤ 2030) : d ≠ 8 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2030_8_2_1 (by omega) h)
    have ex2600_1 (h : m ≤ 2600) : d ≠ 1 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2600_1_2_1 (by omega) h)
    have ex2600_9 (h : m ≤ 2600) : d ≠ 9 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2600_9_2_1 (by omega) h)
    have ex2600_10 (h : m ≤ 2600) : d ≠ 10 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2600_10_2_1 (by omega) h)
    have ex2600_11 (h : m ≤ 2600) : d ≠ 11 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2600_11_2_1 (by omega) h)
    omega
  · rw [decide_eq_true (by omega : 2600 < m)] at he
    have ex3429_1 (h : m ≤ 3429) : d ≠ 1 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block3429_1_2_1 (by omega) h)
    have ex3429_9 (h : m ≤ 3429) : d ≠ 9 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block3429_9_2_1 (by omega) h)
    have ex3429_10 (h : m ≤ 3429) : d ≠ 10 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block3429_10_2_1 (by omega) h)
    have ex3429_11 (h : m ≤ 3429) : d ≠ 11 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block3429_11_2_1 (by omega) h)
    omega

lemma omitted3 (bounds : TriBounds) {m d : ℕ} (hl : 151 ≤ m) (hh : m ≤ 3429)
    (hd : 5 ≤ d) (hd' : d ≤ 11)
    (he : ¬Quote (decide (2600 < m)) m d 3 1 (priceCap (decide (2600 < m)))) :
    2031 ≤ m ∧ (m ≤ 2340 → d ≤ 9) ∧ (2601 ≤ m → m ≤ 2750 → d ≤ 9) := by
  by_cases hm : m ≤ 2600
  · rw [decide_eq_false (by omega : ¬2600 < m)] at he
    have ex2030_5 (h : m ≤ 2030) : d ≠ 5 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2030_5_3_1 (by omega) h)
    have ex2030_6 (h : m ≤ 2030) : d ≠ 6 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2030_6_3_1 (by omega) h)
    have ex2030_7 (h : m ≤ 2030) : d ≠ 7 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2030_7_3_1 (by omega) h)
    have ex2030_8 (h : m ≤ 2030) : d ≠ 8 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2030_8_3_1 (by omega) h)
    have ex2030_9 (h : m ≤ 2030) : d ≠ 9 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2030_9_3_1 (by omega) h)
    have ex2340_10 (h : m ≤ 2340) : d ≠ 10 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2340_10_3_1 (by omega) h)
    have ex2340_11 (h : m ≤ 2340) : d ≠ 11 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2340_11_3_1 (by omega) h)
    omega
  · rw [decide_eq_true (by omega : 2600 < m)] at he
    have ex2750_10 (h : m ≤ 2750) : d ≠ 10 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2750_10_3_1 (by omega) h)
    have ex2750_11 (h : m ≤ 2750) : d ≠ 11 := by
      intro ht
      rw [ht] at he
      exact he (bounds.block2750_11_3_1 (by omega) h)
    omega

end
end Koala7039
