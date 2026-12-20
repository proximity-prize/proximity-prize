import ProximityPrize.SubmissionLower.CostTwo7039
import ProximityPrize.SubmissionLower.FinalEscape7039
set_option Elab.async false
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

variable {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {A : Finset K} {W : WindowCert} {p : Poly4}
    {D : Donors (xPlan W) A (kernels M F)}

def TriBound (l h d k : ℕ) : Prop :=
  ∀ {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K}
    {F : P1.FamilyAt 179050 M Γ} {p : Poly4} {a : ℕ},
    391 ≤ M.overhead → M.overhead ≤ 3322 →
    l ≤ M.overhead.toNat → M.overhead.toNat ≤ h →
    Triad p d a → p.degreeOf 3 = a → 1 ≤ a → a ≤ 398 →
    ∀ {Δ : Finset K}, Δ ⊆ Γ →
    (∀ γ ∈ Δ, MvPolynomial.eval (jetPoint M F γ) p = 0) → Δ.card ≤ k

structure TriBounds : Prop where
  lowThree : TriBound 2031 2600 9 70060000000000000
  midThree : TriBound 2601 2900 8 57190000000000000
  midNine : TriBound 2601 2900 9 62680000000000000
  endShort : TriBound 2901 3322 8 41280000000000000
  endNine : TriBound 2901 3322 9 45650000000000000
  lateNine : TriBound 3001 3322 9 42210000000000000
  midLong : TriBound 3001 3322 11 51560000000000000
  endLong : TriBound 3201 3322 11 46330000000000000

theorem three_settled (bounds : TriBounds) (b : Carrier M F W A D) (f : Funding W)
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3322)
    (hl : W.lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ W.hi) (hs : A ⊆ Γ)
    (hi : Irreducible p) (hp : Terminal D p)
    (hu : (exactClass4 p).1.2.2.1 = 1) (hr : (exactClass4 p).1.2.2.2 = 3)
    (hd0 : 5 ≤ (exactClass4 p).1.1) (hd : (exactClass4 p).1.1 ≤ 11)
    (he : ¬handled (decide (2600 < M.overhead.toNat)) M.overhead.toNat (exactClass4 p)) :
    Settled M F A W p := by
  have hc := chamber4_exactClass4 p
  unfold Chamber4 at hc
  have hpos : 1 ≤ (exactClass4 p).1.1 := by omega
  unfold handled at he
  rw [hu,hr] at he
  obtain ⟨hb,hd9,hd8,hmid1,hmid,hmid2,hd6⟩ := omitted3 (by omega) (by omega) hd0 hd he
  have ha := hp.a
  have hmax := hp.maxA
  have pc (d : ℕ) (hc' : (exactClass4 p).1.1 ≤ d) : Triad p d (exactClass4 p).2 := by
    refine ⟨hi,?_,hasCap4_mono ?_ (hasCap4_exactClass4 p),hr,by omega⟩
    · rw [degreeOf_eq_sup]; exact hu
    · refine ⟨⟨hc',?_,hu.le,hr.le⟩,le_rfl⟩
      change (exactClass4 p).1.2.1 ≤ 3
      omega
  have hS : locus A (kernels M F) p ⊆ Γ := Subset.trans (Finset.filter_subset _ _) hs
  have hv : ∀ γ ∈ locus A (kernels M F) p, MvPolynomial.eval (jetPoint M F γ) p = 0 :=
    fun γ hγ => RingHom.mem_ker.mp (mem_filter.mp hγ).2
  by_cases h1 : M.overhead.toNat ≤ 2600
  · refine paid_settled b (f.lowThree (by omega) (by omega)) ?_ ?_
    · simp only [Reserve.loss,leClass4,leCap4]; omega
    · exact bounds.lowThree hlo hhi hb h1 (pc _ (by omega)) rfl ha hmax hS hv
  by_cases h2 : M.overhead.toNat ≤ 2900
  · by_cases h7 : (exactClass4 p).1.1 = 7
    · refine paid_settled b (f.midSeven (by omega) (by omega)) ?_ ?_
      · simp only [Reserve.loss,leClass4,leCap4]; omega
      · exact bounds.midThree hlo hhi (by omega) h2 (pc _ (by omega)) rfl ha hmax hS hv
    by_cases h8 : (exactClass4 p).1.1 = 8
    · refine paid_settled b (f.midThree (by omega) (by omega)) ?_ ?_
      · simp only [Reserve.loss,leClass4,leCap4]; omega
      · exact bounds.midThree hlo hhi (by omega) h2 (pc _ (by omega)) rfl ha hmax hS hv
    · refine paid_settled b (f.midNine (by omega) (by omega)) ?_ ?_
      · simp only [Reserve.loss,leClass4,leCap4]; omega
      · exact bounds.midNine hlo hhi (by omega) h2 (pc _ (by omega)) rfl ha hmax hS hv
  by_cases h3 : (exactClass4 p).1.1 ≤ 8
  · by_cases h4 : (exactClass4 p).1.1 = 6
    · refine paid_settled b (f.endSix (by omega) (by omega)) ?_ ?_
      · simp only [Reserve.loss,leClass4,leCap4]; omega
      · exact bounds.endShort hlo hhi (by omega) (by omega) (pc _ h3) rfl ha hmax hS hv
    · refine paid_settled b (f.endShort (by omega) (by omega)) ?_ ?_
      · simp only [Reserve.loss,leClass4,leCap4]; omega
      · exact bounds.endShort hlo hhi (by omega) (by omega) (pc _ h3) rfl ha hmax hS hv
  by_cases h4 : (exactClass4 p).1.1 ≤ 9
  · by_cases h5 : M.overhead.toNat ≤ 3000
    · refine paid_settled b (f.endNine (by omega) (by omega)) ?_ ?_
      · simp only [Reserve.loss,leClass4,leCap4]; omega
      · exact bounds.endNine hlo hhi (by omega) (by omega) (pc _ h4) rfl ha hmax hS hv
    · refine paid_settled b (f.lateNine (by omega) (by omega)) ?_ ?_
      · simp only [Reserve.loss,leClass4,leCap4]; omega
      · exact bounds.lateNine hlo hhi (by omega) (by omega) (pc _ h4) rfl ha hmax hS hv
  by_cases h5 : M.overhead.toNat ≤ 3200
  · refine paid_settled b (f.midLong (by omega) (by omega)) ?_ ?_
    · simp only [Reserve.loss,leClass4,leCap4]; omega
    · exact bounds.midLong hlo hhi (by omega) (by omega) (pc _ hd) rfl ha hmax hS hv
  · refine paid_settled b (f.endLong (by omega) (by omega)) ?_ ?_
    · simp only [Reserve.loss,leClass4,leCap4]; omega
    · exact bounds.endLong hlo hhi (by omega) (by omega) (pc _ hd) rfl ha hmax hS hv

theorem makeBudget (bounds : TriBounds) (f : Funding W)
    (checks : sizeOK W ∧ W.ones 4 = W.ones 5 ∧ common (xPlan W) ∧ W.h0.A ≤ 25000)
    (plain : feasible W .plain 50000000000) : Budget39 W := by
  refine ⟨checks.1, checks.2.1, checks.2.2.1, checks.2.2.2, plain, ?_⟩
  intro u del M Γ F A D hlo hhi hl hh hs b p hi hp _ he
  by_cases hm : handled (decide (2600 < M.overhead.toNat)) M.overhead.toNat (exactClass4 p)
  · have htest : decide (2600 < M.overhead.toNat) = decide (2600 < W.hi) := by
      have hf := f.separated
      simp only [decide_eq_decide]; omega
    rw [htest] at hm
    exact menu_settled b hp hm
  unfold exceptional bonus wideCase at he
  by_cases hr : (exactClass4 p).1.2.2.2 = 2
  · exact two_settled b f hlo hhi hl hh hs hi hp (by omega) hr (by omega) hm
  · exact three_settled bounds b f hlo hhi hl hh hs hi hp (by omega) (by omega) (by omega) (by omega) hm


end
end Koala7039
