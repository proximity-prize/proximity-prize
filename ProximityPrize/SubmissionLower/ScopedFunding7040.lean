import ProximityPrize.SubmissionLower.ScopedMount7040
import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Mount7039
import ProximityPrize.SubmissionLower.Reserve7024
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

open Koala7000.Cascade26A
open Koala7000.Anchor25QCert

open Koala7000.Cascade26A (LocalQuote ScopedCarrier scopedFeasible)

variable {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {A : Finset K} {W : WindowCert} {e : Reserve} {p : Poly4}
    {D : Donors (xPlan W) A (kernels M F)}

lemma scoped_menu_settled_with (b : ScopedCarrier M F W A D) (hp : Terminal D p)
    (ho : MenuQuote (xPlan W) M.overhead.toNat (exactClass4 p) (scopedPlainCeiling (xPlan W)) ∨
      LocalQuote (xPlan W) M.overhead.toNat (exactClass4 p) (scopedPlainCeiling (xPlan W))) :
    ScopedSettled M F A W p := by
  obtain ⟨Vs,U,V,hc,hv,hnd,hU,hV,hvan⟩ := b.menu p hp _ ho
  have hb : (Vs.biUnion (locus A (kernels M F))).card ≤ 50000000000 := by
    by_cases ht : bonus (exactClass4 p) 5
    · rw [if_pos ht] at hc
      exact (extra_values b.init.oracle hp (ht.2.2.trans (by decide)) Vs hc hv).trans (by decide)
    · rw [if_neg ht] at hc
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)]
      simp
  have hEq : Reserve.plain.bank (xPlan W) = bankCap (scopedPlainCeiling (xPlan W)) := by
    by_cases hw : (xPlan W).hi ≤ 2600 <;> simp [Reserve.bank, scopedPlainCeiling, hw]
  let L := Vs.biUnion (locus A (kernels M F))
  refine Or.inl ⟨A \ L, Finset.sdiff_subset, ?_, U,V,hnd,hEq.symm ▸ hU,hasCap4_mono hp.bound hV,?_⟩
  · have h : A ⊆ A \ L ∪ L := by
      intro γ hγ
      by_cases h : γ ∈ L
      · exact mem_union.mpr (Or.inr h)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hγ,h⟩))
    exact ((card_le_card h).trans (card_union_le _ _)).trans (Nat.add_le_add_left hb _)
  intro γ hγ hj
  obtain ⟨hA,hL⟩ := Finset.mem_sdiff.mp hγ
  rcases hvan γ hA hj with ⟨q,hq,hj⟩|h
  · exact (hL (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hA,hj⟩⟩)).elim
  · exact h

lemma scoped_menu_settled (b : ScopedCarrier M F W A D) (hp : Terminal D p)
    (hwide : StandardPlainWindow W)
    (ho : handled (decide (2600 < W.hi)) M.overhead.toNat (exactClass4 p)) :
    ScopedSettled M F A W p := by
  have hEq : scopedPlainCeiling (xPlan W) = priceCap (decide (2600 < W.hi)) := by
    have hscope : StandardPlainWindow (xPlan W) := hwide
    by_cases hw : W.hi ≤ 2600
    · simp [scopedPlainCeiling, show (xPlan W).hi ≤ 2600 from hw, priceCap, not_lt_of_ge hw]
    · simp [scopedPlainCeiling, show ¬(xPlan W).hi ≤ 2600 from hw, priceCap, lt_of_not_ge hw,
        highPlainCeiling_standard hscope]
  apply scoped_menu_settled_with b hp
  rw [hEq]
  exact Or.inl (Or.inl ho)

lemma scoped_paid_settled (b : ScopedCarrier M F W A D) {k : ℕ} (h : scopedFeasible W e k)
    (hloss : leClass4 e.loss (exactClass4 p))
    (hcnt : (locus A (kernels M F) p).card ≤ k) : ScopedSettled M F A W p := by
  obtain ⟨ss,h1,h2,h3,h4⟩ := b.paid h
  exact Or.inr ⟨e,hloss,ss,h1,h2,h3,(Nat.add_le_add_left hcnt _).trans h4⟩


end
end Koala7039
