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

structure Funding (W : WindowCert) : Prop where
  separated : W.hi ≤ 2600 ∨ 2601 ≤ W.lo
  lowTwo : W.lo ≤ 2600 → 2031 ≤ W.hi → feasible W .four 52500000000000000
  lowThree : W.lo ≤ 2600 → 2031 ≤ W.hi → feasible W (.custom 7 2 3) 67700000000000000
  midSmall : W.lo ≤ 2900 → 2601 ≤ W.hi → feasible W .small 31200000000000000
  midLarge : W.lo ≤ 2900 → 2601 ≤ W.hi → feasible W .six 41000000000000000
  midThree : W.lo ≤ 2900 → 2601 ≤ W.hi → feasible W (.custom 8 2 3) 55500000000000000
  endSmall : W.lo ≤ 3349 → 2901 ≤ W.hi → feasible W .small 22000000000000000
  endFive : W.lo ≤ 3349 → 2901 ≤ W.hi → feasible W .wide 28100000000000000
  endSeven : W.lo ≤ 3349 → 2901 ≤ W.hi → feasible W .large 30900000000000000
  endEight : W.lo ≤ 3000 → 2901 ≤ W.hi → feasible W (.custom 8 1 2) 33170000000000000
  lateEight : W.lo ≤ 3349 → 3001 ≤ W.hi → feasible W (.custom 8 1 2) 32400000000000000
  endShort : W.lo ≤ 3349 → 2901 ≤ W.hi → feasible W (.custom 7 2 3) 37090000000000000
  endSix : W.lo ≤ 3349 → 3201 ≤ W.hi → feasible W (.custom 6 2 3) 37090000000000000
  endNine : W.lo ≤ 3000 → 2901 ≤ W.hi → feasible W (.custom 9 2 3) 41060000000000000
  lateNine : W.lo ≤ 3349 → 3001 ≤ W.hi → feasible W (.custom 9 2 3) 39820000000000000
  endLong : W.lo ≤ 3349 → 3201 ≤ W.hi → feasible W (.custom 10 2 3) 42950000000000000

variable {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {A : Finset K} {W : WindowCert} {e : Reserve} {p : Poly4}
    {D : Donors (xPlan W) A (kernels M F)}

def priceCap (b : Bool) : Ceiling :=
  if b then (384,129,62,4200000) else (323,109,54,4200000)

def handled (b : Bool) (m : ℕ) (x : Class4) :=
  Quote b m x.1.1 x.1.2.2.2 x.1.2.2.1 (priceCap b)

lemma menu_settled_with (b : Carrier M F W A D) (hp : Terminal D p)
    (hwide : StandardPlainWindow W)
    (ho : MenuQuote (xPlan W) M.overhead.toNat (exactClass4 p) (priceCap (decide (2600 < W.hi)))) :
    Settled M F A W p := by
  obtain ⟨Vs,U,V,hc,hv,hnd,hU,hV,hvan⟩ := b.menu p hp _ ho
  have hb : (Vs.biUnion (locus A (kernels M F))).card ≤ 50000000000 := by
    by_cases ht : bonus (exactClass4 p) 5
    · rw [if_pos ht] at hc
      exact (extra_values b.init.oracle hp (ht.2.2.trans (by decide)) Vs hc hv).trans (by decide)
    · rw [if_neg ht] at hc
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)]
      simp
  have hEq : Reserve.plain.bank (xPlan W) = bankCap (priceCap (decide (2600 < W.hi))) := by
    by_cases hw : W.hi ≤ 2600
    · simp [Reserve.bank,xPlan,hw,priceCap,not_lt_of_ge hw]
    · have hscope : StandardPlainWindow (xPlan W) := hwide
      simp [Reserve.bank, show ¬(xPlan W).hi ≤ 2600 from hw, priceCap, lt_of_not_ge hw,
        highPlainCeiling_standard hscope]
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

lemma menu_settled (b : Carrier M F W A D) (hp : Terminal D p)
    (hwide : StandardPlainWindow W)
    (ho : handled (decide (2600 < W.hi)) M.overhead.toNat (exactClass4 p)) :
    Settled M F A W p :=
  menu_settled_with b hp hwide (Or.inl ho)

lemma paid_settled (b : Carrier M F W A D) {k : ℕ} (h : feasible W e k)
    (hloss : leClass4 e.loss (exactClass4 p))
    (hcnt : (locus A (kernels M F) p).card ≤ k) : Settled M F A W p := by
  obtain ⟨ss,h1,h2,h3,h4⟩ := b.paid h
  exact Or.inr ⟨e,hloss,ss,h1,h2,h3,(Nat.add_le_add_left hcnt _).trans h4⟩


end
end Koala7039
