import ProximityPrize.SubmissionLower.Mark7044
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

noncomputable local instance ringPrice7044 : CommRing Poly4 := inferInstance

open Koala7024.Contact
open scoped Classical
noncomputable section

open Koala7014.CascadePair.Surface (md nn md_scale md_add md_rays swap md_mono)

def surface44 (k : ℕ) (xb yb : Class4) (C0 : Cap4) (B0 : ℕ) (C1 : Cap4)
    (f : ℕ) (S : Ideal Poly4) : ℚ :=
  md S J0Class4 (C0,B0*(p7000+1)) +
    md S UClass4 (C0,B0*(p7000+1)) +
    md S J0Class4 (C1,25000) +
    md S UClass4 (C1,25000) +
    (((Kcost1 T7014 k (pairL0 xb.1 yb.1 C1)):ℚ)/10000) * md S (pairL0 xb.1 yb.1 C1,0) (C1,25000) +
    768 * md S (C1,25000) (C1,25000) +
    ((12*(f:ℚ)/5+2)*p7000) * md S UClass4 (C1,25000) +
    ((12*(f:ℚ)/5+2)*((Kcost1 T7014 k (pairL0 xb.1 yb.1 C0)):ℚ)/10000) * md S (C1,25000) (pairL0 xb.1 yb.1 C0,0) +
    ((f:ℚ)*p7000*(Kcost1 T7014 k (pairL0 xb.1 yb.1 C0))/10000) * md S UClass4 (pairL0 xb.1 yb.1 C0,0)

def price44 (k : ℕ) (x y xb yb : Class4) (C0 : Cap4) (B0 : ℕ) (C1 : Cap4) (f : ℕ) : ℚ :=
  (I4 x y J0Class4 J0Class4 : ℚ) +
    (I4 x y J0Class4 Y0Class4 : ℚ) +
    (p7000:ℚ) * (I4 x y J0Class4 UClass4 : ℚ) +
    (Cstat k:ℚ) * (I4 x y UClass4 (xb.1,0) : ℚ) +
    (I4 x y J0Class4 (C0,B0*(p7000+1)) : ℚ) +
    (I4 x y UClass4 (C0,B0*(p7000+1)) : ℚ) +
    (I4 x y J0Class4 (C1,25000) : ℚ) +
    (I4 x y UClass4 (C1,25000) : ℚ) +
    (((Kcost1 T7014 k (pairL0 xb.1 yb.1 C1)):ℚ)/10000) * (I4 x y (pairL0 xb.1 yb.1 C1,0) (C1,25000) : ℚ) +
    768 * (I4 x y (C1,25000) (C1,25000) : ℚ) +
    ((12*(f:ℚ)/5+2)*p7000) * (I4 x y UClass4 (C1,25000) : ℚ) +
    ((12*(f:ℚ)/5+2)*((Kcost1 T7014 k (pairL0 xb.1 yb.1 C0)):ℚ)/10000) * (I4 x y (C1,25000) (pairL0 xb.1 yb.1 C0,0) : ℚ) +
    ((f:ℚ)*p7000*(Kcost1 T7014 k (pairL0 xb.1 yb.1 C0))/10000) * (I4 x y UClass4 (pairL0 xb.1 yb.1 C0,0) : ℚ)

def numerator44 (k : ℕ) (x y xb yb : Class4) (C0 : Cap4) (B0 : ℕ) (C1 : Cap4) (f : ℕ) : ℤ :=
  ((50000 : ℕ) : ℤ) * I4 x y J0Class4 J0Class4 +
    ((50000 : ℕ) : ℤ) * I4 x y J0Class4 Y0Class4 +
    ((50000*p7000 : ℕ) : ℤ) * I4 x y J0Class4 UClass4 +
    ((50000*Cstat k : ℕ) : ℤ) * I4 x y UClass4 (xb.1,0) +
    ((50000 : ℕ) : ℤ) * I4 x y J0Class4 (C0,B0*(p7000+1)) +
    ((50000 : ℕ) : ℤ) * I4 x y UClass4 (C0,B0*(p7000+1)) +
    ((50000 : ℕ) : ℤ) * I4 x y J0Class4 (C1,25000) +
    ((50000 : ℕ) : ℤ) * I4 x y UClass4 (C1,25000) +
    ((5*(Kcost1 T7014 k (pairL0 xb.1 yb.1 C1)) : ℕ) : ℤ) * I4 x y (pairL0 xb.1 yb.1 C1,0) (C1,25000) +
    ((38400000 : ℕ) : ℤ) * I4 x y (C1,25000) (C1,25000) +
    (((12*f+10)*10000*p7000 : ℕ) : ℤ) * I4 x y UClass4 (C1,25000) +
    (((12*f+10)*(Kcost1 T7014 k (pairL0 xb.1 yb.1 C0)) : ℕ) : ℤ) * I4 x y (C1,25000) (pairL0 xb.1 yb.1 C0,0) +
    ((5*f*p7000*(Kcost1 T7014 k (pairL0 xb.1 yb.1 C0)) : ℕ) : ℤ) * I4 x y UClass4 (pairL0 xb.1 yb.1 C0,0)

def rates44 (k : ℕ) (xb yb : Class4) (C0 : Cap4) (B0 : ℕ) (C1 : Cap4) (f : ℕ) (i : Fin 5) : ℕ :=
  (ceilDivInt (numerator44 k (eAxis i) yb xb yb C0 B0 C1 f) 50000).toNat

variable {k : ℕ} {x y xb yb : Class4} {C0 C1 : Cap4} {B0 f : ℕ}

lemma price44_mono (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hyb : Chamber4 yb.1)
    (hxb : Chamber4 xb.1) (hC0 : Chamber4 C0) (hC1 : Chamber4 C1) (hle : leClass4 y yb) :
    price44 k x y xb yb C0 B0 C1 f ≤ price44 k x yb xb yb C0 B0 C1 f := by
  have hL0 : Chamber4 (pairL0 xb.1 yb.1 C0) := chamber4_env4 _ _ _ _
  have hL1 : Chamber4 (pairL0 xb.1 yb.1 C1) := chamber4_env4 _ _ _ _
  have hm : ∀ U V : Class4, Chamber4 U.1 → Chamber4 V.1 →
      (I4 x y U V : ℚ) ≤ (I4 x yb U V : ℚ) := by
    intro U V hU hV
    exact_mod_cast I4_mono hx hy hyb hU hU hV (leClass4_refl x) hle (leClass4_refl U) (leClass4_refl V)
  unfold price44
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hm J0Class4 J0Class4 chamber4_J0 chamber4_J0)
      (hm J0Class4 Y0Class4 chamber4_J0 chamber4_Y0))
      (mul_le_mul_of_nonneg_left (hm J0Class4 UClass4 chamber4_J0 chamber4_U) (by positivity)))
      (mul_le_mul_of_nonneg_left (hm UClass4 (xb.1,0) chamber4_U hxb) (by positivity)))
      (hm J0Class4 (C0,B0*(p7000+1)) chamber4_J0 hC0))
      (hm UClass4 (C0,B0*(p7000+1)) chamber4_U hC0))
      (hm J0Class4 (C1,25000) chamber4_J0 hC1))
      (hm UClass4 (C1,25000) chamber4_U hC1))
      (mul_le_mul_of_nonneg_left (hm (pairL0 xb.1 yb.1 C1,0) (C1,25000) hL1 hC1) (by positivity)))
      (mul_le_mul_of_nonneg_left (hm (C1,25000) (C1,25000) hC1 hC1) (by positivity)))
      (mul_le_mul_of_nonneg_left (hm UClass4 (C1,25000) chamber4_U hC1) (by positivity)))
      (mul_le_mul_of_nonneg_left (hm (C1,25000) (pairL0 xb.1 yb.1 C0,0) hC1 hL0) (by positivity)))
      (mul_le_mul_of_nonneg_left (hm UClass4 (pairL0 xb.1 yb.1 C0,0) chamber4_U hL0) (by positivity)))

lemma sum_price44 {ι : Type*} (T : Finset ι) (idx : ι → Ideal Poly4)
    (k : ℕ) (x y xb yb : Class4) {C0 C1 : Cap4} (B0 f : ℕ)
    (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    (hsum : ∀ A B : Class4, Chamber4 A.1 → Chamber4 B.1 →
      ∑ a ∈ T, md (idx a) A B ≤ (I4 x y A B : ℚ)) :
    specialCost k x y xb + (∑ a ∈ T, surface44 k xb yb C0 B0 C1 f (idx a)) ≤
      price44 k x y xb yb C0 B0 C1 f := by
  have hL0 : Chamber4 (pairL0 xb.1 yb.1 C0) := chamber4_env4 _ _ _ _
  have hL1 : Chamber4 (pairL0 xb.1 yb.1 C1) := chamber4_env4 _ _ _ _
  unfold surface44
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hsum J0Class4 (C0,B0*(p7000+1)) chamber4_J0 hC0)
      (hsum UClass4 (C0,B0*(p7000+1)) chamber4_U hC0))
      (hsum J0Class4 (C1,25000) chamber4_J0 hC1))
      (hsum UClass4 (C1,25000) chamber4_U hC1))
      (mul_le_mul_of_nonneg_left (hsum (pairL0 xb.1 yb.1 C1,0) (C1,25000) hL1 hC1) (by positivity)))
      (mul_le_mul_of_nonneg_left (hsum (C1,25000) (C1,25000) hC1 hC1) (by positivity)))
      (mul_le_mul_of_nonneg_left (hsum UClass4 (C1,25000) chamber4_U hC1) (by positivity)))
      (mul_le_mul_of_nonneg_left (hsum (C1,25000) (pairL0 xb.1 yb.1 C0,0) hC1 hL0) (by positivity)))
      (mul_le_mul_of_nonneg_left (hsum UClass4 (pairL0 xb.1 yb.1 C0,0) chamber4_U hL0) (by positivity)))).trans_eq ?_
  unfold specialCost price44
  ring

lemma price44_eq : price44 k x y xb yb C0 B0 C1 f =
    (numerator44 k x y xb yb C0 B0 C1 f : ℚ) / (50000 : ℕ) := by
  unfold price44 numerator44
  push_cast
  ring

lemma price44_le_rates :
    price44 k x yb xb yb C0 B0 C1 f ≤ ∑ i : Fin 5,
      (rates44 k xb yb C0 B0 C1 f i : ℚ) * (coord5 x i : ℚ) := by
  have hi : ∀ U V : Class4, (I4 x yb U V : ℚ) =
      ∑ i : Fin 5, (I4 (eAxis i) yb U V : ℚ) * (coord5 x i : ℚ) := by
    intro U V
    rw [I4_decomp_left]
    simp [Fin.sum_univ_succ,coord5]
    <;> ring
  have he : price44 k x yb xb yb C0 B0 C1 f = ∑ i : Fin 5,
      price44 k (eAxis i) yb xb yb C0 B0 C1 f * (coord5 x i : ℚ) := by
    unfold price44
    simp only [hi,add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  rw [he]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [price44_eq]
  refine (div_le_ceilDivInt _ (by decide : 0 < (50000:ℕ))).trans ?_
  unfold rates44
  exact_mod_cast Int.self_le_toNat _

end
end Koala7014.CascadePair
