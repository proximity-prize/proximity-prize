import ProximityPrize.SubmissionLower.Price7044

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

noncomputable local instance ringShare7044 : CommRing Poly4 := inferInstance

open Koala7024.Contact
open scoped Classical
noncomputable section

open Koala7014.CascadePair.Surface (md nn md_scale md_add md_rays swap md_mono)

namespace Surface
def shift (a : ℕ) : ℚ := (a:ℚ) / 100

def room (B0 _g0 B : ℕ) : Prop := B0 ≤ B ∧ B ≤ 256
instance (B0 g0 B : ℕ) : Decidable (room B0 g0 B) := by unfold room; infer_instance

def eff (B g : ℕ) : ℕ := max (B/(g+1)) ((10*(B-g)+12*g-1)/(12*g))
def floorV (B g : ℕ) : ℚ := (eff B g : ℚ)

lemma eff_bound {B g : ℕ} (hg : 1 ≤ g) :
    2*(B:ℚ)/g ≤ 12*floorV B g/5 + 2 ∧
      coeffFull B g ≤ 12*floorV B g/5 + 2 ∧ ((B/(g+1):ℕ):ℚ) ≤ floorV B g := by
  have hgp : 0 < (g:ℚ) := by exact_mod_cast hg
  have hh : (10*(B-g)+12*g-1)/(12*g) < eff B g + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  have hm := (Nat.div_lt_iff_lt_mul (by omega : 0 < 12*g)).mp hh
  rw [Nat.add_mul, one_mul] at hm
  have hn : 10 * B ≤ eff B g * (12*g) + 10*g := by omega
  have hq : 10 * (B:ℚ) ≤ (eff B g:ℚ) * (12*g) + 10*g := by exact_mod_cast hn
  have h0 : 2 * (B:ℚ) / g ≤ 12*floorV B g/5 + 2 := by
    rw [div_le_iff₀ hgp,floorV]
    linarith
  refine ⟨h0,?_,Nat.cast_le.mpr (le_max_left _ _)⟩
  unfold coeffFull
  have hpos : 0 ≤ floorV B g := Nat.cast_nonneg _
  have hgp' : 1 ≤ ((g+1:ℕ):ℚ) := by exact_mod_cast (show 1 ≤ g + 1 by omega)
  rw [← max_add_add_right]
  refine max_le ?_ ?_
  · have hh' := (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) hgp')
    linarith
  · have hl := one_div_le_one_div_of_le hgp (show (g:ℚ) ≤ ((g+1:ℕ):ℚ) by push_cast; linarith)
    rw [sub_div]
    have hp : 0 ≤ 1/(g:ℚ) := by positivity
    simp only [div_eq_mul_inv] at hl hp h0 ⊢
    linarith only [hl,hp,h0]

def covered (a k : ℕ) (x y : Class4) (C0 : Cap4) (_B0 _g0 : ℕ) (C1 : Cap4) : Bool :=
  let L0 := pairL0 x.1 y.1 C0
  let c := Kcost1 T7014 k L0
  let test (u v : ℕ) := decide (a*(120000*u + 5*c*v) ≤ 10000000*u)
  test C1.1 L0.1 && test C1.2.1 L0.2.1 && test C1.2.2.1 L0.2.2.1 && test C1.2.2.2 L0.2.2.2

lemma cover_le {S : Ideal Poly4} (hs : DimLE4 S 2) {a k : ℕ} {x y : Class4}
    {C0 C1 : Cap4} {B0 g0 : ℕ}
    (hc : Chamber4 C1) (ha : a ≤ 80) (h : covered a k x y C0 B0 g0 C1 = true) :
    let L0 := pairL0 x.1 y.1 C0
    shift a * (12/5*md S UClass4 (C1,25000) +
      (Kcost1 T7014 k L0 : ℚ)/10000*md S UClass4 (L0,0)) ≤ 2*md S UClass4 (C1,25000) := by
  let L0 := pairL0 x.1 y.1 C0
  let c := Kcost1 T7014 k L0
  let R : Class4 := (C1,25000)
  let Q : Class4 := (L0,0)
  have hq : Chamber4 Q.1 := chamber4_env4 _ _ _ _
  have hl : leClass4 (scaleClass4 a (addClass4 (scaleClass4 120000 R) (scaleClass4 (5*c) Q)))
      (scaleClass4 10000000 R) := by
    simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
    refine ⟨⟨h1,h2,h3,h4⟩,?_⟩
    simp only [scaleClass4,addClass4,R,Q,mul_zero,add_zero]
    omega
  have ht := chamber4_scale (show Chamber4 R.1 from hc) 120000
  have ht' := chamber4_scale hq (5*c)
  have hv := md_mono hs chamber4_U (chamber4_scale (chamber4_add ht ht') a)
    (chamber4_scale hc 10000000) hl
  rw [md_scale hs chamber4_U (chamber4_add ht ht'),md_add hs chamber4_U ht ht',
    md_scale hs chamber4_U hc,md_scale hs chamber4_U hq,md_scale hs chamber4_U hc] at hv
  push_cast at hv
  change shift a * (12/5*md S UClass4 R + (c:ℚ)/10000*md S UClass4 Q) ≤ 2*md S UClass4 R
  unfold shift
  linarith only [hv]

end Surface

end
end Koala7014.CascadePair
