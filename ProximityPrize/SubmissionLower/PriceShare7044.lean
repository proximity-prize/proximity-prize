import ProximityPrize.SubmissionLower.Share7044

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

noncomputable local instance ringPriceShare7044 : CommRing Poly4 := inferInstance

open Koala7024.Contact
open scoped Classical
noncomputable section

open Koala7014.CascadePair.Surface (md nn md_scale md_add md_rays swap md_mono)

namespace Surface

private lemma share44 {w q d f c b : ℚ} (h1 : w ≤ 1) (hd : 0 ≤ d)
    (hc : b*d ≤ c) (hh : w*(q+b) ≤ f+b) :
    w*(c+q*d) ≤ c + f*d := by
  have h2 := mul_le_mul_of_nonneg_right hh hd
  have h3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hc)
  linarith only [h2,h3]

private lemma evaluate44 {w q b f h u v β t j e m n p c : ℚ}
    (h0 : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hc : 0 ≤ c) (hw : 0 ≤ w) (h1 : w ≤ 1) (hh : w*(q+b) ≤ f+b) (hb : b ≤ 4/5)
    (hcov : b * (12/5*m + c/10000*n) ≤ 2*m)
    (hβ : β ≤ 12*q/5+2) (ht : t ≤ q) (hj : 3*j ≤ 768) (he : e ≤ 12*q/5+2) :
    w*(h + c/10000*(β*u + t*p*n) + (3*j*v + e*p*m)) ≤
      h + 768*v + ((12*f/5+2)*p)*m + ((12*f/5+2)*c/10000)*u + (f*p*c/10000)*n := by
  have hb' : b*(12/5) ≤ 2 := by linarith
  have hw1 := share44 h1 (by norm_num : (0:ℚ) ≤ 12/5) hb' hh
  have hw2 := share44 h1 (by positivity) hcov hh
  have hw3 : w*β ≤ 12*f/5+2 := (mul_le_mul_of_nonneg_left hβ hw).trans (by linarith only [hw1])
  have hw4 : w*(e*m+t*c/10000*n) ≤ (12*f/5+2)*m+f*c/10000*n := by
    have ht' := mul_le_mul_of_nonneg_right ht (show 0 ≤ c/10000*n by positivity)
    have he' := mul_le_mul_of_nonneg_right he hm
    have hg := mul_le_mul_of_nonneg_left (add_le_add he' ht') hw
    linarith only [hw2,hg]
  have hw5 : w*(3*j) ≤ 768 := (mul_le_mul_of_nonneg_left hj hw).trans (by linarith only [h1])
  have hv' := mul_le_mul_of_nonneg_right hw5 hv
  have hm' := mul_le_mul_of_nonneg_right hw4 hp
  have hu' := mul_le_mul_of_nonneg_right hw3 (show 0 ≤ c/10000*u by positivity)
  have hh' := mul_le_mul_of_nonneg_right h1 h0
  linarith only [hv',hm',hu',hh']

lemma surface_share {k a : ℕ} {x y : Class4} {C0 C1 : Cap4} {B0 g0 B g f : ℕ}
    {S : Ideal Poly4} {w : ℚ} (hs : DimLE4 S 2) (hc : Chamber4 C1)
    (hg : 1 ≤ g) (hr : room B0 g0 B) (ha : a ≤ 80) (hcov : covered a k x y C0 B0 g0 C1 = true)
    (hw : 0 ≤ w) (h1 : w ≤ 1) (hf : w*(floorV B g + shift a) ≤ (f:ℚ) + shift a) :
    w * rawNew k x y C0 B0 C1 B g S ≤ surface44 k x y C0 B0 C1 f S := by
  let L0 := pairL0 x.1 y.1 C0
  let L1 := pairL0 x.1 y.1 C1
  let R := (C1,25000)
  let A := (C0,B0*(p7000+1))
  let z := md S J0Class4 A + md S UClass4 A +
    (md S J0Class4 R + md S UClass4 R +
    (Kcost1 T7014 k L1 : ℚ)/10000*md S (L1,0) R)
  have hz : 0 ≤ z := add_nonneg (add_nonneg (nn hs _ _) (nn hs _ _))
    (add_nonneg (add_nonneg (nn hs _ _) (nn hs _ _)) (mul_nonneg (by positivity) (nn hs _ _)))
  have hd : shift a ≤ 4/5 := by
    unfold shift
    have ha' : (a:ℚ) ≤ 80 := by exact_mod_cast ha
    linarith
  have hb : 3*(B:ℚ) ≤ 768 := by
    have hb' : (B:ℚ) ≤ 256 := by exact_mod_cast hr.2
    linarith
  obtain ⟨he,hβ,ht⟩ := eff_bound (B := B) hg
  have hn := evaluate44 hz (nn hs R (L0,0)) (nn hs R R) (nn hs UClass4 R)
    (nn hs UClass4 (L0,0)) (Nat.cast_nonneg p7000) (Nat.cast_nonneg (Kcost1 T7014 k L0))
    hw h1 hf hd (cover_le hs hc ha hcov) hβ ht hb he
  refine le_trans (le_of_eq ?_) (hn.trans_eq ?_)
  · dsimp only [rawNew,z,R,A,L0,L1]
    rw [Nat.cast_mul]
    ring
  · dsimp only [z,R,A,L0,L1,surface44]
    ring
end Surface

end
end Koala7014.CascadePair
