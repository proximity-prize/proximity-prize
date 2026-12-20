import ProximityPrize.SubmissionLower.SurfaceBill7039
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7014.CascadePair.Surface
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

/-- Scope for reusing an earlier cut when the later certificate has a larger floor. -/
def covered (a k : ℕ) (x y : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) : Bool :=
  decide (funds a (pairN k x.1 y.1 C0 B0 g0 C1 0)
    (pairDcl C0 B0 g0 C1 0).1 C0 B0 g0)

def room (B0 g0 B : ℕ) : Prop :=
  25000 + B * p7000 ≤ (g0 + 1) * (B0 + (B0 - 1) * p7000)

instance (B0 g0 B : ℕ) : Decidable (room B0 g0 B) := by
  unfold room; infer_instance

def floorV (B g : ℕ) : ℚ := ((B/(g+1):ℕ) : ℚ)

lemma max_penalty {B g : ℕ} (hg : 1 ≤ g) :
    penalty B g ≤ 4 * floorV B g + 2 := by
  unfold penalty floorV
  have hf : B < (B/(g+1)+1)*(g+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < g+1)).mp (Nat.lt_succ_self _)
  have he : (B:ℚ)+1 ≤ (((B/(g+1):ℕ) : ℚ)+1)*((g:ℚ)+1) := by exact_mod_cast hf
  have hg' : (1:ℚ) ≤ (g:ℚ) := by exact_mod_cast hg
  apply max_le
  · have := Nat.cast_nonneg (α:=ℚ) (B/(g+1)); linarith
  · apply (div_le_iff₀ (show (0:ℚ)<(g:ℚ) by linarith)).mpr
    have hh := mul_le_mul_of_nonneg_left hg' (Nat.cast_nonneg (α:=ℚ) (B/(g+1)))
    linarith only [he,hh]

lemma ref_penalty (f : ℕ) : 4 * (f:ℚ) ≤ penalty (2*f+1) 1 := by
  apply le_trans _ (le_max_right _ _)
  push_cast
  linarith

lemma shift_penalty {w : ℚ} {a f B g : ℕ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (ha : a ≤ 300) (hg : 1 ≤ g)
    (hwf : w * (floorV B g + shift a) ≤ (f:ℚ) + shift a) :
    w * penalty B g ≤ penalty (2*f+1) 1 + 12 := by
  have hd : shift a ≤ 3 := by
    have : (a:ℚ) ≤ 300 := by exact_mod_cast ha
    unfold shift
    linarith
  have h1 := mul_le_mul_of_nonneg_left (max_penalty (B:=B) hg) hw
  have h2 := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hw')
  linarith only [hwf,h1,h2,hw,ref_penalty f]

lemma share_num {w c b d t δ f q β α : ℚ} {g : ℕ} (hg : 1 ≤ g)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hfunds : δ*d ≤ c) (hshift : w * (q+δ) ≤ f+δ) (hpen : w*β ≤ α) :
    w * (c + b/((g+1:ℕ):ℚ) + q*d + β*t) ≤
        c + b/((1+1:ℕ):ℚ) + f*d + α*t := by
  have hq := mul_le_mul_of_nonneg_left hfunds (sub_nonneg.mpr hw')
  have hp := mul_le_mul_of_nonneg_right hpen ht
  have hs := mul_le_mul_of_nonneg_right hshift hd
  have hu : w * (b/((g+1:ℕ):ℚ)) ≤ b/((1+1:ℕ):ℚ) := by
    refine le_trans (mul_le_of_le_one_left (by positivity) hw') ?_
    exact div_le_div_of_nonneg_left hb (by positivity) (Nat.cast_le.mpr (Nat.add_le_add_right hg _))
  linarith only [hq,hp,hs,hu]

lemma seed_same {C0 C1 : Cap4} {B0 g0 B : ℕ} (hb : room B0 g0 B) :
    pairDcl C0 B0 g0 C1 B = pairDcl C0 B0 g0 C1 0 := by
  unfold pairDcl
  dsimp only
  have hz : room B0 g0 0 := by
    unfold room at hb ⊢
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right p7000 (Nat.zero_le B)) _) hb
  rw [max_eq_left hb,max_eq_left hz]

lemma surface_share {k a : ℕ} {x y : Class4} {C0 C1 : Cap4} {B0 g0 B g f : ℕ}
    {w : ℚ} {S : Ideal Poly4} (h : DimLE4 S 2)
    (hc : Chamber4 C0) (hc' : Chamber4 C1) (hg : 1 ≤ g)
    (hroom : room B0 g0 B) (hr : room B0 g0 (2*f+1))
    (ha : a ≤ 300) (hcov : covered a k x y C0 B0 g0 C1 = true)
    (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hwf : w * (floorV B g + shift a) ≤ (f:ℚ) + shift a) :
    w * rawCost k x y C0 B0 g0 C1 B g S ≤ surfaceCost k x y C0 B0 g0 C1 (2*f+1) 1 S := by
  let D := pairDcl C0 B0 g0 C1 0
  let N := pairN k x.1 y.1 C0 B0 g0 C1 0
  have hd : Chamber4 D.1 := chamber4_max (chamber4_scale hc _) hc'
  have hn : Chamber4 N := chamber4_env4 _ _ _ _
  have he : (g0+1)*(B0-1)*p7000 ≤ D.2 := by
    apply le_trans _ (le_max_left _ _)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have ht : funds a N D.1 C0 B0 g0 := of_decide_eq_true hcov
  have hf := fixed_ge h hd hc hn (Kcost1 T7014 k (pairL0 x.1 y.1 C0)) (pairL0 x.1 y.1 C0) he ht
  rw [raw_eq,cost_eq]
  unfold invoice
  dsimp only
  rw [seed_same hroom,seed_same hr]
  unfold weigh
  rw [show (2*f+1)/(1+1) = f by omega]
  exact share_num hg hw hw' (div_nonneg (fee_nn h _ _) (by norm_num))
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (fee_nn h _ _)) (by norm_num))
    (mul_nonneg (by positivity) (fee_nn h _ _)) hf hwf (shift_penalty hw hw' ha hg hwf)

end
end Koala7014.CascadePair.Surface
