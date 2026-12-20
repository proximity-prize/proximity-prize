import ProximityPrize.SubmissionLower.SurfaceOrder7039
import ProximityPrize.SubmissionLower.AccountSurfaces7024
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

variable {S : Ideal Poly4} {A : Class4} {c : Cap4}

/-- Linear evaluation of the unshifted spatial part of a class on a surface. -/
def fee (S : Ideal Poly4) (c : Cap4) (A : Class4) :=
  raySum c (fun V => md S V A)

lemma fee_nn (h : DimLE4 S 2) (c : Cap4) (A : Class4) : 0 ≤ fee S c A := by
  unfold fee raySum
  have hY := nn h Y0Class4 A
  have hZ := nn h Z0Class4 A
  have hJ := nn h J0Class4 A
  have hK := nn h K0Class4 A
  positivity

lemma fee_eq (h : DimLE4 S 2) (hc : Chamber4 c) (ha : Chamber4 A.1) :
    fee S c A = md S A (c,0) := by
  rw [fee, show (fun V => md S V A) = md S A by funext V; exact swap S V A,
      md_rays h ha hc]

def penalty (B g : ℕ) : ℚ := max 1 ((2 * (B:ℚ)-2) / (g:ℚ))

lemma penalty_nn (B g : ℕ) : 0 ≤ penalty B g :=
  le_trans zero_le_one (le_max_left _ _)

def fixed (S : Ideal Poly4) (A0 R0 : Class4) (D : Class4)
    (B0 g0 K : ℕ) (L : Cap4) : ℚ :=
  md S J0Class4 A0 + md S UClass4 A0 +
    ((D.2:ℚ) * md S UClass4 A0 + fee S D.1 A0) / ((g0+1 : ℕ) : ℚ) +
    (K:ℚ)/10000 * penalty B0 g0 * fee S L R0

def weigh (S : Ideal Poly4) (A0 R0 R1 : Class4) (D : Class4)
    (B0 g0 K : ℕ) (L N : Cap4) (B g : ℕ) (β : ℚ) : ℚ :=
  fixed S A0 R0 D B0 g0 K L +
  fee S N R1 / 10000 / ((g+1:ℕ) : ℚ) +
  ((B / (g+1) : ℕ) : ℚ) * ((p7000:ℚ) * fee S N UClass4 / 10000) +
  β * ((K:ℚ) / 10000 * fee S L R1)

lemma expand (S : Ideal Poly4) (A0 R0 R1 : Class4) (D : Class4)
    (B0 g0 K : ℕ) (L N : Cap4) (B g : ℕ) (β : ℚ) :
    weigh S A0 R0 R1 D B0 g0 K L N B g β =
    md S J0Class4 A0 + md S UClass4 A0 +
      ((D.2:ℚ)*md S UClass4 A0 +
       ((D.1.1-D.1.2.1 : ℕ):ℚ)*md S Y0Class4 A0 +
       ((D.1.2.2.2-2*D.1.2.2.1 : ℕ):ℚ)*md S Z0Class4 A0 +
       ((D.1.2.2.2-D.1.2.1 : ℕ):ℚ)*md S J0Class4 A0 +
       ((D.1.2.1+D.1.2.2.1-D.1.2.2.2 : ℕ):ℚ)*md S K0Class4 A0) / ((g0+1:ℕ):ℚ) +
      (1 / 10000 : ℚ) * raySum N (fun V =>
         md S V R1 / ((g+1:ℕ):ℚ) + ((B/(g+1)*p7000:ℕ):ℚ)*md S V UClass4) +
      (K:ℚ)/10000 * (penalty B0 g0 * fee S L R0 + β * fee S L R1) := by
  unfold weigh fixed fee raySum
  rw [Nat.cast_mul]
  ring

def invoice (k : ℕ) (x y : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4)
    (B g : ℕ) (β : ℚ) (S : Ideal Poly4) : ℚ :=
  let L := pairL0 x.1 y.1 C0
  weigh S (C0,B0*(p7000+1)) (C0,B0) (C1,25000)
    (pairDcl C0 B0 g0 C1 B) B0 g0 (Kcost1 T7014 k L)
    L (pairN k x.1 y.1 C0 B0 g0 C1 B) B g β

lemma raw_eq (k : ℕ) (x y : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4)
    (B g : ℕ) (S : Ideal Poly4) :
    rawCost k x y C0 B0 g0 C1 B g S = invoice k x y C0 B0 g0 C1 B g (penalty B g) S := by
  unfold invoice
  dsimp only
  rw [expand]
  rfl

lemma cost_eq (k : ℕ) (x y : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4)
    (B g : ℕ) (S : Ideal Poly4) :
    surfaceCost k x y C0 B0 g0 C1 B g S =
      invoice k x y C0 B0 g0 C1 B g (penalty B g + 12) S := by
  unfold invoice
  dsimp only
  rw [expand]
  rfl


/-- Offsets are measured in hundredths. The test is integral. -/
def shift (a : ℕ) : ℚ := (a:ℚ) / 100

def funds (a : ℕ) (N D C0 : Cap4) (B0 g0 : ℕ) : Prop :=
  leCap4 (scaleCap4 (a*(g0+1)) N)
    (scaleCap4 1000000
      (addCap4 (scaleCap4 B0 D) (scaleCap4 ((g0+1)*(B0-1)) C0)))

instance (a : ℕ) (N D C0 : Cap4) (B0 g0 : ℕ) : Decidable (funds a N D C0 B0 g0) := by
  unfold funds leCap4
  infer_instance

lemma fund_eval (h : DimLE4 S 2) {N D C0 : Cap4}
    (hn : Chamber4 N) (hd : Chamber4 D) (hc : Chamber4 C0)
    {a B0 g0 : ℕ} (hg : funds a N D C0 B0 g0) :
    ((a:ℚ)*((g0+1:ℕ):ℚ)) * md S UClass4 (N,0) ≤
    1000000 * ((B0:ℚ) * md S UClass4 (D,0) +
      (((g0+1)*(B0-1) : ℕ):ℚ) * md S UClass4 (C0,0)) := by
  let nx := scaleClass4 (a*(g0+1)) (N,0)
  let ny := addClass4 (scaleClass4 B0 (D,0)) (scaleClass4 ((g0+1)*(B0-1)) (C0,0))
  have hx : Chamber4 nx.1 := chamber4_scale hn _
  have hv := chamber4_scale hd B0
  have hw := chamber4_scale hc ((g0+1)*(B0-1))
  have hy : Chamber4 ny.1 := chamber4_add hv hw
  have he : leClass4 nx (scaleClass4 1000000 ny) := by
    refine ⟨hg,?_⟩
    simp [nx,ny,scaleClass4,addClass4]
  have ht := md_mono (A:=UClass4) h chamber4_U hx (chamber4_scale hy _) he
  unfold nx at ht
  rw [md_scale (B:=(N,0)) h chamber4_U hn, md_scale (B:=ny) h chamber4_U hy] at ht
  unfold ny at ht
  rw [md_add h chamber4_U hv hw, md_scale (B:=(D,0)) h chamber4_U hd,
      md_scale (B:=(C0,0)) h chamber4_U hc, Nat.cast_mul] at ht
  norm_num only [Nat.cast_ofNat] at ht
  exact ht

lemma principal (h : DimLE4 S 2) {D : Class4} {C0 : Cap4} (hd : Chamber4 D.1)
    (hc : Chamber4 C0) (B0 g0 : ℕ)
    (hseed : (g0+1)*(B0-1)*p7000 ≤ D.2) :
    (p7000:ℚ)*((B0:ℚ) * md S UClass4 (D.1,0) +
      (((g0+1)*(B0-1) : ℕ):ℚ) * md S UClass4 (C0,0)) ≤
      (D.2:ℚ)*md S UClass4 (C0,B0*(p7000+1)) + fee S D.1 (C0,B0*(p7000+1)) := by
  have ha : Chamber4 (C0,B0*(p7000+1)).1 := hc
  have h1 : (B0:ℚ)*p7000*md S UClass4 (D.1,0) ≤ fee S D.1 (C0,B0*(p7000+1)) := by
    rw [fee_eq h hd ha,swap S (C0,_) (D.1,0), md_strip (A:=(D.1,0)) h hd hc,
        swap S (D.1,0) UClass4]
    refine le_add_of_nonneg_of_le (nn h _ _) (mul_le_mul_of_nonneg_right ?_ (nn h _ _))
    exact_mod_cast Nat.mul_le_mul_left B0 (Nat.le_succ _)
  have h2 : (((g0+1)*(B0-1)*p7000 : ℕ):ℚ)*md S UClass4 (C0,0) ≤
      (D.2:ℚ)*md S UClass4 (C0,B0*(p7000+1)) := by
    apply mul_le_mul (Nat.cast_le.mpr hseed) _ (nn h _ _) (by positivity)
    rw [md_strip (A:=UClass4) h chamber4_U hc (B0*(p7000+1))]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (nn h _ _))
  rw [Nat.cast_mul] at h2
  linarith only [h1,h2]

lemma fixed_ge (h : DimLE4 S 2) {D : Class4} {N C0 : Cap4} (hd : Chamber4 D.1)
    (hc : Chamber4 C0) (hn : Chamber4 N) {a B0 g0 : ℕ} (K : ℕ) (L : Cap4)
    (hseed : (g0+1)*(B0-1)*p7000 ≤ D.2) (hg : funds a N D.1 C0 B0 g0) :
    shift a * ((p7000:ℚ) * fee S N UClass4 / 10000) ≤
      fixed S (C0,B0*(p7000+1)) (C0,B0) D B0 g0 K L := by
  rw [fee_eq (A:=UClass4) h hn chamber4_U]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg (by positivity) (penalty_nn _ _))
    (fee_nn h _ _))
  apply le_add_of_nonneg_of_le (add_nonneg (nn h _ _) (nn h _ _))
  apply (le_div_iff₀ (by positivity : (0:ℚ)<((g0+1:ℕ):ℚ))).mpr
  refine le_trans ?_ (principal h hd hc B0 g0 hseed)
  have hi := mul_le_mul_of_nonneg_left (fund_eval h hn hd hc hg) (by positivity : (0:ℚ) ≤ p7000)
  unfold shift
  convert div_le_div_of_nonneg_right hi (show (0:ℚ) ≤ 1000000 by norm_num) using 1 <;> ring

end
end Koala7014.CascadePair.Surface
