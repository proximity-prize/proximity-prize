import ProximityPrize.SubmissionLower.Offers7039
import ProximityPrize.SubmissionLower.Rounded7039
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

open scoped Classical
open Koala7024.Contact

def unitShare : Share := ⟨fun _ => 1,fun _ => zero_le_one,fun _ => le_rfl⟩

lemma unitShare_total (B : Finset K) : unitShare.total B = B.card := by
  simp [Share.total, share_one]
where share_one (γ : K) : unitShare γ = 1 := rfl

def multAt (a f : ℕ) := 100*f+a

lemma multAt_eq (a f : ℕ) : (multAt a f : ℚ) = 100 * ((f : ℚ) + shift a) := by
  unfold multAt shift
  push_cast
  ring

def partRate (a f g : ℕ) : ℚ := multAt a f / (multAt a g : ℚ)

lemma part_bounds {a f g : ℕ} (hle : f ≤ g) (h : 0 < multAt a g) :
    0 ≤ partRate a f g ∧ partRate a f g ≤ 1 := by
  have hm : multAt a f ≤ multAt a g := by unfold multAt; omega
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),?_⟩
  rw [partRate,div_le_iff₀ (Nat.cast_pos.mpr h),one_mul]
  exact_mod_cast hm

def blend (B : Finset K) (σ : Share) {a f g : ℕ} (hle : f ≤ g)
    (h : 0 < multAt a g) : Share where
  atMark γ := if γ ∈ B then partRate a f g * σ γ else 1
  nn γ := by
    split
    · exact mul_nonneg (part_bounds hle h).1 (σ.nn γ)
    · exact zero_le_one
  bound γ := by
    split
    · exact mul_le_one₀ (part_bounds hle h).2 (σ.nn γ) (σ.bound γ)
    · exact le_rfl

lemma blend_total {A B : Finset K} (hsub : B ⊆ A) (σ : Share)
    {a f g : ℕ} (hle : f ≤ g) (h : 0 < multAt a g) :
    (blend B σ hle h).total A = (A.card : ℚ) - B.card + partRate a f g * σ.total B := by
  have hcard : (A.card : ℚ) = ((A \ B).card : ℚ) + B.card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hsub).symm
  unfold Share.total
  rw [← Finset.sum_sdiff hsub, hcard, add_sub_cancel_right, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · have he : ∀ γ ∈ A \ B, blend B σ hle h γ = 1 :=
      fun γ hγ => ite_eq_right (Finset.mem_sdiff.mp hγ).2
    rw [Finset.sum_congr rfl he]
    simp
  · exact Finset.sum_congr rfl fun γ hγ => ite_eq_left hγ

def toll (a f g cost : ℕ) : ℕ :=
  ((multAt a g - multAt a f)*cost + (multAt a g-1)) / multAt a g

lemma toll_bound {a f g cost : ℕ} (hle : f ≤ g) (h : 0 < multAt a g) :
    (1 - partRate a f g) * cost ≤ (toll a f g cost : ℚ) := by
  have hm : multAt a f ≤ multAt a g := by unfold multAt; omega
  have he : (multAt a g - multAt a f)*cost ≤ toll a f g cost * multAt a g := by
    have hv := Nat.mod_add_div ((multAt a g - multAt a f)*cost+(multAt a g-1)) (multAt a g)
    have hu := Nat.mod_lt ((multAt a g - multAt a f)*cost+(multAt a g-1)) h
    unfold toll
    rw [mul_comm _ (multAt a g)]
    omega
  have hpos : 0 < (multAt a g : ℚ) := Nat.cast_pos.mpr h
  rw [partRate, ← div_self hpos.ne', ← sub_div, div_mul_eq_mul_div, div_le_iff₀ hpos]
  rw [← Nat.cast_sub hm]
  exact_mod_cast he

variable {u del} {M : P1.ModelAt 35095 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {a f g b0 g0 b n : ℕ} {A B : Finset K} {C : Cap4} {σ : Share}

def WitnessAt (M : P1.ModelAt 35095 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (A R : Finset K) (C : Cap4) (b n : ℕ) : Prop :=
  ∀ S : Ideal Poly4, IsResidualSurf S → (∃ γ ∈ R, S ≤ pointKer4 (jetPoint M F γ)) →
     CutOn M F A C b n S

lemma blend_offer (ho : Offer M F B σ a g b0 g0 C)
    (hw : WitnessAt M F A (A \ B) C b n)
    (hb : 1 ≤ b) (hbl : b < p7000) (hn : 1 ≤ n) (hr : room b0 g0 b)
    (hd : b / (n+1) ≤ f) (hle : f ≤ g) (h : 0 < multAt a g) :
    Offer M F A (blend B σ hle h) a f b0 g0 C := by
  intro S hs
  by_cases hhit : ∃ γ ∈ A \ B, S ≤ pointKer4 (jetPoint M F γ)
  · refine ⟨b,n,1,hb,hbl,hn,hr,zero_le_one,le_rfl,?_,fun γ _ _ => (blend B σ hle h).bound γ,hw S hs hhit⟩
    rw [one_mul, floorV]
    exact add_le_add_left (Nat.cast_le.mpr hd) _
  have hmem : ∀ γ ∈ A, S ≤ pointKer4 (jetPoint M F γ) → γ ∈ B := by
    intro γ hγ hi
    exact by_contra fun hn => hhit ⟨γ,Finset.mem_sdiff.mpr ⟨hγ,hn⟩,hi⟩
  obtain ⟨r,k,w,h1,h2,h3,h4,hw0,hw1,hc,hw',H,hdeg,hcap,hproper,he⟩ := ho S hs
  have hq := part_bounds hle h
  refine ⟨r,k,partRate a f g*w,h1,h2,h3,h4,mul_nonneg hq.1 hw0,
    mul_le_one₀ hq.2 hw0 hw1,?_,?_,H,hdeg,hcap,hproper,fun γ hγ ht => he γ (hmem γ hγ ht) ht⟩
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hc hq.1).trans ?_
    change ((multAt a f : ℚ) / multAt a g) * _ ≤ _
    have hpos : (multAt a g : ℚ) ≠ 0 := (Nat.cast_pos.mpr h).ne'
    rw [div_mul_eq_mul_div,div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) hpos.symm),
      multAt_eq, multAt_eq]
    exact le_of_eq (by ring)
  · intro γ hγ ht
    have hz := hmem γ hγ ht
    change (if γ ∈ B then partRate a f g * σ γ else 1) ≤ _
    rw [ite_eq_left hz]
    exact mul_le_mul_of_nonneg_left (hw' γ hz ht) hq.1


end
end Koala7014.CascadePair.Surface
