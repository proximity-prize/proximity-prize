import ProximityPrize.SubmissionLower.PriceShare7044
import ProximityPrize.SubmissionLower.Fractional7039
import ProximityPrize.SubmissionLower.LastCut7029
set_option autoImplicit false
set_option maxHeartbeats 2400000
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


noncomputable section

open Surface Koala7024.Contact

/-- A certificate may depend on the surface. All marks incident to it are
covered by this certificate, up to the fractions assigned by the current pass. -/
def Offer {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (A : Finset K) (σ : Share)
    (a f B0 g0 : ℕ) (C : Cap4) : Prop :=
  ∀ S : Ideal Poly4, IsResidualSurf S → ∃ (B g : ℕ) (w : ℚ),
    1 ≤ B ∧ B < p7000 ∧ 1 ≤ g ∧ room B0 g0 B ∧
    0 ≤ w ∧ w ≤ 1 ∧ w * (floorV B g + shift a) ≤ (f:ℚ) + shift a ∧
    (∀ γ ∈ A, S ≤ pointKer4 (jetPoint M F γ) → σ γ ≤ w) ∧ CutOn M F A C B g S

def guards39 (k : ℕ) (x y : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (a f : ℕ) : Bool :=
  pairGuardsBool k x y C0 B0 g0 C1 (2*f+1) 1 &&
    covered a k x y C0 B0 g0 C1 && decide (a ≤ 80) && nextChecks k x y C0 C1

lemma switch_guard {k : ℕ} {x y : Class4} {C0 C1 : Cap4} {B0 g0 B g B' g' : ℕ}
    (h : pairGuardsBool k x y C0 B0 g0 C1 B g = true)
    (h1 : 1 ≤ B') (h2 : B' < p7000) (h3 : 1 ≤ g') :
    pairGuardsBool k x y C0 B0 g0 C1 B' g' = true := by
  simp only [pairGuardsBool, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l, _⟩,p⟩,q⟩,_⟩,_⟩,r⟩,s⟩,t⟩,u⟩,v⟩,w⟩,z⟩,i⟩,j⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l,h3⟩,p⟩,q⟩,h1⟩,h2⟩,r⟩,s⟩,t⟩,u⟩,v⟩,w⟩,z⟩,i⟩,j⟩

variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {A A' : Finset K} {σ : Share} {a f B0 g0 : ℕ} {C : Cap4}

lemma Offer.subset (h : Offer M F A σ a f B0 g0 C) (hsub : A' ⊆ A) :
    Offer M F A' σ a f B0 g0 C := by
  intro S hs
  obtain ⟨B,g,w,hB,hlt,hg,hr,hw,h1,hf,hm,H,hd,hc,hn,hv⟩ := h S hs
  exact ⟨B,g,w,hB,hlt,hg,hr,hw,h1,hf,fun γ hγ => hm γ (hsub hγ),H,hd,hc,hn,
    fun γ hγ => hv γ (hsub hγ)⟩

lemma Offer.price (h : Offer M F A σ a f B0 g0 C)
    {k : ℕ} {x y : Class4} {C0 : Cap4} (hc : Chamber4 C0) (hc' : Chamber4 C)
    (hgr : guards39 k x y C0 B0 g0 C a f = true)
    {S : Ideal Poly4} (hs : IsResidualSurf S) {G : Finset K} (hG : G ⊆ A)
    (hon : ∀ γ ∈ G, S ≤ pointKer4 (jetPoint M F γ))
    (ht : ∀ B g, pairGuardsBool k x y C0 B0 g0 C B g = true → nextChecks k x y C0 C = true → room B0 g0 B → CutOn M F A C B g S →
      (G.card : ℚ) ≤ rawNew k x y C0 B0 C B g S) :
    σ.total G ≤ surface44 k x y C0 B0 C f S := by
  simp only [guards39, Bool.and_eq_true, decide_eq_true_eq] at hgr
  obtain ⟨⟨⟨hpair,hcov⟩,ha⟩,hnext⟩ := hgr
  obtain ⟨B,g,w,hB,hlt,hg,hr,hw,h1,hf,hm,hcut⟩ := h S hs
  have bound := ht B g (switch_guard hpair hB hlt hg) hnext hr hcut
  exact (σ.total_le (fun γ hγ => hm γ (hG hγ) (hon γ hγ))).trans
    ((mul_le_mul_of_nonneg_left bound hw).trans
      (surface_share hs.dim2 hc' hg hr ha hcov hw h1 hf))

end
end Koala7014.CascadePair
