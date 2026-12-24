import ProximityPrize.SubmissionLower.Full7044
import ProximityPrize.SubmissionLower.FiveTotal7044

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

noncomputable local instance ringFresh7044 : CommRing Poly4 := inferInstance

open Koala7024.Contact
open scoped Classical
noncomputable section

open Koala7014.CascadePair.Surface (md nn md_scale md_add md_rays swap md_mono)

open Koala7044.Five (point_charge d4 Size)
open Koala7000.StaticDiff (natDegree_affineHilbertPolynomial_ext5_eq dimLE4_iff_hilbert_le)

lemma fresh_charge {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) {S : Ideal Poly4} (hRes : IsResidualSurf S)
    {F1 F0 : Poly5} {R : Class4} {B g : ℕ}
    (hf : specFrob F1 ∉ S) (hf₀ : specFrob F0 ∉ S)
    (hb : 0 < B) (hb' : B < p7000) (hg : 0 < g)
    (hr : Chamber4 R.1) (hF : Size F1 R B) (hF₀ : Size F0 R B)
    {G : Finset K} (hsub : G ⊆ Γ) (hbase : ∀ γ ∈ G, S ≤ pointKer4 (jetPoint M F γ))
    (hl : ∀ γ ∈ G, ∃ j, F1.coeff j ∉ pointKer4 (jetPoint M F γ))
    (hv : ∀ γ ∈ G, allOrders F1 g (pointKer4 (jetPoint M F γ)))
    (ha : ∀ γ ∈ G, specFrob F0 ∈ pointKer4 (jetPoint M F γ))
    (hx : ∀ γ ∈ G, ∀ C : Ideal Poly4, (S ⊔ Ideal.span {specFrob F0}).IsMinimalPrime C →
      C ≤ pointKer4 (jetPoint M F γ) → ¬ allOrders F1 g C) :
    (G.card : ℚ) ≤ 3*(B:ℚ)*md S R R + 2*(B:ℚ)/g*p7000*md S UClass4 R := by
  classical
  have hd : d4 S = 2 := by
    have hu := (dimLE4_iff_hilbert_le hRes.isPrime.ne_top 2).mp hRes.dim2
    have hn := mt (dimLE4_iff_hilbert_le hRes.isPrime.ne_top 1).mpr hRes.ndim1
    rw [natDegree_affineHilbertPolynomial_ext5_eq] at hu hn
    unfold d4
    omega
  have hi : Set.InjOn (jetPoint M F) (G : Set K) :=
    (jetPoint_injOn M F).mono (show (G : Set K) ⊆ (Γ : Set K) from hsub)
  have hi' := point_charge hRes.isPrime hRes.dim2 hd (F := F1) (F₀ := F0) hf hf₀ hb hb' hg
    hr hF hF₀ (G.image (jetPoint M F))
    (by rintro _ hx; obtain ⟨a,hm,rfl⟩ := Finset.mem_image.mp hx; exact hbase a hm)
    (by rintro _ hx; obtain ⟨a,hm,rfl⟩ := Finset.mem_image.mp hx; exact hl a hm)
    (by rintro _ hx; obtain ⟨a,hm,rfl⟩ := Finset.mem_image.mp hx; exact hv a hm)
    (by rintro _ hx; obtain ⟨a,hm,rfl⟩ := Finset.mem_image.mp hx; exact ha a hm)
    (by rintro _ hx'; obtain ⟨a,hm,rfl⟩ := Finset.mem_image.mp hx'; exact hx a hm)
  rw [Finset.card_image_of_injOn hi,swap S R UClass4] at hi'
  have hgp : 0 < (g : ℚ) := by positivity
  refine (mul_le_mul_iff_right₀ hgp).mp (hi'.trans_eq ?_)
  field_simp
  <;> ring

lemma list_count44 (A Zs V W H : Finset K) :
    (A.card : ℚ) ≤ (V.card : ℚ) + W.card + H.card + Zs.card +
      ((A \ Zs) \ (V ∪ W ∪ H)).card := by
  have sub : A ⊆ V ∪ W ∪ H ∪ Zs ∪ ((A \ Zs) \ (V ∪ W ∪ H)) := by
    intro x h
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have h := Finset.card_le_card sub
  have h1 := Finset.card_union_le V W
  have h2 := Finset.card_union_le (V ∪ W) H
  have h3 := Finset.card_union_le (V ∪ W ∪ H) Zs
  have h4 := Finset.card_union_le (V ∪ W ∪ H ∪ Zs) ((A \ Zs) \ (V ∪ W ∪ H))
  exact_mod_cast (show A.card ≤ V.card + W.card + H.card + Zs.card +
      ((A \ Zs) \ (V ∪ W ∪ H)).card by omega)

end
end Koala7014.CascadePair
