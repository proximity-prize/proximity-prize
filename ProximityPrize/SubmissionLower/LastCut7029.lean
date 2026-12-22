import ProximityPrize.SubmissionLower.WeightedBezout7024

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

noncomputable local instance lastCutCommRing : CommRing Poly4 := inferInstance


open scoped Classical
noncomputable section

def CutOn {u del} (M : P1.ModelAt 35503 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (A : Finset K) (C : Cap4) (B g : ℕ) (S : Ideal Poly4) : Prop :=
  ∃ H : Poly5,
    H.natDegree ≤ B ∧ (∀ j, HasCap4 (H.coeff j) (C, 25000)) ∧
    (∃ j, H.coeff j ∉ S) ∧ ∀ γ ∈ A, S ≤ pointKer4 (jetPoint M F γ) →
      ∀ i ≤ g, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv i H)) = 0

/-- On every residual surface we can choose a proper last cut. Only
the marks on this surface have to satisfy its jet conditions. -/
def LastCut {u del} (M : P1.ModelAt 35503 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (A : Finset K) (C : Cap4) (B g : ℕ) : Prop :=
  ∀ S : Ideal Poly4, IsResidualSurf S → ∃ H : Poly5,
    H.natDegree ≤ B ∧ (∀ j, HasCap4 (H.coeff j) (C, 25000)) ∧
    (∃ j, H.coeff j ∉ S) ∧ ∀ γ ∈ A, S ≤ pointKer4 (jetPoint M F γ) →
      ∀ i ≤ g, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv i H)) = 0

variable {u del} {M : P1.ModelAt 35503 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7000 M Γ} {A A' : Finset K} {C : Cap4} {B g : ℕ}

lemma LastCut.subset (h : LastCut M F A C B g) (hsub : A' ⊆ A) :
    LastCut M F A' C B g := by
  intro S hs
  obtain ⟨H,hd,hc,hn,hv⟩ := h S hs
  exact ⟨H,hd,hc,hn,fun γ hγ => hv γ (hsub hγ)⟩

/-- The asymmetric construction uses a coefficient that survives at
a single incident mark. All its seed derivatives through n have the
same vanishing in the other variable on the whole set. -/
lemma lastCut_of_coefficient {n : ℕ} {H : Poly5} {j : ℕ}
    (hd : H.natDegree ≤ B) (hc : ∀ a, HasCap4 (H.coeff a) (C,25000))
    (hvan : ∀ γ ∈ A, ∀ i ≤ n, ∀ k ≤ g, MvPolynomial.eval (jetPoint M F γ)
      (specFrob (Polynomial.hasseDeriv k (hasseZ5 i H))) = 0)
    (hnz : ∀ γ ∈ A, ∃ i ≤ n, MvPolynomial.eval (jetPoint M F γ) (hasseZ4 i (H.coeff j)) ≠ 0) :
    LastCut M F A C B g := by
  intro S hS
  by_cases h : ∃ γ ∈ A, S ≤ pointKer4 (jetPoint M F γ)
  · obtain ⟨γ,hγ,hs⟩ := h
    obtain ⟨i,hi,hn⟩ := hnz γ hγ
    refine ⟨hasseZ5 i H,?_,?_,⟨j,?_⟩,fun β hb _ => hvan β hb i hi⟩
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun a ha => ?_
      rw [Koala7000.FloorBeforeFrob.coeff_hasseZ5, Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt ha), map_zero]
    · intro a
      rw [Koala7000.FloorBeforeFrob.coeff_hasseZ5]
      exact hasCap4_mono (c1 := (C,25000-i)) ⟨leCap4_refl _,Nat.sub_le _ _⟩ (Koala7000.FloorBeforeFrob.hasCap4_hasseZ4 i (hc a))
    · rw [Koala7000.FloorBeforeFrob.coeff_hasseZ5]
      exact fun hm => hn (RingHom.mem_ker.mp (hs hm))
  · refine ⟨1, by simp,?_,⟨0,?_⟩,fun γ hγ hle => (h ⟨γ,hγ,hle⟩).elim⟩
    · intro a
      rw [Polynomial.coeff_one]
      split_ifs
      · simpa using Koala7014.Bezout4Cap.hasCap4_C (C,25000) 1
      · exact Koala7014.Bezout4Cap.hasCap4_zero _
    · rw [Polynomial.coeff_one_zero]
      exact fun hm => hS.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem S hm isUnit_one)

lemma lastCut_of_symmetric {H : Poly5}
    (hsub : A ⊆ Γ) (hB : B ≤ 25000) (hne : H ≠ 0)
    (hp : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H.coeff j))
    (hd : H.natDegree ≤ B) (hc : ∀ j, HasCap4 (H.coeff j) (C,B))
    (hv : ∀ γ ∈ A, ∀ i ≤ g, ∀ k ≤ g, MvPolynomial.eval (jetPoint M F γ)
      (specFrob (Polynomial.hasseDeriv k (hasseZ5 i H))) = 0) :
    LastCut M F A C B g := by
  intro S hS
  have hmem : S ∈ ({S} : Finset (Ideal Poly4)) := by simp
  obtain ⟨FI,FII,cI,cII,ei,eii,di,ci,dii,cii,ni,_,nii⟩ :=
    select_typeI_typeII (g := g) hne hp hd hc {S} (by simpa using hS)
  by_cases hI : IsTypeI H g S
  · refine ⟨FI,di,fun j => hasCap4_mono (c1 := (C,B)) ⟨leCap4_refl _,hB⟩ (ci j),ni S hmem hI,?_⟩
    intro γ hγ _ r hr
    rw [ei, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hasseDeriv_C_mul_poly5, map_mul, map_mul]
    rw [hv γ hγ i.1 (Nat.le_of_lt_succ i.2) r hr, mul_zero]
  · refine ⟨FII,dii,fun j => hasCap4_mono (c1 := (C,0)) ⟨leCap4_refl _,Nat.zero_le _⟩ (cii j),nii S hmem hI,?_⟩
    intro γ hγ honS r hr
    rw [eii, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hasseDeriv_C_mul_poly5, hasseDeriv_swapZVConj, map_mul, map_mul]
    have hmem : hasseZ4 r (H.coeff j.1) ∈ S := by
      by_contra hnot; exact hI ⟨r, hr, j.1, hnot⟩
    have h0 : MvPolynomial.eval (jetPoint M F γ) (hasseZ4 r (H.coeff j.1)) = 0 :=
      RingHom.mem_ker.mp (honS hmem)
    have hev := aeval_jetPoint_specFrob_swapZVConj M F (hsub hγ) (hasseZ4 r (H.coeff j.1))
    change MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cII j))))) *
        MvPolynomial.eval (jetPoint M F γ) (specFrob (swapZVConj (hasseZ4 r (H.coeff j.1)))) = 0
    change MvPolynomial.eval (jetPoint M F γ) (specFrob (swapZVConj (hasseZ4 r (H.coeff j.1)))) = _ at hev
    rw [hev, show MvPolynomial.aeval (jetPoint M F γ) (hasseZ4 r (H.coeff j.1)) = 0 from h0, map_zero, mul_zero]

end
end Koala7014.CascadePair
