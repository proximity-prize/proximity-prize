import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-! The fixed last coordinate of the partner absorbs the linear
contribution from the surfaces carrying the exceptional coefficient. -/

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
  hasCap4_specFrob curveFull_iff_forall_hasseDeriv_mem surface_cycle_mult_gen surface_25V_exc_gen surface_26F_good_gen
  curve_nonfull_count)
open scoped Polynomial BigOperators Pointwise

noncomputable local instance : CommRing Poly4 := inferInstance

open Koala7014.ReverseCheck (earlyMatrix22)

private lemma absorb_linear22 (a : Fin 5 → ℤ) (n : ℤ) (y : Class4)
    (A : ℕ) (hy : 0 < y.2) (heq : y.2 = A) :
    (∑ j : Fin 5, (a j : ℚ) * (coord5 y j : ℚ)) + (n : ℚ) ≤
      ((∑ j : Fin 5, (a j + if j = 4 then ceilDivInt n A else 0) * (coord5 y j : ℤ) : ℤ) : ℚ) := by
  subst A
  have hn := (div_le_iff₀ (by exact_mod_cast hy : (0 : ℚ) < (y.2 : ℚ))).mp (div_le_ceilDivInt n hy)
  simp only [Fin.sum_univ_five, coord5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  linarith

theorem cascade_pair_bound_E {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1058 ≤ M.overhead) (hhi : M.overhead ≤ 3600)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    {C0 C1 : Cap4} {B0 g0 B1 g1 Az BX : ℕ} (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    {H0' H1' : Poly5} (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (C0, B0))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH1'_deg : H1'.natDegree ≤ B1) (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (C1, B1))
    {Q : Poly5} {jQ : ℕ} {q : Class4} (hq : Chamber4 q.1)
    (hQndvd : ¬ P1 ∣ Q.coeff jQ) (hQcoeff : HasCap4 (Q.coeff jQ) q)
    (hQdeg : Q.natDegree ≤ BX) (hQcap : ∀ j, HasCap4 (Q.coeff j) (C1, Az))
    (hBX : BX ≤ B1) (hAz : B1 ≤ Az)
    (hypos : 0 < y.2) (hy_eq : y.2 = ybar.2)
    (hguards : pairGuardsIBool k xbar ybar C0 B0 g0 C1 B1 g1 Az = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g1, ∀ r1 ≤ g1,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0)
    (hvanQ : ∀ γ ∈ Γ_pair, ∀ r1 ≤ g1,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 Q)) = 0) :
    (Γ_pair.card : ℚ) ≤ ∑ i : Fin 5,
      ((∑ j : Fin 5, earlyMatrix22 k xbar ybar q C0 B0 g0 C1 B1 g1 Az BX i j *
        (coord5 y j : ℤ) : ℤ) : ℚ) * (coord5 x i : ℚ) := by
  have h := cascade_pair_bound_EQ M F hlo hhi Dpole hres h22J hk hx hy hxbar hybar hle_x hle_y
    hP1_irr hndvd hP1_cap hP2_cap hC0 hC1 hH0'_ne hH1'_ne hH0'_prim hH0'_deg hH0'_cap
    hH1'_prim hH1'_deg hH1'_cap hq hQndvd hQcoeff hQdeg hQcap hBX hAz
    hguards hsub hvan1 hvan2 hvanH0 hvanH1 hvanQ
  unfold pairGuardsIBool at hguards
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hg1⟩, hB0⟩, _⟩, hB1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hh := pairCostEQ_le_matInt (k := k) (x := x) (y := y) (xbar := xbar) (ybar := ybar)
    (C0 := C0) (C1 := C1) (Az := Az) (BX := BX) (le_max_right g0 1) hg1 hB0 hB1
  have he := extraCostEQ_le_rates k x q xbar ybar C0 B0 g0 C1 B1 g1 Az BX
  refine (h.trans (add_le_add hh he)).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (absorb_linear22 _ _ y ybar.2 hypos hy_eq) (Nat.cast_nonneg _)

end Koala7014.CascadePair
