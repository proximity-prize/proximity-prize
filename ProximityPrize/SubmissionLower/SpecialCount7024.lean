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

noncomputable local instance : CommRing Poly4 := inferInstance

open scoped Classical
noncomputable section

/-- The special surfaces are bounded without the contact weighting. -/
def specialCost (k : ℕ) (x y xbar : Class4) : ℚ :=
  (I4 x y J0Class4 J0Class4 : ℚ) + ((I4 x y J0Class4 Y0Class4 : ℚ) +
    (p7000 : ℚ) * (I4 x y J0Class4 UClass4 : ℚ)) +
    (Cstat k : ℚ) * (I4 x y UClass4 (xbar.1, 0) : ℚ)

lemma special_surfaces {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 349 ≤ M.overhead) (hhi : M.overhead ≤ 3934)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    (hxbar_u : 1 ≤ xbar.1.2.2.1) (hxbar_lt : xbar.1.1 < p7000)
    (hg_Y0J0 : I4 xbar ybar Y0Class4 J0Class4 < (p7000 : ℤ))
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ) :
    ∃ Γ_spec : Finset K, (Γ_spec.card : ℚ) ≤ specialCost k x y xbar ∧
      ∀ γ ∈ Γ_pair \ Γ_spec, ∀ S0, (Ideal.span {P1,P2}).IsMinimalPrime S0 →
        S0 ≤ pointKer4 (jetPoint M F γ) → IsResidualSurf S0 := by
  classical
  let kM : ℕ := b7000 + M.overhead.toNat
  have hCstat_le : Cstat kM ≤ Cstat k :=
    Cstat_mono_mid (by dsimp only [kM, b7000]; omega) (by dsimp only [kM, b7000]; omega) hk
  -- Step 1: Decompose `AllMin := (Ideal.span {P1, P2}).minimalPrimesFinset` into special + residual surfaces!
  let J12 : Ideal Poly4 := Ideal.span {P1, P2}
  let AllMin : Finset (Ideal Poly4) := J12.minimalPrimesFinset
  have hAll_min : ∀ S ∈ AllMin, J12.IsMinimalPrime S := fun S hS => Ideal.mem_minimalPrimesFinset.mp hS
  have hAll_dim : ∀ S ∈ AllMin, DimLE4 S 2 ∧ ¬ DimLE4 S 1 := fun S hS =>
    minimalPrime_pair_dim2 hP1_irr hndvd (hAll_min S hS)
  let isVert (S : Ideal Poly4) : Prop :=
    ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 3) f ∈ S
  let isAlgY (S : Ideal Poly4) : Prop :=
    ∃ R : Poly4, R ≠ 0 ∧ R ∈ S ∧ R.degreeOf 1 = 0 ∧ R.degreeOf 2 = 0
  let VertS := AllMin.filter fun S => isVert S
  let AlgYS := AllMin.filter fun S => ¬ isVert S ∧ isAlgY S
  let ProdS := AllMin.filter fun S => ¬ isVert S ∧ ¬ isAlgY S ∧ IsProductZ S
  let Surfs := AllMin.filter fun S => ¬ isVert S ∧ ¬ isAlgY S ∧ ¬ IsProductZ S
  have hSurfs_res : ∀ S ∈ Surfs, IsResidualSurf S := fun S hS => by
    obtain ⟨hS_all, hnv, hna, hnp⟩ := Finset.mem_filter.mp hS
    have hmin := hAll_min S hS_all
    have hdim := hAll_dim S hS_all
    have hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ S :=
      fun f hf hmem => hnv ⟨f, hf, hmem⟩
    have hnotAlgY : ∀ f : Poly4, f ≠ 0 → f.degreeOf 1 = 0 → f.degreeOf 2 = 0 → f ∉ S :=
      fun f hf h1 h2 hmem => hna ⟨f, hf, hmem, h1, h2⟩
    have hdomY : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) f ∉ S := by
      intro f hf hmem
      have hne : Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) f ≠ 0 := by
        intro h0
        have hcomp := congrArg (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial BaseField), 0, 0]) h0
        rw [map_zero] at hcomp
        have heq : ∀ r : Polynomial BaseField,
            MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial BaseField), 0, 0]
              (Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) r) = r := fun r => by
          induction r using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, map_add, ha, hb]
          | monomial n c =>
            rw [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, MvPolynomial.aeval_X]
            exact Polynomial.C_mul_X_pow_eq_monomial
        exact hf ((heq f).symm.trans hcomp)
      have hdeg0 : ∀ (g : Polynomial BaseField) (j : Fin 4), j ≠ 0 →
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) g).degreeOf j = 0 := by
        intro g j hj
        induction g using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [map_add]
          exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le j _ _).trans (max_le (le_of_eq ha) (le_of_eq hb)))
        | monomial n c =>
          rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
          exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le j _ _).trans (by
            rw [MvPolynomial.degreeOf_C, zero_add]
            exact (MvPolynomial.degreeOf_pow_le j _ _).trans (by rw [MvPolynomial.degreeOf_X, ite_eq_right hj, mul_zero])))
      exact hnotAlgY _ hne (hdeg0 f 1 (by decide)) (hdeg0 f 2 (by decide)) hmem
    exact ⟨hmin.isPrime, hdim.1, hdim.2, hdomZ, hdomY, hnotAlgY, hnp⟩
  have hI4_mono_xy : ∀ c3 c4 : Class4, Chamber4 c3.1 → Chamber4 c4.1 →
      I4 x y c3 c4 ≤ I4 xbar ybar c3 c4 := fun c3 c4 hc3 hc4 =>
    I4_mono hxbar hy hybar hc3 hc3 hc4 hle_x hle_y (leClass4_refl c3) (leClass4_refl c4)
  -- Step 2: Count shifts on `SpecSurfs = VertS ∪ AlgYS ∪ ProdS`!
  let Γ_on (S : Ideal Poly4) : Finset K := Γ_pair.filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
  let Γ_vert := VertS.biUnion Γ_on
  let Γ_algY := AlgYS.biUnion Γ_on
  let Γ_prod := ProdS.biUnion Γ_on
  let Γ_spec := Γ_vert ∪ Γ_algY ∪ Γ_prod
  let Γ_res := Γ_pair \ Γ_spec
  have hvert_card : (Γ_vert.card : ℚ) ≤ (I4 x y J0Class4 J0Class4 : ℚ) := by
    have hbi : (Γ_vert.card : ℚ) ≤ ∑ S ∈ VertS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine hbi.trans ((Finset.sum_le_sum fun S hS => ?_).trans
      (sum_surfs_mixedDeg4_le_I4 hx hy chamber4_J0 chamber4_J0 hP1_irr hndvd hP1_cap hP2_cap VertS
        (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)))
    obtain ⟨hS_all, hS_vert⟩ := Finset.mem_filter.mp hS
    have hmin := hAll_min S hS_all
    have hdim := hAll_dim S hS_all
    by_cases hne : (Γ_on S).Nonempty
    · obtain ⟨γ0, hγ0⟩ := hne
      have hon0 : S ≤ pointKer4 (jetPoint M F γ0) := (Finset.mem_filter.mp hγ0).2
      have hcard1 : (Γ_on S).card ≤ 1 :=
        vertical_prime_count M F hmin.isPrime hS_vert (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      have hlin : MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3) ∈ S := by
        obtain ⟨f, hfne, hfin⟩ := hS_vert
        have hex : ∃ n, ∃ g : Polynomial BaseField, g ≠ 0 ∧ g.natDegree = n ∧ Polynomial.aeval (MvPolynomial.X 3) g ∈ S :=
          ⟨f.natDegree, f, hfne, rfl, hfin⟩
        obtain ⟨g, hgne, _, hgin⟩ := Nat.find_spec hex
        have hmin_d : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) q ∈ S →
            Nat.find hex ≤ q.natDegree := fun q hq hqin => Nat.find_min' hex ⟨q, hq, rfl, hqin⟩
        have hev0 : g.eval (jetPoint M F γ0 3) = 0 := by
          have h0 := RingHom.mem_ker.mp (hon0 hgin)
          have hcomp : ∀ q : Polynomial BaseField, MvPolynomial.eval (jetPoint M F γ0) (Polynomial.aeval (MvPolynomial.X 3) q) =
              q.eval (jetPoint M F γ0 3) := fun q => by
            induction q using Polynomial.induction_on' with
            | add a b ha hb => simp [map_add, ha, hb]
            | monomial n c => simp [Polynomial.eval_monomial]
          rwa [hcomp] at h0
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev0
        have hmul : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) g =
            (MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3)) * Polynomial.aeval (MvPolynomial.X 3) q := by
          rw [hq, map_mul]; simp
        rw [hmul] at hgin
        rcases hmin.isPrime.mem_or_mem hgin with h1 | h2
        · exact h1
        · exfalso
          have hqne : q ≠ 0 := fun h0 => hgne (by rw [hq, h0, mul_zero])
          have hdg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (jetPoint M F γ0 3)) hqne
          rw [← hq, Polynomial.natDegree_X_sub_C] at hdg
          have := hmin_d q hqne h2; omega
      have h1le := one_le_mixedDeg4_J0J0_of_vertical_surf
        (cs := ![unitClass4, unitClass4, J0Class4, J0Class4])
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4])
        rfl rfl hmin.isPrime hdim.1 hdim.2 hon0 hlin
      have hswap_J : mixedDeg4 ![J0Class4, J0Class4, unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, J0Class4, J0Class4] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_J0 chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      rw [hswap_J]; exact le_trans (by exact_mod_cast hcard1) h1le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact mixedDeg4_nonneg _ S {0, 1} (by simpa using hdim.1)
  have halgY_card : (Γ_algY.card : ℚ) ≤ (I4 x y J0Class4 Y0Class4 : ℚ) + (p7000 : ℚ) * (I4 x y J0Class4 UClass4 : ℚ) := by
    have hbi : (Γ_algY.card : ℚ) ≤ ∑ S ∈ AlgYS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum1 := sum_surfs_mixedDeg4_le_I4 hx hy chamber4_J0 chamber4_Y0 hP1_irr hndvd hP1_cap hP2_cap AlgYS
      (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hsum2 := sum_surfs_mixedDeg4_le_I4 hx hy chamber4_J0 chamber4_U hP1_irr hndvd hP1_cap hP2_cap AlgYS
      (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hper : ∀ S ∈ AlgYS, ((Γ_on S).card : ℚ) ≤
        mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} +
          (p7000 : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} := fun S hS => by
      obtain ⟨hS_all, hnv, ⟨R, hRne, hRin, hR1, hR2⟩⟩ := Finset.mem_filter.mp hS
      have hmin := hAll_min S hS_all
      have hdim := hAll_dim S hS_all
      have hdomZ : ∀ g : Polynomial BaseField, g ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) g ∉ S :=
        fun g hg hmem => hnv ⟨g, hg, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩
      have hswY : mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, J0Class4, Y0Class4] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_Y0 chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      have hswU : mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, J0Class4, UClass4] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_U chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      have hguardS : mixedDeg4 ![unitClass4, unitClass4, J0Class4, Y0Class4] S {2, 3} < (p7000 : ℚ) := by
        rw [← hswY]
        have hle1 : mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} ≤
            ∑ S' ∈ AlgYS, mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S' {0, 1} :=
          Finset.single_le_sum (fun S' hS' => mixedDeg4_nonneg _ S' {0, 1}
            (by simpa using (hAll_dim S' (Finset.mem_filter.mp hS').1).1)) hS
        have hsym : I4 xbar ybar J0Class4 Y0Class4 = I4 xbar ybar Y0Class4 J0Class4 := I4_symm23 _ _ _ _
        have hle2 : I4 x y J0Class4 Y0Class4 ≤ I4 xbar ybar J0Class4 Y0Class4 :=
          hI4_mono_xy J0Class4 Y0Class4 chamber4_J0 chamber4_Y0
        have hltQ : (I4 xbar ybar J0Class4 Y0Class4 : ℚ) < (p7000 : ℚ) := by rw [hsym]; exact_mod_cast hg_Y0J0
        linarith [hle1, hsum1, (show (I4 x y J0Class4 Y0Class4 : ℚ) ≤ (I4 xbar ybar J0Class4 Y0Class4 : ℚ) by exact_mod_cast hle2)]
      rw [hswY, hswU]
      exact algY_surface_count M F (by omega) Dpole hres
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0 | exact chamber4_Y0)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4]) rfl rfl
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0 | exact chamber4_U)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4]) rfl rfl
        hmin.isPrime hdim.1 hdim.2 hdomZ hRne hRin hR1 hR2 hguardS
        ((Finset.filter_subset _ _).trans hsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    calc (Γ_algY.card : ℚ) ≤ ∑ S ∈ AlgYS, ((Γ_on S).card : ℚ) := hbi
      _ ≤ ∑ S ∈ AlgYS, (mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} +
            (p7000 : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) :=
          Finset.sum_le_sum hper
      _ = (∑ S ∈ AlgYS, mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1}) +
            (p7000 : ℚ) * ∑ S ∈ AlgYS, mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (I4 x y J0Class4 Y0Class4 : ℚ) + (p7000 : ℚ) * (I4 x y J0Class4 UClass4 : ℚ) :=
          add_le_add hsum1 (mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg _))
  have hprod_card : (Γ_prod.card : ℚ) ≤ (Cstat k : ℚ) * (I4 x y UClass4 (xbar.1, 0) : ℚ) := by
    have hbi : (Γ_prod.card : ℚ) ≤ ∑ S ∈ ProdS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsumP := sum_surfs_mixedDeg4_le_I4 (E1 := (xbar.1, 0)) hx hy chamber4_U hxbar
      hP1_irr hndvd hP1_cap hP2_cap ProdS (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hper : ∀ S ∈ ProdS, ((Γ_on S).card : ℚ) ≤
        (Cstat kM : ℚ) * mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} := fun S hS => by
      obtain ⟨hS_all, hnv, _, hpr⟩ := Finset.mem_filter.mp hS
      have hmin := hAll_min S hS_all
      have hdim := hAll_dim S hS_all
      have hz_nS : MvPolynomial.X 3 ∉ S := fun hm =>
        hnv ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using hm⟩
      have hsw : mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, UClass4, (xbar.1, 0)] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_U hxbar chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      rw [hsw]
      exact product_1D_surface_count M F hlo (by omega)
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_U | exact hxbar)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, UClass4])
        hxbar hxbar_u hxbar_lt rfl rfl hmin.isPrime hdim.1 hdim.2 hz_nS hpr hP1_irr.ne_zero
        (hasCap4_mono hle_x hP1_cap) (hmin.le (Ideal.subset_span (by simp)))
        ((Finset.filter_subset _ _).trans hsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hsum_nn : 0 ≤ ∑ S ∈ ProdS, mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} :=
      Finset.sum_nonneg fun S hS => mixedDeg4_nonneg _ S {0, 1} (by simpa using (hAll_dim S (Finset.mem_filter.mp hS).1).1)
    calc (Γ_prod.card : ℚ) ≤ ∑ S ∈ ProdS, ((Γ_on S).card : ℚ) := hbi
      _ ≤ ∑ S ∈ ProdS, (Cstat kM : ℚ) * mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} :=
          Finset.sum_le_sum hper
      _ = (Cstat kM : ℚ) * ∑ S ∈ ProdS, mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} := by
          rw [← Finset.mul_sum]
      _ ≤ (Cstat k : ℚ) * (I4 x y UClass4 (xbar.1, 0) : ℚ) :=
          mul_le_mul (by exact_mod_cast hCstat_le) hsumP hsum_nn (Nat.cast_nonneg (Cstat k))
  refine ⟨Γ_spec, ?_, ?_⟩
  · have hcard := (Finset.card_union_le (Γ_vert ∪ Γ_algY) Γ_prod).trans
      (Nat.add_le_add_right (Finset.card_union_le Γ_vert Γ_algY) _)
    have hb : (Γ_spec.card : ℚ) ≤ (Γ_vert.card : ℚ) + (Γ_algY.card : ℚ) + (Γ_prod.card : ℚ) := by
      exact_mod_cast hcard
    exact hb.trans (add_le_add (add_le_add hvert_card halgY_card) hprod_card)
  · intro γ0 hγ0 S0 hmin hS0_pt
    obtain ⟨hγ0_pair,hγ0_nspec⟩ := Finset.mem_sdiff.mp hγ0
    have hS0_all : S0 ∈ AllMin := Ideal.mem_minimalPrimesFinset.mpr hmin
    have hS0_Surfs : S0 ∈ Surfs := by
      refine Finset.mem_filter.mpr ⟨hS0_all, ?_, ?_, ?_⟩
      · intro hv; exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
      · intro ha
        by_cases hv : isVert S0
        · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
        · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv, ha⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
      · intro hp
        by_cases hv : isVert S0
        · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
        · by_cases ha : isAlgY S0
          · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv, ha⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
          · exact hγ0_nspec (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv, ha, hp⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩))
    exact hSurfs_res S0 hS0_Surfs

end

end Koala7014.CascadePair
