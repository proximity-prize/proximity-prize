import ProximityPrize.SubmissionLower.IsolateContact7024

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

noncomputable local instance extraSectionRing : CommRing Poly4 := inferInstance

open Koala7024.Contact
open scoped Classical
noncomputable section

/-! Points at which the seed contact order jumps are counted by a separate
proper cut of cap `ybar`. There is no Frobenius multiplier in this cut. -/

def extraGuards (k : ℕ) (Q : Class4) : Bool :=
  let L0 := scaleCap4 3 Q.1
  decide (1 ≤ L0.1) && decide (1000 * lamMode1 T7014 k L0 < 129 * p7000) &&
    decide (Kcost1 T7014 k L0 ≤ 120000) && decide (M4 Q.1 Q.1 Q.1 < (p7000 : ℤ))

def extraCost (k : ℕ) (x y xbar Q : Class4) : ℤ :=
  I4 x y J0Class4 J0Class4 + I4 x y J0Class4 Y0Class4 +
    (p7000 : ℤ) * I4 x y J0Class4 UClass4 + (Cstat k : ℤ) * I4 x y UClass4 (xbar.1, 0) +
    I4 x y J0Class4 Q + I4 x y UClass4 Q + 12 * I4 x y (scaleCap4 3 Q.1, 0) Q

def excessDegree (S : Ideal Poly4) (Q : Class4) : ℚ :=
  mixedDeg4 ![J0Class4, Q, unitClass4, unitClass4] S {0, 1} +
  mixedDeg4 ![UClass4, Q, unitClass4, unitClass4] S {0, 1} +
  12 * mixedDeg4 ![(scaleCap4 3 Q.1, 0), Q, unitClass4, unitClass4] S {0, 1}

def extraGuardsAsym (k : ℕ) (xbar ybar : Class4) : Bool :=
  let L0 := addCap4 xbar.1 (scaleCap4 2 ybar.1)
  decide (1 ≤ L0.1) && decide (1000 * lamMode1 T7014 k L0 < 129 * p7000) &&
    decide (Kcost1 T7014 k L0 ≤ 120000) && decide (M4 xbar.1 ybar.1 ybar.1 < (p7000 : ℤ))

def extraCostAsym (k : ℕ) (x y xbar ybar : Class4) : ℤ :=
  I4 x y J0Class4 J0Class4 + I4 x y J0Class4 Y0Class4 +
    (p7000 : ℤ) * I4 x y J0Class4 UClass4 + (Cstat k : ℤ) * I4 x y UClass4 (xbar.1, 0) +
    I4 x y J0Class4 ybar + I4 x y UClass4 ybar +
    12 * I4 x y (addCap4 xbar.1 (scaleCap4 2 ybar.1), 0) ybar

def excessDegreeAsym (S : Ideal Poly4) (xbar ybar : Class4) : ℚ :=
  mixedDeg4 ![J0Class4, ybar, unitClass4, unitClass4] S {0, 1} +
  mixedDeg4 ![UClass4, ybar, unitClass4, unitClass4] S {0, 1} +
  12 * mixedDeg4 ![(addCap4 xbar.1 (scaleCap4 2 ybar.1), 0), ybar, unitClass4, unitClass4] S {0, 1}

lemma addCap4_scale2_self (c : Cap4) : addCap4 c (scaleCap4 2 c) = scaleCap4 3 c := by
  rcases c with ⟨d, t, u, w⟩
  unfold addCap4 scaleCap4
  simp only [Prod.mk.injEq]
  omega

lemma extraGuardsAsym_self (k : ℕ) (Q : Class4) : extraGuardsAsym k Q Q = extraGuards k Q := by
  unfold extraGuardsAsym extraGuards
  rw [addCap4_scale2_self]

lemma extraCostAsym_self (k : ℕ) (x y Q : Class4) :
    extraCostAsym k x y Q Q = extraCost k x y Q Q := by
  unfold extraCostAsym extraCost
  rw [addCap4_scale2_self]

lemma excessDegreeAsym_self (S : Ideal Poly4) (Q : Class4) :
    excessDegreeAsym S Q Q = excessDegree S Q := by
  unfold excessDegreeAsym excessDegree
  rw [addCap4_scale2_self]

lemma excessDegreeAsym_nonneg {S : Ideal Poly4} (hdim : DimLE4 S 2) (xbar ybar : Class4) :
    0 ≤ excessDegreeAsym S xbar ybar :=
  add_nonneg (add_nonneg (mixedDeg4_nonneg _ S {0,1} (by simpa using hdim))
    (mixedDeg4_nonneg _ S {0,1} (by simpa using hdim)))
    (mul_nonneg (by norm_num) (mixedDeg4_nonneg _ S {0,1} (by simpa using hdim)))

lemma excessDegree_nonneg {S : Ideal Poly4} (hdim : DimLE4 S 2) (Q : Class4) :
    0 ≤ excessDegree S Q := by
  rw [← excessDegreeAsym_self]
  exact excessDegreeAsym_nonneg hdim Q Q

/-- Bound one additional proper section of cap `ybar` on a residual surface of
`(P1, P2)` with caps `(xbar, ybar)`. -/
lemma extra_section_asym {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {xbar ybar : Class4} (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hguard : extraGuardsAsym k xbar ybar = true)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 xbar) (hP2_cap : HasCap4 P2 ybar)
    {S : Ideal Poly4} (hRes : IsResidualSurf S) (hpair : (Ideal.span {P1,P2}).IsMinimalPrime S)
    (hgUA0 : mixedDeg4 ![UClass4, ybar, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ))
    {B : Finset K} (hsub : B ⊆ Γ)
    (hΓS_onS : ∀ γ ∈ B, S ≤ pointKer4 (jetPoint M F γ))
    {P3 : Poly4} (hA0_cap : HasCap4 P3 ybar) (hF0_prop : P3 ∉ S)
    (hvan : ∀ γ ∈ B, P3 ∈ pointKer4 (jetPoint M F γ))
    (hproper : ∀ γ ∈ B, ∀ R, (Ideal.span {P1,P2}).IsMinimalPrime R →
      R ≤ pointKer4 (jetPoint M F γ) → P3 ∉ R) :
    (B.card : ℚ) ≤ excessDegreeAsym S xbar ybar := by
  classical
  haveI := hRes.isPrime
  let kM := b7000 + M.overhead.toNat
  let L0 := addCap4 xbar.1 (scaleCap4 2 ybar.1)
  let K : ℕ := 120000
  unfold extraGuardsAsym at hguard
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
  obtain ⟨⟨⟨hL0_pos, heps_k⟩, hK⟩, _⟩ := hguard
  have hL0_ch : Chamber4 L0 := chamber4_add hxbar (chamber4_scale hybar 2)
  have hK_le : Kcost1 T7014 kM L0 ≤ K := (Kcost1_mono_k hk heps_k).trans hK
  let isVert (R : Ideal Poly4) : Prop :=
    ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 3) f ∈ R
  let JC := S ⊔ Ideal.span {P3}
  let Γ_onC (C : Ideal Poly4) : Finset K1.K := (B).filter fun γ => C ≤ pointKer4 (jetPoint M F γ)
  let AllC := JC.minimalPrimesFinset.filter fun C => (Γ_onC C).Nonempty
  have hAllC_min : ∀ C ∈ AllC, JC.IsMinimalPrime C := fun C hC =>
    Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
  have hAllC_dim : ∀ C ∈ AllC, DimLE4 C 1 ∧ ¬ DimLE4 C 0 := fun C hC =>
    minimalPrime_surfCut_dim1 hRes.isPrime hRes.dim2 hRes.ndim1 hF0_prop (hAllC_min C hC)
  have hAllC_cov : B ⊆ AllC.biUnion Γ_onC := fun γ hγ => by
    have hle : JC ≤ pointKer4 (jetPoint M F γ) := by
      refine sup_le (hΓS_onS γ hγ) ?_
      rw [Ideal.span_singleton_le_iff_mem]
      exact hvan γ hγ
    have : (pointKer4 (jetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨C, hCmin, hCle⟩ := Ideal.exists_minimalPrimes_le hle
    have hγC : γ ∈ Γ_onC C := Finset.mem_filter.mpr ⟨hγ, hCle⟩
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hCmin, ⟨γ, hγC⟩⟩, hγC⟩
  let isConstY (C : Ideal Poly4) : Prop :=
    ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 0) f ∈ C
  let VertC := AllC.filter fun C => isVert C
  let ConstYC := AllC.filter fun C => ¬ isVert C ∧ isConstY C
  let Curves := AllC.filter fun C => ¬ isVert C ∧ ¬ isConstY C
  have hA0_div : ∀ (gen : Class4) (hgen : Chamber4 gen.1) (Sub : Finset (Ideal Poly4)),
      Sub ⊆ AllC → ∑ C ∈ Sub, curveDeg4 C gen ≤ mixedDeg4 ![gen, ybar, unitClass4, unitClass4] S {0, 1} := fun gen hgen Sub hSub => by
    let cs : Fin 4 → Class4 := ![gen, ybar, unitClass4, unitClass4]
    have hcov_c : CoversCoords4 cs := coversCoords4_of_unit (i := 2) (by simp [cs, leClass4, leCap4])
    have hch_c : ∀ i, Chamber4 (cs i).1 := fun i => by
      fin_cases i <;> first | exact hgen | exact hybar | exact chamber4_unit
    have hdiv := divisorBound4_poly4 hcov_c S {0} 1 hRes.isPrime (by decide) (by simpa using hRes.dim2)
      (P3) (by simpa [cs] using hA0_cap) hF0_prop Sub id (fun _ => 1) (Set.injOn_id _)
      (fun C hC => ⟨hAllC_min C (hSub hC), one_le_lengthAt4 (hAllC_min C (hSub hC))⟩)
    have hsum_eq : ∑ C ∈ Sub, ((1 : ℕ) : ℚ) * mixedDeg4 cs C {0} = ∑ C ∈ Sub, curveDeg4 C gen := by
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [Nat.cast_one, one_mul]
      exact mixedDeg4_curve_eq_curveDeg4 (hAllC_dim C (hSub hC)).1 hch_c
        (by simp [cs, leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
    dsimp only [id] at hdiv
    rw [hsum_eq] at hdiv
    simpa [cs, show insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0, 1} by decide] using hdiv
  have hVertC_le : ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) ≤ mixedDeg4 ![J0Class4, ybar, unitClass4, unitClass4] S {0, 1} := by
    refine (Finset.sum_le_sum fun C hC => ?_).trans (hA0_div J0Class4 chamber4_J0 VertC (Finset.filter_subset _ _))
    obtain ⟨hC_all, hCv⟩ := Finset.mem_filter.mp hC
    have hmin := hAllC_min C hC_all
    have hdim := hAllC_dim C hC_all
    obtain ⟨γ0, hγ0⟩ := (Finset.mem_filter.mp hC_all).2
    have hon0 := (Finset.mem_filter.mp hγ0).2
    have hcard1 : (Γ_onC C).card ≤ 1 :=
      vertical_prime_count M F hmin.isPrime hCv (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hlin : MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3) ∈ C := by
      obtain ⟨f, hfne, hfin⟩ := hCv
      have hex : ∃ n, ∃ g : Polynomial BaseField, g ≠ 0 ∧ g.natDegree = n ∧ Polynomial.aeval (MvPolynomial.X 3) g ∈ C :=
        ⟨f.natDegree, f, hfne, rfl, hfin⟩
      obtain ⟨g, hgne, _, hgin⟩ := Nat.find_spec hex
      have hmin_d : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) q ∈ C →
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
    exact le_trans (by exact_mod_cast hcard1) (one_le_curveDeg4_J0_of_vertical hmin.isPrime hdim.1 hdim.2 hon0 hlin)
  have hConstYC_le : ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) ≤ mixedDeg4 ![UClass4, ybar, unitClass4, unitClass4] S {0, 1} := by
    refine (Finset.sum_le_sum fun C hC => ?_).trans (hA0_div UClass4 chamber4_U ConstYC (Finset.filter_subset _ _))
    obtain ⟨hC_all, hCnv, hCcY⟩ := Finset.mem_filter.mp hC
    have hmin := hAllC_min C hC_all
    have hdim := hAllC_dim C hC_all
    obtain ⟨γ0, hγ0⟩ := (Finset.mem_filter.mp hC_all).2
    have hon0 := (Finset.mem_filter.mp hγ0).2
    have hcard1 : (Γ_onC C).card ≤ 1 :=
      constY_prime_count M F hmin.isPrime hCcY ((Finset.filter_subset _ _).trans hsub)
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hdom : MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3) ∉ C := fun hm =>
      hCnv ⟨Polynomial.X - Polynomial.C (jetPoint M F γ0 3), Polynomial.X_sub_C_ne_zero _,
        by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]; exact hm⟩
    exact le_trans (by exact_mod_cast hcard1) (one_le_curveDeg4_U_of_domZ hmin.isPrime hdim.1 hon0 hdom)
  have hCurves_props : ∀ C ∈ Curves, C.IsPrime ∧ S ≤ C ∧ DimLE4 C 1 ∧
      (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q ∉ C) ∧
      (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) q ∉ C) ∧
      curveDeg4 C UClass4 < (p7000 : ℚ) := fun C hC => by
    obtain ⟨hC_all, hCnv, hCnY⟩ := Finset.mem_filter.mp hC
    have hmin := hAllC_min C hC_all
    have hdim := hAllC_dim C hC_all
    have hdegU : curveDeg4 C UClass4 < (p7000 : ℚ) := by
      have h1 := hA0_div UClass4 chamber4_U {C} (Finset.singleton_subset_iff.mpr hC_all)
      rw [Finset.sum_singleton] at h1
      exact h1.trans_lt hgUA0
    exact ⟨hmin.isPrime, le_trans le_sup_left hmin.le, hdim.1,
      fun q hq hm => hCnv ⟨q, hq, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩,
      fun q hq hm => hCnY ⟨q, hq, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩,
      hdegU⟩
  have hCurves_22J : ∀ C ∈ Curves, IsolatedCurve22J_7014 T7014 kM L0 C := fun C hC => by
    obtain ⟨hC_all, hCnv, hCnY⟩ := Finset.mem_filter.mp hC
    obtain ⟨hCP, hSC, hdimC, _, _, hdegU⟩ := hCurves_props C hC
    obtain ⟨γ0, hγ0⟩ := (Finset.mem_filter.mp hC_all).2
    have hγ0_S : γ0 ∈ B := (Finset.mem_filter.mp hγ0).1
    have hγ0_C : C ≤ pointKer4 (jetPoint M F γ0) := (Finset.mem_filter.mp hγ0).2
    have hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C :=
      fun f hf hm => hCnv ⟨f, hf, hm⟩
    have hdomY : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) f ∉ C :=
      fun f hf hm => hCnY ⟨f, hf, hm⟩
    have heps_kM : 1000 * lamMode1 T7014 kM L0 < 129 * p7000 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 1000 (lamMode1_mono_k hk)) heps_k
    have hmin3 := minimal_triple hP1_irr hndvd hCP (hAllC_dim _ hC_all).2
      (hSC (hpair.le (Ideal.subset_span (by simp))))
      (hSC (hpair.le (Ideal.subset_span (by simp))))
      (show P3 ∈ C from (hAllC_min C hC_all).le (Ideal.mem_sup_right (Ideal.subset_span rfl)))
      (fun R hR hRC => hproper γ0 hγ0_S R hR (hRC.trans hγ0_C))
    exact isolatedCurve22J_of_minimalPrime hL0_ch hL0_pos heps_kM hCP hdimC hdomZ hdomY hdegU
      hxbar hybar hybar
      (by dsimp [L0, addCap4, scaleCap4]; omega) (by dsimp [L0, addCap4, scaleCap4]; omega)
      (by dsimp [L0, addCap4, scaleCap4]; omega) (by dsimp [L0, addCap4, scaleCap4]; omega)
      hP1_cap hP2_cap hA0_cap hmin3
  have h22J_C : ∀ C ∈ Curves, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * curveDeg4 C (L0, 0) := fun C hC => by
    have h1 := h22J M F hlo hhi L0 C (hCurves_22J C hC) (Γ_onC C)
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ f hf => RingHom.mem_ker.mp ((Finset.mem_filter.mp hγ).2 hf))
    rw [deg4Cap_eq_curveDeg4 (hCurves_props C hC).2.2.1 hL0_ch] at h1
    have hdeg_nn : 0 ≤ curveDeg4 C (L0, 0) := mixedDeg4_nonneg _ C {0} (by simpa using (hCurves_props C hC).2.2.1)
    have hK_Q : (Kcost1 T7014 kM L0 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK_le
    have h1' : (10000 : ℚ) * ((Γ_onC C).card : ℚ) ≤ (K : ℚ) * curveDeg4 C (L0, 0) := by
      have hcast : ((10000 * (Γ_onC C).card : ℕ) : ℚ) = (10000 : ℚ) * ((Γ_onC C).card : ℚ) := by push_cast; ring
      rw [← hcast]; exact h1.trans (mul_le_mul_of_nonneg_right hK_Q hdeg_nn)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 10000), mul_comm]
    exact h1'
  have hAllC_part : ((B).card : ℚ) ≤
      ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) + ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) +
      ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) := by
    have hbi : ((B).card : ℚ) ≤ ∑ C ∈ AllC, ((Γ_onC C).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hAllC_cov).trans Finset.card_biUnion_le
    have hsub_all : AllC ⊆ VertC ∪ ConstYC ∪ Curves := fun C hC => by
      by_cases hv : isVert C
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, hv⟩))
      · by_cases hy' : isConstY C
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, hv, hy'⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, hv, hy'⟩)
    have hle_u := Finset.sum_le_sum_of_subset_of_nonneg (f := fun C => ((Γ_onC C).card : ℚ))
      hsub_all (fun _ _ _ => Nat.cast_nonneg _)
    have u1 : ∑ C ∈ (VertC ∪ ConstYC) ∪ Curves, ((Γ_onC C).card : ℚ) ≤
        ∑ C ∈ VertC ∪ ConstYC, ((Γ_onC C).card : ℚ) + ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) := by
      have := Finset.sum_union_inter (s₁ := VertC ∪ ConstYC) (s₂ := Curves) (f := fun C => ((Γ_onC C).card : ℚ))
      have hnn : 0 ≤ ∑ C ∈ (VertC ∪ ConstYC) ∩ Curves, ((Γ_onC C).card : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    have u2 : ∑ C ∈ VertC ∪ ConstYC, ((Γ_onC C).card : ℚ) ≤
        ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) + ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) := by
      have := Finset.sum_union_inter (s₁ := VertC) (s₂ := ConstYC) (f := fun C => ((Γ_onC C).card : ℚ))
      have hnn : 0 ≤ ∑ C ∈ VertC ∩ ConstYC, ((Γ_onC C).card : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    linarith
  have hCurves_le : ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) ≤
      12 * mixedDeg4 ![(L0,0), ybar, unitClass4, unitClass4] S {0,1} := by
    refine (Finset.sum_le_sum h22J_C).trans ?_
    rw [← Finset.mul_sum, show (K : ℚ) / 10000 = 12 by norm_num [K]]
    exact mul_le_mul_of_nonneg_left (hA0_div (L0,0) hL0_ch Curves (Finset.filter_subset _ _))
      (by norm_num)
  exact hAllC_part.trans (add_le_add (add_le_add hVertC_le hConstYC_le) hCurves_le)

/-- Bound one additional proper section on a residual surface. Its equation
avoids all minimal components through the marked points being counted. -/
lemma extra_section {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {Q : Class4} (hC0 : Chamber4 Q.1) (hguard : extraGuards k Q = true)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 Q) (hP2_cap : HasCap4 P2 Q)
    {S : Ideal Poly4} (hRes : IsResidualSurf S) (hpair : (Ideal.span {P1,P2}).IsMinimalPrime S)
    (hgUA0 : mixedDeg4 ![UClass4, Q, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ))
    {B : Finset K} (hsub : B ⊆ Γ)
    (hΓS_onS : ∀ γ ∈ B, S ≤ pointKer4 (jetPoint M F γ))
    {P3 : Poly4} (hA0_cap : HasCap4 P3 Q) (hF0_prop : P3 ∉ S)
    (hvan : ∀ γ ∈ B, P3 ∈ pointKer4 (jetPoint M F γ))
    (hproper : ∀ γ ∈ B, ∀ R, (Ideal.span {P1,P2}).IsMinimalPrime R →
      R ≤ pointKer4 (jetPoint M F γ) → P3 ∉ R) :
    (B.card : ℚ) ≤ excessDegree S Q := by
  rw [← excessDegreeAsym_self]
  exact extra_section_asym M F hlo hhi h22J hk hC0 hC0 (by rwa [extraGuardsAsym_self])
    hP1_irr hndvd hP1_cap hP2_cap hRes hpair hgUA0 hsub hΓS_onS hA0_cap hF0_prop hvan hproper

lemma jump_count_asym {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {xbar ybar : Class4} (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hguard : extraGuardsAsym k xbar ybar = true)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 xbar) (hP2_cap : HasCap4 P2 ybar)
    {S : Ideal Poly4} (hRes : IsResidualSurf S) (hpair : (Ideal.span {P1,P2}).IsMinimalPrime S)
    (hgUA0 : mixedDeg4 ![UClass4, ybar, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ))
    {D : ℕ → Poly4} {g : ℕ} (hcap : ∀ i < g, HasCap4 (D i) ybar)
    {A : Finset K} (hsub : A ⊆ Γ)
    (hon : ∀ γ ∈ A, S ≤ pointKer4 (jetPoint M F γ))
    (hmax : ∀ γ ∈ A, ∀ R, (Ideal.span {P1,P2}).IsMinimalPrime R →
      R ≤ pointKer4 (jetPoint M F γ) → weight D g R ≤ weight D g S) :
    ((A.filter (fun γ => weight D g S < weight D g (pointKer4 (jetPoint M F γ)))).card : ℚ)
      ≤ excessDegreeAsym S xbar ybar := by
  classical
  let B := A.filter (fun γ => weight D g S < weight D g (pointKer4 (jetPoint M F γ)))
  by_cases hb : B.Nonempty
  · obtain ⟨a,ha⟩ := hb
    let T := (Ideal.span {P1,P2}).minimalPrimesFinset.filter fun R =>
      ∃ γ ∈ A, R ≤ pointKer4 (jetPoint M F γ)
    have hr : weight D g S + 1 ≤ g :=
      Nat.le_trans (Finset.mem_filter.mp ha).2 (weight_le _ _ _)
    have hT : ∀ R ∈ T, weight D g R < weight D g S + 1 := by
      intro R hR
      obtain ⟨hm,γ,hγ,hRγ⟩ := Finset.mem_filter.mp hR
      exact Nat.lt_succ_of_le (hmax γ hγ R (Ideal.mem_minimalPrimesFinset.mp hm) hRγ)
    obtain ⟨P3,hP3,havoid,hvan⟩ := avoid_low hcap hr T hT
    have haA := (Finset.mem_filter.mp ha).1
    have hS : S ∈ T := Finset.mem_filter.mpr
      ⟨Ideal.mem_minimalPrimesFinset.mpr hpair,a,haA,hon a haA⟩
    refine extra_section_asym M F hlo hhi h22J hk hxbar hybar hguard hP1_irr hndvd hP1_cap hP2_cap
      hRes hpair hgUA0 ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => hon γ (Finset.mem_filter.mp hγ).1) hP3 (havoid S hS) ?_ ?_
    · intro γ hγ
      exact hvan _ (fun i hi => weight_spec _ _ _ i (hi.trans_le (Finset.mem_filter.mp hγ).2))
    · intro γ hγ R hR hRγ
      exact havoid R (Finset.mem_filter.mpr
        ⟨Ideal.mem_minimalPrimesFinset.mpr hR,γ,(Finset.mem_filter.mp hγ).1,hRγ⟩)
  · change (B.card : ℚ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.card_empty, Nat.cast_zero]
    exact excessDegreeAsym_nonneg hRes.dim2 xbar ybar

lemma jump_count {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {Q : Class4} (hC0 : Chamber4 Q.1) (hguard : extraGuards k Q = true)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 Q) (hP2_cap : HasCap4 P2 Q)
    {S : Ideal Poly4} (hRes : IsResidualSurf S) (hpair : (Ideal.span {P1,P2}).IsMinimalPrime S)
    (hgUA0 : mixedDeg4 ![UClass4, Q, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ))
    {D : ℕ → Poly4} {g : ℕ} (hcap : ∀ i < g, HasCap4 (D i) Q)
    {A : Finset K} (hsub : A ⊆ Γ)
    (hon : ∀ γ ∈ A, S ≤ pointKer4 (jetPoint M F γ))
    (hmax : ∀ γ ∈ A, ∀ R, (Ideal.span {P1,P2}).IsMinimalPrime R →
      R ≤ pointKer4 (jetPoint M F γ) → weight D g R ≤ weight D g S) :
    ((A.filter (fun γ => weight D g S < weight D g (pointKer4 (jetPoint M F γ)))).card : ℚ)
      ≤ excessDegree S Q := by
  rw [← excessDegreeAsym_self]
  exact jump_count_asym M F hlo hhi h22J hk hC0 hC0 (by rwa [extraGuardsAsym_self])
    hP1_irr hndvd hP1_cap hP2_cap hRes hpair hgUA0 hcap hsub hon hmax

end

end Koala7014.CascadePair
