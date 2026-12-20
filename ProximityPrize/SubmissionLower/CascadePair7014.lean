import ProximityPrize.SubmissionLower.Offers7039
import ProximityPrize.SubmissionLower.IncidentCount7024
import ProximityPrize.SubmissionLower.ExtraSection7024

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

open Koala7024.Contact
open scoped Classical
noncomputable section

/-! Weighted pair theorem. Consecutive derivative equations are charged first
at the generic point with its local length and then on one extra proper cut. -/

lemma extraCost_eq (k : ℕ) (x y xbar ybar : Class4) :
    (extraCost k x y xbar ybar : ℚ) = specialCost k x y xbar +
      ((I4 x y J0Class4 ybar : ℚ) + (I4 x y UClass4 ybar : ℚ) +
        12 * (I4 x y (scaleCap4 3 ybar.1, 0) ybar : ℚ)) := by
  unfold extraCost specialCost
  push_cast
  ring

lemma extraCostAsym_eq (k : ℕ) (x y xbar ybar : Class4) :
    (extraCostAsym k x y xbar ybar : ℚ) = specialCost k x y xbar +
      ((I4 x y J0Class4 ybar : ℚ) + (I4 x y UClass4 ybar : ℚ) +
        12 * (I4 x y (addCap4 xbar.1 (scaleCap4 2 ybar.1), 0) ybar : ℚ)) := by
  unfold extraCostAsym specialCost
  push_cast
  ring

/-- Asymmetric weighted pair theorem allowing distinct caps `(xbar, ybar)`. -/
theorem weighted_pair_bound_asym {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    {C0 C1 : Cap4} {B0 g0 a f : ℕ} {σ : Share} (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    {H0' : Poly5} (hH0'_ne : H0' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (C0, B0))
    (hguards : guards39 k xbar ybar C0 B0 g0 C1 a f = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : Offer M F Γ_pair σ a f B0 g0 C1)
    {D : ℕ → Poly4} {g : ℕ} (hg : 1 ≤ g) (hD0 : D 0 = P2) (hDcap : ∀ i < g, HasCap4 (D i) ybar)
    (hextra : 1 < g → extraGuardsAsym k xbar ybar = true)
    (hlen : ∀ S, ∀ hm : (Ideal.span {P1,P2}).IsMinimalPrime S, IsResidualSurf S →
      (weight D g S : ℕ∞) ≤ LengthAt4 (Ideal.span {P1,P2}) S hm.isPrime) :
    (∑ γ ∈ Γ_pair, σ γ * (weight D g (pointKer4 (jetPoint M F γ)) : ℚ)) ≤
      pairCostQ k x y xbar ybar C0 B0 g0 C1 (2*f+1) 1 +
        ((g-1 : ℕ) : ℚ) * (extraCostAsym k x y xbar ybar : ℚ) := by
  classical
  have hguard_copy := hguards
  simp only [guards39,Bool.and_eq_true] at hguards
  obtain ⟨⟨⟨hguards,_⟩,_⟩,_⟩ := hguards
  unfold pairGuardsBool at hguards
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg0, hg1⟩, hB0_pos⟩, hB0_lt⟩, hB1_pos⟩, hB1_lt⟩,
    hxbar_u⟩, hxbar_lt⟩, hL0_pos⟩, heps_k⟩, hg_ray4⟩, hg_Y0J0⟩, hg_C0⟩, hg_R0Y0⟩, hg_R1Y0⟩
  obtain ⟨Γ_spec,hspec,hrest⟩ := special_surfaces M F hlo hhi Dpole hres hk hx hy hxbar hybar
    hle_x hle_y hP1_irr hndvd hP1_cap hP2_cap hxbar_u hxbar_lt hg_Y0J0 hsub
  let Γ_res := Γ_pair \ Γ_spec
  let J12 : Ideal Poly4 := Ideal.span {P1, P2}
  let AllMin : Finset (Ideal Poly4) := J12.minimalPrimesFinset
  have hAll_min : ∀ S ∈ AllMin, J12.IsMinimalPrime S := fun S hS => Ideal.mem_minimalPrimesFinset.mp hS
  have hAll_cov : ∀ γ ∈ Γ_pair, ∃ S ∈ AllMin, S ≤ pointKer4 (jetPoint M F γ) := fun γ hγ => by
    have hle : J12 ≤ pointKer4 (jetPoint M F γ) := by
      rw [Ideal.span_le]; rintro f (rfl | rfl)
      · exact RingHom.mem_ker.mpr (hvan1 γ hγ)
      · exact RingHom.mem_ker.mpr (hvan2 γ hγ)
    have : (pointKer4 (jetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨S, hS, hSle⟩ := Ideal.exists_minimalPrimes_le hle
    exact ⟨S, Ideal.mem_minimalPrimesFinset.mpr hS, hSle⟩
  let Surfs := AllMin.filter IsResidualSurf
  have hSurfs_res : ∀ S ∈ Surfs, IsResidualSurf S := fun S hS => (Finset.mem_filter.mp hS).2
  have hSurf_min : ∀ S ∈ Surfs, J12.IsMinimalPrime S := fun S hS =>
    hAll_min S (Finset.mem_filter.mp hS).1
  let W := weight D g
  let w := fun γ : K => W (pointKer4 (jetPoint M F γ))
  let score := priority W (IsTypeI H0' g0)
  let G := fun S : Ideal Poly4 => Γ_res.filter fun γ =>
    S ≤ pointKer4 (jetPoint M F γ) ∧
      ∀ R ∈ Surfs, R ≤ pointKer4 (jetPoint M F γ) → score R ≤ score S
  have hW : ∀ S ∈ Surfs, 1 ≤ W S := by
    intro S hS
    apply weight_pos hg
    rw [hD0]
    exact (hSurf_min S hS).le (Ideal.subset_span (by simp))
  have hcov : Γ_res ⊆ Surfs.biUnion G := by
    intro γ hγ
    obtain ⟨S,hS,hle⟩ := hAll_cov γ (Finset.mem_sdiff.mp hγ).1
    have hin : S ∈ Surfs := Finset.mem_filter.mpr ⟨hS,hrest γ hγ S (hAll_min S hS) hle⟩
    let V := Surfs.filter fun R => R ≤ pointKer4 (jetPoint M F γ)
    have hn : V.Nonempty := ⟨S,Finset.mem_filter.mpr ⟨hin,hle⟩⟩
    obtain ⟨R,hR,hm⟩ := Finset.exists_max_image V score hn
    exact Finset.mem_biUnion.mpr ⟨R,(Finset.mem_filter.mp hR).1,
      Finset.mem_filter.mpr ⟨hγ,(Finset.mem_filter.mp hR).2,
        fun A ha hleA => hm A (Finset.mem_filter.mpr ⟨ha,hleA⟩)⟩⟩
  have hGsub : ∀ S ∈ Surfs, G S ⊆ Γ_pair :=
    fun _ _ _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  have hon : ∀ S ∈ Surfs, ∀ γ ∈ G S, S ≤ pointKer4 (jetPoint M F γ) :=
    fun _ _ _ h => (Finset.mem_filter.mp h).2.1
  have hpri : ∀ S ∈ Surfs, ∀ γ ∈ G S, ∀ R, J12.IsMinimalPrime R →
      R ≤ pointKer4 (jetPoint M F γ) → R ∈ Surfs ∧ score R ≤ score S := by
    intro S _ γ hγ R hR hle
    have hr : R ∈ Surfs := Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hR,
      hrest γ (Finset.mem_filter.mp hγ).1 R hR hle⟩
    exact ⟨hr,(Finset.mem_filter.mp hγ).2.2 R hr hle⟩
  have hper : ∀ S ∈ Surfs, σ.total (G S) ≤ surfaceCost k xbar ybar C0 B0 g0 C1 (2*f+1) 1 S := by
    intro S hS
    refine hvanH1.price hC0 hC1 hguard_copy (hSurfs_res S hS) (hGsub S hS) (hon S hS) ?_
    intro B' g' hgr
    exact incident_bound M F hlo hhi h22J hk hx hy hxbar hybar hle_x hle_y
      hP1_irr hndvd hP1_cap hP2_cap hC0 hC1 hH0'_ne hH0'_prim hH0'_deg hH0'_cap
      hgr hsub hvanH0 hg hD0 hDcap
      Surfs hSurf_min hSurfs_res G hGsub hon hpri S hS
  let T := Surfs.sigma fun S => Finset.range (W S)
  have hsumW : ∀ E0 E1 : Class4, Chamber4 E0.1 → Chamber4 E1.1 →
      ∑ a ∈ T, mixedDeg4 ![E0,E1,unitClass4,unitClass4] a.1 {0,1} ≤ (I4 x y E0 E1 : ℚ) := by
    intro E0 E1 h0 h1
    dsimp only [T]
    rw [sum_replicated Surfs W (fun S => mixedDeg4 ![E0,E1,unitClass4,unitClass4] S {0,1})]
    exact sum_surfs_weighted hx hy h0 h1 hP1_irr hndvd hP1_cap hP2_cap Surfs hSurf_min W
      (fun S hS => hlen S (hSurf_min S hS) (hSurfs_res S hS))
  have hpaid : specialCost k x y xbar + (∑ a ∈ T, σ.total (G a.1)) ≤
      pairCostQ k x y xbar ybar C0 B0 g0 C1 (2*f+1) 1 :=
    (add_le_add le_rfl (Finset.sum_le_sum fun a ha => hper a.1 (Finset.mem_sigma.mp ha).1)).trans
      (sum_surfaceCost T Sigma.fst k x y xbar ybar B0 g0 (2*f+1) 1 hC0 hC1 hsumW)
  have hsum_I4 : ∀ E0 E1 : Class4, Chamber4 E0.1 → Chamber4 E1.1 →
      ∑ S ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ (I4 x y E0 E1 : ℚ) := fun E0 E1 h0 h1 =>
    sum_surfs_mixedDeg4_le_I4 hx hy h0 h1 hP1_irr hndvd hP1_cap hP2_cap Surfs hSurf_min
  have hGbad : ∀ S ∈ Surfs,
      (((G S).filter fun γ => W S < w γ).card : ℚ) ≤ excessDegreeAsym S xbar ybar := by
    intro S hS
    by_cases hbig : 1 < g
    · have hcheck := hextra hbig
      have hU : mixedDeg4 ![UClass4,ybar,unitClass4,unitClass4] S {0,1} < (p7000 : ℚ) := by
        have hle : mixedDeg4 ![UClass4,ybar,unitClass4,unitClass4] S {0,1} ≤ (I4 x y UClass4 ybar : ℚ) :=
          (Finset.single_le_sum (fun R hR => mixedDeg4_nonneg ![UClass4,ybar,unitClass4,unitClass4]
            R {0,1} (by simpa using (hSurfs_res R hR).dim2)) hS).trans
            (hsum_I4 UClass4 ybar chamber4_U hybar)
        have hmon : I4 x y UClass4 ybar ≤ I4 xbar ybar UClass4 ybar :=
          I4_mono hxbar hy hybar chamber4_U chamber4_U hybar hle_x hle_y (leClass4_refl _) (leClass4_refl _)
        have hi : I4 xbar ybar UClass4 ybar = M4 xbar.1 ybar.1 ybar.1 := by
          unfold I4 M4 M4Z cap4Z UClass4; ring
        unfold extraGuardsAsym at hcheck
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
        exact hle.trans_lt (by exact_mod_cast (hmon.trans_eq hi).trans_lt hcheck.2)
      refine jump_count_asym M F hlo hhi h22J hk hxbar hybar hcheck hP1_irr hndvd
        (hasCap4_mono hle_x hP1_cap) (hasCap4_mono hle_y hP2_cap)
        (hSurfs_res S hS) (hSurf_min S hS) hU hDcap ((hGsub S hS).trans hsub) (hon S hS) ?_
      exact fun γ hγ R hR hle => (priority_le (hpri S hS γ hγ R hR hle).2).1
    · have he : ((G S).filter fun γ => W S < w γ) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        exact fun γ _ => not_lt.mpr ((weight_le D g _).trans ((le_of_not_gt hbig).trans (hW S hS)))
      rw [he, Finset.card_empty, Nat.cast_zero]
      exact excessDegreeAsym_nonneg (hSurfs_res S hS).dim2 xbar ybar
  have hexcess : specialCost k x y xbar +
      (∑ S ∈ Surfs, (((G S).filter fun γ => W S < w γ).card : ℚ)) ≤
        (extraCostAsym k x y xbar ybar : ℚ) := by
    rw [extraCostAsym_eq]
    refine add_le_add le_rfl ((Finset.sum_le_sum hGbad).trans ?_)
    unfold excessDegreeAsym
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (add_le_add (hsum_I4 J0Class4 ybar chamber4_J0 hybar)
      (hsum_I4 UClass4 ybar chamber4_U hybar))
      (mul_le_mul_of_nonneg_left (hsum_I4 (addCap4 xbar.1 (scaleCap4 2 ybar.1),0) ybar
        (chamber4_add hxbar (chamber4_scale hybar 2)) hybar) (by norm_num))
  refine (σ.charge G Surfs W w hcov hW (fun γ => weight_le D g _)).trans ?_
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hspec (Nat.cast_nonneg g)) le_rfl)
    le_rfl).trans ?_
  refine le_trans ?_ (add_le_add hpaid (mul_le_mul_of_nonneg_left hexcess (Nat.cast_nonneg (g-1))))
  rw [Nat.cast_sub hg, Nat.cast_one]
  dsimp only [T]
  exact le_of_eq (by ring)

theorem weighted_pair_bound {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    {C0 C1 : Cap4} {B0 g0 a f : ℕ} {σ : Share} (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    {H0' : Poly5} (hH0'_ne : H0' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (C0, B0))
    (hguards : guards39 k xbar ybar C0 B0 g0 C1 a f = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : Offer M F Γ_pair σ a f B0 g0 C1)
    {D : ℕ → Poly4} {g : ℕ} (hg : 1 ≤ g) (hD0 : D 0 = P2) (hDcap : ∀ i < g, HasCap4 (D i) ybar)
    (hextra : 1 < g → xbar = ybar ∧ extraGuards k ybar = true)
    (hlen : ∀ S, ∀ hm : (Ideal.span {P1,P2}).IsMinimalPrime S, IsResidualSurf S →
      (weight D g S : ℕ∞) ≤ LengthAt4 (Ideal.span {P1,P2}) S hm.isPrime) :
    (∑ γ ∈ Γ_pair, σ γ * (weight D g (pointKer4 (jetPoint M F γ)) : ℚ)) ≤
      pairCostQ k x y xbar ybar C0 B0 g0 C1 (2*f+1) 1 +
        ((g-1 : ℕ) : ℚ) * (extraCost k x y xbar ybar : ℚ) := by
  by_cases hbig : 1 < g
  · obtain ⟨rfl, hcheck⟩ := hextra hbig
    have h1 := weighted_pair_bound_asym M F hlo hhi Dpole hres h22J hk hx hy hxbar hybar
      hle_x hle_y hP1_irr hndvd hP1_cap hP2_cap hC0 hC1 hH0'_ne hH0'_prim hH0'_deg hH0'_cap
      hguards hsub hvan1 hvan2 hvanH0 hvanH1 hg hD0 hDcap
      (fun _ => by rwa [extraGuardsAsym_self]) hlen
    rwa [extraCostAsym_self] at h1
  · have hg1 : g - 1 = 0 := by omega
    have h1 := weighted_pair_bound_asym M F hlo hhi Dpole hres h22J hk hx hy hxbar hybar
      hle_x hle_y hP1_irr hndvd hP1_cap hP2_cap hC0 hC1 hH0'_ne hH0'_prim hH0'_deg hH0'_cap
      hguards hsub hvan1 hvan2 hvanH0 hvanH1 hg hD0 hDcap
      (fun h => (hbig h).elim) hlen
    simpa only [hg1, Nat.cast_zero, zero_mul, add_zero] using h1

/-- Ordinary pair bound via one auxiliary equation. -/
theorem cascade_pair_bound_Q {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    {C0 C1 : Cap4} {B0 g0 a f : ℕ} {σ : Share} (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    {H0' : Poly5} (hH0'_ne : H0' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (C0, B0))
    (hguards : guards39 k xbar ybar C0 B0 g0 C1 a f = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : Offer M F Γ_pair σ a f B0 g0 C1) :
    σ.total Γ_pair ≤ pairCostQ k x y xbar ybar C0 B0 g0 C1 (2*f+1) 1 := by
  classical
  let D := fun _ : ℕ => P2
  have hQ := weighted_pair_bound M F hlo hhi Dpole hres h22J hk hx hy hxbar hybar hle_x hle_y
    hP1_irr hndvd hP1_cap hP2_cap hC0 hC1 hH0'_ne hH0'_prim hH0'_deg hH0'_cap
    hguards hsub hvan1 hvan2 hvanH0 hvanH1
    (D := D) (g := 1) le_rfl rfl (fun _ _ => hasCap4_mono hle_y hP2_cap)
    (by omega) (fun S hm _ => by
      rw [weight_one (D := D) (show D 0 ∈ S from hm.le (Ideal.subset_span (by simp [D])))]
      simpa using one_le_lengthAt4 hm)
  have he : ∀ γ ∈ Γ_pair, weight D 1 (pointKer4 (jetPoint M F γ)) = 1 :=
    fun γ hγ => weight_one (RingHom.mem_ker.mpr (hvan2 γ hγ))
  rw [Finset.sum_congr rfl (fun γ hγ => congrArg (fun r : ℕ => σ γ * (r : ℚ)) (he γ hγ))] at hQ
  simpa [Share.total] using hQ

end

end Koala7014.CascadePair
