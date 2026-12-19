import ProximityPrize.SubmissionLower.AccountSurfaces7024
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

noncomputable local instance : CommRing Poly4 := inferInstance

open Koala7024.Contact
open scoped Classical
noncomputable section

/-- The usual per-surface estimate remains valid under priority by contact
length. On the isolated-curve step we replace the second equation to remove
interference by components of lower priority. -/
lemma incident_bound {u del} (M : P1.ModelAt 34805 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 976 ≤ M.overhead) (hhi : M.overhead ≤ 3623)
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    {C0 C1 : Cap4} {B0 g0 B1 g1 : ℕ} (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    {H0' H1' : Poly5} (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (C0, B0))
    (hH1'_deg : H1'.natDegree ≤ B1) (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (C1, B1))
    (hguards : pairGuardsBool k xbar ybar C0 B0 g0 C1 B1 g1 = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g1, ∀ r1 ≤ g1,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0)
    {D : ℕ → Poly4} {g : ℕ} (hg : 1 ≤ g) (hD0 : D 0 = P2) (hDcap : ∀ i < g, HasCap4 (D i) ybar)
    (Surfs : Finset (Ideal Poly4))
    (hSurf_min : ∀ S ∈ Surfs, (Ideal.span {P1,P2}).IsMinimalPrime S)
    (hSurfs_res : ∀ S ∈ Surfs, IsResidualSurf S)
    (Γ_S_of : Ideal Poly4 → Finset K)
    (hsubS : ∀ S ∈ Surfs, Γ_S_of S ⊆ Γ_pair)
    (honS : ∀ S ∈ Surfs, ∀ γ ∈ Γ_S_of S, S ≤ pointKer4 (jetPoint M F γ))
    (hpri : ∀ S ∈ Surfs, ∀ γ ∈ Γ_S_of S, ∀ R, (Ideal.span {P1,P2}).IsMinimalPrime R →
      R ≤ pointKer4 (jetPoint M F γ) → R ∈ Surfs ∧
      priority (weight D g) (IsTypeI H0' g0) R ≤ priority (weight D g) (IsTypeI H0' g0) S) :
    ∀ S ∈ Surfs, ((Γ_S_of S).card : ℚ) ≤ surfaceCost k xbar ybar C0 B0 g0 C1 B1 g1 S := by
  classical
  unfold pairGuardsBool at hguards
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg0, hg1⟩, hB0_pos⟩, hB0_lt⟩, hB1_pos⟩, hB1_lt⟩,
    hxbar_u⟩, hxbar_lt⟩, hL0_pos⟩, heps_k⟩, hg_ray4⟩, hg_Y0J0⟩, hg_C0⟩, hg_R0Y0⟩, hg_R1Y0⟩
  let kM : ℕ := b7000 + M.overhead.toNat
  let L0 : Cap4 := pairL0 xbar.1 ybar.1 C0
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, B1)
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let a1 : Class4 := (C0, B0 + (B0 - 1) * p7000)
  let A1 : Class4 := (C1, B1 * (p7000 + 1))
  let r0 : ℕ := g0 + 1
  let r1 : ℕ := g1 + 1
  let Dcl : Class4 := pairDcl C0 B0 g0 C1 B1
  let N : Cap4 := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat : Class4 := pairA1hat C1 B1 g1
  have hL0_ch : Chamber4 L0 := chamber4_env4 _ _ _ _
  have hDcl_ch : Chamber4 Dcl.1 := chamber4_max (chamber4_scale hC0 r0) hC1
  have hN_ch : Chamber4 N := chamber4_env4 _ _ _ _
  have hK_le : Kcost1 T7014 kM L0 ≤ Kcost1 T7014 k L0 := Kcost1_mono_k hk heps_k
  have hI4_mono_xy : ∀ c3 c4 : Class4, Chamber4 c3.1 → Chamber4 c4.1 →
      I4 x y c3 c4 ≤ I4 xbar ybar c3 c4 := fun c3 c4 hc3 hc4 =>
    I4_mono hxbar hy hybar hc3 hc3 hc4 hle_x hle_y (leClass4_refl c3) (leClass4_refl c4)
  let isVert (R : Ideal Poly4) : Prop :=
    ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 3) f ∈ R
  -- Step 3: Select generic Type I / Type II cuts for `H0'` and `H1'` on `Surfs`, plus `F0_comb`!
  obtain ⟨F0_I, F0_II, c0I, c0II, hF0I_eq, hF0II_eq, hF0I_deg, hF0I_cap, hF0II_deg, hF0II_cap,
    hF0I_I, hF0I_II, hF0II_II⟩ :=
    select_typeI_typeII hH0'_ne hH0'_prim hH0'_deg hH0'_cap Surfs hSurfs_res
  obtain ⟨c_comb, F0_comb, hc_comb_ne, hF0comb_eq, hF0comb_deg, hF0comb_cap, hF0comb_nz⟩ :=
    exists_combined_H0_cut hF0I_deg hF0I_cap hF0II_deg hF0II_cap Surfs hF0I_I hF0I_II hF0II_II
  obtain ⟨F1_I, F1_II, c1I, c1II, hF1I_eq, hF1II_eq, hF1I_deg, hF1I_cap, hF1II_deg, hF1II_cap,
    hF1I_I, hF1I_II, hF1II_II⟩ :=
    select_typeI_typeII hH1'_ne hH1'_prim hH1'_deg hH1'_cap Surfs hSurfs_res
  -- Guards on EVERY `S ∈ Surfs` (including the 5th ray `K0Class4`!):
  have hS_guard : ∀ S ∈ Surfs,
      mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) := fun S hS => by
    have hle_I4 : ∀ E0 E1 : Class4, Chamber4 E0.1 → Chamber4 E1.1 →
        mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ (I4 xbar ybar E0 E1 : ℚ) := fun E0 E1 h0 h1 => by
      have hsingle : mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤
          ∑ S' ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S' {0, 1} :=
        Finset.single_le_sum (fun S' hS' => mixedDeg4_nonneg _ S' {0, 1}
          (by simpa using (hSurfs_res S' hS').dim2)) hS
      have hsum := sum_surfs_mixedDeg4_le_I4 hx hy h0 h1 hP1_irr hndvd hP1_cap hP2_cap Surfs hSurf_min
      have hmono : (I4 x y E0 E1 : ℚ) ≤ (I4 xbar ybar E0 E1 : ℚ) := by exact_mod_cast hI4_mono_xy E0 E1 h0 h1
      linarith
    have hI_YU : I4 xbar ybar Y0Class4 UClass4 ≤ M4 xbar.1 ybar.1 ray4 := by
      have h1 : I4 xbar ybar Y0Class4 UClass4 = M4 xbar.1 ybar.1 Y0Class4.1 := by
        unfold I4 M4 M4Z cap4Z UClass4 Y0Class4; ring
      rw [h1]; exact M4_mono_right hxbar hybar ⟨by decide, by decide, by decide, by decide⟩
    have hI_ZU : I4 xbar ybar Z0Class4 UClass4 ≤ M4 xbar.1 ybar.1 ray4 := by
      have h1 : I4 xbar ybar Z0Class4 UClass4 = M4 xbar.1 ybar.1 Z0Class4.1 := by
        unfold I4 M4 M4Z cap4Z UClass4 Z0Class4; ring
      rw [h1]; exact M4_mono_right hxbar hybar ⟨by decide, by decide, by decide, by decide⟩
    have hI_JU : I4 xbar ybar J0Class4 UClass4 ≤ M4 xbar.1 ybar.1 ray4 := by
      have h1 : I4 xbar ybar J0Class4 UClass4 = M4 xbar.1 ybar.1 J0Class4.1 := by
        unfold I4 M4 M4Z cap4Z UClass4 J0Class4; ring
      rw [h1]; exact M4_mono_right hxbar hybar ⟨by decide, by decide, by decide, by decide⟩
    have hI_KU : I4 xbar ybar K0Class4 UClass4 = M4 xbar.1 ybar.1 ray4 := by
      unfold I4 M4 M4Z cap4Z UClass4 K0Class4; ring
    have hI_YR0 : I4 xbar ybar Y0Class4 R0 = I4 xbar ybar R0 Y0Class4 := I4_symm23 _ _ _ _
    have hI_YR1 : I4 xbar ybar Y0Class4 R1 = I4 xbar ybar R1 Y0Class4 := I4_symm23 _ _ _ _
    have hI_UA0 : I4 xbar ybar UClass4 A0 = M4 xbar.1 ybar.1 C0 := by unfold I4 M4 M4Z cap4Z UClass4 A0; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hle_I4 Y0Class4 UClass4 chamber4_Y0 chamber4_U).trans_lt (by exact_mod_cast hI_YU.trans_lt hg_ray4)
    · exact (hle_I4 Z0Class4 UClass4 chamber4_Z0 chamber4_U).trans_lt (by exact_mod_cast hI_ZU.trans_lt hg_ray4)
    · exact (hle_I4 J0Class4 UClass4 chamber4_J0 chamber4_U).trans_lt (by exact_mod_cast hI_JU.trans_lt hg_ray4)
    · exact (hle_I4 K0Class4 UClass4 chamber4_K0 chamber4_U).trans_lt (by rw [hI_KU]; exact_mod_cast hg_ray4)
    · exact (hle_I4 Y0Class4 R0 chamber4_Y0 hC0).trans_lt (by rw [hI_YR0]; exact_mod_cast hg_R0Y0)
    · exact (hle_I4 Y0Class4 R1 chamber4_Y0 hC1).trans_lt (by rw [hI_YR1]; exact_mod_cast hg_R1Y0)
    · exact (hle_I4 UClass4 A0 chamber4_U hC0).trans_lt (by rw [hI_UA0]; exact_mod_cast hg_C0)
  have hvan_FI : ∀ {H' F_I : Poly5} {g : ℕ} {cI : Fin (g + 1) → L},
      F_I = ∑ i : Fin (g + 1), Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cI i))) * hasseZ5 i.1 H' →
      (∀ γ ∈ Γ_pair, ∀ r0 ≤ g, ∀ r1 ≤ g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H'))) = 0) →
      ∀ γ ∈ Γ_pair, ∀ r ≤ g, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F_I)) = 0 := by
    intro H' F_I g cI hEq hV γ hγ r hr
    rw [hEq, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hasseDeriv_C_mul_poly5, map_mul, map_mul]
    rw [hV γ hγ i.1 (Nat.le_of_lt_succ i.2) r hr, mul_zero]
  have hvan_FII : ∀ {H' F_II : Poly5} {B g : ℕ} {cII : Fin (B + 1) → L} {S : Ideal Poly4},
      F_II = ∑ j : Fin (B + 1), Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cII j))) * swapZVConj (H'.coeff j.1) →
      ¬ IsTypeI H' g S →
      ∀ γ ∈ Γ_pair, S ≤ pointKer4 (jetPoint M F γ) →
      ∀ r ≤ g, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F_II)) = 0 := by
    intro H' F_II B g cII S hEq hII γ hγ_pair honS r hr
    rw [hEq, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hasseDeriv_C_mul_poly5, hasseDeriv_swapZVConj, map_mul, map_mul]
    have hmem : hasseZ4 r (H'.coeff j.1) ∈ S := by
      by_contra hnot; exact hII ⟨r, hr, j.1, hnot⟩
    have h0 : MvPolynomial.eval (jetPoint M F γ) (hasseZ4 r (H'.coeff j.1)) = 0 :=
      RingHom.mem_ker.mp (honS hmem)
    have hev := aeval_jetPoint_specFrob_swapZVConj M F (hsub hγ_pair) (hasseZ4 r (H'.coeff j.1))
    change MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cII j))))) *
        MvPolynomial.eval (jetPoint M F γ) (specFrob (swapZVConj (hasseZ4 r (H'.coeff j.1)))) = 0
    change MvPolynomial.eval (jetPoint M F γ) (specFrob (swapZVConj (hasseZ4 r (H'.coeff j.1)))) = _ at hev
    rw [hev, show MvPolynomial.aeval (jetPoint M F γ) (hasseZ4 r (H'.coeff j.1)) = 0 from h0, map_zero, mul_zero]
  -- Step 4: Per-surface bound on EVERY `S ∈ Surfs` using all 5 generators `{U, Y0, Z0, J0, K0}`!
  let beta0 : ℚ := max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ))
  let beta1 : ℚ := max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ))
  let K : ℕ := Kcost1 T7014 k L0
  let surfRHS (S : Ideal Poly4) : ℚ :=
    mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
    mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
    ((Dcl.2 : ℚ) * mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
      ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, A0, unitClass4, unitClass4] S {0, 1} +
      ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, A0, unitClass4, unitClass4] S {0, 1} +
      ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
      ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, A0, unitClass4, unitClass4] S {0, 1}) / (r0 : ℚ) +
    (1 / 10000 : ℚ) * (
      ((N.1 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
        ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
      ((N.2.2.2 - 2 * N.2.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
        ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
      ((N.2.2.2 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
        ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
      ((N.2.1 + N.2.2.1 - N.2.2.2 : ℕ) : ℚ) * (mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
        ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1})) +
    ((K : ℚ) / 10000) * (
      beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1}) +
      beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1}))
  have hper_surf : ∀ S ∈ Surfs, ((Γ_S_of S).card : ℚ) ≤ surfRHS S := by
    intro S hS
    have hRes := hSurfs_res S hS
    haveI : S.IsPrime := hRes.isPrime
    obtain ⟨hgYU, hgZU, hgJU, hgKU, hgYR0, hgYR1, hgUA0⟩ := hS_guard S hS
    let F0_S : Poly5 := if IsTypeI H0' g0 S then F0_I else F0_II
    let F1_S : Poly5 := if IsTypeI H1' g1 S then F1_I else F1_II
    have hF0_deg : F0_S.natDegree ≤ B0 := by dsimp only [F0_S]; split_ifs <;> assumption
    have hF0_cap : ∀ j, HasCap4 (F0_S.coeff j) R0 := fun j => by
      dsimp only [F0_S]; split_ifs
      · exact hF0I_cap j
      · exact hasCap4_mono (c1 := (C0, 0)) (c2 := R0) ⟨leCap4_refl C0, Nat.zero_le B0⟩ (hF0II_cap j)
    have hF0_nz : ∃ j, F0_S.coeff j ∉ S := by
      dsimp only [F0_S]; split_ifs with hI
      · exact hF0I_I S hS hI
      · exact hF0II_II S hS hI
    have hF0_prop : specFrob F0_S ∉ S := surface_proper_cut hRes hC0 hF0_nz hF0_cap hgYU hgYR0
    have hF1_deg : F1_S.natDegree ≤ B1 := by dsimp only [F1_S]; split_ifs <;> assumption
    have hF1_cap : ∀ j, HasCap4 (F1_S.coeff j) R1 := fun j => by
      dsimp only [F1_S]; split_ifs
      · exact hF1I_cap j
      · exact hasCap4_mono (c1 := (C1, 0)) (c2 := R1) ⟨leCap4_refl C1, Nat.zero_le B1⟩ (hF1II_cap j)
    have hF1_nz : ∃ j, F1_S.coeff j ∉ S := by
      dsimp only [F1_S]; split_ifs with hI
      · exact hF1I_I S hS hI
      · exact hF1II_II S hS hI
    have hF1_prop : specFrob F1_S ∉ S := surface_proper_cut hRes hC1 hF1_nz hF1_cap hgYU hgYR1
    have hΓS_sub_pair : Γ_S_of S ⊆ Γ_pair := hsubS S hS
    have hΓS_onS : ∀ γ ∈ Γ_S_of S, S ≤ pointKer4 (jetPoint M F γ) := honS S hS
    have hΓS_vanF0 : ∀ r ≤ g0, ∀ γ ∈ Γ_S_of S,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F0_S)) = 0 := fun r hr γ hγ => by
      dsimp only [F0_S]; split_ifs with hI
      · exact hvan_FI hF0I_eq hvanH0 γ (hΓS_sub_pair hγ) r hr
      · exact hvan_FII hF0II_eq hI γ (hΓS_sub_pair hγ) (hΓS_onS γ hγ) r hr
    have hΓS_vanF1 : ∀ r ≤ g1, ∀ γ ∈ Γ_S_of S,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F1_S)) = 0 := fun r hr γ hγ => by
      dsimp only [F1_S]; split_ifs with hI
      · exact hvan_FI hF1I_eq hvanH1 γ (hΓS_sub_pair hγ) r hr
      · exact hvan_FII hF1II_eq hI γ (hΓS_sub_pair hγ) (hΓS_onS γ hγ) r hr
    let JC := S ⊔ Ideal.span {specFrob F0_S}
    let Γ_onC (C : Ideal Poly4) : Finset K1.K := (Γ_S_of S).filter fun γ => C ≤ pointKer4 (jetPoint M F γ)
    let AllC := JC.minimalPrimesFinset.filter fun C => (Γ_onC C).Nonempty
    have hAllC_min : ∀ C ∈ AllC, JC.IsMinimalPrime C := fun C hC =>
      Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
    have hAllC_dim : ∀ C ∈ AllC, DimLE4 C 1 ∧ ¬ DimLE4 C 0 := fun C hC =>
      minimalPrime_surfCut_dim1 hRes.isPrime hRes.dim2 hRes.ndim1 hF0_prop (hAllC_min C hC)
    have hAllC_cov : Γ_S_of S ⊆ AllC.biUnion Γ_onC := fun γ hγ => by
      have hle : JC ≤ pointKer4 (jetPoint M F γ) := by
        refine sup_le (hΓS_onS γ hγ) ?_
        rw [Ideal.span_singleton_le_iff_mem]
        exact RingHom.mem_ker.mpr (by simpa [Polynomial.hasseDeriv_zero] using hΓS_vanF0 0 (Nat.zero_le g0) γ hγ)
      have : (pointKer4 (jetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
      obtain ⟨C, hCmin, hCle⟩ := Ideal.exists_minimalPrimes_le hle
      have hγC : γ ∈ Γ_onC C := Finset.mem_filter.mpr ⟨hγ, hCle⟩
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hCmin, ⟨γ, hγC⟩⟩, hγC⟩
    let isConstY (C : Ideal Poly4) : Prop :=
      ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 0) f ∈ C
    let VertC := AllC.filter fun C => isVert C
    let ConstYC := AllC.filter fun C => ¬ isVert C ∧ isConstY C
    let Curves := AllC.filter fun C => ¬ isVert C ∧ ¬ isConstY C
    have hA0_cap : HasCap4 (specFrob F0_S) A0 := by
      have h := hasCap4_specFrob hF0_deg hF0_cap
      exact hasCap4_mono (by
        simp only [A0, R0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
        exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩) h
    have hA0_div : ∀ (gen : Class4) (hgen : Chamber4 gen.1) (Sub : Finset (Ideal Poly4)),
        Sub ⊆ AllC → ∑ C ∈ Sub, curveDeg4 C gen ≤ mixedDeg4 ![gen, A0, unitClass4, unitClass4] S {0, 1} := fun gen hgen Sub hSub => by
      let cs : Fin 4 → Class4 := ![gen, A0, unitClass4, unitClass4]
      have hcov_c : CoversCoords4 cs := coversCoords4_of_unit (i := 2) (by simp [cs, leClass4, leCap4])
      have hch_c : ∀ i, Chamber4 (cs i).1 := fun i => by
        fin_cases i <;> first | exact hgen | exact hC0 | exact chamber4_unit
      have hdiv := divisorBound4_poly4 hcov_c S {0} 1 hRes.isPrime (by decide) (by simpa using hRes.dim2)
        (specFrob F0_S) (by simpa [cs] using hA0_cap) hF0_prop Sub id (fun _ => 1) (Set.injOn_id _)
        (fun C hC => ⟨hAllC_min C (hSub hC), one_le_lengthAt4 (hAllC_min C (hSub hC))⟩)
      have hsum_eq : ∑ C ∈ Sub, ((1 : ℕ) : ℚ) * mixedDeg4 cs C {0} = ∑ C ∈ Sub, curveDeg4 C gen := by
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [Nat.cast_one, one_mul]
        exact mixedDeg4_curve_eq_curveDeg4 (hAllC_dim C (hSub hC)).1 hch_c
          (by simp [cs, leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      dsimp only [id] at hdiv
      rw [hsum_eq] at hdiv
      simpa [cs, show insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0, 1} by decide] using hdiv
    have hVertC_le : ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) ≤ mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} := by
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
    have hConstYC_le : ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) ≤ mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} := by
      refine (Finset.sum_le_sum fun C hC => ?_).trans (hA0_div UClass4 chamber4_U ConstYC (Finset.filter_subset _ _))
      obtain ⟨hC_all, hCnv, hCcY⟩ := Finset.mem_filter.mp hC
      have hmin := hAllC_min C hC_all
      have hdim := hAllC_dim C hC_all
      obtain ⟨γ0, hγ0⟩ := (Finset.mem_filter.mp hC_all).2
      have hon0 := (Finset.mem_filter.mp hγ0).2
      have hcard1 : (Γ_onC C).card ≤ 1 :=
        constY_prime_count M F hmin.isPrime hCcY ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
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
      have hγ0_S : γ0 ∈ Γ_S_of S := (Finset.mem_filter.mp hγ0).1
      have hγ0_C : C ≤ pointKer4 (jetPoint M F γ0) := (Finset.mem_filter.mp hγ0).2
      have hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C :=
        fun f hf hm => hCnv ⟨f, hf, hm⟩
      have hdomY : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) f ∉ C :=
        fun f hf hm => hCnY ⟨f, hf, hm⟩
      have heps_kM : 1000 * lamMode1 T7014 kM L0 < 129 * p7000 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 1000 (lamMode1_mono_k hk)) heps_k
      let P3 : Poly4 := if IsTypeI H0' g0 S then specFrob F0_I else specFrob F0_comb
      have hP3_cap : HasCap4 P3 A0 := by
        dsimp only [P3]; split_ifs
        · exact hasCap4_mono (by
            simp only [A0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
            exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩)
            (hasCap4_specFrob hF0I_deg hF0I_cap)
        · exact hasCap4_mono (by
            simp only [A0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
            exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩)
            (hasCap4_specFrob hF0comb_deg hF0comb_cap)
      have hP3_inC : P3 ∈ C := by
        have hF0S_inC : specFrob F0_S ∈ C :=
          (hAllC_min C hC_all).le (Ideal.mem_sup_right (Ideal.subset_span rfl))
        dsimp only [P3, F0_S] at hF0S_inC ⊢
        split_ifs with hI
        · rw [ite_eq_left hI] at hF0S_inC; exact hF0S_inC
        · rw [ite_eq_right hI] at hF0S_inC
          rw [hF0comb_eq, map_add, map_mul]
          have hFI_inS : specFrob F0_I ∈ S := by
            dsimp only [specFrob]; rw [Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
            exact S.sum_mem fun j _ => S.mul_mem_right _ (hF0I_II S hS hI j)
          exact C.add_mem (hSC hFI_inS) (C.mul_mem_left _ hF0S_inC)
      have hproper : ∀ R, (Ideal.span {P1,P2}).IsMinimalPrime R → R ≤ C →
          weight D g S ≤ weight D g R → P3 ∉ R := by
        intro S0 hS0_min hS0_C hweight
        obtain ⟨hS0_Surfs,hprio⟩ := hpri S hS γ0 hγ0_S S0 hS0_min (hS0_C.trans hγ0_C)
        have hRes0 := hSurfs_res S0 hS0_Surfs
        haveI : S0.IsPrime := hRes0.isPrime
        obtain ⟨hgYU0, _, _, _, hgYR00, _, _⟩ := hS_guard S0 hS0_Surfs
        dsimp only [P3]; split_ifs with hI
        · have hS0_I : IsTypeI H0' g0 S0 := (priority_le hprio).2 hweight hI
          exact surface_proper_cut hRes0 hC0 (hF0I_I S0 hS0_Surfs hS0_I) hF0I_cap hgYU0 hgYR00
        · exact surface_proper_cut hRes0 hC0 (hF0comb_nz S0 hS0_Surfs) hF0comb_cap hgYU0 hgYR00
      have hSmin := hSurf_min S hS
      have hP1_S : P1 ∈ S := hSmin.le (Ideal.subset_span (by simp))
      have hP2_S : P2 ∈ S := hSmin.le (Ideal.subset_span (by simp))
      have hpos : 1 ≤ weight D g S := weight_pos hg (hD0.symm ▸ hP2_S)
      have hn : ¬ P1 ∣ P3 := fun hd => hproper S hSmin hSC le_rfl (S.mem_of_dvd hd hP1_S)
      obtain ⟨Q',hQ'cap,hmin3⟩ := isolate_weighted hP1_irr hndvd hD0 hDcap
        (weight_le D g S) hpos hCP (hAllC_dim C hC_all).2 (hSC hP1_S)
        (fun i hi => hSC (weight_spec _ _ _ i hi)) hP3_inC hn hproper
      have hL0_ge := env4_ge ((xbar.1.1 + ybar.1.1 + C0.1 : ℤ) - 3)
        ((xbar.1.2.1 + ybar.1.2.1 + C0.2.1 : ℤ) - 2)
        ((xbar.1.2.2.1 + ybar.1.2.2.1 + C0.2.2.1 : ℤ) - 1)
        ((xbar.1.2.2.2 + ybar.1.2.2.2 + C0.2.2.2 : ℤ) - 3)
      have hsum1 : xbar.1.1 + ybar.1.1 + C0.1 ≤ L0.1 + 3 := by
        have := hL0_ge.1; dsimp only [L0, pairL0]; omega
      have hsum2 : xbar.1.2.1 + ybar.1.2.1 + C0.2.1 ≤ L0.2.1 + 2 := by
        have := hL0_ge.2.1; dsimp only [L0, pairL0]; omega
      have hsum3 : xbar.1.2.2.1 + ybar.1.2.2.1 + C0.2.2.1 ≤ L0.2.2.1 + 1 := by
        have := hL0_ge.2.2.1; dsimp only [L0, pairL0]; omega
      have hsum4 : xbar.1.2.2.2 + ybar.1.2.2.2 + C0.2.2.2 ≤ L0.2.2.2 + 3 := by
        have := hL0_ge.2.2.2; dsimp only [L0, pairL0]; omega
      exact isolatedCurve22J_of_minimalPrime hL0_ch hL0_pos heps_kM hCP hdimC hdomZ hdomY hdegU
        hxbar hybar hC0 hsum1 hsum2 hsum3 hsum4 (hasCap4_mono hle_x hP1_cap) hQ'cap hP3_cap hmin3
    -- Construct `FiveSliceData S Curves` and partition `Curves` into the 5 disjoint groups!
    obtain ⟨data⟩ := exists_five_slice_data hRes hgYU hgZU hgJU hgKU Curves hCurves_props
    let G1 := Curves.filter fun C => if h : C ∈ Curves then ¬ CurveFull data F0_S g0 C h else False
    let G2 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ ¬ CurveGood data F0_S g0 C h else False
    let G3 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ CurveGood data F0_S g0 C h ∧ ¬ CurveFull data F1_S g1 C h else False
    let G4 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ CurveGood data F0_S g0 C h ∧ CurveFull data F1_S g1 C h ∧ ¬ CurveGood data F1_S g1 C h else False
    let G5 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ CurveGood data F0_S g0 C h ∧ CurveFull data F1_S g1 C h ∧ CurveGood data F1_S g1 C h else False
    have hCurves_part : ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) ≤
        ∑ C ∈ G1, ((Γ_onC C).card : ℚ) + ∑ C ∈ G2, ((Γ_onC C).card : ℚ) +
        ∑ C ∈ G3, ((Γ_onC C).card : ℚ) + ∑ C ∈ G4, ((Γ_onC C).card : ℚ) +
        ∑ C ∈ G5, ((Γ_onC C).card : ℚ) := by
      have hsub_u : Curves ⊆ G1 ∪ G2 ∪ G3 ∪ G4 ∪ G5 := fun C hC => by
        by_cases hf0 : CurveFull data F0_S g0 C hC
        · by_cases hg0' : CurveGood data F0_S g0 C hC
          · by_cases hf1 : CurveFull data F1_S g1 C hC
            · by_cases hg1' : CurveGood data F1_S g1 C hC
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0', hf1, hg1']⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0', hf1, hg1']⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0', hf1]⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0']⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0]⟩))))
      have hle_u := Finset.sum_le_sum_of_subset_of_nonneg (f := fun C => ((Γ_onC C).card : ℚ))
        hsub_u (fun _ _ _ => Nat.cast_nonneg _)
      have hunion_le : ∀ A B : Finset (Ideal Poly4),
          ∑ C ∈ A ∪ B, ((Γ_onC C).card : ℚ) ≤ ∑ C ∈ A, ((Γ_onC C).card : ℚ) + ∑ C ∈ B, ((Γ_onC C).card : ℚ) :=
        fun A B => by
          have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun C => ((Γ_onC C).card : ℚ))
          have hnn : 0 ≤ ∑ C ∈ A ∩ B, ((Γ_onC C).card : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          linarith
      linarith [hle_u, hunion_le (G1 ∪ G2 ∪ G3 ∪ G4) G5, hunion_le (G1 ∪ G2 ∪ G3) G4,
        hunion_le (G1 ∪ G2) G3, hunion_le G1 G2]
    have h22J_C : ∀ C ∈ Curves, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * curveDeg4 C (L0, 0) := fun C hC => by
      have h1 := h22J M F hlo hhi L0 C (hCurves_22J C hC) (Γ_onC C)
        ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
        (fun γ hγ f hf => RingHom.mem_ker.mp ((Finset.mem_filter.mp hγ).2 hf))
      rw [deg4Cap_eq_curveDeg4 (hCurves_props C hC).2.2.1 hL0_ch] at h1
      have hdeg_nn : 0 ≤ curveDeg4 C (L0, 0) := mixedDeg4_nonneg _ C {0} (by simpa using (hCurves_props C hC).2.2.1)
      have hK_Q : (Kcost1 T7014 kM L0 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK_le
      have h1' : (10000 : ℚ) * ((Γ_onC C).card : ℚ) ≤ (K : ℚ) * curveDeg4 C (L0, 0) := by
        have hcast : ((10000 * (Γ_onC C).card : ℕ) : ℚ) = (10000 : ℚ) * ((Γ_onC C).card : ℚ) := by push_cast; ring
        rw [← hcast]; exact h1.trans (mul_le_mul_of_nonneg_right hK_Q hdeg_nn)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 10000), mul_comm]
      exact h1'
    have hG1_le : ∑ C ∈ G1, ((Γ_onC C).card : ℚ) ≤ (1 / (r0 : ℚ)) * ∑ C ∈ G1, curveDeg4 C Dcl := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun C hC => ?_
      obtain ⟨hC_in, hcond⟩ := Finset.mem_filter.mp hC
      rw [dif_pos hC_in] at hcond
      have hC_all := (Finset.mem_filter.mp hC_in).1
      have hprops := hCurves_props C hC_in
      have hF0_inC : specFrob F0_S ∈ C := (hAllC_min C hC_all).le (Ideal.mem_sup_right (Ideal.subset_span rfl))
      have hnf := (curve_nonfull_count M F data hC_in hprops.1 hprops.2.2.1 hC0 hF0_deg hF0_cap hcond
        (jetPoint_injOn M F) ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun r hr γ hγ => hΓS_vanF0 r hr γ (Finset.mem_filter.mp hγ).1)).2 hF0_inC
      have ha1_eq : addClass4 R0 (scaleClass4 ((B0 - 1) * p7000) UClass4) = a1 := by
        simp [R0, a1, addClass4, addCap4, scaleClass4, scaleCap4, UClass4]
      rw [ha1_eq] at hnf
      have hr0_a1 : leClass4 (scaleClass4 r0 a1) Dcl := by
        change leClass4 (scaleClass4 r0 a1) (maxClass4 (scaleClass4 r0 a1) A1)
        exact leClass4_max_left (scaleClass4 r0 a1) A1
      have hsc := curveDeg4_mono hprops.2.2.1 (chamber4_scale hC0 r0) hDcl_ch hr0_a1
      rw [curveDeg4_scale hprops.2.2.1 hC0 r0] at hsc
      have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
      have hdiv : curveDeg4 C a1 ≤ (1 / (r0 : ℚ)) * curveDeg4 C Dcl := by
        rw [one_div_mul_eq_div, le_div_iff₀ hr0_pos, mul_comm]; exact hsc
      exact hnf.trans hdiv
    have hG3_le : ∑ C ∈ G3, ((Γ_onC C).card : ℚ) ≤ ∑ C ∈ G3, curveDeg4 C Dcl := by
      refine Finset.sum_le_sum fun C hC => ?_
      obtain ⟨hC_in, hcond⟩ := Finset.mem_filter.mp hC
      rw [dif_pos hC_in] at hcond
      have hprops := hCurves_props C hC_in
      have hnf := curve_nonfull_count M F data hC_in hprops.1 hprops.2.2.1 hC1 hF1_deg hF1_cap hcond.2.2
        (jetPoint_injOn M F) ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun r hr γ hγ => hΓS_vanF1 r hr γ (Finset.mem_filter.mp hγ).1)
      have hA1_eq : addClass4 R1 (scaleClass4 (B1 * p7000) UClass4) = A1 := by
        simp only [R1, A1, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, mul_zero, add_zero, mul_one]
        exact Prod.ext rfl (by rw [Nat.mul_add, mul_one, Nat.add_comm])
      have ha1'_le : leClass4 (addClass4 R1 (scaleClass4 ((B1 - 1) * p7000) UClass4)) A1 := by
        simp only [R1, A1, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
        refine ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_⟩
        have hsub1 : (B1 - 1) * p7000 ≤ B1 * p7000 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        rw [Nat.mul_add, mul_one, Nat.add_comm]
        exact Nat.add_le_add_right hsub1 B1
      have hleA1 : ((Γ_onC C).card : ℚ) ≤ curveDeg4 C A1 := by
        by_cases hm : specFrob F1_S ∈ C
        · exact (hnf.2 hm).trans (curveDeg4_mono hprops.2.2.1 (chamber4_add hC1 (chamber4_scale chamber4_U _)) hC1 ha1'_le)
        · rw [hA1_eq] at hnf; exact hnf.1 hm
      exact hleA1.trans (curveDeg4_mono hprops.2.2.1 hC1 hDcl_ch (by
        change leClass4 A1 (maxClass4 (scaleClass4 r0 a1) A1)
        exact leClass4_max_right (scaleClass4 r0 a1) A1))
    have hG5_le : ∑ C ∈ G5, ((Γ_onC C).card : ℚ) ≤
        ∑ C ∈ G5, curveDeg4 C Dcl + (1 / 10000 : ℚ) * ∑ C ∈ G5, curveDeg4 C (N, 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun C hC => ?_
      have hC_in := (Finset.mem_filter.mp hC).1
      exact (h22J_C C hC_in).trans (curveDeg4_envelope_26C (hCurves_props C hC_in).2.2.1 hC0 hC1)
    have hG1_G35_disj : Disjoint G1 (G3 ∪ G5) := by
      rw [Finset.disjoint_left]; intro C hC1 hC35
      have hC_in := (Finset.mem_filter.mp hC1).1
      have h1 := (Finset.mem_filter.mp hC1).2; rw [dif_pos hC_in] at h1
      rcases Finset.mem_union.mp hC35 with h3 | h5
      · have h := (Finset.mem_filter.mp h3).2; rw [dif_pos hC_in] at h; exact h1 h.1
      · have h := (Finset.mem_filter.mp h5).2; rw [dif_pos hC_in] at h; exact h1 h.1
    have hG3_G5_disj : Disjoint G3 G5 := by
      rw [Finset.disjoint_left]; intro C h3 h5
      have hC_in := (Finset.mem_filter.mp h3).1
      have hc3 := (Finset.mem_filter.mp h3).2; rw [dif_pos hC_in] at hc3
      have hc5 := (Finset.mem_filter.mp h5).2; rw [dif_pos hC_in] at hc5
      exact hc3.2.2 hc5.2.2.1
    -- Combine `G1` + `r0 * (G3 ∪ G5)` via `surface_cycle_mult_gen` on ALL 5 generators!
    have hmult_Dcl : (1 / (r0 : ℚ)) * ∑ C ∈ G1, curveDeg4 C Dcl +
        ∑ C ∈ G3, curveDeg4 C Dcl + ∑ C ∈ G5, curveDeg4 C Dcl ≤
        ((Dcl.2 : ℚ) * mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, A0, unitClass4, unitClass4] S {0, 1}) / (r0 : ℚ) := by
      have hgen_m : ∀ idx : Fin 5,
          ∑ C ∈ G1, curveDeg4 C (data.gen idx) + (r0 : ℚ) * (∑ C ∈ G3 ∪ G5, curveDeg4 C (data.gen idx)) ≤
            mixedDeg4 ![data.gen idx, A0, unitClass4, unitClass4] S {0, 1} := fun idx => by
        have h := surface_cycle_mult_gen hRes data idx hC0 hF0_deg hF0_cap hF0_prop
          (Finset.filter_subset _ _) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          hG1_G35_disj
          (fun C hC => (hAllC_min C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1).le (Ideal.mem_sup_right (Ideal.subset_span rfl)))
          (fun C hC => by
            have hC_in : C ∈ Curves := (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hC
            rcases Finset.mem_union.mp hC with h3 | h5
            · have h' := (Finset.mem_filter.mp h3).2; rw [dif_pos hC_in] at h'; exact h'.2.1
            · have h' := (Finset.mem_filter.mp h5).2; rw [dif_pos hC_in] at h'; exact h'.2.1)
        have hA0_eq : addClass4 R0 (scaleClass4 (B0 * p7000) UClass4) = A0 := by
          simp only [R0, A0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, mul_zero, add_zero, mul_one]
          exact Prod.ext rfl (by rw [Nat.mul_add, mul_one, Nat.add_comm])
        rw [hA0_eq] at h; exact h
      have h0 := hgen_m 0; have h1 := hgen_m 1; have h2 := hgen_m 2; have h3 := hgen_m 3; have h4 := hgen_m 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
      have hdecomp_sum : ∀ Sub : Finset (Ideal Poly4), Sub ⊆ Curves →
          ∑ C ∈ Sub, curveDeg4 C Dcl =
            (Dcl.2 : ℚ) * ∑ C ∈ Sub, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C K0Class4 := fun Sub hSub => by
        rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (hSub hC)).2.2.1 hDcl_ch]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hdecomp_sum G1 (Finset.filter_subset _ _), hdecomp_sum G3 (Finset.filter_subset _ _),
        hdecomp_sum G5 (Finset.filter_subset _ _)]
      have hunion_gen : ∀ g : Class4, ∑ C ∈ G3 ∪ G5, curveDeg4 C g =
          ∑ C ∈ G3, curveDeg4 C g + ∑ C ∈ G5, curveDeg4 C g := fun g => Finset.sum_union hG3_G5_disj
      rw [hunion_gen UClass4] at h0; rw [hunion_gen Y0Class4] at h1
      rw [hunion_gen Z0Class4] at h2; rw [hunion_gen J0Class4] at h3; rw [hunion_gen K0Class4] at h4
      have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
      rw [le_div_iff₀ hr0_pos]
      have hcomb := add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg Dcl.2))
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (Dcl.1.1 - Dcl.1.2.1))))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1))))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (Dcl.1.2.2.2 - Dcl.1.2.1))))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2)))
      have hlin_lhs : ((1 / (r0 : ℚ)) * ((Dcl.2 : ℚ) * ∑ C ∈ G1, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C K0Class4) +
          ((Dcl.2 : ℚ) * ∑ C ∈ G3, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C K0Class4) +
          ((Dcl.2 : ℚ) * ∑ C ∈ G5, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C K0Class4)) * (r0 : ℚ) =
          (Dcl.2 : ℚ) * (∑ C ∈ G1, curveDeg4 C UClass4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C UClass4 + ∑ C ∈ G5, curveDeg4 C UClass4)) +
          ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C Y0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C Y0Class4 + ∑ C ∈ G5, curveDeg4 C Y0Class4)) +
          ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C Z0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C Z0Class4 + ∑ C ∈ G5, curveDeg4 C Z0Class4)) +
          ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C J0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C J0Class4 + ∑ C ∈ G5, curveDeg4 C J0Class4)) +
          ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C K0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C K0Class4 + ∑ C ∈ G5, curveDeg4 C K0Class4)) := by
        field_simp [hr0_pos.ne']; ring
      rw [hlin_lhs]; exact hcomb
    -- Bound `G5` against `(N, 0)` via `surface_26F_good_gen` on generators `Y0, Z0, J0, K0`:
    have hG5_N_le : ∑ C ∈ G5, curveDeg4 C (N, 0) ≤
        ((N.1 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.2.2 - 2 * N.2.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.2.2 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.1 + N.2.2.1 - N.2.2.2 : ℕ) : ℚ) * (mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) := by
      have hgen_f : ∀ idx : Fin 5,
          ∑ C ∈ G5, curveDeg4 C (data.gen idx) ≤
            mixedDeg4 ![data.gen idx, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
              ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![data.gen idx, UClass4, unitClass4, unitClass4] S {0, 1} := fun idx =>
        surface_26F_good_gen hRes data idx hC1 hF1_nz hF1_deg hF1_cap hF1_prop (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h'.2.2.2)
      have h1 := hgen_f 1; have h2 := hgen_f 2; have h3 := hgen_f 3; have h4 := hgen_f 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hN_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
    -- Bound `G2` and `G4` via `h22J_C` + `surface_25V_exc_gen` on generators `Y0, Z0, J0, K0`:
    have hG2_le : ∑ C ∈ G2, ((Γ_onC C).card : ℚ) ≤
        ((K : ℚ) / 10000) * (beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1})) := by
      have hstep1 : ∑ C ∈ G2, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * ∑ C ∈ G2, curveDeg4 C (L0, 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun C hC => h22J_C C (Finset.mem_filter.mp hC).1
      refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hgen_e : ∀ idx : Fin 5,
          ∑ C ∈ G2, curveDeg4 C (data.gen idx) ≤
            beta0 * mixedDeg4 ![data.gen idx, R0, unitClass4, unitClass4] S {0, 1} := fun idx =>
        surface_25V_exc_gen hRes data idx hC0 hB0_lt hg0 hF0_nz hF0_deg hF0_cap (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h')
      have h1 := hgen_e 1; have h2 := hgen_e 2; have h3 := hgen_e 3; have h4 := hgen_e 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hL0_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum := add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (L0.1 - L0.2.1)))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (L0.2.2.2 - 2 * L0.2.2.1))))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (L0.2.2.2 - L0.2.1))))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (L0.2.1 + L0.2.2.1 - L0.2.2.2)))
      exact hsum.trans_eq (by ring)
    have hG4_le : ∑ C ∈ G4, ((Γ_onC C).card : ℚ) ≤
        ((K : ℚ) / 10000) * (beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1})) := by
      have hstep1 : ∑ C ∈ G4, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * ∑ C ∈ G4, curveDeg4 C (L0, 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun C hC => h22J_C C (Finset.mem_filter.mp hC).1
      refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hgen_e : ∀ idx : Fin 5,
          ∑ C ∈ G4, curveDeg4 C (data.gen idx) ≤
            beta1 * mixedDeg4 ![data.gen idx, R1, unitClass4, unitClass4] S {0, 1} := fun idx =>
        surface_25V_exc_gen hRes data idx hC1 hB1_lt hg1 hF1_nz hF1_deg hF1_cap (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h'.2.2)
      have h1 := hgen_e 1; have h2 := hgen_e 2; have h3 := hgen_e 3; have h4 := hgen_e 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hL0_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum := add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (L0.1 - L0.2.1)))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (L0.2.2.2 - 2 * L0.2.2.1))))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (L0.2.2.2 - L0.2.1))))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (L0.2.1 + L0.2.2.1 - L0.2.2.2)))
      exact hsum.trans_eq (by ring)
    have hAllC_part : ((Γ_S_of S).card : ℚ) ≤
        ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) + ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) +
        ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) := by
      have hbi : ((Γ_S_of S).card : ℚ) ≤ ∑ C ∈ AllC, ((Γ_onC C).card : ℚ) := by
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
    have hG5_N_scaled := mul_le_mul_of_nonneg_left hG5_N_le (by norm_num : (0 : ℚ) ≤ 1 / 10000)
    have hG24 : ∑ C ∈ G2, ((Γ_onC C).card : ℚ) + ∑ C ∈ G4, ((Γ_onC C).card : ℚ) ≤
        ((K : ℚ) / 10000) * (beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1}) +
          beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1})) := by
      rw [mul_add]; exact add_le_add hG2_le hG4_le
    dsimp only [surfRHS]
    linarith [hAllC_part, hVertC_le, hConstYC_le, hCurves_part, hG1_le, hG3_le, hG5_le, hmult_Dcl,
      hG5_N_scaled, hG24]
  exact hper_surf

end

end Koala7014.CascadePair
