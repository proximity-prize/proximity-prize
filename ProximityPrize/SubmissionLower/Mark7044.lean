import ProximityPrize.SubmissionLower.Fresh7044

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

noncomputable local instance ringMark7044 : CommRing Poly4 := inferInstance

open Koala7024.Contact
open scoped Classical
noncomputable section

open Koala7014.CascadePair.Surface (md nn md_scale md_add md_rays swap md_mono)

def nextChecks (k : ℕ) (x y : Class4) (C0 C1 : Cap4) : Bool :=
  let L1 := pairL0 x.1 y.1 C1
  decide (C0.1 ≤ C1.1) && decide (C0.2.1 ≤ C1.2.1) && decide (C0.2.2.1 ≤ C1.2.2.1) &&
    decide (C0.2.2.2 ≤ C1.2.2.2) && decide (1 ≤ L1.1) &&
    decide (1000 * lamMode1 T7014 k L1 < 129*p7000) && decide (M4 x.1 y.1 C1 < (p7000 : ℤ))

def rawNew (k : ℕ) (x y : Class4) (C0 : Cap4) (B0 : ℕ) (C1 : Cap4) (B g : ℕ)
    (S : Ideal Poly4) : ℚ :=
  let R := (C1,25000)
  let A := (C0,B0*(p7000+1))
  let L0 := pairL0 x.1 y.1 C0
  let L1 := pairL0 x.1 y.1 C1
  md S J0Class4 A + md S UClass4 A +
    ((Kcost1 T7014 k L0 : ℚ)/10000) * (coeffFull B g * md S R (L0,0) +
      ((B / (g + 1) * p7000 : ℕ) : ℚ) * md S UClass4 (L0,0)) +
    (md S J0Class4 R + md S UClass4 R + ((Kcost1 T7014 k L1 : ℚ)/10000) * md S (L1,0) R) +
    (3*(B:ℚ)*md S R R + 2*(B:ℚ)/g*p7000*md S UClass4 R)

lemma incident_new {u del} (M : P1.ModelAt 35561 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4527)
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    {C0 C1 : Cap4} {B0 g0 B1 g1 : ℕ} (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    {H0' : Poly5} (hH0'_ne : H0' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (C0, B0))
    (hguards : pairGuardsBool k xbar ybar C0 B0 g0 C1 B1 g1 = true)
    (hcur : nextChecks k xbar ybar C0 C1 = true) (hroom : B0 ≤ B1 ∧ B1 ≤ 256)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    {D : ℕ → Poly4} {g : ℕ} (hg : 1 ≤ g) (hD0 : D 0 = P2) (hDcap : ∀ i < g, HasCap4 (D i) ybar)
    (Surfs : Finset (Ideal Poly4))
    (hSurf_min : ∀ S ∈ Surfs, (Ideal.span {P1,P2}).IsMinimalPrime S)
    (hSurfs_res : ∀ S ∈ Surfs, IsResidualSurf S)
    (Γ_S_of : Ideal Poly4 → Finset K)
    (hsubS : ∀ S ∈ Surfs, Γ_S_of S ⊆ Γ_pair)
    (honS : ∀ S ∈ Surfs, ∀ γ ∈ Γ_S_of S, S ≤ pointKer4 (jetPoint M F γ))
    (hpri : ∀ S ∈ Surfs, ∀ γ ∈ Γ_S_of S, ∀ R, (Ideal.span {P1,P2}).IsMinimalPrime R →
      R ≤ pointKer4 (jetPoint M F γ) → R ∈ Surfs ∧
      refined Surfs (C1,25000) (weight D g) (IsTypeI H0' g0) R ≤ refined Surfs (C1,25000) (weight D g) (IsTypeI H0' g0) S) :
    ∀ S ∈ Surfs, CutOn M F Γ_pair C1 B1 g1 S → ((Γ_S_of S).card : ℚ) ≤ rawNew k xbar ybar C0 B0 C1 B1 g1 S := by
  classical
  simp only [nextChecks, Bool.and_eq_true, decide_eq_true_eq] at hcur
  obtain ⟨⟨⟨⟨⟨⟨c₁,c₂⟩,c₃⟩,c₄⟩,hL1_pos⟩,heps1⟩,hg_C1⟩ := hcur
  have hRR : leClass4 (C0,B0) (C1,25000) :=
    ⟨⟨c₁,c₂,c₃,c₄⟩,show B0 ≤ 25000 by omega⟩
  unfold pairGuardsBool at hguards
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg0, hg1⟩, hB0_pos⟩, hB0_lt⟩, hB1_pos⟩, hB1_lt⟩,
    hxbar_u⟩, hxbar_lt⟩, hL0_pos⟩, heps_k⟩, hg_ray4⟩, hg_Y0J0⟩, hg_C0⟩, hg_R0Y0⟩, hg_R1Y0⟩
  let kM : ℕ := b7000 + M.overhead.toNat
  let L0 : Cap4 := pairL0 xbar.1 ybar.1 C0
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, 25000)
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  have hL0_ch : Chamber4 L0 := chamber4_env4 _ _ _ _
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
  -- Guards on EVERY `S ∈ Surfs` (including the 5th ray `K0Class4`!):
  have hS_guard : ∀ S ∈ Surfs,
      mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      md S UClass4 R1 < (p7000 : ℚ) ∧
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
    have hI_UR1 : I4 xbar ybar UClass4 R1 = M4 xbar.1 ybar.1 C1 := by
      unfold I4 M4 M4Z cap4Z UClass4 R1; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hle_I4 Y0Class4 UClass4 chamber4_Y0 chamber4_U).trans_lt (by exact_mod_cast hI_YU.trans_lt hg_ray4)
    · exact (hle_I4 Z0Class4 UClass4 chamber4_Z0 chamber4_U).trans_lt (by exact_mod_cast hI_ZU.trans_lt hg_ray4)
    · exact (hle_I4 J0Class4 UClass4 chamber4_J0 chamber4_U).trans_lt (by exact_mod_cast hI_JU.trans_lt hg_ray4)
    · exact (hle_I4 K0Class4 UClass4 chamber4_K0 chamber4_U).trans_lt (by rw [hI_KU]; exact_mod_cast hg_ray4)
    · exact (hle_I4 Y0Class4 R0 chamber4_Y0 hC0).trans_lt (by rw [hI_YR0]; exact_mod_cast hg_R0Y0)
    · exact (hle_I4 Y0Class4 R1 chamber4_Y0 hC1).trans_lt (by rw [hI_YR1]; exact_mod_cast hg_R1Y0)
    · exact (hle_I4 UClass4 R1 chamber4_U hC1).trans_lt (by rw [hI_UR1]; exact_mod_cast hg_C1)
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
  let K : ℕ := Kcost1 T7014 k L0
  intro S hS hvanH1
  ·
    have hRes := hSurfs_res S hS
    haveI : S.IsPrime := hRes.isPrime
    obtain ⟨hgYU, hgZU, hgJU, hgKU, hgYR0, hgYR1, hgUR1, hgUA0⟩ := hS_guard S hS
    let F0_S : Poly5 := if IsTypeI H0' g0 S then F0_I else F0_II
    obtain ⟨F1_S,hF1_deg,hF1_cap,hF1_nz,hF1_van⟩ := hvanH1
    change ∀ j, HasCap4 (F1_S.coeff j) R1 at hF1_cap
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
      exact hF1_van γ (hΓS_sub_pair hγ) (hΓS_onS γ hγ) r hr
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
        obtain ⟨hgYU0, _, _, _, hgYR00, _, _, _⟩ := hS_guard S0 hS0_Surfs
        dsimp only [P3]; split_ifs with hI
        · have hS0_I : IsTypeI H0' g0 S0 := (priority_le (refined_le hprio)).2 hweight hI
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

    let H := Curves.filter fun C => allOrders F1_S g1 C
    let Zs := (Γ_S_of S).filter fun γ => ∀ j, F1_S.coeff j ∈ pointKer4 (jetPoint M F γ)
    let Xs := VertC.biUnion Γ_onC
    let Ys := ConstYC.biUnion Γ_onC
    let Ws := H.biUnion Γ_onC
    let G := (Γ_S_of S \ Zs) \ (Xs ∪ Ys ∪ Ws)
    have hsubZ : Zs ⊆ Γ_S_of S := Finset.filter_subset _ _
    have hsubG : G ⊆ Γ_S_of S := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hH_le : (Ws.card : ℚ) ≤ ((K:ℚ)/10000) * (coeffFull B1 g1 * md S R1 (L0,0) +
        ((B1 / (g1 + 1) * p7000 : ℕ) : ℚ) * md S UClass4 (L0,0)) := by
      have hfull := full_bound hRes data (fun C hc => (hCurves_props C hc).2.2.1)
        (R := R1) hC1 hB1_lt hg1 hF1_nz hF1_deg hF1_cap hF1_prop (G := H)
        (Finset.filter_subset _ _) (fun C hc => (Finset.mem_filter.mp hc).2) hL0_ch
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hfull (by positivity))
      rw [Finset.mul_sum]
      refine le_trans ?_ (Finset.sum_le_sum fun C hc => h22J_C C (Finset.mem_filter.mp hc).1)
      exact_mod_cast (Finset.card_biUnion_le (s := H) (t := Γ_onC))
    have hZ_le : (Zs.card : ℚ) ≤ md S J0Class4 R1 + md S UClass4 R1 +
        (Kcost1 T7014 k (pairL0 xbar.1 ybar.1 C1) : ℚ) / 10000 *
          md S (pairL0 xbar.1 ybar.1 C1,0) R1 := by
      obtain ⟨q,hq,hs,ht,hz⟩ := missing_cut (H := H0') (g := g0) hS
        (fun j => hasCap4_mono hRR (hH0'_cap j)) hF1_cap hF1_nz (weight D g)
      refine zero_section M F hlo hhi h22J hk hxbar hybar (Q := R1) hC1 hL1_pos heps1
        hP1_irr hndvd (hasCap4_mono hle_x hP1_cap) hg hD0 hDcap hRes (hSurf_min S hS)
        hgUR1 (hsubZ.trans (hΓS_sub_pair.trans hsub)) (fun a ha => hΓS_onS a (hsubZ ha)) hq hs
        (fun a ha => hz _ (hΓS_onS a (hsubZ ha)) (Finset.mem_filter.mp ha).2) ?_
      intro a ha T hT hle hw
      obtain ⟨hts,hscore⟩ := hpri S hS a (hsubZ ha) T hT hle
      exact ht T hts hscore hw
    have hG_le : (G.card : ℚ) ≤ 3*(B1:ℚ)*md S R1 R1 + 2*(B1:ℚ)/g1*p7000*md S UClass4 R1 := by
      refine fresh_charge M F hRes hF1_prop hF0_prop hB1_pos hB1_lt hg1 (R := R1) hC1
        ⟨hF1_deg,hF1_cap⟩ ⟨hF0_deg.trans hroom.1,fun j => hasCap4_mono hRR (hF0_cap j)⟩
        (hsubG.trans (hΓS_sub_pair.trans hsub)) (fun a ha => hΓS_onS a (hsubG ha)) ?_ ?_ ?_ ?_
      · intro a ha
        by_contra! hh
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).2 (Finset.mem_filter.mpr ⟨hsubG ha,hh⟩)
      · intro a ha i hi
        exact RingHom.mem_ker.mpr (hΓS_vanF1 i hi a (hsubG ha))
      · intro a ha
        exact RingHom.mem_ker.mpr (by simpa [Polynomial.hasseDeriv_zero] using hΓS_vanF0 0 (Nat.zero_le g0) a (hsubG ha))
      · intro a ha C hc hle hall
        have hac : a ∈ Γ_onC C := Finset.mem_filter.mpr ⟨hsubG ha,hle⟩
        have hm : C ∈ AllC := Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hc,⟨a,hac⟩⟩
        apply (Finset.mem_sdiff.mp ha).2
        by_cases hv : isVert C
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨C,Finset.mem_filter.mpr ⟨hm,hv⟩,hac⟩))
        by_cases hy' : isConstY C
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨C,Finset.mem_filter.mpr ⟨hm,hv,hy'⟩,hac⟩))
        have hcur : C ∈ Curves := Finset.mem_filter.mpr ⟨hm,hv,hy'⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨hcur,hall⟩,hac⟩)
    have hv : (Xs.card : ℚ) ≤ md S J0Class4 A0 :=
      le_trans (by exact_mod_cast (Finset.card_biUnion_le (s := VertC) (t := Γ_onC))) hVertC_le
    have hy' : (Ys.card : ℚ) ≤ md S UClass4 A0 :=
      le_trans (by exact_mod_cast (Finset.card_biUnion_le (s := ConstYC) (t := Γ_onC))) hConstYC_le
    exact (list_count44 (Γ_S_of S) Zs Xs Ys Ws).trans
      (add_le_add (add_le_add (add_le_add (add_le_add hv hy') hH_le) hZ_le) hG_le)

end
end Koala7014.CascadePair
