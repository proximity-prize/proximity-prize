-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky010
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCurve -/
section
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Quartz71.Curve
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1 scaled_max_le_Kcost1)
lemma positive_different (keep : Keep)
    (M : Model) {Γ : Finset K} (F : Family M Γ)
    (hoh_lo : 0 ≤ M.overhead) (hoh_hi : M.overhead ≤ 5411)
    {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 178373 (131071 + M.overhead.toNat) L0 C)
    (hkeep : Admissible keep L0)
    (hG_pos : 0 < Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))))
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (selectedJet keep M F γ) f = 0)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p))) < 1) :
    let k_deg : ℕ := 131071 + M.overhead.toNat
    let ε : ℚ := 1 - (1000 * (lamMode1 178373 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
    (Γ_C.card : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) := by
  dsimp only
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let ε : ℚ := 1 - (1000 * (lamMode1 178373 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
  have ha_pos_z : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :=
    one_le_deg_poleDiv4Cap hC
  let a : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC)).toNat
  have ha_cast : (a : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :=
    Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  let nodeL : Fin (2 ^ 18) → L := fun i => algebraMap K L (P1.node i)
  have hnode_inj : Function.Injective nodeL :=
    (algebraMap K L).injective.comp P1.node.injective
  let wordL : Fin (2 ^ 18) → L := fun i => algebraMap K L (M.word i)
  have hsL_deg : ∀ γ ∈ Γ_C, (liftPoly (F.scalar γ)).natDegree ≤ k_deg := fun γ hγ => by
    dsimp only [liftPoly, k_deg]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
    · rw [h0, Polynomial.natDegree_zero]; omega
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      omega
  have hsL_match : ∀ (γ : K) (hγ : γ ∈ Γ_C),
      let S_γ : Finset (Fin (2 ^ 18)) := (F.mark γ (hΓ_sub hγ)).bad.support
      178373 ≤ S_γ.card ∧ ∀ i ∈ S_γ, (liftPoly (F.scalar γ)).eval (nodeL i) = wordL i := by
    intro γ hγ
    refine ⟨(F.mark γ (hΓ_sub hγ)).bad.agreement, fun i hi => ?_⟩
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
  have hkT : k_deg < 178373 := by dsimp only [k_deg]; omega
  have hpos_gap : 0 < 2 ^ 18 + k_deg - 2 * 178373 := by dsimp only [k_deg]; omega
  obtain ⟨B, hBranchA | hBranchB⟩ :=
    shifted_basis_dichotomy (n := 2 ^ 18) (k := k_deg) (T := 178373) hnode_inj wordL hkT hpos_gap
  ·
    obtain ⟨_, hunique⟩ := hBranchA
    have hcard_le1 : Γ_C.card ≤ 1 := Finset.card_le_one.mpr fun γ₁ hγ₁ γ₂ hγ₂ => by
      obtain ⟨hS₁, hm₁⟩ := hsL_match γ₁ hγ₁
      obtain ⟨hS₂, hm₂⟩ := hsL_match γ₂ hγ₂
      have hf_eq : liftPoly (F.scalar γ₁) = liftPoly (F.scalar γ₂) :=
        hunique hS₁ hS₂ (hsL_deg γ₁ hγ₁) (hsL_deg γ₂ hγ₂) hm₁ hm₂
      exact F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
        (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hf_eq)
    rw [← ha_cast]
    have hcard_q : (Γ_C.card : ℚ) ≤ (a : ℚ) := by exact_mod_cast (le_trans hcard_le1 ha_pos)
    have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
    have h89 : (a : ℚ) ≤ (89 / 10 : ℚ) * (a : ℚ) := by linarith
    have hmax : (89 / 10 : ℚ) * (a : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) * (a : ℚ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) ha_nn
    push_cast
    exact le_trans hcard_q (le_trans h89 hmax)
  ·
    obtain ⟨_, _, _, hB_factor⟩ := hBranchB
    have hdet : B.a.1 * B.b.2 - B.a.2 * B.b.1 ≠ 0 := B.det_ne_zero
    let S_fin := shiftedMobileFinset hC B.a B.b
    have hne_S : S_fin.Nonempty := shiftedMobileFinset_nonempty hC hdet
    have h0_S : ∀ m ∈ S_fin, m ≠ 0 := fun _ hm => shiftedMobileFinset_ne_zero hC B.a B.b hm
    have hmiss_bound := mobile4Cap_missing_lifts_bound keep M F hC Γ_C v_of hv_under hv_le hv_lt
    obtain ⟨hb0_nn, hG_le⟩ := shiftedMobile_Z_bound hC hdet
    let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := S_fin
    let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty := hne_S.image _
    let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
      (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
    let b_0 : ℕ := (Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z).toNat
    have hb0_cast : (b_0 : ℤ) = Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z :=
      Int.toNat_of_nonneg hb0_nn
    let Γ_rat : Finset K := Γ_C.filter fun γ =>
      Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) = 1
    let Γ_miss : Finset K := Γ_C.filter fun γ =>
      Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1
    have hcard_split : Γ_rat.card + Γ_miss.card = Γ_C.card :=
      Finset.card_filter_add_card_filter_not _
    obtain ⟨S, _, hnef, hAA, hBB, hAB_eq, _, _, hRA_eq, hRB_eq, hnoX, hnoZ⟩ :=
      exists_minimal_tame_jung_resolution (C := L) (K := CurveK4 C hC) (CurveK4.tame_K0 C hC)
    have hAB_pos : 0 < inter S (SurfaceCanonical7000.poleDivX S) (SurfaceCanonical7000.poleDivZ S) := by
      rw [hAB_eq, CurveK4.finrank_K0_eq C hC]; have := hC.deg_pos; omega
    have hG_S_pos : 0 < inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S) := by
      rw [hRB_eq]; exact hG_pos
    have hDA_le : inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivX S) ≤ (a : ℤ) := by
      rw [mobileDiv_inter_poleDivX S hnoX S_fin hne_S,
        mobileDivCurve_shifted_eq_poleDiv4Cap hC hdet, ha_cast]
    have hDB_eq : inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivZ S) = (b_0 : ℤ) := by
      rw [mobileDiv_inter_poleDivZ S hnoZ S_fin hne_S]; exact hb0_cast.symm
    have hG_S_le : inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S) ≤ 2 * (b_0 : ℤ) := by
      rw [hRB_eq, hb0_cast]; exact hG_le
    have hmiss_S : 2 * (Γ_miss.card : ℤ) +
        inter S (differentDiv S) (SurfaceCanonical7000.poleDivX S) ≤ 2 * (a : ℤ) := by
      rw [hRA_eq, ha_cast]; exact hmiss_bound
    let z_of : K → L := fun γ => algebraMap K L (M.label γ)
    have hz_inj : Set.InjOn z_of Γ_rat := fun γ₁ _ γ₂ _ h => by
      have hlbl : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective h
      unfold Model.label at hlbl
      exact sub_left_inj.mp hlbl
    let C_pair : K → { D : S.toProjModel.PrimeDiv // IsHorizX S D } := fun γ =>
      (horizPrimeDivEquivPlace S hnoX).symm (Sum.inl (v_of γ))
    let C_i : K → S.toProjModel.PrimeDiv := fun γ => (C_pair γ).1
    have hG_lift : ∀ γ ∈ Γ_rat, IsRatLiftGraph S (z_of γ) (C_i γ) := fun γ hγ => by
      have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγ).1
      have hdeg1 : Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) = 1 :=
        (Finset.mem_filter.mp hγ).2
      constructor
      · rw [horizPrimeDivEquivPlace_ord S hnoX (C_pair γ), Equiv.apply_symm_apply]
        have hfx_eq :
            toFX L (CurveK4 C hC) (zk L (CurveK4 C hC) - algebraMap L (CurveK4 C hC) (z_of γ)) =
            evalFX hC (MvPolynomial.X (3 : Fin 4)) -
              algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) := by
          rw [map_sub, evalFX_X3 hC]; rfl
        rw [hfx_eq]
        have hlt := hv_lt γ hγC (MvPolynomial.X (3 : Fin 4))
        have h3 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R := BaseField) (3 : Fin 4))) =
            RatFunc.C (z_of γ) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (Polynomial.C (z_of γ))) = RatFunc.C (z_of γ)
          rw [baseFieldEquivRatFunc_algebraMap]; rfl
        rw [h3] at hlt
        have hne : evalFX hC (MvPolynomial.X (3 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) ≠ 0 := by
          rw [evalFX_X3 hC]
          have hrew :
              algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
                (RatFunc.X : RatFunc (RatFunc L)) -
              algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) =
              algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
                (RatFunc.X - RatFunc.C (RatFunc.C (z_of γ))) := by
            rw [map_sub]; congr 1
          rw [hrew]
          refine (map_ne_zero_iff _
            (fieldHom_injective (algebraMap (RatFunc (RatFunc L))
              (FiberX L (CurveK4 C hC))))).mpr ?_
          rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
          exact (map_ne_zero_iff _
            (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
            (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
        change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) _ < 1 at hlt
        rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) hne,
          ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
        omega
      · rw [inter_poleDivX_single_horiz_eq_place_deg S hnoX (C_i γ) (C_pair γ).2,
          Equiv.apply_symm_apply, hdeg1]; rfl
    have hlam_eq : (2 ^ 18 + k_deg - 2 * 178373) * (L0.1 - L0.2.1) + k_deg * L0.2.1 =
        lamMode1 178373 k_deg L0 := rfl
    have hpoly_lift : ∀ γ ∈ Γ_rat, ∃ g : L[X],
        (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i γ).1, IsLocalRing.residue (C_i γ).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
        (∀ m ∈ S_fin, ∃ (q : L[X]) (hmC : m ∈ (C_i γ).1) (hXC : Xk L (CurveK4 C hC) ∈ (C_i γ).1),
          q.natDegree ≤ lamMode1 178373 k_deg L0 ∧
          IsLocalRing.residue (C_i γ).1 ⟨m, hmC⟩ =
            Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (CurveK4 C hC), hXC⟩)
              (g * q)) := by
      intro γ hγ
      have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγ).1
      let sL : L[X] := liftPoly (F.scalar γ)
      let S_γ : Finset (Fin (2 ^ 18)) := (F.mark γ (hΓ_sub hγC)).bad.support
      obtain ⟨hS_card, hS_match⟩ := hsL_match γ hγC
      let g : L[X] := (subVanishPoly nodeL S_γ) ^ (L0.1 - L0.2.1)
      refine ⟨g, ?_, ?_⟩
      ·
        have hor : B.a.1 * sL + B.a.2 ≠ 0 ∨ B.b.1 * sL + B.b.2 ≠ 0 := by
          by_contra hboth; push Not at hboth
          apply hdet
          calc B.a.1 * B.b.2 - B.a.2 * B.b.1
              = B.a.1 * (B.b.1 * sL + B.b.2) - B.b.1 * (B.a.1 * sL + B.a.2) := by ring
            _ = 0 := by rw [hboth.1, hboth.2]; ring
        have hwit : ∃ (idx : ℕ × ℕ × ℕ × ℕ) (p : L[X]),
            idx ∈ shiftedIndex L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 ∧
            p ≠ 0 ∧
            MvPolynomial.aeval (selectedJet keep M F γ) (shiftedGen B.a B.b L0.1 L0.2.1 idx) =
              algebraMap L[X] BaseField p := by
          rcases hor with ha_ne | hb_ne
          · refine ⟨(L0.1 - L0.2.1, 0, 0, 0), (B.a.1 * sL + B.a.2) ^ (L0.1 - L0.2.1),
              mem_shiftedIndex.mpr ⟨le_rfl, by simp, by simp, by simp⟩,
              pow_ne_zero _ ha_ne, ?_⟩
            have hev := shiftedGen_aeval_jet B.a B.b L0.1 L0.2.1 (L0.1 - L0.2.1, 0, 0, 0) sL
              (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
            rw [eval_shift_selected keep M F γ _ _ _ _ _ ⟨Or.inr rfl,Or.inr rfl⟩]
            simpa [jetPoint, sL, hasse2] using hev
          · refine ⟨(0, 0, 0, 0), (B.b.1 * sL + B.b.2) ^ (L0.1 - L0.2.1),
              mem_shiftedIndex.mpr ⟨Nat.zero_le _, by simp, by simp, by simp⟩,
              pow_ne_zero _ hb_ne, ?_⟩
            have hev := shiftedGen_aeval_jet B.a B.b L0.1 L0.2.1 (0, 0, 0, 0) sL
              (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
            rw [eval_shift_selected keep M F γ _ _ _ _ _ ⟨Or.inr rfl,Or.inr rfl⟩]
            simpa [jetPoint, sL, hasse2] using hev
        obtain ⟨idx, p, hidx, hp_ne, hev_eq⟩ := hwit
        let P_idx : Poly4 := shiftedGen B.a B.b L0.1 L0.2.1 idx
        let m₀ : CurveK4 C hC := CurveK4.fromPoly4 C hC P_idx
        have hm₀_ne : m₀ ≠ 0 := by
          intro h0
          have hmemC : P_idx ∈ C := by
            rw [← CurveK4.ker_fromPoly4 C hC, RingHom.mem_ker]; exact h0
          have hev0 : MvPolynomial.aeval (selectedJet keep M F γ) P_idx = 0 := hΓ_vanish γ hγC P_idx hmemC
          rw [hev_eq] at hev0
          exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] BaseField)).mp hev0)
        have hm₀_S : m₀ ∈ S_fin :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hidx), hm₀_ne⟩
        have hx_le : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ)) (toFX L (CurveK4 C hC) m₀) ≤ 1 := by
          rw [Equiv.apply_symm_apply]; exact hv_le γ hγC P_idx
        have hx_lt : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ))
            (toFX L (CurveK4 C hC) m₀ -
              algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (algebraMap L[X] (RatFunc L) p)) < 1 := by
          rw [Equiv.apply_symm_apply]
          have h := hv_lt γ hγC P_idx
          rw [hev_eq, baseFieldEquivRatFunc_algebraMap] at h
          exact h
        obtain ⟨hm₀C, hXC, hres⟩ := residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) m₀ p hx_le hx_lt
        refine ⟨m₀, hm₀_S, hm₀C, ?_⟩
        rw [hres]
        exact residue_aeval_ne_zero_of_ne_zero S (C_pair γ) p hp_ne hXC
      ·
        intro m hm
        obtain ⟨P_idx, hP_poly, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hP_poly
        obtain ⟨hi, hrjl, _, _⟩ := mem_shiftedIndex.mp hidx
        obtain ⟨q, hq_eq, hq_deg⟩ :=
          hB_factor hS_card (hsL_deg γ hγC) hS_match hi hrjl
        have hev_eq : MvPolynomial.aeval (selectedJet keep M F γ) (shiftedGen B.a B.b L0.1 L0.2.1 idx) =
            algebraMap L[X] BaseField (g * q) := by
          have hev := shiftedGen_aeval_jet B.a B.b L0.1 L0.2.1 idx sL
            (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
          have hdim : (keep.first = true ∨ idx.2.2.1 = 0) ∧ (keep.second = true ∨ idx.2.2.2 = 0) := by
            obtain ⟨_,hjl,_,hl⟩ := mem_shiftedIndex.mp hidx
            exact ⟨hkeep.1.imp_right (fun h => by omega), hkeep.2.imp_right (fun h => by omega)⟩
          rw [eval_shift_selected keep M F γ _ _ _ _ _ hdim]
          change MvPolynomial.aeval ![algebraMap L[X] BaseField sL,
            algebraMap L[X] BaseField sL.derivative,
            algebraMap L[X] BaseField (Polynomial.hasseDeriv 2 sL),
            algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ)))]
              (shiftedGen B.a B.b L0.1 L0.2.1 idx) = _
          rw [hev, hq_eq]
        have hx_le : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ))
            (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC (shiftedGen B.a B.b L0.1 L0.2.1 idx))) ≤ 1 := by
          rw [Equiv.apply_symm_apply]
          exact hv_le γ hγC (shiftedGen B.a B.b L0.1 L0.2.1 idx)
        have hx_lt : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ))
            (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC (shiftedGen B.a B.b L0.1 L0.2.1 idx)) -
              algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
                (algebraMap L[X] (RatFunc L) (g * q))) < 1 := by
          rw [Equiv.apply_symm_apply]
          have h := hv_lt γ hγC (shiftedGen B.a B.b L0.1 L0.2.1 idx)
          rw [hev_eq, baseFieldEquivRatFunc_algebraMap] at h
          exact h
        obtain ⟨hmC, hXC, hres⟩ :=
          residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) _ (g * q) hx_le hx_lt
        exact ⟨q, hmC, hXC, hlam_eq ▸ hq_deg, hres⟩
    have hp_pos : 0 < ringChar L := by rw [ringChar_L]; decide
    have heps_char : 1000 * lamMode1 178373 k_deg L0 < 129 * ringChar L := by
      rw [ringChar_L]; exact hC.eps_pos
    have hcore := core_mode1_surface_bound hnoX hnoZ (CurveK4.tame_K0 C hC) hnef hAA hBB hAB_pos
      hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (lamMode1 178373 k_deg L0)
      heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
    rw [hcard_split, ringChar_L] at hcore
    rw [← ha_cast]
    dsimp only [k_deg, ε] at hcore ⊢
    simpa using hcore
theorem selected_jet (keep : Keep) :
  ∀ (M : Model) {Γ : Finset K}
    (F : Family M Γ),
    0 ≤ M.overhead → M.overhead ≤ 5411 →
    ∀ (L0 : Cap4) (C : Ideal Poly4),
      (Admissible keep L0) →
      IsolatedCurve22J_7014 178373 (131071 + M.overhead.toNat) L0 C →
      ∀ (Γ_C : Finset K),
        Γ_C ⊆ Γ →
        (∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (selectedJet keep M F γ) f = 0) →
        ((10000 * Γ_C.card : ℕ) : ℚ) ≤
          (Kcost1 178373 (131071 + M.overhead.toNat) L0 : ℚ) * deg4Cap C L0 := by
  intro M Γ F hoh_lo hoh_hi L0 C hkeep hC Γ_C hΓ_sub hΓ_vanish
  by_cases hΓ_empty : Γ_C = ∅
  · rw [hΓ_empty, Finset.card_empty, mul_zero, Nat.cast_zero]
    have hdeg_nn : (0 : ℚ) ≤ deg4Cap C L0 := by
      rw [deg4Cap_eq_poleDiv4Cap_deg hC]
      have := one_le_deg_poleDiv4Cap hC
      exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
    exact mul_nonneg (Nat.cast_nonneg _) hdeg_nn
  obtain ⟨γ_def, hγ_def⟩ := Finset.nonempty_iff_ne_empty.mpr hΓ_empty
  have hex_place : ∀ γ ∈ Γ_C,
      ∃ v : IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
        v.asIdeal.under (RatFunc L)[X] =
          Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
            Set (RatFunc L)[X]) ∧
        (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1) ∧
        (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC))
          (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p))) < 1) :=
    fun γ hγ => exists_finPlace_of_jetPoint hC (selectedJet keep M F γ) (hΓ_vanish γ hγ)
      (algebraMap K L (M.label γ)) rfl
  let v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) :=
    fun γ => if hγ : γ ∈ Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
  have hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]) :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.1
  have hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4,
      (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.1
  have hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p))) < 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.2
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let ε : ℚ := 1 - (1000 * (lamMode1 178373 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
  have hdeg_nn : (0 : ℚ) ≤
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) := by
    have := one_le_deg_poleDiv4Cap hC
    exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
  have hG_nn : 0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) := by
    unfold Divisor.deg; rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ =>
      mul_nonneg (diffDiv_nonneg (RatFunc L) (FiberZ L (CurveK4 C hC)) P) (Nat.cast_nonneg _)
  have hmain_bound : (Γ_C.card : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) := by
    by_cases hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
        (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) = 0
    · have hv_z : ∀ γ ∈ Γ_C, Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
          (evalFX hC (MvPolynomial.X (3 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
              (RatFunc.C (algebraMap K L (M.label γ)))) < 1 := fun γ hγ => by
        have h := hv_lt γ hγ (MvPolynomial.X (3 : Fin 4))
        have h3 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R := BaseField) (3 : Fin 4))) =
            RatFunc.C (algebraMap K L (M.label γ)) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) =
            RatFunc.C (algebraMap K L (M.label γ))
          rw [baseFieldEquivRatFunc_algebraMap]; rfl
        rw [h3] at h; exact h
      have hv_Y : ∀ γ ∈ Γ_C, Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
          (evalFX hC (MvPolynomial.X (0 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
              (algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)))) < 1 := fun γ hγ => by
        have h := hv_lt γ hγ (MvPolynomial.X (0 : Fin 4))
        have h0 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R := BaseField) (0 : Fin 4))) =
            algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ))) = _
          exact baseFieldEquivRatFunc_algebraMap _
        rw [h0] at h; exact h
      have h89 := card_le_mode1_mul_deg_poleDiv4Cap_of_G_eq_zero M F hoh_lo hoh_hi hC hG0
        Γ_C hΓ_sub (fun γ => Sum.inl (v_of γ)) hv_z hv_Y
      exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
    · exact positive_different keep M F hoh_lo hoh_hi hC hkeep
        (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hΓ_sub hΓ_vanish v_of hv_under hv_le hv_lt
  rw [deg4Cap_eq_poleDiv4Cap_deg hC]
  have hK := scaled_max_le_Kcost1 178373 k_deg L0 hC.eps_pos
  calc ((10000 * Γ_C.card : ℕ) : ℚ)
      = (10000 : ℚ) * (Γ_C.card : ℚ) := by push_cast; ring
    _ ≤ (10000 : ℚ) * (max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ)) :=
        mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
    _ = ((10000 : ℚ) * max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2)) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) :=
        (mul_assoc _ _ _).symm
    _ ≤ (Kcost1 178373 k_deg L0 : ℚ) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) :=
        mul_le_mul_of_nonneg_right hK hdeg_nn
end
end Quartz71.Curve
end

/- QuartzBridge -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 deg4Cap)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
namespace Curve
def point4 (keep : Keep) (g : Decoders) (z : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (g z)
  ![ι sL, if keep.first then ι sL.derivative else 0,
    if keep.second then ι (Polynomial.hasseDeriv 2 sL) else 0,
    ι (Polynomial.C (algebraMap K L z))]
theorem fromInput_jet (h : Input r g t B V F a w) (keep : Keep) (z : K) :
    selectedJet keep _ (fromInput h) z = point4 keep g z := by
  simp only [selectedJet,fromInput,model,Model.label,sub_zero]
  rfl
theorem label_inj (keep : Keep) (g : Decoders) :
    Function.Injective (fun z => point4 keep g z 3) := by
  intro x y h
  apply (algebraMap K L).injective
  apply Polynomial.C_injective
  exact IsFractionRing.injective (Polynomial L) BaseField h
theorem decoder_inj (h : Input r g t B V F a w) (keep : Keep) :
    Set.InjOn (fun z => point4 keep g z 0) t := by
  intro x hx y hy hxy
  apply h.inj hx hy
  apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  exact IsFractionRing.injective (Polynomial L) BaseField hxy
theorem retune {T k T' k' : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C)
    (heps : 1000 * lamMode1 T' k' L0 < 129 * p7000) :
    IsolatedCurve22J_7014 T' k' L0 C :=
  ⟨hC.isPrime,hC.chamber,hC.cap_pos,heps,hC.dom_z,hC.dom_Y,hC.fin_over_z,
    hC.deg_pos,hC.deg_lt_p,hC.isolated⟩
theorem eps_old {k : ℕ} {L0 : Cap4} (heps : 1000 * lamMode1 178373 k L0 < 129 * p7000) :
    1000 * lamMode1 179108 k L0 < 129 * p7000 := by
  apply lt_of_le_of_lt _ heps
  unfold lamMode1
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by decide) _)) _)
theorem lam_mono {T k k' : ℕ} {L0 : Cap4} (hk : k ≤ k') :
    lamMode1 T k L0 ≤ lamMode1 T k' L0 := by
  unfold lamMode1
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.add_le_add_left hk _) _))
    (Nat.mul_le_mul_right _ hk)
theorem cost_low {T k : ℕ} {L0 : Cap4} (hlam : lamMode1 T k L0 ≤ 18720360) :
    1000 * lamMode1 T k L0 < 129 * p7000 ∧ Kcost1 T k L0 ≤ 89000 := by
  constructor
  · change _ < 274861129857
    omega
  unfold Kcost1
  dsimp only
  apply max_le le_rfl
  set a := 129 * p7000 - 1000 * lamMode1 T k L0
  have ha : 256140769857 ≤ a := by
    change 256140769857 ≤ 274861129857 - _
    omega
  have ha0 : 0 < a := by omega
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha0 ha0)]
  change 40000 * 274861129857 * (274861129857 + a) + a*a - 1 ≤ _
  have h2 : 40000 * 274861129857 * (274861129857 + a) ≤ 89000 * (a*a) := by
    nlinarith only [ha, sq_nonneg (a - 256140769857), Nat.sub_add_cancel ha]
  omega
theorem value_cost {d k : ℕ} (hd : d ≤ 447) (hk : k ≤ 136482) :
    1000 * lamMode1 178373 k (d,0,0,0) < 129 * p7000 ∧
    Kcost1 178373 k (d,0,0,0) ≤ 89000 := by
  apply cost_low
  apply (lam_mono hk).trans
  change 41880 * (d - 0) + 136482 * 0 ≤ 18720360
  omega
end Curve
open Curve
theorem Input.isolated (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (keep : Keep) {L0 : Cap4} {C : Ideal Poly4} (hk : Admissible keep L0)
    (hC : IsolatedCurve22J_7014 178373 (131071 + (B.natDegree - a)) L0 C)
    (hv : ∀ z ∈ Γ, ∀ f ∈ C, eval (point4 keep g z) f = 0) :
    ((10000 * Γ.card : ℕ) : ℚ) ≤
      (Kcost1 178373 (131071 + (B.natDegree-a)) L0 : ℚ) * deg4Cap C L0 := by
  have hm : (model r (B.natDegree-a)).overhead.toNat = B.natDegree-a := by simp [model]
  have hs : 0 ≤ (model r (B.natDegree-a)).overhead := by simp [model]
  have ht : (model r (B.natDegree-a)).overhead ≤ 5411 := by
    have := h.upper
    simp only [model]
    omega
  have hc := selected_jet keep _ (fromInput h) hs ht L0 C hk
  rw [hm] at hc
  refine hc hC Γ hΓ ?_
  intro z hz f hf
  rw [fromInput_jet]
  exact hv z hz f hf
end Quartz71
end
end

/- QuartzCensus -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
structure Core (C : Ideal Poly4) : Prop where
  isPrime : C.IsPrime
  dom_z : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) f ∉ C
  dom_Y : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) f ∉ C
  fin_over_z : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_pos : 1 ≤ Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_lt_p : Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) < p7000
def Spans (C : Ideal Poly4) (S : Set (Fin 3 →₀ ℕ)) : Prop :=
  Submodule.span RatZ ((fun m => Ideal.Quotient.mk (C.map toPoly3Z)
    (MvPolynomial.monomial m (1 : RatZ))) '' S) = ⊤
def Rectangle (d a : ℕ) : Set (Fin 3 →₀ ℕ) :=
  {m | m 0 ≤ d ∧ m 1 ≤ a ∧ m 2 = 0}
def Slice (s : Cap4) : Set (Fin 3 →₀ ℕ) :=
  Support4Cap3 s.1 s.2.1 s.2.2.1 s.2.2.2
abbrev Witness (C : Ideal Poly4) (D : ℕ) :=
  IsolatedCurve22J_7014 0 0 (D,D,D,2*D) C
def rectPoint (g : Decoders) (z : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  ![ι (liftPoly (g z)),ι (Polynomial.C (algebraMap K L (σ z))),0,
    ι (Polynomial.C (algebraMap K L z))]
def PoleBound (C : Ideal Poly4) (i : Fin 4) (n : ℕ) : Prop :=
  ∀ D (hC : Witness C D), Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (poleDivOfSet hC ({0,Finsupp.single i 1} : Set (Fin 4 →₀ ℕ))) ≤ (n : ℤ)
end
end Quartz71.Census
end

/- QuartzWitness -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Bezoutian3Cap7000 (poly4SubmonoidZ isLocalization_poly3Z)
variable {C : Ideal Poly4} {P J : Ideal Poly3Z}
lemma Core.prime (h : Core C) : (C.map toPoly3Z).IsPrime := by
  let : Algebra Poly4 Poly3Z := toPoly3Z.toAlgebra
  have hloc := isLocalization_poly3Z
  have hdisj : Disjoint (poly4SubmonoidZ : Set Poly4) (C : Set Poly4) := by
    rw [Set.disjoint_left]
    rintro _ ⟨f,hf,rfl⟩ hm
    exact h.dom_z f hf hm
  exact IsLocalization.isPrime_of_isPrime_disjoint poly4SubmonoidZ Poly3Z C h.isPrime hdisj
lemma integral_coordinates {R : Type} [Field R] {P : Ideal (MvPolynomial (Fin 3) R)} (h : P.IsPrime)
    (hi : ∀ i : Fin 3, IsIntegral R (Ideal.Quotient.mk P (MvPolynomial.X i))) :
    P.IsMaximal := by
  let _ : P.IsPrime := h
  let _ : IsDomain (MvPolynomial (Fin 3) R ⧸ P) := Ideal.Quotient.isDomain _
  have ha : Algebra.IsIntegral R (MvPolynomial (Fin 3) R ⧸ P) := by
    constructor
    intro x
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using MvPolynomial.induction_on with
    | C a =>
      change IsIntegral R (algebraMap R (MvPolynomial (Fin 3) R ⧸ P) a)
      exact isIntegral_algebraMap
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | mul_X f i hf => rw [map_mul]; exact hf.mul (hi i)
  have hinj : Function.Injective (algebraMap R (MvPolynomial (Fin 3) R ⧸ P)) := RingHom.injective _
  have hf : IsField (MvPolynomial (Fin 3) R ⧸ P) :=
    (Algebra.IsIntegral.isField_iff_isField (R := R) (S := MvPolynomial (Fin 3) R ⧸ P) hinj).mp
      (Field.toIsField R)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hf
lemma quotient_aeval (P : Ideal Poly3Z) (i : Fin 3) (f : Polynomial RatZ) :
    Polynomial.aeval (MvPolynomial.X i) f ∈ P ↔
      Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i)) f = 0 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.of_eq (congrArg (fun x => x = 0)
    (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ RatZ P) (MvPolynomial.X i) f).symm)
lemma Core.relations (h : Core C) :
    ∃ R : Fin 3 → Poly3Z, (Ideal.span {R 0,R 1,R 2}).IsMinimalPrime (C.map toPoly3Z) := by
  let I := C.map toPoly3Z
  have hi : I.IsPrime := h.prime
  let _ : Module.Finite RatZ (Poly3Z ⧸ I) := h.fin_over_z
  have ha : Algebra.IsIntegral RatZ (Poly3Z ⧸ I) := Algebra.IsIntegral.of_finite RatZ _
  have hc (i : Fin 3) : ∃ f : Polynomial RatZ, f.Monic ∧
      Polynomial.aeval (MvPolynomial.X i) f ∈ I := by
    obtain ⟨f,hf,he⟩ := ha.isIntegral (Ideal.Quotient.mk I (MvPolynomial.X i))
    exact ⟨f,hf,(quotient_aeval I i f).mpr he⟩
  choose f hf hmem using hc
  let R : Fin 3 → Poly3Z := fun i => Polynomial.aeval (MvPolynomial.X i) (f i)
  have hs : Ideal.span {R 0,R 1,R 2} ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|rfl|rfl)
    · exact hmem _
    · exact hmem _
    · exact hmem _
  refine ⟨R,⟨hi,hs⟩,?_⟩
  intro J hJ hJI
  have hm : J.IsMaximal := by
    refine integral_coordinates hJ.1 fun i => ⟨f i,hf i,(quotient_aeval J i _).mp ?_⟩
    apply hJ.2
    exact Ideal.subset_span (show R i ∈ ({R 0,R 1,R 2} : Set Poly3Z) by fin_cases i <;> simp)
  exact (hm.eq_of_le hi.ne_top hJI).ge
lemma Core.witness (h : Core C) : ∃ D, Witness C D := by
  obtain ⟨R,hr⟩ := h.relations
  let B := Finset.univ.sup fun i => (R i).support.sup fun d => d 0 + d 1 + d 2
  let D := 3*B+1
  let cap : Cap4 := (B,B,B,2*B)
  refine ⟨D,h.isPrime,?_,?_,?_,h.dom_z,h.dom_Y,h.fin_over_z,h.deg_pos,h.deg_lt_p,
    fun _ => cap,R,?_,?_,?_,?_,?_,?_,hr⟩
  · simp only [Chamber4]; omega
  · unfold D; omega
  · simp [lamMode1,p7000]
  · intro i; simp only [Chamber4,cap]; omega
  · dsimp [cap,D]; omega
  · dsimp [cap,D]; omega
  · dsimp [cap,D]; omega
  · dsimp [cap,D]; omega
  · intro i d hd
    have hb : d 0+d 1+d 2 ≤ B :=
      le_trans (Finset.le_sup (f := fun d : Fin 3 →₀ ℕ => d 0+d 1+d 2) hd)
        (Finset.le_sup (f := fun i => (R i).support.sup fun d => d 0+d 1+d 2) (Finset.mem_univ i))
    change d 2 ≤ B ∧ d 1+d 2 ≤ B ∧ d 1+2*d 2 ≤ 2*B ∧ d 0+d 1+d 2 ≤ B
    omega
end
end Quartz71.Census
end

/- QuartzAtlas -/
section
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Bezoutian3Cap7000 (toPoly3Z_monomial_embed3 ratZEquivRatFunc ratZEquivK0Field)
structure Window where
  support : Set (Fin 4 →₀ ℕ)
  finite : support.Finite
  zero : 0 ∈ support
  value : Finsupp.single 0 1 ∈ support
namespace Window
variable (W : Window) {C : Ideal Poly4} {D : ℕ}
instance : Finite W.support := W.finite.to_subtype
def front : Set (Fin 3 →₀ ℕ) := {m | embed3 m ∈ W.support}
def terms : Finset Poly4 := W.finite.toFinset.image
  (fun m => MvPolynomial.monomial m (1 : BaseField))
def generates (Q : Finset Poly4) : Prop :=
  Submodule.span BaseField (Q : Set Poly4) =
    Submodule.span BaseField (W.terms : Set Poly4)
theorem term_mem {m : Fin 4 →₀ ℕ} (hm : m ∈ W.support) :
    MvPolynomial.monomial m (1 : BaseField) ∈ W.terms :=
  Finset.mem_image_of_mem _ (W.finite.mem_toFinset.mpr hm)
theorem one_mem {Q : Finset Poly4} (he : W.generates Q) :
    (1 : Poly4) ∈ Submodule.span BaseField (Q : Set Poly4) := by
  rw [he]
  exact Submodule.subset_span (by simpa using W.term_mem W.zero)
theorem spans_curve (hC : Witness C D) (hspan_ratZ : Spans C W.front) :
    Submodule.span (RatFunc (RatFunc L))
      ((fun m => TameJung7000.toFX L (CurveK4 C hC)
        (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
          W.front) = ⊤ := by
  have : (C.map toPoly3Z).IsMaximal := isMaximal_map_toPoly3Z hC
  let : Field (Poly3Z ⧸ C.map toPoly3Z) := Ideal.Quotient.field (C.map toPoly3Z)
  have : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z) := hC.fin_over_z
  unfold Spans at hspan_ratZ
  rw [eq_top_iff]
  intro x _
  let xQ : Poly3Z ⧸ C.map toPoly3Z :=
    CurveK4.toQuotEquiv C hC ((TameJung7000.toFX L (CurveK4 C hC)).symm x)
  have hx_mem : xQ ∈ Submodule.span RatZ
      ((fun α => Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1 : RatZ))) ''
        W.front) := by
    rw [hspan_ratZ]; trivial
  have hmem := Submodule.span_induction
    (p := fun y _ =>
      TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y) ∈
        Submodule.span (RatFunc (RatFunc L))
          ((fun m => TameJung7000.toFX L (CurveK4 C hC)
            (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
              W.front))
    (by
      rintro _ ⟨α, hα, rfl⟩
      refine Submodule.subset_span ⟨α, hα, ?_⟩
      change TameJung7000.toFX L (CurveK4 C hC)
          (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 α) 1)) =
        TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm
          (Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1 : RatZ))))
      congr 1
      rw [CurveK4.fromPoly4_eq_mk_toPoly3Z, toPoly3Z_monomial_embed3]; rfl)
    (by rw [map_zero, map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add, map_add]; exact Submodule.add_mem _ ha hb)
    (fun r y _ hy => by
      have hsmul : TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm (r • y)) =
          (ratZEquivRatFunc r) •
            TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y) := by
        rw [map_smul]
        change TameJung7000.toFX L (CurveK4 C hC)
            (algebraMap RatZ (CurveK4 C hC) r * (CurveK4.toQuotEquiv C hC).symm y) =
          algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (ratZEquivRatFunc r) *
            TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y)
        rw [map_mul]
        congr 1
        change algebraMap RatZ (CurveK4 C hC) r =
          algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r))
        rw [AlgEquiv.symm_apply_apply]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hy) hx_mem
  simpa [xQ] using hmem
def pole (hC : Witness C D) : Divisor (RatFunc L) (FiberX L (CurveK4 C hC)) :=
  poleDivOfSet hC W.support
def weight (hC : Witness C D) : ℤ :=
  Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC)
end Window
end
end Quartz71.Census
end
end Twice
