-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky012

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzPrice -/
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
open Quartz71.Curve (Model Family exists_finPlace_of_jetPoint)
open Koala7014.IsolatedJet22J (scaled_max_le_Kcost1)
variable (W : Window) {C : Ideal Poly4} {D : ℕ}
theorem window_price (M : Model) {Γ : Finset K}
    (F : Family M Γ) (hoh_lo : 0 ≤ M.overhead) (hoh_hi : M.overhead ≤ 5310)
    (jet : K → Fin 4 → BaseField) (h₀ : ∀ γ, jet γ 0 =
      algebraMap L[X] BaseField (liftPoly (F.scalar γ)))
    (h₃ : ∀ γ, jet γ 3 = algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
    (L0 : Cap4) (hC : Witness C D) (hs : Spans C W.front)
    (heps : 1000*lamMode1 178460 (131071 + M.overhead.toNat) L0 < 129*p7000)
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (jet γ) f = 0)
    (hprep : Γ_C.card ≤ 1 ∨ Prepared W jet Γ_C (lamMode1 178460 (131071 + M.overhead.toNat) L0)) :
    ((10000 * Γ_C.card : ℕ) : ℚ) ≤
      (Kcost1 178460 (131071 + M.overhead.toNat) L0 : ℚ) * (W.weight hC : ℚ) := by
  by_cases hsmall : Γ_C.card ≤ 1
  · have hwe : (1 : ℚ) ≤ (W.weight hC : ℚ) := by
      unfold Window.weight
      exact_mod_cast W.weight_pos hC
    have hK := scaled_max_le_Kcost1 178460 (131071 + M.overhead.toNat) L0 heps
    have hk' : (10000 : ℚ) ≤ (Kcost1 178460 (131071 + M.overhead.toNat) L0 : ℚ) :=
      le_trans (le_trans (by norm_num : (10000 : ℚ) ≤ 10000 * (89/10))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) hK
    push_cast
    exact mul_le_mul hk' (le_trans (by exact_mod_cast hsmall : (Γ_C.card : ℚ) ≤ 1) hwe)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  replace hprep := hprep.resolve_left hsmall
  have hΓ_empty : Γ_C ≠ ∅ := by
    intro hh
    simp [hh] at hsmall
  obtain ⟨γ_def, hγ_def⟩ := Finset.nonempty_iff_ne_empty.mpr hΓ_empty
  have hex_place : ∀ γ ∈ Γ_C,
      ∃ v : IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
        v.asIdeal.under (RatFunc L)[X] =
          Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
            Set (RatFunc L)[X]) ∧
        (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1) ∧
        (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC))
          (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p))) < 1) :=
    fun γ hγ => exists_finPlace_of_jetPoint hC (jet γ) (hΓ_vanish γ hγ)
      (algebraMap K L (M.label γ)) (h₃ γ)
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
        (baseFieldEquivRatFunc (MvPolynomial.aeval (jet γ) p))) < 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.2
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let ε : ℚ := 1 - (1000 * (lamMode1 178460 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
  have hdeg_nn : (0 : ℚ) ≤
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ) := by
    have := W.weight_pos hC
    exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
  have hG_nn : 0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) := by
    unfold Divisor.deg; rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ =>
      mul_nonneg (diffDiv_nonneg (RatFunc L) (FiberZ L (CurveK4 C hC)) P) (Nat.cast_nonneg _)
  have hmain_bound : (Γ_C.card : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ) := by
    by_cases hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
        (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) = 0
    · have hv_z : ∀ γ ∈ Γ_C, Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
          (evalFX hC (MvPolynomial.X (3 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
              (RatFunc.C (algebraMap K L (M.label γ)))) < 1 := fun γ hγ => by
        have h := hv_lt γ hγ (MvPolynomial.X (3 : Fin 4))
        have h3 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R := BaseField) (3 : Fin 4))) =
            RatFunc.C (algebraMap K L (M.label γ)) := by
          rw [MvPolynomial.aeval_X,h₃ γ]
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
            (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R := BaseField) (0 : Fin 4))) =
            algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)) := by
          rw [MvPolynomial.aeval_X,h₀ γ]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ))) = _
          exact baseFieldEquivRatFunc_algebraMap _
        rw [h0] at h; exact h
      have h89 := still W M F hoh_lo hoh_hi hC hG0
        Γ_C hΓ_sub (fun γ => Sum.inl (v_of γ)) hv_z hv_Y
      exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
    · exact mobile_price W M jet h₃ L0 hC hs heps
        (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hprep hΓ_vanish v_of hv_under hv_le hv_lt
  unfold Window.weight
  have hK := scaled_max_le_Kcost1 178460 k_deg L0 heps
  calc ((10000 * Γ_C.card : ℕ) : ℚ)
      = (10000 : ℚ) * (Γ_C.card : ℚ) := by push_cast; ring
    _ ≤ (10000 : ℚ) * (max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ)) :=
        mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
    _ = ((10000 : ℚ) * max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2)) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ) :=
        (mul_assoc _ _ _).symm
    _ ≤ (Kcost1 178460 k_deg L0 : ℚ) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC) : ℚ) :=
        mul_le_mul_of_nonneg_right hK hdeg_nn
end
end Quartz71.Census
end

/- QuartzJet -/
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
open scoped Pointwise
open Koala7014.Bezout4Cap (support4Cap_deg4Cap_sets)
namespace Window
variable {C : Ideal Poly4} {D : ℕ}
def jet (L0 : Cap4) (hp : 1 ≤ L0.1) : Window where
  support := Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
  finite := Support4Cap_finite _ _ _ _ _
  zero := zero_mem_Support4Cap _ _ _ _ _
  value := by simp [Support4Cap,hp]
theorem jet_front {L0 : Cap4} (hp : 1 ≤ L0.1) : (jet L0 hp).front = Slice L0 := by
  ext m
  simp [front, jet, Slice, Support4Cap, Support4Cap3, embed3]
theorem jet_generates {L0 : Cap4} (hp : 1 ≤ L0.1) (hch : Chamber4 L0)
    {a b : L[X] × L[X]} (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    (jet L0 hp).generates ((shiftedIndex L0.1 L0.2.1 L0.2.2.1 L0.2.2.2).image
      (shiftedGen a b L0.1 L0.2.1)) := by
  unfold generates terms
  rw [shiftedGen_span_eq_support4Cap_span hdet hch.2.1,Finset.coe_image,Set.Finite.coe_toFinset]
  have he : Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 =
      (jet L0 hp).support := by
    ext m
    simp [Koala7014.ShiftedBasis.Support4Cap, jet, Support4Cap]
    tauto
  rw [he]
variable (hC : Witness C D) {L0 : Cap4} (hch : Chamber4 L0)
lemma jet_sub_poles (hch : Chamber4 L0) :
    poleDivOfSet hC
      (Support4Cap (2 * L0.1 + 1) (2 * L0.2.1 + 1) (2 * L0.2.2.1 + 1) (2 * L0.2.2.2 + 2) 1) -
    poleDivOfSet hC
      (Support4Cap (L0.1 + 1) (L0.2.1 + 1) (L0.2.2.1 + 1) (L0.2.2.2 + 2) 1) =
      poleDivOfSet hC (Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0) := by
  let S₀ := Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
  let S₁ := Support4Cap 1 1 1 2 1
  have h0₀ : (0 : Fin 4 →₀ ℕ) ∈ S₀ := zero_mem_Support4Cap _ _ _ _ _
  have h0₁ : (0 : Fin 4 →₀ ℕ) ∈ S₁ := zero_mem_Support4Cap _ _ _ _ _
  obtain ⟨hset2, hset1⟩ := support4Cap_deg4Cap_sets hch
  have h2S₀ : (2 : ℕ) • S₀ = S₀ + S₀ := by
    rw [succ_nsmul, one_nsmul]
  have h0_add : (0 : Fin 4 →₀ ℕ) ∈ S₀ + S₀ := by
    simpa using Set.add_mem_add h0₀ h0₀
  let : Finite (S₀ + S₀) := (S₀.toFinite.add S₀.toFinite).to_subtype
  let : Finite (S₀ + S₀ + S₁) := ((S₀ + S₀).toFinite.add S₁.toFinite).to_subtype
  let : Finite (S₀ + S₁) := (S₀.toFinite.add S₁.toFinite).to_subtype
  have hdiv2 : poleDivOfSet hC
      (Support4Cap (2 * L0.1 + 1) (2 * L0.2.1 + 1) (2 * L0.2.2.1 + 1) (2 * L0.2.2.2 + 2) 1) =
      poleDivOfSet hC S₀ + poleDivOfSet hC S₀ + poleDivOfSet hC S₁ := by
    rw [poleDivOfSet_congr hC (h2S₀ ▸ hset2).symm,
      poleDivOfSet_add hC h0_add h0₁, poleDivOfSet_add hC h0₀ h0₀]
  have hdiv1 : poleDivOfSet hC
      (Support4Cap (L0.1 + 1) (L0.2.1 + 1) (L0.2.2.1 + 1) (L0.2.2.2 + 2) 1) =
      poleDivOfSet hC S₀ + poleDivOfSet hC S₁ := by
    rw [poleDivOfSet_congr hC hset1.symm, poleDivOfSet_add hC h0₀ h0₁]
  rw [hdiv2, hdiv1]
  abel
theorem jet_weight (hch : Chamber4 L0) (hp : 1 ≤ L0.1) :
    deg4Cap C L0 = ((jet L0 hp).weight hC : ℚ) := by
  unfold weight pole
  unfold deg4Cap
  rw [affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
      affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
      ← Int.cast_sub, ← Divisor.deg_sub, jet_sub_poles hC hch]
  rfl
end Window
end
end Quartz71.Census
end

/- QuartzPrepare -/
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
open Quartz71.Curve (Keep Model Family Admissible selectedJet eval_shift_selected)
theorem prepared_jet (keep : Keep) (M : Model) {Γ : Finset K}
    (F : Family M Γ) (hoh_lo : 0 ≤ M.overhead) (hoh_hi : M.overhead ≤ 5310)
    (L0 : Cap4) (hch : Chamber4 L0) (hp : 1 ≤ L0.1)
    (hkeep : Admissible keep L0) (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ) :
    Γ_C.card ≤ 1 ∨ Prepared (Window.jet L0 hp) (selectedJet keep M F) Γ_C
      (lamMode1 178460 (131071 + M.overhead.toNat) L0) := by
  let k_deg : ℕ := 131071 + M.overhead.toNat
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
      178460 ≤ S_γ.card ∧ ∀ i ∈ S_γ, (liftPoly (F.scalar γ)).eval (nodeL i) = wordL i := by
    intro γ hγ
    refine ⟨(F.mark γ (hΓ_sub hγ)).bad.agreement, fun i hi => ?_⟩
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
  have hkT : k_deg < 178460 := by dsimp only [k_deg]; omega
  have hpos_gap : 0 < 2 ^ 18 + k_deg - 2 * 178460 := by dsimp only [k_deg]; omega
  obtain ⟨B, hBranchA | hBranchB⟩ :=
    shifted_basis_dichotomy (n := 2 ^ 18) (k := k_deg) (T := 178460) hnode_inj wordL hkT hpos_gap
  ·
    obtain ⟨_, hunique⟩ := hBranchA
    have hcard_le1 : Γ_C.card ≤ 1 := Finset.card_le_one.mpr fun γ₁ hγ₁ γ₂ hγ₂ => by
      obtain ⟨hS₁, hm₁⟩ := hsL_match γ₁ hγ₁
      obtain ⟨hS₂, hm₂⟩ := hsL_match γ₂ hγ₂
      have hf_eq : liftPoly (F.scalar γ₁) = liftPoly (F.scalar γ₂) :=
        hunique hS₁ hS₂ (hsL_deg γ₁ hγ₁) (hsL_deg γ₂ hγ₂) hm₁ hm₂
      exact F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
        (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hf_eq)
    exact Or.inl hcard_le1
  · obtain ⟨_, _, _, hB_factor⟩ := hBranchB
    refine Or.inr ⟨_,Window.jet_generates hp hch B.det_ne_zero,?_⟩
    intro γ hγC
    let sL : L[X] := liftPoly (F.scalar γ)
    let S_γ : Finset (Fin (2 ^ 18)) := (F.mark γ (hΓ_sub hγC)).bad.support
    obtain ⟨hS_card, hS_match⟩ := hsL_match γ hγC
    let g : L[X] := (subVanishPoly nodeL S_γ) ^ (L0.1 - L0.2.1)
    refine ⟨g,?_⟩
    intro P hP_poly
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
    exact ⟨q,hq_deg,hev_eq⟩
end
end Quartz71.Census
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4 deg4Cap)
open Curve Census
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Input.spanning (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (keep : Keep) {L0 : Cap4} {C : Ideal Poly4} (hk : Admissible keep L0)
    (hch : Chamber4 L0) (hp : 1 ≤ L0.1)
    (heps : 1000 * lamMode1 178460 (131071 + (B.natDegree - a)) L0 < 129 * p7000)
    (hcore : Core C) (hspan : Spans C (Slice L0))
    (hv : ∀ z ∈ Γ, ∀ f ∈ C, MvPolynomial.eval (point4 keep g z) f = 0) :
    ((10000 * Γ.card : ℕ) : ℚ) ≤
      (Kcost1 178460 (131071 + (B.natDegree-a)) L0 : ℚ) * deg4Cap C L0 := by
  obtain ⟨D,hC⟩ := hcore.witness
  have hm : (model r (B.natDegree-a)).overhead.toNat = B.natDegree-a := by simp [model]
  have hs : 0 ≤ (model r (B.natDegree-a)).overhead := by simp [model]
  have ht : (model r (B.natDegree-a)).overhead ≤ 5310 := by
    have := h.upper
    simp only [model]
    omega
  rw [Window.jet_weight hC hch hp,←hm]
  refine window_price (Window.jet L0 hp) _ (fromInput h) hs ht
    (selectedJet keep _ (fromInput h)) (fun _ => rfl) (fun _ => rfl) L0 hC
    (by rwa [Window.jet_front]) (by rwa [hm]) Γ hΓ ?_
    (prepared_jet keep _ (fromInput h) hs ht L0 hch hp hk Γ hΓ)
  intro z hz f hf
  rw [fromInput_jet]
  exact hv z hz f hf
end Quartz71
end
end

/- QuartzSegment -/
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
open scoped Pointwise
namespace Window
def segment (i : Fin 4) (n : ℕ) : Set (Fin 4 →₀ ℕ) := Finsupp.single i '' Set.Iic n
instance (i : Fin 4) (n : ℕ) : Finite (segment i n) :=
  ((Set.finite_Iic n).image (Finsupp.single i)).to_subtype
lemma segment_zero (i : Fin 4) (n : ℕ) : 0 ∈ segment i n := by
  exact ⟨0, Nat.zero_le _, Finsupp.single_zero _⟩
theorem segment_add (i : Fin 4) (a b : ℕ) : segment i (a+b) = segment i a + segment i b := by
  ext m
  constructor
  · rintro ⟨j,hj,rfl⟩
    change j ≤ a + b at hj
    refine ⟨_,⟨min j a, Set.mem_Iic.mpr (min_le_right _ _),rfl⟩,
      _,⟨j - min j a, Set.mem_Iic.mpr (by omega),rfl⟩,?_⟩
    dsimp only
    rw [← Finsupp.single_add, Nat.add_sub_of_le (min_le_left _ _)]
  · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,rfl⟩
    exact ⟨j+k,Nat.add_le_add hj hk,Finsupp.single_add _ _ _⟩
lemma segment_one (i : Fin 4) : segment i 1 = {0,Finsupp.single i 1} := by
  ext m
  constructor
  · rintro ⟨n,hn,rfl⟩
    change n ≤ 1 at hn
    interval_cases n <;> simp
  · rintro (rfl|rfl)
    · exact segment_zero _ _
    · exact ⟨1,Set.mem_Iic.mpr le_rfl,rfl⟩
def rectangle (d a : ℕ) (hd : 1 ≤ d) : Window where
  support := segment 0 d + segment 1 a
  finite := (segment 0 d).toFinite.add (segment 1 a).toFinite
  zero := by simpa using Set.add_mem_add (segment_zero 0 d) (segment_zero 1 a)
  value := by
    have h : Finsupp.single (0 : Fin 4) 1 ∈ segment 0 d := ⟨1,hd,rfl⟩
    simpa using Set.add_mem_add h (segment_zero 1 a)
theorem rectangle_front {d : ℕ} (a : ℕ) (hd : 1 ≤ d) :
    (rectangle d a hd).front = Rectangle d a := by
  ext m
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,he⟩
    have h₀ := DFunLike.congr_fun he 0
    have h₁ := DFunLike.congr_fun he 1
    have h₂ := DFunLike.congr_fun he 2
    simp [embed3] at h₀ h₁ h₂
    exact ⟨h₀ ▸ hj, h₁ ▸ hk, h₂.symm⟩
  · rintro ⟨hj,hk,hl⟩
    refine ⟨_,⟨m 0,hj,rfl⟩,_,⟨m 1,hk,rfl⟩,?_⟩
    simp [embed3,hl]
variable {C : Ideal Poly4} {D : ℕ} (hC : Witness C D)
lemma segment_cost (i : Fin 4) (n : ℕ) {h : ℕ} (hb : PoleBound C i h) :
    Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
      (poleDivOfSet hC (segment i n)) ≤ ↑(n*h) := by
  induction n with
  | zero =>
    let : Finite (segment i 0 + segment i 0) :=
      ((segment i 0).toFinite.add (segment i 0).toFinite).to_subtype
    have he := poleDivOfSet_congr hC (segment_add i 0 0)
    rw [poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _)] at he
    have hd := congrArg (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))) he
    rw [Divisor.deg_add] at hd
    simp only [Nat.zero_add,Nat.zero_mul,Nat.cast_zero] at *
    omega
  | succ n ih =>
    let : Finite (segment i n + segment i 1) :=
      ((segment i n).toFinite.add (segment i 1).toFinite).to_subtype
    rw [poleDivOfSet_congr hC (segment_add i n 1),
      poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _),
      poleDivOfSet_congr hC (segment_one i), Divisor.deg_add, Nat.succ_mul n h, Nat.cast_add]
    exact add_le_add ih (hb D hC)
theorem rectangle_cost {d H T : ℕ} (a : ℕ) (hd : 1 ≤ d)
    (hu : PoleBound C 0 H) (ht : PoleBound C 1 T) :
    (rectangle d a hd).weight hC ≤ ↑(d*H+a*T) := by
  let : Finite (segment 0 d + segment 1 a) :=
    ((segment 0 d).toFinite.add (segment 1 a).toFinite).to_subtype
  unfold weight pole
  change Divisor.deg _ _ (poleDivOfSet hC (segment 0 d + segment 1 a)) ≤ _
  rw [poleDivOfSet_add hC (segment_zero _ _) (segment_zero _ _), Divisor.deg_add, Nat.cast_add]
  exact add_le_add (segment_cost hC _ _ hu) (segment_cost hC _ _ ht)
end Window
end
end Quartz71.Census
end

/- QuartzExpand -/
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
open scoped Pointwise
namespace Window
theorem mem_terms {W : Window} {P : Poly4} : P ∈ W.terms ↔
    ∃ m ∈ W.support, MvPolynomial.monomial m (1 : BaseField) = P := by
  simp [terms,Finset.mem_image,Set.Finite.mem_toFinset]
abbrev line (d : ℕ) (hd : 1 ≤ d) := jet (d,0,0,0) hd
theorem line_support {d : ℕ} (hd : 1 ≤ d) :
    (line d hd).support = segment 0 d := by
  ext m
  constructor
  · rintro ⟨h₃,h₂,h₁,hw,hu⟩
    dsimp only at h₃ h₂ h₁ hw hu
    refine ⟨m 0,Set.mem_Iic.mpr (by omega),?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨j,hj,rfl⟩
    change j ≤ d at hj
    simp [line,jet,Support4Cap,hj]
def expand (Q : Finset Poly4) (a : ℕ) : Finset Poly4 :=
  (Q ×ˢ Finset.range (a+1)).image (fun p => p.1 * MvPolynomial.X (1 : Fin 4) ^ p.2)
lemma mem_expand {Q : Finset Poly4} {P : Poly4} {a : ℕ} :
    P ∈ expand Q a ↔ ∃ R ∈ Q, ∃ j ≤ a, R * MvPolynomial.X (1 : Fin 4) ^ j = P := by
  simp [expand,Finset.mem_image, and_assoc]
lemma rectangle_terms {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    (rectangle d a hd).terms = expand (line d hd).terms a := by
  ext P
  rw [mem_terms,mem_expand]
  constructor
  · rintro ⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,(line d hd).term_mem (m := m) (by rwa [line_support]),j,hj,?_⟩
    exact (MvPolynomial.monomial_add_single).symm
  · rintro ⟨R,hR,j,hj,rfl⟩
    obtain ⟨m,hm,rfl⟩ := mem_terms.mp hR
    rw [line_support] at hm
    exact ⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,MvPolynomial.monomial_add_single⟩
lemma span_expand_le {Q R : Finset Poly4} (a : ℕ)
    (hle : Submodule.span BaseField (Q : Set Poly4) ≤ Submodule.span BaseField (R : Set Poly4)) :
    Submodule.span BaseField (expand Q a : Set Poly4) ≤
      Submodule.span BaseField (expand R a : Set Poly4) := by
  rw [Submodule.span_le]
  intro P hP
  obtain ⟨U,hY,j,hj,rfl⟩ := mem_expand.mp hP
  have hY' := hle (Submodule.subset_span (a := U) hY)
  exact Submodule.span_induction
    (p := fun U _ => U * MvPolynomial.X (1 : Fin 4) ^ j ∈
      Submodule.span BaseField (expand R a : Set Poly4))
    (fun X₀ hX => Submodule.subset_span (mem_expand.mpr ⟨X₀,hX,j,hj,rfl⟩))
    (by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx) hY'
theorem rectangle_generates {d : ℕ} {hd : 1 ≤ d} {Q : Finset Poly4} (a : ℕ)
    (hQ : (line d hd).generates Q) :
    (rectangle d a hd).generates (expand Q a) := by
  unfold generates at *
  rw [rectangle_terms]
  exact le_antisymm (span_expand_le a hQ.le) (span_expand_le a hQ.ge)
theorem eval_line {d : ℕ} {hd : 1 ≤ d} {Q : Finset Poly4}
    (hQ : (line d hd).generates Q) {P : Poly4} (hP : P ∈ Q)
    {x y : Fin 4 → BaseField} (hxy : x 0 = y 0) :
    MvPolynomial.aeval x P = MvPolynomial.aeval y P := by
  have hm : P ∈ Submodule.span BaseField ((line d hd).terms : Set Poly4) := by
    rw [←hQ]
    exact Submodule.subset_span hP
  refine Submodule.span_induction
    (p := fun R _ => MvPolynomial.aeval x R = MvPolynomial.aeval y R)
    ?_ (by simp) (fun _ _ _ _ hx hy => by simp only [map_add,hx,hy])
    (fun r _ _ hx => by simp only [map_smul,hx]) hm
  intro R hR
  obtain ⟨m,hm,rfl⟩ := mem_terms.mp hR
  rw [line_support] at hm
  obtain ⟨j,_,rfl⟩ := hm
  rw [← MvPolynomial.X_pow_eq_monomial]
  simp [hxy]
end Window
end
end Quartz71.Census
end

/- QuartzScale -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz71.Curve Census
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Curve.cost_rectangle {T k : ℕ} {L0 : Cap4} (hlam : lamMode1 T k L0 ≤ 41605000) :
    1000 * lamMode1 T k L0 < 129 * p7000 ∧ Kcost1 T k L0 ≤ 102677 := by
  constructor
  · change _ < 274861129857
    omega
  unfold Kcost1
  dsimp only
  apply max_le (by decide)
  set a := 129 * p7000 - 1000 * lamMode1 T k L0
  have ha : 233256129857 ≤ a := by
    change 233256129857 ≤ 274861129857 - _
    omega
  have ha0 : 0 < a := by omega
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha0 ha0)]
  change 40000 * 274861129857 * (274861129857 + a) + a*a - 1 ≤ _
  have h2 : 40000 * 274861129857 * (274861129857 + a) ≤ 102677 * (a*a) := by
    nlinarith only [ha, sq_nonneg (a - 233256129857), Nat.sub_add_cancel ha]
  omega
theorem Census.Prepared.rectangle {d n : ℕ} (A : ℕ) {hd : 1 ≤ d}
    {x : K → Fin 4 → BaseField} (hx : ∀ z, x z 0 = rectPoint g z 0)
    (hp : Prepared (Window.line d hd) x Γ n) :
    Prepared (Window.rectangle d A hd) (rectPoint g) Γ n := by
  obtain ⟨Q,hQ,he⟩ := hp
  refine ⟨_,Window.rectangle_generates A hQ,?_⟩
  intro z hz
  obtain ⟨g₀,hg₀⟩ := he z hz
  refine ⟨g₀,?_⟩
  intro R hR
  obtain ⟨P,hP,j,_,rfl⟩ := Window.mem_expand.mp hR
  obtain ⟨q,hq,heq⟩ := hg₀ P hP
  refine ⟨q * Polynomial.C ((algebraMap K L (σ z))^j),
    (Polynomial.natDegree_mul_C_le _ _).trans hq,?_⟩
  rw [map_mul, Window.eval_line hQ hP (hx z).symm, heq, map_pow, aeval_X]
  change algebraMap (Polynomial L) BaseField (g₀*q) *
    (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (σ z))))^j = _
  rw [map_mul _ g₀ q, map_mul _ g₀ (q*_),
    map_mul _ q (Polynomial.C _), map_pow Polynomial.C, map_pow, mul_assoc]
theorem consume_rectangle_price {c k h : ℕ} {v : ℤ}
    (hp : ((10000*c : ℕ) : ℚ) ≤ (k:ℚ) * (v:ℚ))
    (hv : v ≤ (h:ℤ)) : 10000*c ≤ k*h := by
  have hv' : (v:ℚ) ≤ (h:ℚ) := by exact_mod_cast hv
  exact_mod_cast hp.trans (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _))
end Quartz71
end
end

/- QuartzRectJet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option profiler true
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz71.Curve Census
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Input.rect_prepared (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {d : ℕ} (A : ℕ) (hd : 1 ≤ d)
    (hs : 0 ≤ (model r (B.natDegree-a)).overhead)
    (ht' : (model r (B.natDegree-a)).overhead ≤ 5310) :
    Γ.card ≤ 1 ∨ Prepared (Window.rectangle d A hd) (rectPoint g) Γ
      (lamMode1 178460 (131071 + (model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)) := by
  let x := selectedJet value _ (fromInput h)
  have he : ∀ z, x z 0 = rectPoint g z 0 := by
    intro z
    dsimp only [x]
    rw [fromInput_jet]
    rfl
  have hc : Chamber4 (d,0,0,0) :=
    ⟨Nat.le_refl _, Nat.zero_le _, le_rfl, le_rfl⟩
  have ha : Admissible value (d,0,0,0) := ⟨.inr rfl,.inr rfl⟩
  let m := lamMode1 178460 (131071 + (model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)
  have hmap : Prepared (Window.line d hd) x Γ m →
      Prepared (Window.rectangle d A hd) (rectPoint g) Γ m :=
    Prepared.rectangle (hd := hd) (x := x) (Γ := Γ) (g := g) A he
  exact Or.imp_right hmap (prepared_jet value _ (fromInput h) hs ht' (d,0,0,0) hc hd ha Γ hΓ)
end Quartz71
end
end

/- QuartzRectUpper -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz71.Curve Census
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Input.rectangle_Kcost (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {d A H T : ℕ} {C : Ideal Poly4} (hd : 1 ≤ d)
    (heps : 1000 * lamMode1 178460 (131071 + (B.natDegree - a)) (d,0,0,0) < 129 * p7000)
    (hcore : Core C) (hspan : Spans C (Rectangle d A))
    (hu : PoleBound C 0 H) (ht : PoleBound C 1 T)
    (hv : ∀ z ∈ Γ, ∀ f ∈ C, eval (rectPoint g z) f = 0) :
    10000 * Γ.card ≤ Kcost1 178460 (131071 + (B.natDegree-a)) (d,0,0,0) * (d*H + A*T) := by
  obtain ⟨D,hC⟩ := hcore.witness
  have hm : (model r (B.natDegree-a)).overhead.toNat = B.natDegree-a := by simp [model]
  have hs : 0 ≤ (model r (B.natDegree-a)).overhead := by simp [model]
  have ht' : (model r (B.natDegree-a)).overhead ≤ 5310 := by
    have := h.upper
    simp only [model]
    omega
  rw [←hm]
  refine consume_rectangle_price (c := Γ.card) (k := Kcost1 178460 (131071 + (model r (B.natDegree-a)).overhead.toNat) (d,0,0,0)) (h := d*H+A*T) (v := (Window.rectangle d A hd).weight hC) ?_
    (Window.rectangle_cost hC A hd hu ht)
  refine window_price (Window.rectangle d A hd) _ (fromInput h) hs ht'
    (rectPoint g) (fun _ => rfl) ?_ (d,0,0,0) hC
    (by rw [Window.rectangle_front]; exact hspan) (by rw [hm]; exact heps) Γ hΓ (fun z hz f hf => hv z hz f hf) ?_
  · intro z
    change algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L z)) =
      algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (z-0)))
    rw [sub_zero]
  · exact h.rect_prepared hΓ A hd hs ht'
end Quartz71
end
end

/- QuartzRectangle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Quartz71.Curve Census
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Input.rectangle (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {A H T : ℕ} {C : Ideal Poly4} (hcore : Core C) (hspan : Spans C (Rectangle 1000 A))
    (hu : PoleBound C 0 H) (ht : PoleBound C 1 T)
    (hv : ∀ z ∈ Γ, ∀ f ∈ C, eval (rectPoint g z) f = 0) :
    10000 * Γ.card ≤ 102677 * (1000*H + A*T) := by
  have hk : 131071 + (B.natDegree-a) ≤ 136381 := by have := h.upper; omega
  obtain ⟨heps,hcost⟩ := Curve.cost_rectangle
    ((Curve.lam_mono (T := 178460) (L0 := (1000,0,0,0)) hk).trans (by decide))
  exact (h.rectangle_Kcost (d := 1000) hΓ (by decide) heps hcore hspan hu ht hv).trans
    (Nat.mul_le_mul_right _ hcost)
end Quartz71
end
end

/- IrisGeoLabels -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71.Multi Koala73.Geometry
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open Soft.Twist (σ)
open Quartz71.Curve (Keep point4)
open Quartz71.Census (rectPoint)
variable {g : Decoders} {w z : K} {t : Finset K} {h : ℕ}
def label : K →+* Ω :=
  (algebraMap BaseField Ω).comp ((algebraMap (Polynomial L) BaseField).comp
    (Polynomial.C.comp (algebraMap K L)))
theorem label_injective : Function.Injective label := label.injective
theorem third (g : Decoders) (w z : K) : point g w z 3 = label z - label w :=
  map_sub label z w
private theorem lbl (n : ℕ) (x : K) :
    algebraMap BaseField Ω ((algebraMap (Polynomial L) BaseField
      (Polynomial.C (algebraMap K L x)))^n) = label (x^n) := by
  rw [map_pow]
  exact (map_pow label x n).symm
private theorem fifth_slot (a b c d e : BaseField) :
    (![a,b,c,d,e] : Fin 5 → BaseField) 4 = e := rfl
theorem fourth (g : Decoders) (w z : K) : point g w z 4 = label (σ z) - label (σ w) := by
  unfold point physicalPoint
  rw [fifth_slot,lbl]
  rw [← map_sub,← map_sub]
  rfl
def jetMap (keep : Keep) (w : K) : Fin 4 → R :=
  ![MvPolynomial.X 0,if keep.first then MvPolynomial.X 1 else 0,
    if keep.second then MvPolynomial.X 2 else 0,MvPolynomial.X 3 + MvPolynomial.C (label w)]
def rectMap (w : K) : Fin 4 → R :=
  ![MvPolynomial.X 0,MvPolynomial.X 4 + MvPolynomial.C (label (σ w)),0,
    MvPolynomial.X 3 + MvPolynomial.C (label w)]
theorem jet_actual (g : Decoders) (w z : K) (keep : Keep) (i : Fin 4) :
    aeval (point g w z) (jetMap keep w i) = algebraMap BaseField Ω (point4 keep g z i) := by
  fin_cases i
  · exact MvPolynomial.aeval_X (point g w z) 0
  · by_cases h : keep.first = true
    · simp [jetMap,point4,h,point,physicalPoint]
    · simp [jetMap,point4,h]
  · by_cases h : keep.second = true
    · simp [jetMap,point4,h,point,physicalPoint]
    · simp [jetMap,point4,h]
  · change aeval (point g w z) (MvPolynomial.X 3 + MvPolynomial.C (label w)) = label z
    rw [map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,third]
    exact sub_add_cancel _ _
theorem rect_actual (g : Decoders) (w z : K) (i : Fin 4) :
    aeval (point g w z) (rectMap w i) = algebraMap BaseField Ω (rectPoint g z i) := by
  fin_cases i
  · exact MvPolynomial.aeval_X (point g w z) 0
  · change aeval (point g w z) (MvPolynomial.X 4 + MvPolynomial.C (label (σ w))) = label (σ z)
    rw [map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,fourth]
    exact sub_add_cancel _ _
  · simp [rectMap,rectPoint]
  · change aeval (point g w z) (MvPolynomial.X 3 + MvPolynomial.C (label w)) = label z
    rw [map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,third]
    exact sub_add_cancel _ _
theorem jet_injective (g : Decoders) (keep : Keep) : Function.Injective (point4 keep g) :=
  fun _ _ h => Quartz71.Curve.label_inj keep g (congrFun h 3)
theorem rect_injective (g : Decoders) : Function.Injective (rectPoint g) :=
  fun _ _ h => Quartz71.Curve.label_inj Quartz71.Curve.value g (congrFun h 3)
theorem single_standard (i : Fin 5) : MvPolynomial.X i ∈ standard (Fin 5) Ω := by
  simp [standard,MvPolynomial.mem_restrictTotalDegree]
theorem affine_standard (i : Fin 5) (c : Ω) : MvPolynomial.X i + MvPolynomial.C c ∈ standard (Fin 5) Ω :=
  Submodule.add_mem _ (single_standard i) (by simp [standard,MvPolynomial.mem_restrictTotalDegree])
theorem jet_linear (w : K) (keep : Keep) (i : Fin 4) : jetMap keep w i ∈ standard (Fin 5) Ω := by
  fin_cases i
  · exact single_standard _
  · by_cases h : keep.first = true <;> simp [jetMap,h,single_standard]
  · by_cases h : keep.second = true <;> simp [jetMap,h,single_standard]
  · exact affine_standard _ _
theorem rect_linear (w : K) (i : Fin 4) : rectMap w i ∈ standard (Fin 5) Ω := by
  fin_cases i
  · exact single_standard _
  · exact affine_standard _ _
  · exact Submodule.zero_mem _
  · exact affine_standard _ _
theorem Packet.input (p : Packet g w t h) (hl : 891 ≤ h) (hu : h ≤ 5310) :
    ∃ r B V F a, Quartz71.Input r g t B V F a w ∧ B.natDegree - a = h := by
  obtain ⟨r,B,V,F,a,hc,hh,he,_⟩ := p
  exact ⟨r,B,V,F,a,⟨hc,hh,by omega,by omega⟩,by omega⟩
end Iris71.Geo
end
end

/- IrisDegreeZero -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Atlas71.Multi Koala73.Geometry MvPolynomial
variable {k σ τ ι : Type} [Field k] [Finite σ] [Finite τ] [Fintype ι]
variable {I : Ideal (MvPolynomial σ k)}
theorem zero_maximal (hp : I.IsPrime) (hd : dim I = 0) : I.IsMaximal := by
  let S := MvPolynomial σ k ⧸ I
  let : Module.Finite k S := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
  let := Algebra.IsIntegral.of_finite k S
  have hs := (Algebra.IsIntegral.isField_iff_isField (R:=k) (S:=S)
    (algebraMap k S).injective).mp (Field.toIsField k)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr hs
variable [Infinite k]
theorem zero_rank (hd : dim I = 0) : mixed I [] = finrank k (MvPolynomial σ k ⧸ I) := by
  let := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
  have h := ordinary_deg I
  rw [affineDegree_eq_finrank,deg,hd] at h
  exact h
theorem zero_positive (hp : I.IsPrime) (hd : dim I = 0) : 1 ≤ mixed I [] := by
  let := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
  rw [zero_rank hd]
  exact_mod_cast (finrank_pos (R:=k) (M:=MvPolynomial σ k ⧸ I))
variable (e : (τ ⊕ ι) ≃ σ)
theorem generic_zero (hp : I.IsPrime) (hi : independent e I) (hd : dim I = Fintype.card ι) :
    dim (I.map (generic e k)) = 0 := by
  have := generic_dimension e hp hi
  omega
theorem generic_rank (hp : I.IsPrime) (hi : independent e I) (hd : dim I = Fintype.card ι) :
    mixed I (directions k (seedPoly e k)) =
      finrank (Param k ι) (MvPolynomial τ (Param k ι) ⧸ I.map (generic e k)) := by
  let : Infinite (Param k ι) := Infinite.of_injective _ (algebraMap k (Param k ι)).injective
  have h := generic_mixed e (l:=[]) hp hi (by simp [ProperList]) (by simp [hd])
  rw [List.append_nil,List.map_nil,zero_rank (generic_zero e hp hi hd)] at h
  exact h
theorem via_fibre {Q : Prop} (hp : I.IsPrime) (hi : independent e I) (hd : dim I = Fintype.card ι)
    (h : ∀ (E : Type) [Field E] [Algebra k E] [Algebra (Param k ι) E]
      [IsScalarTower k (Param k ι) E] [Module.Finite (Param k ι) E]
      (f : MvPolynomial σ k →ₐ[k] E) (g : MvPolynomial τ (Param k ι) →ₐ[Param k ι] E),
        (∀ x, x ∈ I ↔ f x = 0) → (∀ x, g (generic e k x) = f x) →
        Function.Surjective g →
        mixed I (directions k (seedPoly e k)) = finrank (Param k ι) E → Q) : Q := by
  let D := Param k ι
  let J := I.map (generic e k)
  let E := MvPolynomial τ D ⧸ J
  obtain ⟨hj,hc⟩ := generic_prime e hp hi
  have h₀ := generic_zero e hp hi hd
  let : J.IsMaximal := zero_maximal hj h₀
  let : Field E := Ideal.Quotient.field J
  let : Module.Finite D E := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero h₀
  let g : MvPolynomial τ D →ₐ[D] E := Ideal.Quotient.mkₐ D J
  let f := (g.restrictScalars k).comp (generic e k)
  apply h E f g _ (fun _ => rfl) (Ideal.Quotient.mk_surjective)
    (generic_rank e hp hi hd)
  intro x
  have hmem : x ∈ I ↔ generic e k x ∈ J := by
    exact Iff.of_eq (congrArg (fun P : Ideal _ => x ∈ P) hc.symm)
  exact hmem.trans Ideal.Quotient.eq_zero_iff_mem.symm
variable {E : Type} [Field E] [Algebra k E] [Algebra (Param k ι) E]
variable {f : MvPolynomial σ k →ₐ[k] E} {g : MvPolynomial τ (Param k ι) →ₐ[Param k ι] E}
omit [Infinite k] [Finite σ] [Finite τ] [Fintype ι] in
theorem generic_kernel (hf : ∀ x, x ∈ I ↔ f x = 0) (hc : ∀ x, g (generic e k x) = f x) :
    I.map (generic e k) = RingHom.ker g := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact (hc x).trans ((hf x).mp hx)
  · intro x hx
    obtain ⟨a,b,ha,hb⟩ := generic_cover e x
    have hh : a ∈ I := by
      rw [hf,← hc,ha,map_mul,show g x = 0 from hx,zero_mul]
    apply (Ideal.unit_mul_mem_iff_mem _ hb).mp
    rw [mul_comm,← ha]
    exact Ideal.mem_map_of_mem _ hh
theorem generic_range (hp : I.IsPrime) (hi : independent e I) (hd : dim I ≤ Fintype.card ι)
    (hf : ∀ x, x ∈ I ↔ f x = 0) (hc : ∀ x, g (generic e k x) = f x) :
    mixed I (directions k (seedPoly e k)) = finrank (Param k ι) g.range := by
  have h := generic_dimension e hp hi
  rw [generic_rank e hp hi (by omega),generic_kernel e hf hc,
    (Ideal.quotientKerEquivRange g).toLinearEquiv.finrank_eq]
end Iris71.Height
end
end

/- IrisGeoFibre -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E}
theorem coordinate_trans (hf : ∀ x, x ∈ J ↔ f x = 0) {i : Fin 5} (h : Nonconstant J i) :
    Transcendental Ω (f (MvPolynomial.X i)) := by
  intro ha
  obtain ⟨c,hc⟩ := closed_const ha
  apply h c
  rw [hf,map_sub,sub_eq_zero]
  exact hc.trans (f.commutes _).symm
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
structure Fibre (J : Ideal R) (f : R →ₐ[Ω] E) : Prop where
  vanish : ∀ x, x ∈ J ↔ f x = 0
  seed : f (MvPolynomial.X 3) =
    algebraMap (Generic 1) E (coeffMap Ω (Fin 1) (MvPolynomial.X 0))
  full : Function.Surjective (aeval (R:=Generic 1)
    ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)])
  degree : lineN J = finrank (Generic 1) E
theorem via_line {Q : Prop} (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (h : ∀ (E : Type) [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
      [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
      (f : R →ₐ[Ω] E), Fibre J f → Q) : Q := by
  apply via_fibre slotsS hp (independent_slotsS hp hs) (by simpa using hd)
  intro E _ _ _ _ _ f g hf hc hg hn
  apply h E f
  rw [directions_slotsS] at hn
  refine ⟨hf,?_,?_,hn⟩
  · have ht := hc (seedPoly slotsS Ω 0)
    rw [generic_right,g.commutes] at ht
    exact ht.symm
  · have hv (i : Fin 4) := hc (MvPolynomial.X (slotsS (.inl i)))
    have hh : aeval (R:=Generic 1) ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
        f (MvPolynomial.X 2),f (MvPolynomial.X 4)] = g := by
      ext i
      rw [MvPolynomial.aeval_X]
      have he := hv i
      rw [generic_left] at he
      rw [he]
      fin_cases i <;> rfl
    rw [hh]
    exact hg
section Surface
variable [Algebra (Generic 2) E] [IsScalarTower Ω (Generic 2) E]
structure Fibre2 (J : Ideal R) (f : R →ₐ[Ω] E) : Prop where
  vanish : ∀ x, x ∈ J ↔ f x = 0
  seed : ∀ i, f (seedPoly slots Ω i) =
    algebraMap (Generic 2) E (coeffMap Ω (Fin 2) (MvPolynomial.X i))
  full : Function.Surjective (aeval (R:=Generic 2)
    ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)])
  degree : surfaceN J = finrank (Generic 2) E
theorem via_surface {Q : Prop} (hp : J.IsPrime) (hd : dim J = 2) (hs : seedIdeal J = ⊥)
    (h : ∀ (E : Type) [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
      [IsScalarTower Ω (Generic 2) E] [Module.Finite (Generic 2) E]
      (f : R →ₐ[Ω] E), Fibre2 J f → Q) : Q := by
  apply via_fibre slots hp (independent_slots hs) (by simpa using hd)
  intro E _ _ _ _ _ f g hf hc hg hn
  apply h E f
  have hl : ProperList [S,T] := by
    intro A h
    simp at h
    rcases h with rfl|rfl <;> exact box_good ..
  rw [← mixed_perm hl (I:=J) (by simp [hd]) directions_slots_perm.symm] at hn
  refine ⟨hf,?_,?_,hn⟩
  · intro i
    have ht := hc (seedPoly slots Ω i)
    rw [generic_right,g.commutes] at ht
    exact ht.symm
  · have hv (i : Fin 3) := hc (MvPolynomial.X (slots (.inl i)))
    have hh : aeval (R:=Generic 2) ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
        f (MvPolynomial.X 2)] = g := by
      ext i
      rw [MvPolynomial.aeval_X]
      have he := hv i
      rw [generic_left] at he
      rw [he]
      fin_cases i <;> rfl
    rw [hh]
    exact hg
end Surface
end Iris71.Geo
end
end

/- IrisDescentTensor -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule TensorProduct
open scoped TensorProduct
variable {k Ω L F ι : Type*} [Field k] [Field Ω] [Field L] [Field F]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable [Algebra k F] [Fintype ι]
theorem agree [Normal k Ω] (j : L →ₐ[k] F) (i : Ω →ₐ[k] F) (x : Ω) :
    ∃ y : Ω, j (algebraMap Ω L y) = i x := by
  let a := j.comp (IsScalarTower.toAlgHom k Ω L)
  letI : Algebra Ω F := a.toAlgebra
  letI : IsScalarTower k Ω F := IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
  exact ⟨i.restrictNormal Ω x,i.restrictNormal_commutes Ω x⟩
theorem independent [Normal k Ω] (j : L →ₐ[k] F) (i : Ω →ₐ[k] F)
    {b : ι → L} (hb : LinearIndependent Ω b) (c : ι → Ω)
    (h : ∑ t, i (c t)*j (b t) = 0) : ∀ t, c t = 0 := by
  choose d hd using fun t => agree j i (c t)
  have dz : ∑ t, d t • b t = 0 := by
    apply j.injective
    change j (∑ t, d t • b t) = j 0
    simp only [map_sum,Algebra.smul_def,map_mul,hd,map_zero,h]
  have de := Fintype.linearIndependent_iff.mp hb d dz
  intro t
  apply i.injective
  change i (c t) = i 0
  rw [← hd,de,map_zero,map_zero,map_zero]
def descend (k Ω L : Type*) [Field k] [Field Ω] [Field L] [Algebra k Ω]
    [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L] :
    (Ω ⊗[k] L) →ₐ[Ω] L :=
  Algebra.TensorProduct.lift (Algebra.ofId Ω L) (AlgHom.id k L) (fun _ _ => Commute.all _ _)
@[simp] theorem descend_tmul (c : Ω) (x : L) :
    descend k Ω L (c ⊗ₜ[k] x) = c • x := (Algebra.smul_def _ _).symm
theorem unit_sum [Normal k Ω] {b : ι → L} (hb : LinearIndependent Ω b)
    {c : ι → Ω} (hc : ¬∀ t, c t = 0) :
    IsUnit (∑ t, c t ⊗ₜ[k] b t : Ω ⊗[k] L) := by
  by_contra hn
  obtain ⟨M,hM,hx⟩ := exists_max_ideal_of_mem_nonunits hn
  letI := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ k M
  let i := q.comp (Algebra.TensorProduct.includeLeft : Ω →ₐ[k] Ω ⊗[k] L)
  let j := q.comp (Algebra.TensorProduct.includeRight : L →ₐ[k] Ω ⊗[k] L)
  apply hc
  apply independent j i hb
  have h₀ : q (∑ t, c t ⊗ₜ[k] b t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [map_sum] at h₀
  simp only [i,j,AlgHom.comp_apply,← map_mul,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  exact h₀
end Iris71.Descent
end
end

/- IrisDescentRank -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule TensorProduct
open scoped TensorProduct
variable {k Ω L ι : Type*} [Field k] [Field Ω] [Field L]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable [Fintype ι]
theorem finrank_extension (Ω : Type*) [Field Ω] [Algebra k Ω]
    {U : Submodule k L} (hf : U.FG) :
    finrank Ω (U.baseChange Ω) ≤ finrank k U := by
  letI : Module.Finite k U := Module.Finite.iff_fg.mpr hf
  have h := LinearMap.finrank_le_finrank_of_surjective (U.toBaseChange_surjective Ω)
  rwa [Module.finrank_baseChange] at h
theorem product_tmul {U V : Submodule k L} {g : Ω ⊗[k] L}
    (hg : g ∈ U.baseChange Ω) (c : Ω) {b : L} (hb : b ∈ V) :
    g * (c ⊗ₜ[k] b) ∈ (U*V).baseChange Ω := by
  let f := LinearMap.mulRight Ω (c ⊗ₜ[k] b)
  have h : U.baseChange Ω ≤ ((U*V).baseChange Ω).comap f := by
    rw [baseChange_le_iff_le_comap]
    intro x hx
    change (1 ⊗ₜ[k] x) * (c ⊗ₜ[k] b) ∈ (U*V).baseChange Ω
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_baseChange_of_mem _ (mul_mem_mul hx hb)
  exact h hg
def paired (g : Ω ⊗[k] L) (b : ι → L) :
    ((ι → Ω) × (ι → Ω)) →ₗ[Ω] (Ω ⊗[k] L) where
  toFun w := (∑ i, w.1 i ⊗ₜ[k] b i) + g * (∑ i, w.2 i ⊗ₜ[k] b i)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_tmul,Finset.sum_add_distrib,mul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,← smul_tmul',← Finset.smul_sum,
      mul_smul_comm,RingHom.id_apply,smul_add]
theorem paired_injective [Normal k Ω] {b : ι → L} (hb : LinearIndependent Ω b)
    {g : Ω ⊗[k] L} (hg : g ≠ 0) (h0 : descend k Ω L g = 0) :
    Function.Injective (paired g b) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨a,c⟩ (h : (∑ i, a i ⊗ₜ[k] b i) + g * (∑ i, c i ⊗ₜ[k] b i) = 0)
  have h' := congrArg (descend k Ω L) h
  simp only [map_add,map_sum,map_mul,h0,zero_mul,add_zero,map_zero,descend_tmul] at h'
  have ha : a = 0 := funext <| Fintype.linearIndependent_iff.mp hb a h'
  subst a
  simp only [Pi.zero_apply,zero_tmul,Finset.sum_const_zero,zero_add] at h
  have hc : ∀ i, c i = 0 := by
    by_contra hn
    obtain ⟨v,hv⟩ := unit_sum (k:=k) hb hn
    apply hg
    rw [← hv] at h
    have := congrArg (fun x => x * (↑v⁻¹ : Ω ⊗[k] L)) h
    simpa [mul_assoc] using this
  exact Prod.ext rfl (funext hc)
theorem doubled [Normal k Ω] {U V : Submodule k L} (h1 : 1 ∈ U) (hf : U.FG) (ht : V.FG)
    {g : Ω ⊗[k] L} (hg : g ≠ 0) (hu : g ∈ U.baseChange Ω) (h0 : descend k Ω L g = 0)
    {b : ι → L} (hb : LinearIndependent Ω b) (hv : ∀ i, b i ∈ V) :
    2 * Fintype.card ι ≤ finrank k (U*V : Submodule k L) := by
  letI : Module.Finite k (U*V : Submodule k L) := Module.Finite.iff_fg.mpr (hf.mul ht)
  letI : Module.Finite Ω ((U*V).baseChange Ω) :=
    Module.Finite.of_surjective _ ((U*V).toBaseChange_surjective Ω)
  have hmem : ∀ w, paired g b w ∈ (U*V).baseChange Ω := by
    rintro ⟨a,c⟩
    apply add_mem
    · apply sum_mem
      intro i _
      exact tmul_mem_baseChange_of_mem _ (by simpa using mul_mem_mul h1 (hv i))
    · rw [Finset.mul_sum]
      exact sum_mem fun i _ => product_tmul hu _ (hv i)
  let f := (paired g b).codRestrict ((U*V).baseChange Ω) hmem
  have hin : Function.Injective f := fun _ _ h =>
    paired_injective hb hg h0 (congrArg Subtype.val h)
  have h := LinearMap.finrank_le_finrank_of_injective hin
  rw [Module.finrank_prod,Module.finrank_pi,← two_mul] at h
  exact h.trans (finrank_extension Ω (hf.mul ht))
end Iris71.Descent
end
end
