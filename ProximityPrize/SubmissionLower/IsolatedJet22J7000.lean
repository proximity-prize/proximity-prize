import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Valuation.LocalSubring
import ProximityPrize.SubmissionLower.IsolatedJet22JSpec
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.CurveRRConst7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.CurveFiberDeg7000
import ProximityPrize.SubmissionLower.TameJung7000
import ProximityPrize.SubmissionLower.Bezoutian3Cap7000
import ProximityPrize.SubmissionLower.Castelnuovo7000
import ProximityPrize.SubmissionLower.BranchContactCore7000
import ProximityPrize.SubmissionLower.MobileSystem7000
import ProximityPrize.SubmissionLower.CoreMode0Hodge7000
import ProximityPrize.SubmissionLower.ZeroVertDiff7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Theorem 22.J: Core Mode 0 Isolated-Jet Curve Counting (`IsolatedJet22J7000.lean`)

Assembles the full M5 algebraic geometry stack (`CurveRR7000`, `CurveRRConst7000`, `TameJung7000`,
`P2CechHodge7000`, `Bezoutian3Cap7000`, `Castelnuovo7000`, `BranchContact7000`, `MobileSystem7000`,
`CoreMode0Hodge7000`, `ZeroVertDiff7000`) to prove the frozen interface
`Koala7000.IsolatedJet22J.IsolatedJet22JSpec`:

```lean
theorem isolated_jet_22J_7000 : Koala7000.IsolatedJet22J.IsolatedJet22JSpec
```
-/

namespace Koala7000.IsolatedJet22J

noncomputable section

open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2 hasse2_natDegree_le)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000 SurfaceInter7000
open CurveFiberDeg7000 TameJung7000 Bezoutian3Cap7000 Castelnuovo7000
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 ZeroVertDiff7000

private lemma fieldHom_injective {E₁ E₂ : Type*} [Field E₁] [Field E₂] (f : E₁ →+* E₂) :
    Function.Injective f := fun a b h => by
  by_contra hne
  have h1 := congr_arg f (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
  rw [map_mul, map_sub, map_one, h, sub_self, zero_mul] at h1
  exact zero_ne_one h1

/-! ## Section 1: Exact `Kcost0` Ceiling Comparison -/

private lemma scaled_max_le_Kcost0 (k L1 : ℕ) (heps : 8 * k * L1 < p7000) :
    let ε : ℚ := 1 - (15 / 2 : ℚ) * ((k * L1 : ℕ) : ℚ) / (p7000 : ℚ)
    (10000 : ℚ) * max (49 / 5) (4 * (1 + ε) / ε ^ 2) ≤ (Kcost0 k L1 : ℚ) := by
  dsimp only
  let num : ℕ := 2 * p7000 - 15 * k * L1
  have hnum_lt : 15 * k * L1 < 2 * p7000 := by
    rw [Nat.mul_assoc] at heps ⊢; omega
  have hnum_pos : 0 < num := Nat.sub_pos_of_lt hnum_lt
  have hnum_q : (num : ℚ) = 2 * (p7000 : ℚ) - 15 * (k : ℚ) * (L1 : ℚ) := by
    dsimp only [num]
    rw [Nat.cast_sub (le_of_lt hnum_lt)]
    push_cast; ring
  have hp_ne : (p7000 : ℚ) ≠ 0 := by norm_num [p7000]
  have hnum_ne : (num : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hnum_pos)
  let ε : ℚ := 1 - (15 / 2 : ℚ) * ((k * L1 : ℕ) : ℚ) / (p7000 : ℚ)
  have hε_eq : ε = (num : ℚ) / (2 * (p7000 : ℚ)) := by
    dsimp only [ε]
    rw [Nat.cast_mul, hnum_q]
    field_simp [hp_ne] <;> ring
  have hval_eq : (10000 : ℚ) * (4 * (1 + ε) / ε ^ 2) =
      ((10000 * (4 * (2 * p7000) * (2 * p7000 + num)) : ℕ) : ℚ) /
        ((num * num : ℕ) : ℚ) := by
    rw [hε_eq]
    push_cast
    field_simp [hp_ne, hnum_ne] <;> ring
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 10000)]
  refine max_le ?_ ?_
  · have h1 : (98000 : ℕ) ≤ Kcost0 k L1 := le_max_left _ _
    have hq : ((98000 : ℕ) : ℚ) ≤ (Kcost0 k L1 : ℚ) := Nat.cast_le.mpr h1
    push_cast at hq; linarith
  · rw [hval_eq]
    let A : ℕ := 10000 * (4 * (2 * p7000) * (2 * p7000 + num))
    let B : ℕ := num * num
    have hB_pos : 0 < B := Nat.mul_pos hnum_pos hnum_pos
    have hB_q_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB_pos
    have hceil_nat : A ≤ ((A + B - 1) / B) * B := by
      have hdm : B * ((A + B - 1) / B) + (A + B - 1) % B = A + B - 1 := Nat.div_add_mod (A + B - 1) B
      have hmod : (A + B - 1) % B < B := Nat.mod_lt (A + B - 1) hB_pos
      rw [mul_comm]
      omega
    have hceil_le_K : (A + B - 1) / B ≤ Kcost0 k L1 := le_max_right _ _
    have hdiv_le : (A : ℚ) / (B : ℚ) ≤ (((A + B - 1) / B : ℕ) : ℚ) := by
      rw [div_le_iff₀ hB_q_pos]
      exact_mod_cast hceil_nat
    exact le_trans hdiv_le (Nat.cast_le.mpr hceil_le_K)

/-! ## Section 2: Chevalley Finite Place Extraction from a Jet Point on `C` -/

private lemma exists_finPlace_of_jetPoint {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C)
    (pt : Fin 4 → BaseField)
    (hpt_vanish : ∀ f ∈ C, MvPolynomial.aeval pt f = 0)
    (zL : L) (hpt3 : pt 3 = algebraMap (Polynomial L) BaseField (Polynomial.C zL)) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK C hC))),
      v.asIdeal.under (RatFunc L)[X] =
        Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X]) ∧
      (∀ p : Poly4, v.valuation (FiberX L (CurveK C hC)) (evalFX hC p) ≤ 1) ∧
      (∀ p : Poly4, v.valuation (FiberX L (CurveK C hC))
        (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK C hC))
          (baseFieldEquivRatFunc (MvPolynomial.aeval pt p))) < 1) := by
  let ev : Poly4 →+* BaseField := (MvPolynomial.aeval pt).toRingHom
  have hev_congr : ∀ p q : Poly4, evalFX hC p = evalFX hC q → ev p = ev q := fun p q hEq => by
    have hsub : p - q ∈ C := by
      rw [← ker_evalFX hC, RingHom.mem_ker, map_sub, hEq, sub_self]
    have h0 : ev (p - q) = 0 := hpt_vanish (p - q) hsub
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  let A : Subring (FiberX L (CurveK C hC)) := (evalFX hC).range
  let φ_pt : A →+* BaseField :=
    { toFun := fun x => ev x.2.choose
      map_one' := by
        have hEq : evalFX hC (1 : A).2.choose = evalFX hC 1 := by
          rw [(1 : A).2.choose_spec, map_one]; rfl
        rw [hev_congr _ 1 hEq, map_one]
      map_mul' := fun x y => by
        have hEq : evalFX hC (x * y).2.choose = evalFX hC (x.2.choose * y.2.choose) := by
          rw [(x * y).2.choose_spec, map_mul, x.2.choose_spec, y.2.choose_spec]; rfl
        rw [hev_congr _ _ hEq, map_mul]
      map_zero' := by
        have hEq : evalFX hC (0 : A).2.choose = evalFX hC 0 := by
          rw [(0 : A).2.choose_spec, map_zero]; rfl
        rw [hev_congr _ 0 hEq, map_zero]
      map_add' := fun x y => by
        have hEq : evalFX hC (x + y).2.choose = evalFX hC (x.2.choose + y.2.choose) := by
          rw [(x + y).2.choose_spec, map_add, x.2.choose_spec, y.2.choose_spec]; rfl
        rw [hev_congr _ _ hEq, map_add] }
  have hφ_eval : ∀ p : Poly4, φ_pt ⟨evalFX hC p, ⟨p, rfl⟩⟩ = ev p := fun p =>
    hev_congr _ p (⟨p, rfl⟩ : ∃ q, evalFX hC q = evalFX hC p).choose_spec
  let I : Ideal A := RingHom.ker φ_pt
  have hI_ne_top : I ≠ ⊤ := fun htop => by
    have h1 : (1 : A) ∈ I := by rw [htop]; trivial
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨V, hA_le_V, hI_nonunits⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (K := FiberX L (CurveK C hC)) I hI_ne_top
  have hPoly4_V : ∀ p : Poly4, evalFX hC p ∈ V := fun p => hA_le_V ⟨p, rfl⟩
  have hRF_V : ∀ r : RatFunc L, algebraMap (RatFunc L) (FiberX L (CurveK C hC)) r ∈ V := fun r => by
    have hEq : algebraMap (RatFunc L) (FiberX L (CurveK C hC)) r =
        evalFX hC (MvPolynomial.C (baseFieldEquivRatFunc.symm r)) := by
      rw [evalFX_C, AlgEquiv.apply_symm_apply]
    rw [hEq]; exact hPoly4_V _
  have hsub_nonunits : ∀ p : Poly4,
      evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK C hC))
          (baseFieldEquivRatFunc (MvPolynomial.aeval pt p)) ∈ V.nonunits := fun p => by
    let q : Poly4 := p - MvPolynomial.C (MvPolynomial.aeval pt p)
    have hq_eq : evalFX hC q =
        evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK C hC))
          (baseFieldEquivRatFunc (MvPolynomial.aeval pt p)) := by
      dsimp only [q]; rw [map_sub, evalFX_C]
    rw [← hq_eq]
    refine hI_nonunits ⟨⟨evalFX hC q, ⟨q, rfl⟩⟩, ?_, rfl⟩
    show φ_pt ⟨evalFX hC q, ⟨q, rfl⟩⟩ = 0
    rw [hφ_eval q]
    change MvPolynomial.aeval pt (p - MvPolynomial.C (MvPolynomial.aeval pt p)) = 0
    rw [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hbase_zL : baseFieldEquivRatFunc (pt 3) = RatFunc.C zL := by
    rw [hpt3, baseFieldEquivRatFunc_algebraMap]; rfl
  have hz_nonunits : algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) RatFunc.X -
      algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C zL) ∈ V.nonunits := by
    have h := hsub_nonunits (MvPolynomial.X (3 : Fin 4))
    rwa [evalFX_X3 hC, MvPolynomial.aeval_X, hbase_zL] at h
  have hz_diff_ne : algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (RatFunc.X : RatFunc (RatFunc L)) -
      algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C zL) ≠ 0 := by
    have hrew : algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (RatFunc.X : RatFunc (RatFunc L)) -
        algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C zL) =
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (RatFunc.X - RatFunc.C (RatFunc.C zL)) := by
      rw [map_sub]; congr 1
    rw [hrew]
    refine (map_ne_zero_iff _ (fieldHom_injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))))).mpr ?_
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
      (Polynomial.X_sub_C_ne_zero (RatFunc.C zL))
  have hV_ne_top : V ≠ ⊤ := fun htop => by
    have hlt1 : V.valuation (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C zL)) < 1 := hz_nonunits
    have hinvV : (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C zL))⁻¹ ∈ V := by rw [htop]; trivial
    have hinv_le1 : V.valuation (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C zL))⁻¹ ≤ 1 :=
      V.valuation_le_one ⟨_, hinvV⟩
    have hmul := mul_le_mul' (le_refl (V.valuation
      (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C zL)))) hinv_le1
    rw [← map_mul, mul_inv_cancel₀ hz_diff_ne, map_one, mul_one] at hmul
    exact not_le_of_gt hlt1 hmul
  obtain ⟨P, hP_eq, _⟩ :=
    SurfaceInter7000.exists_unique_place_of_valuationSubring (C := RatFunc L)
      (L := FiberX L (CurveK C hC)) V hRF_V hV_ne_top
  cases hP_case : P with
  | inr w =>
    exfalso
    have hz_in_V : algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (RatFunc.X : RatFunc (RatFunc L)) ∈ V := by
      rw [← evalFX_X3 hC]; exact hPoly4_V (MvPolynomial.X 3)
    rw [← hP_eq, hP_case, Valuation.mem_valuationSubring_iff] at hz_in_V
    have hX0 : algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (RatFunc.X : RatFunc (RatFunc L)) ≠ 0 :=
      (map_ne_zero_iff _ (fieldHom_injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))))).mpr
        RatFunc.X_ne_zero
    have hp := congr_arg (fun D : Divisor (RatFunc L) (FiberX L (CurveK C hC)) => D (Sum.inr w))
      (poleDivElem_X (F := RatFunc L) (K := FiberX L (CurveK C hC)))
    rw [poleDivElem_apply hX0, poleDivX_inr] at hp
    have hram := Place.ramificationIdx_pos (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inr w)
    change 1 ≤ w.asIdeal.ramificationIdx (InftyRing (RatFunc L)) at hram
    have hord_neg : Place.ord (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inr w)
        (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) RatFunc.X) < 0 := by omega
    rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inr w) hX0,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at hz_in_V
    omega
  | inl v =>
    rw [hP_case] at hP_eq
    have hval_le_iff : ∀ x : FiberX L (CurveK C hC), v.valuation (FiberX L (CurveK C hC)) x ≤ 1 ↔ x ∈ V :=
      fun x => by rw [← hP_eq]; exact (Valuation.mem_valuationSubring_iff _ x).symm
    have hval_lt_of_nonunits : ∀ x : FiberX L (CurveK C hC),
        x ∈ V.nonunits → v.valuation (FiberX L (CurveK C hC)) x < 1 := fun x hx => by
      have hxV : x ∈ V := V.nonunits_subset hx
      have hle : v.valuation (FiberX L (CurveK C hC)) x ≤ 1 := (hval_le_iff x).mpr hxV
      refine lt_of_le_of_ne hle fun heq => ?_
      have hx0 : x ≠ 0 := fun h0 => by rw [h0, map_zero] at heq; exact zero_ne_one heq
      have hinvV : x⁻¹ ∈ V := (hval_le_iff x⁻¹).mp (by rw [map_inv₀, heq, inv_one])
      have hlt1 : V.valuation x < 1 := hx
      have hinv_le1 : V.valuation x⁻¹ ≤ 1 := V.valuation_le_one ⟨x⁻¹, hinvV⟩
      have hmul := mul_le_mul' (le_refl (V.valuation x)) hinv_le1
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one, mul_one] at hmul
      exact not_le_of_gt hlt1 hmul
    have hunder : v.asIdeal.under (RatFunc L)[X] =
        Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X]) := by
      have hirr : Irreducible (Polynomial.X - Polynomial.C (RatFunc.C zL) : (RatFunc L)[X]) :=
        Polynomial.irreducible_X_sub_C (RatFunc.C zL)
      have hmax : (Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X])).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hirr
      have hmem : Polynomial.X - Polynomial.C (RatFunc.C zL) ∈ v.asIdeal.under (RatFunc L)[X] := by
        rw [Ideal.mem_comap, ← v.intValuation_lt_one_iff_mem,
          ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := FiberX L (CurveK C hC))]
        change v.valuation (FiberX L (CurveK C hC))
          (algebraMap (O_fin (RatFunc L) (FiberX L (CurveK C hC))) (FiberX L (CurveK C hC))
            (algebraMap (RatFunc L)[X] (O_fin (RatFunc L) (FiberX L (CurveK C hC)))
              (Polynomial.X - Polynomial.C (RatFunc.C zL)))) < 1
        rw [← IsScalarTower.algebraMap_apply (RatFunc L)[X] (O_fin (RatFunc L) (FiberX L (CurveK C hC)))
          (FiberX L (CurveK C hC)), map_sub]
        have hXeq : algebraMap (RatFunc L)[X] (FiberX L (CurveK C hC)) Polynomial.X =
            algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) RatFunc.X := by
          rw [IsScalarTower.algebraMap_apply (RatFunc L)[X] (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))]
          rfl
        have hCeq : algebraMap (RatFunc L)[X] (FiberX L (CurveK C hC)) (Polynomial.C (RatFunc.C zL)) =
            algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C zL) :=
          (IsScalarTower.algebraMap_apply (RatFunc L) (RatFunc L)[X] (FiberX L (CurveK C hC)) (RatFunc.C zL)).symm
        rw [hXeq, hCeq]
        exact hval_lt_of_nonunits _ hz_nonunits
      have hle : Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X]) ≤
          v.asIdeal.under (RatFunc L)[X] := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      have hne_top : v.asIdeal.under (RatFunc L)[X] ≠ ⊤ := fun htop =>
        v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal
          (show (1 : O_fin (RatFunc L) (FiberX L (CurveK C hC))) ∈ v.asIdeal from by
            have h1 : (1 : (RatFunc L)[X]) ∈ v.asIdeal.under (RatFunc L)[X] := by rw [htop]; trivial
            simpa using h1) isUnit_one)
      exact (hmax.eq_of_le hne_top hle).symm
    exact ⟨v, hunder, fun p => (hval_le_iff _).mpr (hPoly4_V p),
      fun p => hval_lt_of_nonunits _ (hsub_nonunits p)⟩

/-! ## Section 3: Mobile 3-Cap System Bridge & Polynomial Restriction on `C_i` -/

private lemma jetPoint_monomial_eq_poly {h A : ℕ} {u del} (M : P1.ModelAt h u del)
    {Γ : Finset K} (F : P1.FamilyAt A M Γ) (γ : K) (hγ : γ ∈ Γ)
    (hoh_nn : 0 ≤ M.overhead)
    {L0 : ℕ × ℕ × ℕ} {e : Fin 4 →₀ ℕ} (he : e ∈ Support3Cap L0.1 L0.2.1 L0.2.2 0) :
    let sL := liftPoly (F.scalar γ)
    let p_e : Polynomial L := sL ^ (e 0) * sL.derivative ^ (e 1) * (hasse2 sL) ^ (e 2)
    p_e.natDegree ≤ (131071 + M.overhead.toNat) * L0.1 ∧
      MvPolynomial.aeval (jetPoint M F γ) (MvPolynomial.monomial e (1 : BaseField)) =
        algebraMap (Polynomial L) BaseField p_e := by
  dsimp only
  let sL := liftPoly (F.scalar γ)
  let k_deg : ℕ := 131071 + M.overhead.toNat
  have hsL_deg : sL.natDegree ≤ k_deg := by
    dsimp only [sL, liftPoly, k_deg]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (F.mark γ hγ).scalar_degree with h0 | hle
    · rw [h0, Polynomial.natDegree_zero]; omega
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      omega
  have hder_deg : sL.derivative.natDegree ≤ k_deg :=
    (Polynomial.natDegree_derivative_le sL).trans ((Nat.sub_le _ _).trans hsL_deg)
  have hh2_deg : (hasse2 sL).natDegree ≤ k_deg :=
    (hasse2_natDegree_le sL).trans ((Nat.sub_le _ _).trans hsL_deg)
  constructor
  · have h1 : (sL ^ (e 0) * sL.derivative ^ (e 1) * (hasse2 sL) ^ (e 2)).natDegree ≤
        (sL ^ (e 0) * sL.derivative ^ (e 1)).natDegree + ((hasse2 sL) ^ (e 2)).natDegree :=
      Polynomial.natDegree_mul_le
    have h2 : (sL ^ (e 0) * sL.derivative ^ (e 1)).natDegree ≤
        (sL ^ (e 0)).natDegree + (sL.derivative ^ (e 1)).natDegree :=
      Polynomial.natDegree_mul_le
    have hp0 : (sL ^ (e 0)).natDegree ≤ e 0 * k_deg :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (e 0) hsL_deg)
    have hp1 : (sL.derivative ^ (e 1)).natDegree ≤ e 1 * k_deg :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (e 1) hder_deg)
    have hp2 : ((hasse2 sL) ^ (e 2)).natDegree ≤ e 2 * k_deg :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (e 2) hh2_deg)
    have hsum_e : e 0 + e 1 + e 2 ≤ L0.1 := he.1
    calc (sL ^ (e 0) * sL.derivative ^ (e 1) * (hasse2 sL) ^ (e 2)).natDegree
        ≤ e 0 * k_deg + e 1 * k_deg + e 2 * k_deg := by omega
      _ = (e 0 + e 1 + e 2) * k_deg := by ring
      _ ≤ L0.1 * k_deg := Nat.mul_le_mul_right k_deg hsum_e
      _ = k_deg * L0.1 := mul_comm _ _
  · have he3 : e 3 = 0 := Nat.eq_zero_of_le_zero he.2.2.2
    rw [MvPolynomial.aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four, he3, pow_zero, mul_one]
    simp only [jetPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, map_mul, map_pow]

private lemma toFX_aeval_Xk {K' : Type*} [Field K'] [Algebra L K']
    [Algebra (K0Field L) K'] [IsScalarTower L (K0Field L) K'] (p : Polynomial L) :
    toFX L K' (Polynomial.aeval (R := L) (Xk L K') p) =
      algebraMap (RatFunc L) (FiberX L K') (algebraMap (Polynomial L) (RatFunc L) p) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    congr 1
    · rw [IsScalarTower.algebraMap_apply L (K0Field L) K']; rfl

private lemma residue_eq_aeval_of_place_val_lt {K' : Type*} [Field K'] [Algebra L K']
    [Algebra (K0Field L) K'] [IsScalarTower L (K0Field L) K']
    [FiniteDimensional (K0Field L) K'] [Algebra.IsSeparable (K0Field L) K']
    (S : SmoothProjSurface L K') (hnoX : NoBasePt S (Xk L K'))
    (D : { D : S.toProjModel.PrimeDiv // IsHorizX S D })
    (x : K') (p : Polynomial L)
    (hx_le : Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D) (toFX L K' x) ≤ 1)
    (hlt : Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D)
      (toFX L K' x - algebraMap (RatFunc L) (FiberX L K') (algebraMap L[X] (RatFunc L) p)) < 1) :
    ∃ (hxD : x ∈ D.1.1) (hXD : Xk L K' ∈ D.1.1),
      IsLocalRing.residue D.1.1 ⟨x, hxD⟩ =
        Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K', hXD⟩) p := by
  have hxD : x ∈ D.1.1 := by
    have hsub := horizPrimeDivEquivPlace_subring S hnoX D
    have hm : x ∈ dvrValuationSubring D.1.1 := by rw [hsub]; exact hx_le
    exact hm
  have hXD : Xk L K' ∈ D.1.1 := by
    have h := D.2 (RatFunc.X : RatFunc L)
    rwa [baseHomX_X] at h
  refine ⟨hxD, hXD, ?_⟩
  let aX : D.1.1 := ⟨Xk L K', hXD⟩
  have haeval_val : (Polynomial.aeval (R := L) aX p).1 = Polynomial.aeval (R := L) (Xk L K') p :=
    (Polynomial.aeval_algHom_apply D.1.1.val aX p).symm
  have hdiff_in_D : x - Polynomial.aeval (R := L) (Xk L K') p ∈ D.1.1 := by
    rw [← haeval_val]; exact D.1.1.sub_mem hxD (Polynomial.aeval aX p).2
  have hdiff_max : (⟨x, hxD⟩ - Polynomial.aeval (R := L) aX p : D.1.1) ∈ IsLocalRing.maximalIdeal D.1.1 := by
    by_cases h0 : x - Polynomial.aeval (R := L) (Xk L K') p = 0
    · have hsub0 : (⟨x, hxD⟩ - Polynomial.aeval (R := L) aX p : D.1.1) = 0 :=
        Subtype.ext (by change x - (Polynomial.aeval (R := L) aX p).1 = 0; rw [haeval_val]; exact h0)
      rw [hsub0]; exact (IsLocalRing.maximalIdeal D.1.1).zero_mem
    · have hord_pos : 0 < S.ordVal D.1 (x - Polynomial.aeval (R := L) (Xk L K') p) := by
        rw [horizPrimeDivEquivPlace_ord S hnoX D]
        have hfx0 : toFX L K' (x - Polynomial.aeval (R := L) (Xk L K') p) ≠ 0 :=
          (map_ne_zero_iff (toFX L K') (toFX L K').injective).mpr h0
        have hlt' : Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D)
            (toFX L K' (x - Polynomial.aeval (R := L) (Xk L K') p)) < 1 := by
          rw [map_sub, toFX_aeval_Xk]; exact hlt
        rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K') _ hfx0,
          ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt'
        omega
      have hmem_m := ((dvrOrd_pos_iff D.1.1 h0).mp hord_pos).2
      have hEq_sub : (⟨x, hxD⟩ - Polynomial.aeval (R := L) aX p : D.1.1) =
          ⟨x - Polynomial.aeval (R := L) (Xk L K') p, hdiff_in_D⟩ :=
        Subtype.ext (by change x - (Polynomial.aeval (R := L) aX p).1 = _; rw [haeval_val])
      rwa [hEq_sub]
  rw [← sub_eq_zero]
  have hres_aeval : ∀ q : Polynomial L,
      Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
        IsLocalRing.residue D.1.1 (Polynomial.aeval (R := L) aX q) := fun q => by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_X,
        map_mul, map_pow]
      rfl
  rw [hres_aeval p, ← map_sub]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr hdiff_max

/-! ## Section 4: Mobile 3-Cap Linear System & Pushforward Bounds -/

/-- Nonzero images of `Support3Cap L0.1 L0.2.1 L0.2.2 0` in `CurveK C hC`. -/
private def mobile3CapFinset {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) : Finset (CurveK C hC) :=
  (((support3Cap_finite L0.1 L0.2.1 L0.2.2 0).toFinset).image
    fun m => CurveK.fromPoly4 C hC (MvPolynomial.monomial m (1 : BaseField))).filter (· ≠ 0)

private lemma one_mem_mobile3CapFinset {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) : (1 : CurveK C hC) ∈ mobile3CapFinset hC := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, ?_, ?_⟩, one_ne_zero⟩
  · exact (support3Cap_finite L0.1 L0.2.1 L0.2.2 0).mem_toFinset.mpr (by simp [Support3Cap])
  · change CurveK.fromPoly4 C hC (1 : Poly4) = 1; exact map_one _

private lemma ne_zero_of_mem_mobile3CapFinset {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) {x : CurveK C hC} (hx : x ∈ mobile3CapFinset hC) : x ≠ 0 :=
  (Finset.mem_filter.mp hx).2

private lemma exists_exp_of_mem_mobile3CapFinset {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) {x : CurveK C hC} (hx : x ∈ mobile3CapFinset hC) :
    ∃ e ∈ Support3Cap L0.1 L0.2.1 L0.2.2 0,
      x = CurveK.fromPoly4 C hC (MvPolynomial.monomial e (1 : BaseField)) := by
  obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  exact ⟨e, (support3Cap_finite L0.1 L0.2.1 L0.2.2 0).mem_toFinset.mp he, hEq.symm⟩

private lemma poleDivMobileCurve_mobile3Cap_eq {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) :
    let S_fin := mobile3CapFinset hC
    let hne : (S_fin.image (toFX L (CurveK C hC))).Nonempty :=
      Finset.Nonempty.image ⟨1, one_mem_mobile3CapFinset hC⟩ _
    poleDivMobileCurve (RatFunc L) (FiberX L (CurveK C hC)) (S_fin.image (toFX L (CurveK C hC))) hne =
      poleDiv3Cap hC := by
  dsimp only
  let S_fin := mobile3CapFinset hC
  let hne : (S_fin.image (toFX L (CurveK C hC))).Nonempty :=
    Finset.Nonempty.image ⟨1, one_mem_mobile3CapFinset hC⟩ _
  ext v
  rw [poleDivMobileCurve_apply, poleDiv3Cap, poleDivOfSet_apply]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_mobile3CapFinset hC hx
    have he_fin : e ∈ (Support3Cap L0.1 L0.2.1 L0.2.2 0).toFinite.toFinset :=
      (Set.Finite.mem_toFinset _).mpr he
    have hle := Finset.le_sup (f := fun m =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
        (evalFX hC (MvPolynomial.monomial m 1)))).toNat) he_fin
    have hleZ : (((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
        (evalFX hC (MvPolynomial.monomial e 1)))).toNat : ℕ) : ℤ) ≤ _ :=
      Int.ofNat_le.mpr hle
    have hto := Int.toNat_of_nonneg (le_max_left 0
      (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (evalFX hC (MvPolynomial.monomial e 1))))
    change max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (evalFX hC (MvPolynomial.monomial e 1))) ≤ _
    omega
  · have hnn : 0 ≤ (S_fin.image (toFX L (CurveK C hC))).sup' hne
        (fun y => max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v y)) := by
      have h1 : (toFX L (CurveK C hC)) 1 ∈ S_fin.image (toFX L (CurveK C hC)) :=
        Finset.mem_image_of_mem _ (one_mem_mobile3CapFinset hC)
      exact le_trans (le_max_left 0 _)
        (Finset.le_sup' (f := fun y => max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v y)) h1)
    have hnat_le : ((Support3Cap L0.1 L0.2.1 L0.2.2 0).toFinite.toFinset.sup fun m =>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
          (evalFX hC (MvPolynomial.monomial m 1)))).toNat) ≤
        ((S_fin.image (toFX L (CurveK C hC))).sup' hne
          (fun y => max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v y))).toNat := by
      refine Finset.sup_le fun m hm => ?_
      have hmS : m ∈ Support3Cap L0.1 L0.2.1 L0.2.2 0 := (Set.Finite.mem_toFinset _).mp hm
      by_cases hm0 : CurveK.fromPoly4 C hC (MvPolynomial.monomial m (1 : BaseField)) = 0
      · have hev0 : evalFX hC (MvPolynomial.monomial m (1 : BaseField)) = 0 := by
          change toFX L (CurveK C hC) (CurveK.fromPoly4 C hC (MvPolynomial.monomial m 1)) = 0
          rw [hm0, map_zero]
        rw [hev0, show Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v 0 = 0 by simp [Place.ord]]
        simp
      · have hmem : CurveK.fromPoly4 C hC (MvPolynomial.monomial m 1) ∈ S_fin :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m,
            (support3Cap_finite _ _ _ _).mem_toFinset.mpr hmS, rfl⟩, hm0⟩
        have hle := Finset.le_sup' (f := fun y => max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v y))
          (Finset.mem_image_of_mem (toFX L (CurveK C hC)) hmem)
        change max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
          (evalFX hC (MvPolynomial.monomial m 1))) ≤ _ at hle
        omega
    have hZ := Int.ofNat_le.mpr hnat_le
    rwa [Int.toNat_of_nonneg hnn] at hZ

private lemma mobile3Cap_spans_FX {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) :
    Submodule.span (RatFunc (RatFunc L))
      (((mobile3CapFinset hC).image (toFX L (CurveK C hC)) : Finset (FiberX L (CurveK C hC))) :
        Set (FiberX L (CurveK C hC))) = ⊤ := by
  rw [eq_top_iff, ← support3Cap3_spans_curveK hC]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  by_cases hm0 : CurveK.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) (1 : BaseField)) = 0
  · rw [hm0, map_zero]
    exact Submodule.zero_mem _
  · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨embed3 m, ?_, rfl⟩, hm0⟩
    refine (support3Cap_finite L0.1 L0.2.1 L0.2.2 0).mem_toFinset.mpr ?_
    simpa [Support3Cap, Support3Cap3, embed3] using hm

private lemma mobile3Cap_spans_FZ {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) :
    let S_fin_sw : Finset (SwapK L (CurveK C hC)) := mobile3CapFinset hC
    Submodule.span (RatFunc (RatFunc L))
      ((S_fin_sw.image (toFX L (SwapK L (CurveK C hC))) : Finset (FiberZ L (CurveK C hC))) :
        Set (FiberZ L (CurveK C hC))) = ⊤ := by
  dsimp only
  let S_fin_sw : Finset (SwapK L (CurveK C hC)) := mobile3CapFinset hC
  let eXZ : FiberX L (CurveK C hC) ≃+* FiberZ L (CurveK C hC) := RingEquiv.refl (CurveK C hC)
  rw [eq_top_iff]
  intro y _
  have hy_mem : eXZ.symm y ∈ Submodule.span (RatFunc (RatFunc L))
      (((mobile3CapFinset hC).image (toFX L (CurveK C hC)) : Finset (FiberX L (CurveK C hC))) :
        Set (FiberX L (CurveK C hC))) := by
    rw [mobile3Cap_spans_FX hC]; trivial
  have hmem := Submodule.span_induction
    (p := fun z _ => eXZ z ∈ Submodule.span (RatFunc (RatFunc L))
      ((S_fin_sw.image (toFX L (SwapK L (CurveK C hC))) : Finset (FiberZ L (CurveK C hC))) :
        Set (FiberZ L (CurveK C hC))))
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun (r : RatFunc (RatFunc L)) z _ hz => by
      let r' : RatFunc (RatFunc L) :=
        K0Field.equivRatFunc L (swapK0 L ((K0Field.equivRatFunc L).symm r))
      have hsmul : eXZ (r • z) = r' • eXZ z := by
        let zK : CurveK C hC := (toFX L (CurveK C hC)).symm z
        let r0 : K0Field L := (K0Field.equivRatFunc L).symm r
        have hr' : (K0Field.equivRatFunc L).symm r' = swapK0 L r0 := AlgEquiv.symm_apply_apply _ _
        change algebraMap (K0Field L) (CurveK C hC) r0 * zK =
          algebraMap (K0Field L) (CurveK C hC) (swapK0 L ((K0Field.equivRatFunc L).symm r')) * zK
        rw [hr', swapK0_swapK0]
      rw [hsmul]
      exact Submodule.smul_mem _ r' hz) hy_mem
  rwa [eXZ.apply_symm_apply] at hmem

private lemma mobile3Cap_pushforward_bounds
    {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K} (F : P1.FamilyAt A M Γ)
    {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4} (hC : IsolatedCurve22J k L0 C)
    (Γ_C : Finset K)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} : Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK C hC)) (evalFX hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (jetPoint M F γ) p))) < 1) :
    let S_fin_sw : Finset (SwapK L (CurveK C hC)) := mobile3CapFinset hC
    let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK C hC)))).Nonempty :=
      Finset.Nonempty.image ⟨1, one_mem_mobile3CapFinset hC⟩ _
    let Δ_Z := poleDivMobileCurve (RatFunc L) (FiberZ L (CurveK C hC))
      (S_fin_sw.image (toFX L (SwapK L (CurveK C hC)))) hneZ
    let Γ_miss := Γ_C.filter fun γ => Place.deg (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inl (v_of γ)) ≠ 1
    Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (diffDiv (RatFunc L) (FiberX L (CurveK C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) ∧
    Divisor.deg (RatFunc L) (FiberZ L (CurveK C hC)) (diffDiv (RatFunc L) (FiberZ L (CurveK C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberZ L (CurveK C hC)) Δ_Z ∧
    0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK C hC)) Δ_Z ∧
    2 * (Γ_miss.card : ℤ) +
      Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (diffDiv (RatFunc L) (FiberX L (CurveK C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) := by
  dsimp only
  let S_fin := mobile3CapFinset hC
  let S_fin_sw : Finset (SwapK L (CurveK C hC)) := S_fin
  let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK C hC)))).Nonempty :=
    Finset.Nonempty.image ⟨1, one_mem_mobile3CapFinset hC⟩ _
  let Δ_Z := poleDivMobileCurve (RatFunc L) (FiberZ L (CurveK C hC))
    (S_fin_sw.image (toFX L (SwapK L (CurveK C hC)))) hneZ
  have hS_rr_FX : ((S_fin.image (toFX L (CurveK C hC)) : Finset (FiberX L (CurveK C hC))) :
      Set (FiberX L (CurveK C hC))) ⊆
      (rrSpace (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) : Set (FiberX L (CurveK C hC))) := by
    rintro _ hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_mobile3CapFinset hC hx
    exact monomial_mem_rrSpace_poleDivOfSet hC he
  have htame_FX : ringChar (RatFunc L) = 0 ∨
      Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) < ringChar (RatFunc L) := by
    rw [FiberX.ringChar_ratFunc L, FiberX.finrank_eq]
    exact CurveK.tame_K0 C hC
  have hH_le := ConstFiber.different_deg_le_two_mul_deg_of_span_tame (RatFunc L) (FiberX L (CurveK C hC))
    htame_FX hS_rr_FX (mobile3Cap_spans_FX hC)
  have hΔ_Z_nn : 0 ≤ Δ_Z := fun v => by
    dsimp only [Δ_Z]; rw [poleDivMobileCurve_apply]
    have h1 : (toFX L (SwapK L (CurveK C hC))) 1 ∈ S_fin_sw.image (toFX L (SwapK L (CurveK C hC))) :=
      Finset.mem_image_of_mem (toFX L (SwapK L (CurveK C hC))) (one_mem_mobile3CapFinset hC)
    exact le_trans (le_max_left 0 _)
      (Finset.le_sup' (f := fun m => max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK C hC)) v m)) h1)
  have hb0_nn : 0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK C hC)) Δ_Z := by
    have h := Divisor.deg_mono (RatFunc L) (FiberZ L (CurveK C hC)) hΔ_Z_nn
    rwa [Divisor.deg_zero] at h
  have hS_rr_FZ : ((S_fin_sw.image (toFX L (SwapK L (CurveK C hC))) : Finset (FiberZ L (CurveK C hC))) :
      Set (FiberZ L (CurveK C hC))) ⊆
      (rrSpace (RatFunc L) (FiberZ L (CurveK C hC)) Δ_Z : Set (FiberZ L (CurveK C hC))) := by
    intro y hy v
    have hy_fin : y ∈ S_fin_sw.image (toFX L (SwapK L (CurveK C hC))) := Finset.mem_coe.mp hy
    by_cases hy0 : y = 0
    · rw [hy0, map_zero]; exact bot_le
    · rw [Place.val_le_exp_iff (RatFunc L) (FiberZ L (CurveK C hC)) v hy0]
      dsimp only [Δ_Z]; rw [poleDivMobileCurve_apply]
      have hle := Finset.le_sup' (f := fun z => max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK C hC)) v z)) hy_fin
      omega
  have htame_FZ : ringChar (RatFunc L) = 0 ∨
      Module.finrank (RatFunc (RatFunc L)) (FiberZ L (CurveK C hC)) < ringChar (RatFunc L) := by
    rw [FiberX.ringChar_ratFunc L]
    change ringChar L = 0 ∨ Module.finrank (K0Field L) (SwapK L (CurveK C hC)) < ringChar L
    rw [(SwapK.finrank_eq L (CurveK C hC)).2]
    exact CurveK.tame_K0 C hC
  have hG_le := ConstFiber.different_deg_le_two_mul_deg_of_span_tame (RatFunc L) (FiberZ L (CurveK C hC))
    htame_FZ hS_rr_FZ (mobile3Cap_spans_FZ hC)
  refine ⟨hH_le, hG_le, hb0_nn, ?_⟩
  let Γ_miss := Γ_C.filter fun γ => Place.deg (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inl (v_of γ)) ≠ 1
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent (RatFunc (RatFunc L))
      ((S_fin.image (toFX L (CurveK C hC)) : Finset (FiberX L (CurveK C hC))) : Set (FiberX L (CurveK C hC)))
  let b_basis : Module.Basis b (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) :=
    Module.Basis.mk hb_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, mobile3Cap_spans_FX hC])
  have : Finite b := Module.Finite.finite_basis b_basis
  let : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) :=
    (Module.finrank_eq_card_basis b_basis).symm
  let e_b : Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))) ≃ b :=
    (Fintype.equivFinOfCardEq hcard).symm
  let s : Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))) → FiberX L (CurveK C hC) :=
    fun i => (e_b i : FiberX L (CurveK C hC))
  have hs_exp : ∀ i, ∃ e ∈ Support3Cap L0.1 L0.2.1 L0.2.2 0,
      s i = evalFX hC (MvPolynomial.monomial e (1 : BaseField)) := fun i => by
    have hmem : s i ∈ S_fin.image (toFX L (CurveK C hC)) := Finset.mem_coe.mp (hb_sub (e_b i).2)
    obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hmem
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_mobile3CapFinset hC hx
    exact ⟨e, he, hEq.symm⟩
  let mkZ : K → RatFunc L := fun γ => RatFunc.C (algebraMap K L (M.label γ))
  have hmkZ_inj : Function.Injective mkZ := fun γ₁ γ₂ h => by
    have h1 : Polynomial.C (algebraMap K L (M.label γ₁)) =
        Polynomial.C (algebraMap K L (M.label γ₂)) :=
      IsFractionRing.injective L[X] (RatFunc L) h
    have h2 : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective (Polynomial.C_injective h1)
    unfold P1.ModelAt.label at h2
    exact sub_left_inj.mp h2
  let T_miss : Finset (RatFunc L) := Γ_miss.image mkZ
  have hT_card : T_miss.card = Γ_miss.card := Finset.card_image_of_injective _ hmkZ_inj
  have hs_indep : LinearIndependent (RatFunc (RatFunc L)) s := hb_li.comp e_b e_b.injective
  have hbound := ConstFiber.missing_rational_lifts_bound_tame (RatFunc L) (FiberX L (CurveK C hC)) htame_FX
    hs_indep (fun i => hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
      intro t₀ ht₀
      obtain ⟨γ, hγm, rfl⟩ := Finset.mem_image.mp ht₀
      have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγm).1
      have hdeg_ne1 : Place.deg (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inl (v_of γ)) ≠ 1 :=
        (Finset.mem_filter.mp hγm).2
      refine ⟨v_of γ, hv_under γ hγC, ?_⟩
      have hΔ_nn : 0 ≤ poleDiv3Cap hC (Sum.inl (v_of γ)) := poleDivOfSet_nonneg hC _ _
      by_cases hΔ0 : poleDiv3Cap hC (Sum.inl (v_of γ)) = 0
      · right
        refine ⟨hΔ0, ?_, fun i => ?_⟩
        · have := Place.deg_pos (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inl (v_of γ)); omega
        · obtain ⟨e, _, hs_eq⟩ := hs_exp i
          refine ⟨baseFieldEquivRatFunc
            (MvPolynomial.aeval (jetPoint M F γ) (MvPolynomial.monomial e (1 : BaseField))), ?_⟩
          rw [hs_eq]; exact hv_lt γ hγC (MvPolynomial.monomial e 1)
      · left
        intro i
        obtain ⟨e, _, hs_eq⟩ := hs_exp i
        rw [hs_eq]
        exact (hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
          (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
  rwa [hT_card] at hbound

/-! ## Section 5: `G > 0` Regime via Minimal Tame Jung Resolution & Hodge Bound -/

private lemma isolated_jet_22J_G_pos
    {u del} (M : P1.ModelAt 34571 u del) {Γ : Finset K} (F : P1.FamilyAt 179322 M Γ)
    (hoh_lo : 1609 ≤ M.overhead)
    {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J (131071 + M.overhead.toNat) L0 C)
    (hG_pos : 0 < Divisor.deg (RatFunc L) (FiberZ L (CurveK C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK C hC))))
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} : Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK C hC)) (evalFX hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (jetPoint M F γ) p))) < 1) :
    let k_deg : ℕ := 131071 + M.overhead.toNat
    let ε : ℚ := 1 - (15 / 2 : ℚ) * ((k_deg * L0.1 : ℕ) : ℚ) / (p7000 : ℚ)
    (Γ_C.card : ℚ) ≤ max (49 / 5) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) : ℚ) := by
  dsimp only
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let S_fin := mobile3CapFinset hC
  have h1_S : (1 : CurveK C hC) ∈ S_fin := one_mem_mobile3CapFinset hC
  have h0_S : ∀ m ∈ S_fin, m ≠ 0 := fun _ hm => ne_zero_of_mem_mobile3CapFinset hC hm
  have ha_pos_z : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) :=
    one_le_deg_poleDiv3Cap hC
  let a : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC)).toNat
  have ha_cast : (a : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) :=
    Int.toNat_of_nonneg (by omega)
  obtain ⟨hH_le, hG_le, hb0_nn, hmiss_bound⟩ :=
    mobile3Cap_pushforward_bounds M F hC Γ_C v_of hv_under hv_le hv_lt
  let S_fin_sw : Finset (SwapK L (CurveK C hC)) := S_fin
  let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK C hC)))).Nonempty :=
    Finset.Nonempty.image ⟨1, h1_S⟩ _
  let Δ_Z := poleDivMobileCurve (RatFunc L) (FiberZ L (CurveK C hC))
    (S_fin_sw.image (toFX L (SwapK L (CurveK C hC)))) hneZ
  let b_0 : ℕ := (Divisor.deg (RatFunc L) (FiberZ L (CurveK C hC)) Δ_Z).toNat
  have hb0_cast : (b_0 : ℤ) = Divisor.deg (RatFunc L) (FiberZ L (CurveK C hC)) Δ_Z :=
    Int.toNat_of_nonneg hb0_nn
  let Γ_rat : Finset K := Γ_C.filter fun γ =>
    Place.deg (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inl (v_of γ)) = 1
  let Γ_miss : Finset K := Γ_C.filter fun γ =>
    Place.deg (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inl (v_of γ)) ≠ 1
  have hcard_split : Γ_rat.card + Γ_miss.card = Γ_C.card :=
    Finset.card_filter_add_card_filter_not _
  obtain ⟨S, _, hnef, hAA, hBB, hAB_eq, _, _, hRA_eq, hRB_eq, hnoX, hnoZ⟩ :=
    exists_minimal_tame_jung_resolution (C := L) (K := CurveK C hC) (CurveK.tame_K0 C hC)
  have hAB_pos : 0 < inter S (SurfaceCanonical7000.poleDivX S) (SurfaceCanonical7000.poleDivZ S) := by
    rw [hAB_eq, CurveK.finrank_K0_eq C hC]; have := hC.deg_pos; omega
  have hG_S_pos : 0 < inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S) := by rw [hRB_eq]; exact hG_pos
  have hDA_eq : inter S (poleDivMobile S S_fin ⟨1, h1_S⟩) (SurfaceCanonical7000.poleDivX S) = (a : ℤ) := by
    rw [poleDivMobile_inter_poleDivX S hnoX S_fin ⟨1, h1_S⟩, poleDivMobileCurve_mobile3Cap_eq hC, ha_cast]
  have hDB_eq : inter S (poleDivMobile S S_fin ⟨1, h1_S⟩) (SurfaceCanonical7000.poleDivZ S) = (b_0 : ℤ) := by
    rw [poleDivMobile_inter_poleDivZ S hnoZ S_fin ⟨1, h1_S⟩]; exact hb0_cast.symm
  have hH_S_le : inter S (differentDiv S) (SurfaceCanonical7000.poleDivX S) ≤ 2 * (a : ℤ) := by
    rw [hRA_eq, ha_cast]; exact hH_le
  have hG_S_le : inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S) ≤ 2 * (b_0 : ℤ) := by
    rw [hRB_eq, hb0_cast]; exact hG_le
  have hmiss_S : 2 * (Γ_miss.card : ℤ) + inter S (differentDiv S) (SurfaceCanonical7000.poleDivX S) ≤ 2 * (a : ℤ) := by
    rw [hRA_eq, ha_cast]; exact hmiss_bound
  let z_of : K → L := fun γ => algebraMap K L (M.label γ)
  have hz_inj : Set.InjOn z_of Γ_rat := fun γ₁ _ γ₂ _ h => by
    have hlbl : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective h
    unfold P1.ModelAt.label at hlbl
    exact sub_left_inj.mp hlbl
  let C_pair : K → { D : S.toProjModel.PrimeDiv // IsHorizX S D } := fun γ =>
    (horizPrimeDivEquivPlace S hnoX).symm (Sum.inl (v_of γ))
  let C_i : K → S.toProjModel.PrimeDiv := fun γ => (C_pair γ).1
  have hG_lift : ∀ γ ∈ Γ_rat, IsRatLiftGraph S (z_of γ) (C_i γ) := fun γ hγ => by
    have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγ).1
    have hdeg1 : Place.deg (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inl (v_of γ)) = 1 :=
      (Finset.mem_filter.mp hγ).2
    constructor
    · rw [horizPrimeDivEquivPlace_ord S hnoX (C_pair γ), Equiv.apply_symm_apply]
      have hfx_eq : toFX L (CurveK C hC) (zk L (CurveK C hC) - algebraMap L (CurveK C hC) (z_of γ)) =
          evalFX hC (MvPolynomial.X (3 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C (z_of γ)) := by
        rw [map_sub, evalFX_X3 hC]; rfl
      rw [hfx_eq]
      have hlt := hv_lt γ hγC (MvPolynomial.X (3 : Fin 4))
      have h3 : baseFieldEquivRatFunc
          (MvPolynomial.aeval (jetPoint M F γ) (MvPolynomial.X (R := BaseField) (3 : Fin 4))) =
          RatFunc.C (z_of γ) := by
        rw [MvPolynomial.aeval_X]
        change baseFieldEquivRatFunc (algebraMap (Polynomial L) BaseField (Polynomial.C (z_of γ))) = RatFunc.C (z_of γ)
        rw [baseFieldEquivRatFunc_algebraMap]; rfl
      rw [h3] at hlt
      have hne : evalFX hC (MvPolynomial.X (3 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C (z_of γ)) ≠ 0 := by
        rw [evalFX_X3 hC]
        have hrew : algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (RatFunc.X : RatFunc (RatFunc L)) -
            algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C (z_of γ)) =
            algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (RatFunc.X - RatFunc.C (RatFunc.C (z_of γ))) := by
          rw [map_sub]; congr 1
        rw [hrew]
        refine (map_ne_zero_iff _ (fieldHom_injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))))).mpr ?_
        rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
        exact (map_ne_zero_iff _ (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
          (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
      change Place.val (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inl (v_of γ)) _ < 1 at hlt
      rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inl (v_of γ)) hne,
        ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
      omega
    · rw [inter_poleDivX_single_horiz_eq_place_deg S hnoX (C_i γ) (C_pair γ).2,
        Equiv.apply_symm_apply, hdeg1]; rfl
  have hpoly_lift : ∀ γ ∈ Γ_rat, ∀ m ∈ S_fin,
      ∃ (p : Polynomial L) (hmC : m ∈ (C_i γ).1) (hXC : Xk L (CurveK C hC) ∈ (C_i γ).1),
        p.natDegree ≤ k_deg * L0.1 ∧
        IsLocalRing.residue (C_i γ).1 ⟨m, hmC⟩ =
          Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (CurveK C hC), hXC⟩) p := by
    intro γ hγ m hm
    have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγ).1
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_mobile3CapFinset hC hm
    obtain ⟨hdeg_le, heval_eq⟩ := jetPoint_monomial_eq_poly M F γ (hΓ_sub hγC) (by omega) he
    let sL := liftPoly (F.scalar γ)
    let p_e : Polynomial L := sL ^ (e 0) * sL.derivative ^ (e 1) * (hasse2 sL) ^ (e 2)
    have hx_le : Place.val (RatFunc L) (FiberX L (CurveK C hC)) (horizPrimeDivEquivPlace S hnoX (C_pair γ))
        (toFX L (CurveK C hC) (CurveK.fromPoly4 C hC (MvPolynomial.monomial e (1 : BaseField)))) ≤ 1 := by
      rw [Equiv.apply_symm_apply]
      exact hv_le γ hγC (MvPolynomial.monomial e 1)
    have hx_lt : Place.val (RatFunc L) (FiberX L (CurveK C hC)) (horizPrimeDivEquivPlace S hnoX (C_pair γ))
        (toFX L (CurveK C hC) (CurveK.fromPoly4 C hC (MvPolynomial.monomial e (1 : BaseField))) -
          algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (algebraMap L[X] (RatFunc L) p_e)) < 1 := by
      rw [Equiv.apply_symm_apply]
      have h := hv_lt γ hγC (MvPolynomial.monomial e 1)
      rw [heval_eq, baseFieldEquivRatFunc_algebraMap] at h
      exact h
    obtain ⟨hmC, hXC, hres⟩ := residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) _ p_e hx_le hx_lt
    exact ⟨p_e, hmC, hXC, hdeg_le, hres⟩
  have hp_pos : 0 < ringChar L := by rw [ringChar_L]; decide
  have heps_char : 8 * (k_deg * L0.1) < ringChar L := by
    rw [ringChar_L, ← mul_assoc]; exact hC.eps_pos
  have hcore := core_mode0_surface_bound hnoX hnoZ (CurveK.tame_K0 C hC) hnef hAA hBB hAB_pos
    hG_S_pos hp_pos S_fin h1_S h0_S a b_0 hDA_eq hDB_eq hH_S_le hG_S_le (k_deg * L0.1)
    heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
  rw [hcard_split, ringChar_L] at hcore
  rw [← ha_cast]
  dsimp only [k_deg] at hcore
  simpa using hcore

/-! ## Section 6: Master Theorem `isolated_jet_22J_7000` -/

/-- **Theorem 22.J (`IsolatedJet22JSpec`):**
For every anchored model/family `(M, F)` at `T = 179322` with `1609 ≤ M.overhead ≤ 3375`,
every generically isolated non-vertical nonconstant-value curve `C` satisfying `IsolatedCurve22J`,
and every subset `Γ_C ⊆ Γ` of shifts whose assigned jet points lie on `C`,
`10000 * Γ_C.card ≤ Kcost0 (131071 + M.overhead.toNat) L0.1 * deg3Cap C L0`. -/
theorem isolated_jet_22J_7000 : Koala7000.IsolatedJet22J.IsolatedJet22JSpec := by
  intro u del M Γ F hoh_lo hoh_hi L0 C hC Γ_C hΓ_sub hΓ_vanish
  by_cases hΓ_empty : Γ_C = ∅
  · rw [hΓ_empty, Finset.card_empty, mul_zero, Nat.cast_zero]
    have hdeg_nn : (0 : ℚ) ≤ deg3Cap C L0 := by
      rw [deg3Cap_eq_poleDiv3Cap_deg hC]
      have := one_le_deg_poleDiv3Cap hC
      exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
    exact mul_nonneg (Nat.cast_nonneg _) hdeg_nn
  obtain ⟨γ_def, hγ_def⟩ := Finset.nonempty_iff_ne_empty.mpr hΓ_empty
  have hex_place : ∀ γ ∈ Γ_C,
      ∃ v : IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK C hC))),
        v.asIdeal.under (RatFunc L)[X] =
          Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} : Set (RatFunc L)[X]) ∧
        (∀ p : Poly4, v.valuation (FiberX L (CurveK C hC)) (evalFX hC p) ≤ 1) ∧
        (∀ p : Poly4, v.valuation (FiberX L (CurveK C hC))
          (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK C hC))
            (baseFieldEquivRatFunc (MvPolynomial.aeval (jetPoint M F γ) p))) < 1) :=
    fun γ hγ => exists_finPlace_of_jetPoint hC (jetPoint M F γ) (hΓ_vanish γ hγ)
      (algebraMap K L (M.label γ)) rfl
  let v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK C hC))) :=
    fun γ => if hγ : γ ∈ Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
  have hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} : Set (RatFunc L)[X]) :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.1
  have hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK C hC)) (evalFX hC p) ≤ 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.1
  have hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (jetPoint M F γ) p))) < 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.2
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let ε : ℚ := 1 - (15 / 2 : ℚ) * ((k_deg * L0.1 : ℕ) : ℚ) / (p7000 : ℚ)
  have hdeg_nn : (0 : ℚ) ≤ (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) : ℚ) := by
    have := one_le_deg_poleDiv3Cap hC
    exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
  have hG_nn : 0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK C hC))) := by
    unfold Divisor.deg; rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ =>
      mul_nonneg (diffDiv_nonneg (RatFunc L) (FiberZ L (CurveK C hC)) P) (Nat.cast_nonneg _)
  have hmain_bound : (Γ_C.card : ℚ) ≤ max (49 / 5) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) : ℚ) := by
    by_cases hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK C hC))
        (diffDiv (RatFunc L) (FiberZ L (CurveK C hC))) = 0
    · have hv_z : ∀ γ ∈ Γ_C, Place.val (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inl (v_of γ))
          (evalFX hC (MvPolynomial.X (3 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK C hC))
              (RatFunc.C (algebraMap K L (M.label γ)))) < 1 := fun γ hγ => by
        have h := hv_lt γ hγ (MvPolynomial.X (3 : Fin 4))
        have h3 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (jetPoint M F γ) (MvPolynomial.X (R := BaseField) (3 : Fin 4))) =
            RatFunc.C (algebraMap K L (M.label γ)) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) =
            RatFunc.C (algebraMap K L (M.label γ))
          rw [baseFieldEquivRatFunc_algebraMap]; rfl
        rw [h3] at h; exact h
      have hv_Y : ∀ γ ∈ Γ_C, Place.val (RatFunc L) (FiberX L (CurveK C hC)) (Sum.inl (v_of γ))
          (evalFX hC (MvPolynomial.X (0 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK C hC))
              (algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)))) < 1 := fun γ hγ => by
        have h := hv_lt γ hγ (MvPolynomial.X (0 : Fin 4))
        have h0 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (jetPoint M F γ) (MvPolynomial.X (R := BaseField) (0 : Fin 4))) =
            algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ))) = _
          exact baseFieldEquivRatFunc_algebraMap _
        rw [h0] at h; exact h
      have hsmall := card_le_scaled_deg_poleDiv3Cap_of_G_eq_zero M F hoh_lo hoh_hi hC hG0
        Γ_C hΓ_sub (fun γ => Sum.inl (v_of γ)) hv_z hv_Y
      exact le_trans hsmall (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
    · exact isolated_jet_22J_G_pos M F hoh_lo hC (lt_of_le_of_ne hG_nn (Ne.symm hG0))
        Γ_C hΓ_sub v_of hv_under hv_le hv_lt
  rw [deg3Cap_eq_poleDiv3Cap_deg hC]
  have hK := scaled_max_le_Kcost0 k_deg L0.1 hC.eps_pos
  calc ((10000 * Γ_C.card : ℕ) : ℚ)
      = (10000 : ℚ) * (Γ_C.card : ℚ) := by push_cast; ring
    _ ≤ (10000 : ℚ) * (max (49 / 5) (4 * (1 + ε) / ε ^ 2) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) : ℚ)) :=
        mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
    _ = ((10000 : ℚ) * max (49 / 5) (4 * (1 + ε) / ε ^ 2)) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) : ℚ) := (mul_assoc _ _ _).symm
    _ ≤ (Kcost0 k_deg L0.1 : ℚ) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) : ℚ) :=
        mul_le_mul_of_nonneg_right hK hdeg_nn

end
end Koala7000.IsolatedJet22J
