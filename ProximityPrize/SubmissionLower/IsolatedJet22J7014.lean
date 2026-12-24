import ProximityPrize.SubmissionLower.IsolatedJet22JSpec7014
import ProximityPrize.SubmissionLower.ShiftedBasis7014
import ProximityPrize.SubmissionLower.Castelnuovo7000
import ProximityPrize.SubmissionLower.CoreMode1Hodge7014
import ProximityPrize.SubmissionLower.Bezoutian4Cap7014
import ProximityPrize.SubmissionLower.ZeroVertDiff7014

set_option Elab.async false
set_option autoImplicit false

/-!
# Theorem 22.J: Mode 1 Four-Cap Isolated-Jet Curve Counting (`IsolatedJet22J7014.lean`)

Assembles the Mode 1 algebraic geometry stack (`IsolatedJet22JSpec7014`, `Bezout4Cap7014`,
`ShiftedBasis7014`, `CoreMode1Hodge7014`, `BezoutianSpan4Cap7014`, `Bezoutian4Cap7014`,
`ZeroVertDiff7014`) to prove the Mode 1 isolated-jet interface:

```lean
theorem isolated_jet_22J_7014 : Koala7014.IsolatedJet22J.IsolatedJet22JSpec7014
```

Architecture:
1. **Chevalley Finite Place Extraction (`exists_finPlace_of_jetPoint`)**: lifts each jet point on
   `C` to a finite place `v_of γ` of `FiberX L (CurveK4 C hC)` lying over `z - z_γ`.
2. **`G = 0` Regime**: applies `ZeroVertDiff7014.card_le_mode1_mul_deg_poleDiv4Cap_of_G_eq_zero`
   (`Γ_C.card ≤ (89 / 10) * deg4Cap C L0`).
3. **`G > 0` Regime via `ShiftedBasis7014.shifted_basis_dichotomy`**:
   - **Branch A (`rowWt k B.a < 178818`)**: at most one degree-`≤ k` decoder matches `wordL` on
     `≥ 178818` nodes; by `F.distinct`, `Γ_C.card ≤ 1 ≤ deg4Cap C L0 ≤ (89 / 10) * deg4Cap C L0`.
   - **Branch B (`178818 ≤ rowWt k B.a`)**: forms the word-adapted shifted 4-cap mobile linear
     system `S_fin` in `CurveK4 C hC`, proves `mobileDiv · A = deg (poleDiv4Cap hC)` via
     `ShiftedBasis7014.shiftedGen_sup_val_eq_support4Cap`, `G ≤ 2 * (mobileDiv · B)` via
     normalization + `Bezoutian4Cap7014.support4Cap3_spans_curveK`, scaled polynomial restriction
     with `g_γ = (subVanishPoly nodeL S_γ)^(L0.1 - L0.2.1)` and quotient degree `≤ lamMode1`,
     nonvanishing residue on `C_i γ` via `det(B.a, B.b) ≠ 0`, and `2 * Γ_miss.card + H ≤ 2 * a`
     via `ConstFiber.missing_rational_lifts_bound_tame`, then invokes
     `CoreMode1Hodge7014.core_mode1_surface_bound` and `IsolatedJet22JSpec7014.scaled_max_le_Kcost1`.
-/

namespace Koala7014.IsolatedJet22J

noncomputable section

open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z jetPoint)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014 ZeroVertDiff7014

private lemma fieldHom_injective {E₁ E₂ : Type*} [Field E₁] [Field E₂] (f : E₁ →+* E₂) :
    Function.Injective f := fun a b h => by
  by_contra hne
  have h1 := congr_arg f (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
  rw [map_mul, map_sub, map_one, h, sub_self, zero_mul] at h1
  exact zero_ne_one h1

/-! ## Section 1: Chevalley Finite Place Extraction from a Jet Point on `C` -/

private lemma exists_finPlace_of_jetPoint {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C)
    (pt : Fin 4 → BaseField)
    (hpt_vanish : ∀ f ∈ C, MvPolynomial.aeval pt f = 0)
    (zL : L) (hpt3 : pt 3 = algebraMap (Polynomial L) BaseField (Polynomial.C zL)) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
      v.asIdeal.under (RatFunc L)[X] =
        Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X]) ∧
      (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1) ∧
      (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC))
        (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
          (baseFieldEquivRatFunc (MvPolynomial.aeval pt p))) < 1) := by
  let ev : Poly4 →+* BaseField := (MvPolynomial.aeval pt).toRingHom
  have hev_congr : ∀ p q : Poly4, evalFX hC p = evalFX hC q → ev p = ev q := fun p q hEq => by
    have hsub : p - q ∈ C := by
      rw [← ker_evalFX hC, RingHom.mem_ker, map_sub, hEq, sub_self]
    have h0 : ev (p - q) = 0 := hpt_vanish (p - q) hsub
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  let A : Subring (FiberX L (CurveK4 C hC)) := (evalFX hC).range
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
    Ideal.image_subset_nonunits_valuationSubring (K := FiberX L (CurveK4 C hC)) I hI_ne_top
  have hPoly4_V : ∀ p : Poly4, evalFX hC p ∈ V := fun p => hA_le_V ⟨p, rfl⟩
  have hRF_V : ∀ r : RatFunc L, algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) r ∈ V :=
    fun r => by
      have hEq : algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) r =
          evalFX hC (MvPolynomial.C (baseFieldEquivRatFunc.symm r)) := by
        rw [evalFX_C, AlgEquiv.apply_symm_apply]
      rw [hEq]; exact hPoly4_V _
  have hsub_nonunits : ∀ p : Poly4,
      evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
          (baseFieldEquivRatFunc (MvPolynomial.aeval pt p)) ∈ V.nonunits := fun p => by
    let q : Poly4 := p - MvPolynomial.C (MvPolynomial.aeval pt p)
    have hq_eq : evalFX hC q =
        evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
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
  have hz_nonunits :
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL) ∈ V.nonunits := by
    have h := hsub_nonunits (MvPolynomial.X (3 : Fin 4))
    rwa [evalFX_X3 hC, MvPolynomial.aeval_X, hbase_zL] at h
  have hz_diff_ne :
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X : RatFunc (RatFunc L)) -
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL) ≠ 0 := by
    have hrew :
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X : RatFunc (RatFunc L)) -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL) =
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
          (RatFunc.X - RatFunc.C (RatFunc.C zL)) := by
      rw [map_sub]; congr 1
    rw [hrew]
    refine (map_ne_zero_iff _
      (fieldHom_injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))))).mpr ?_
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
      (Polynomial.X_sub_C_ne_zero (RatFunc.C zL))
  have hV_ne_top : V ≠ ⊤ := fun htop => by
    have hlt1 : V.valuation (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL)) < 1 := hz_nonunits
    have hinvV : (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL))⁻¹ ∈ V := by
      rw [htop]; trivial
    have hinv_le1 : V.valuation
        (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
          algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL))⁻¹ ≤ 1 :=
      V.valuation_le_one ⟨_, hinvV⟩
    have hmul := mul_le_mul' (le_refl (V.valuation
      (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL)))) hinv_le1
    rw [← map_mul, mul_inv_cancel₀ hz_diff_ne, map_one, mul_one] at hmul
    exact not_le_of_gt hlt1 hmul
  obtain ⟨P, hP_eq, _⟩ :=
    SurfaceInter7000.exists_unique_place_of_valuationSubring (C := RatFunc L)
      (L := FiberX L (CurveK4 C hC)) V hRF_V hV_ne_top
  cases hP_case : P with
  | inr w =>
    exfalso
    have hz_in_V :
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
          (RatFunc.X : RatFunc (RatFunc L)) ∈ V := by
      rw [← evalFX_X3 hC]; exact hPoly4_V (MvPolynomial.X 3)
    rw [← hP_eq, hP_case, Valuation.mem_valuationSubring_iff] at hz_in_V
    have hX0 :
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
          (RatFunc.X : RatFunc (RatFunc L)) ≠ 0 :=
      (map_ne_zero_iff _
        (fieldHom_injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))))).mpr
        RatFunc.X_ne_zero
    have hp := congr_arg (fun D : Divisor (RatFunc L) (FiberX L (CurveK4 C hC)) => D (Sum.inr w))
      (poleDivElem_X (F := RatFunc L) (K := FiberX L (CurveK4 C hC)))
    rw [poleDivElem_apply hX0, poleDivX_inr] at hp
    have hram := Place.ramificationIdx_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w)
    change 1 ≤ w.asIdeal.ramificationIdx (InftyRing (RatFunc L)) at hram
    have hord_neg : Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w)
        (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X) < 0 := by omega
    rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w) hX0,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at hz_in_V
    omega
  | inl v =>
    rw [hP_case] at hP_eq
    have hval_le_iff :
        ∀ x : FiberX L (CurveK4 C hC), v.valuation (FiberX L (CurveK4 C hC)) x ≤ 1 ↔ x ∈ V :=
      fun x => by rw [← hP_eq]; exact (Valuation.mem_valuationSubring_iff _ x).symm
    have hval_lt_of_nonunits : ∀ x : FiberX L (CurveK4 C hC),
        x ∈ V.nonunits → v.valuation (FiberX L (CurveK4 C hC)) x < 1 := fun x hx => by
      have hxV : x ∈ V := V.nonunits_subset hx
      have hle : v.valuation (FiberX L (CurveK4 C hC)) x ≤ 1 := (hval_le_iff x).mpr hxV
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
      have hmax : (Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} :
          Set (RatFunc L)[X])).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hirr
      have hmem : Polynomial.X - Polynomial.C (RatFunc.C zL) ∈ v.asIdeal.under (RatFunc L)[X] := by
        rw [Ideal.mem_comap, ← v.intValuation_lt_one_iff_mem,
          ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap
            (K := FiberX L (CurveK4 C hC))]
        change v.valuation (FiberX L (CurveK4 C hC))
          (algebraMap (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) (FiberX L (CurveK4 C hC))
            (algebraMap (RatFunc L)[X] (O_fin (RatFunc L) (FiberX L (CurveK4 C hC)))
              (Polynomial.X - Polynomial.C (RatFunc.C zL)))) < 1
        rw [← IsScalarTower.algebraMap_apply (RatFunc L)[X]
          (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) (FiberX L (CurveK4 C hC)), map_sub]
        have hXeq : algebraMap (RatFunc L)[X] (FiberX L (CurveK4 C hC)) Polynomial.X =
            algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X := by
          rw [IsScalarTower.algebraMap_apply (RatFunc L)[X] (RatFunc (RatFunc L))
            (FiberX L (CurveK4 C hC))]
          rfl
        have hCeq :
            algebraMap (RatFunc L)[X] (FiberX L (CurveK4 C hC)) (Polynomial.C (RatFunc.C zL)) =
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL) :=
          (IsScalarTower.algebraMap_apply (RatFunc L) (RatFunc L)[X]
            (FiberX L (CurveK4 C hC)) (RatFunc.C zL)).symm
        rw [hXeq, hCeq]
        exact hval_lt_of_nonunits _ hz_nonunits
      have hle : Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X]) ≤
          v.asIdeal.under (RatFunc L)[X] := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      have hne_top : v.asIdeal.under (RatFunc L)[X] ≠ ⊤ := fun htop =>
        v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal
          (show (1 : O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) ∈ v.asIdeal from by
            have h1 : (1 : (RatFunc L)[X]) ∈ v.asIdeal.under (RatFunc L)[X] := by
              rw [htop]; trivial
            simpa using h1) isUnit_one)
      exact (hmax.eq_of_le hne_top hle).symm
    exact ⟨v, hunder, fun p => (hval_le_iff _).mpr (hPoly4_V p),
      fun p => hval_lt_of_nonunits _ (hsub_nonunits p)⟩

/-! ## Section 2: Polynomial Residue Restriction & Nonvanishing on Horizontal Divisors -/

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
  have hdiff_max :
      (⟨x, hxD⟩ - Polynomial.aeval (R := L) aX p : D.1.1) ∈ IsLocalRing.maximalIdeal D.1.1 := by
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

/-- On any horizontal prime divisor `D` over `P¹_X`, the residue of `Xk` is transcendental over `L`:
every nonzero `p : L[X]` evaluates to a nonzero element of `ResidueField D.1.1`. -/
private lemma residue_aeval_ne_zero_of_ne_zero {K' : Type*} [Field K'] [Algebra L K']
    [Algebra (K0Field L) K'] [IsScalarTower L (K0Field L) K']
    [FiniteDimensional (K0Field L) K'] [Algebra.IsSeparable (K0Field L) K']
    (S : SmoothProjSurface L K')
    (D : { D : S.toProjModel.PrimeDiv // IsHorizX S D })
    (p : Polynomial L) (hp : p ≠ 0) (hXD : Xk L K' ∈ D.1.1) :
    Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K', hXD⟩) p ≠ 0 := by
  let r : RatFunc L := algebraMap L[X] (RatFunc L) p
  have hr0 : r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hp
  have hmem_r : baseHomX L K' r ∈ D.1.1 := D.2 r
  have hmem_rinv : baseHomX L K' r⁻¹ ∈ D.1.1 := D.2 r⁻¹
  have hprod : (⟨baseHomX L K' r, hmem_r⟩ : D.1.1) * ⟨baseHomX L K' r⁻¹, hmem_rinv⟩ = 1 := by
    apply Subtype.ext
    change baseHomX L K' r * baseHomX L K' r⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hr0, map_one]
  have hres_ne : IsLocalRing.residue D.1.1 ⟨baseHomX L K' r, hmem_r⟩ ≠ 0 := fun h0 => by
    have h1 := congr_arg (IsLocalRing.residue D.1.1) hprod
    rw [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  let aX : D.1.1 := ⟨Xk L K', hXD⟩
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
  have haeval_eq : Polynomial.aeval (R := L) aX p = ⟨baseHomX L K' r, hmem_r⟩ := by
    apply Subtype.ext
    change D.1.1.val (Polynomial.aeval (R := L) aX p) = baseHomX L K' (algebraMap L[X] (RatFunc L) p)
    rw [← Polynomial.aeval_algHom_apply D.1.1.val aX p, baseHomX_poly]
    rfl
  rw [hres_aeval p, haeval_eq]
  exact hres_ne

/-! ## Section 3: Standard 4-Cap Missing-Lifts Bound & Shifted 4-Cap Mobile System -/

private def mobile4CapFinset {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) : Finset (CurveK4 C hC) :=
  (((Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset).image
    fun m => CurveK4.fromPoly4 C hC (MvPolynomial.monomial m (1 : BaseField))).filter (· ≠ 0)

private lemma exists_exp_of_mem_mobile4CapFinset {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {x : CurveK4 C hC} (hx : x ∈ mobile4CapFinset hC) :
    ∃ e ∈ Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
      x = CurveK4.fromPoly4 C hC (MvPolynomial.monomial e (1 : BaseField)) := by
  obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  exact ⟨e, (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp he, hEq.symm⟩

private lemma mobile4Cap_spans_FX {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) :
    Submodule.span (RatFunc (RatFunc L))
      (((mobile4CapFinset hC).image (toFX L (CurveK4 C hC)) : Finset (FiberX L (CurveK4 C hC))) :
        Set (FiberX L (CurveK4 C hC))) = ⊤ := by
  rw [eq_top_iff, ← support4Cap3_spans_curveK hC]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  by_cases hm0 : CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) (1 : BaseField)) = 0
  · rw [hm0, map_zero]
    exact Submodule.zero_mem _
  · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨embed3 m, ?_, rfl⟩, hm0⟩
    refine (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr ?_
    simpa [Support4Cap, Support4Cap3, embed3] using hm

/-- Coordinates unused by the shifted basis can be set to zero. -/
def filteredJet (keepZ keep : Bool) {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, if keepZ then ι sL.derivative else 0, if keep then ι (hasse2 sL) else 0,
    ι (Polynomial.C (algebraMap K L (M.label γ)))]

abbrev selectedJet (keep : Bool) {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) := filteredJet true keep M F γ

private lemma eval_shift_selected (keepZ keep : Bool) {h A : ℕ} {u del} (M : P1.ModelAt h u del)
    {Γ : Finset K} (F : P1.FamilyAt A M Γ) (γ : K) (a b : L[X] × L[X]) (d t : ℕ)
    (idx : ℕ × ℕ × ℕ × ℕ) (hz : keepZ = true ∨ idx.2.2.1 = 0) (hc : keep = true ∨ idx.2.2.2 = 0) :
    MvPolynomial.aeval (filteredJet keepZ keep M F γ) (shiftedGen a b d t idx) =
      MvPolynomial.aeval (jetPoint M F γ) (shiftedGen a b d t idx) := by
  rcases hz with rfl | hj <;> rcases hc with rfl | he <;>
    simp only [shiftedGen, *, pow_zero, Koala7014.ShiftedBasis.linFormY, map_mul,
      map_pow, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_one] <;> rfl

/-- Missing rational lifts bound on `FiberX L (CurveK4 C hC)`:
`2 * Γ_miss.card + H ≤ 2 * deg (poleDiv4Cap hC)`. -/

private lemma mobile4Cap_missing_lifts_bound (keepZ keep : Bool)
    {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K} (F : P1.FamilyAt A M Γ)
    {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4} (hC : IsolatedCurve22J_7014 T k L0 C)
    (Γ_C : Finset K)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (filteredJet keepZ keep M F γ) p))) < 1) :
    let Γ_miss := Γ_C.filter fun γ =>
      Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1
    2 * (Γ_miss.card : ℤ) +
      Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
        (diffDiv (RatFunc L) (FiberX L (CurveK4 C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) := by
  dsimp only
  let S_fin := mobile4CapFinset hC
  have hS_rr_FX : ((S_fin.image (toFX L (CurveK4 C hC)) : Finset (FiberX L (CurveK4 C hC))) :
      Set (FiberX L (CurveK4 C hC))) ⊆
      (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :
        Set (FiberX L (CurveK4 C hC))) := by
    rintro _ hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_mobile4CapFinset hC hx
    exact monomial_mem_rrSpace_poleDivOfSet hC he
  have htame_FX : ringChar (RatFunc L) = 0 ∨
      Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) < ringChar (RatFunc L) := by
    rw [FiberX.ringChar_ratFunc L, FiberX.finrank_eq]
    exact CurveK4.tame_K0 C hC
  let Γ_miss := Γ_C.filter fun γ =>
    Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent (RatFunc (RatFunc L))
      ((S_fin.image (toFX L (CurveK4 C hC)) : Finset (FiberX L (CurveK4 C hC))) :
        Set (FiberX L (CurveK4 C hC)))
  let b_basis : Module.Basis b (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) :=
    Module.Basis.mk hb_li
      (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, mobile4Cap_spans_FX hC])
  have : Finite b := Module.Finite.finite_basis b_basis
  let : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) :=
    (Module.finrank_eq_card_basis b_basis).symm
  let e_b : Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) ≃ b :=
    (Fintype.equivFinOfCardEq hcard).symm
  let s : Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) →
      FiberX L (CurveK4 C hC) :=
    fun i => (e_b i : FiberX L (CurveK4 C hC))
  have hs_exp : ∀ i, ∃ e ∈ Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
      s i = evalFX hC (MvPolynomial.monomial e (1 : BaseField)) := fun i => by
    have hmem : s i ∈ S_fin.image (toFX L (CurveK4 C hC)) := Finset.mem_coe.mp (hb_sub (e_b i).2)
    obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hmem
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_mobile4CapFinset hC hx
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
  have hbound := ConstFiber.missing_rational_lifts_bound_tame (RatFunc L) (FiberX L (CurveK4 C hC))
    htame_FX hs_indep (fun i => hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
      intro t₀ ht₀
      obtain ⟨γ, hγm, rfl⟩ := Finset.mem_image.mp ht₀
      have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγm).1
      have hdeg_ne1 : Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1 :=
        (Finset.mem_filter.mp hγm).2
      refine ⟨v_of γ, hv_under γ hγC, ?_⟩
      have hΔ_nn : 0 ≤ poleDiv4Cap hC (Sum.inl (v_of γ)) := poleDivOfSet_nonneg hC _ _
      by_cases hΔ0 : poleDiv4Cap hC (Sum.inl (v_of γ)) = 0
      · right
        refine ⟨hΔ0, ?_, fun i => ?_⟩
        · have := Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)); omega
        · obtain ⟨e, _, hs_eq⟩ := hs_exp i
          refine ⟨baseFieldEquivRatFunc
            (MvPolynomial.aeval (filteredJet keepZ keep M F γ) (MvPolynomial.monomial e (1 : BaseField))), ?_⟩
          rw [hs_eq]; exact hv_lt γ hγC (MvPolynomial.monomial e 1)
      · left
        intro i
        obtain ⟨e, _, hs_eq⟩ := hs_exp i
        rw [hs_eq]
        exact (hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
          (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
  rwa [hT_card] at hbound

/-! ### Shifted 4-Cap Mobile System in `CurveK4 C hC` -/

private def shiftedPolyFinset (L0 : Cap4) (a b : L[X] × L[X]) : Finset Poly4 :=
  (shiftedIndex L0.1 L0.2.1 L0.2.2.1 L0.2.2.2).image (shiftedGen a b L0.1 L0.2.1)

private def shiftedMobileFinset {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) (a b : L[X] × L[X]) : Finset (CurveK4 C hC) :=
  ((shiftedPolyFinset L0 a b).image (CurveK4.fromPoly4 C hC)).filter (· ≠ 0)

private lemma shiftedMobileFinset_ne_zero {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) (a b : L[X] × L[X]) {x : CurveK4 C hC}
    (hx : x ∈ shiftedMobileFinset hC a b) : x ≠ 0 :=
  (Finset.mem_filter.mp hx).2

private lemma shiftedMobileFinset_nonempty {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    (shiftedMobileFinset hC a b).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall0 : ∀ p ∈ shiftedPolyFinset L0 a b, CurveK4.fromPoly4 C hC p = 0 := by
    intro p hp
    by_contra hne
    have hmem : CurveK4.fromPoly4 C hC p ∈ shiftedMobileFinset hC a b :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hne⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have h1_mem : (1 : Poly4) ∈ Submodule.span BaseField (shiftedPolyFinset L0 a b : Set Poly4) :=
    one_mem_shiftedGen_span hdet hC.chamber.2.1
  have h1_zero : CurveK4.fromPoly4 C hC (1 : Poly4) = 0 := by
    refine Submodule.span_induction
      (p := fun q _ => CurveK4.fromPoly4 C hC q = 0) ?_ (map_zero _)
      (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c q _ hq => by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, hq, mul_zero]) h1_mem
    intro q hq
    exact hall0 q (Finset.mem_coe.mp hq)
  rw [map_one] at h1_zero
  exact one_ne_zero h1_zero

private lemma mobileDivCurve_shifted_eq_poleDiv4Cap {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    let S_fin := shiftedMobileFinset hC a b
    let hne : (S_fin.image (toFX L (CurveK4 C hC))).Nonempty :=
      (shiftedMobileFinset_nonempty hC hdet).image _
    mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
      (S_fin.image (toFX L (CurveK4 C hC))) hne = poleDiv4Cap hC := by
  dsimp only
  let S_fin := shiftedMobileFinset hC a b
  have hneS : S_fin.Nonempty := shiftedMobileFinset_nonempty hC hdet
  let hne : (S_fin.image (toFX L (CurveK4 C hC))).Nonempty := hneS.image _
  let : Algebra BaseField (FiberX L (CurveK4 C hC)) :=
    ((algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))).comp baseFieldEquivRatFunc.toRingHom).toAlgebra
  let φ : Poly4 →ₐ[BaseField] FiberX L (CurveK4 C hC) :=
    { toRingHom := evalFX hC
      commutes' := fun r => evalFX_C hC r }
  ext v
  have hv_const : ∀ c : BaseField, c ≠ 0 →
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (algebraMap BaseField (FiberX L (CurveK4 C hC)) c) = 1 := fun c hc => by
    change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c)) = 1
    exact Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v
      ((map_ne_zero_iff baseFieldEquivRatFunc baseFieldEquivRatFunc.injective).mpr hc)
  have hsup_eq := shiftedGen_sup_val_eq_support4Cap
    (u := L0.2.2.1) (w := L0.2.2.2)
    (Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v) hv_const φ hdet hC.chamber.2.1
  let dL : ℤ := mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
    (S_fin.image (toFX L (CurveK4 C hC))) hne v
  let dR : ℤ := poleDiv4Cap hC v
  have hLHS : (shiftedPolyFinset L0 a b).sup
      (fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
      WithZero.exp dL := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      by_cases hp0 : CurveK4.fromPoly4 C hC p = 0
      · have hev0 : evalFX hC p = 0 := by
          change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC p) = 0
          rw [hp0, map_zero]
        rw [hev0, map_zero]; exact zero_le
      · have hmem : evalFX hC p ∈ S_fin.image (toFX L (CurveK4 C hC)) :=
          Finset.mem_image.mpr ⟨CurveK4.fromPoly4 C hC p,
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hp0⟩, rfl⟩
        have hev_ne : evalFX hC p ≠ 0 :=
          (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hp0
        rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne,
          WithZero.exp_le_exp]
        exact Finset.le_sup' (f := fun y => -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
          hmem
    · obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup' hne
        (fun y => -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
      obtain ⟨x, hx_S, rfl⟩ := Finset.mem_image.mp hy_mem
      have hx0 : x ≠ 0 := shiftedMobileFinset_ne_zero hC a b hx_S
      obtain ⟨p, hp_poly, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
      have hev_ne : evalFX hC p ≠ 0 :=
        (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hx0
      have hdL_eq : dL = -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p) := hy_eq
      rw [hdL_eq, ← Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne]
      exact Finset.le_sup (f := fun q => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC q)) hp_poly
  have hRHS : ((ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
      (fun m => MvPolynomial.monomial m (1 : BaseField))).sup
      (fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
      WithZero.exp dR := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      have hm_sh := (ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp hm
      have hm_bz : m ∈ Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 :=
        ⟨hm_sh.2.2.2.2, hm_sh.2.2.1, hm_sh.2.1, hm_sh.2.2.2.1, hm_sh.1⟩
      exact monomial_mem_rrSpace_poleDivOfSet hC hm_bz v
    · by_cases hd0 : dR = 0
      · rw [hd0, WithZero.exp_zero]
        have h0_mem : MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (1 : BaseField) ∈
            (ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
              (fun m => MvPolynomial.monomial m (1 : BaseField)) :=
          Finset.mem_image.mpr ⟨0,
            (ShiftedBasis.support4Cap_finite _ _ _ _ _).mem_toFinset.mpr
              (by simp [ShiftedBasis.Support4Cap]), rfl⟩
        have h1 : Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (1 : BaseField))) = 1 := by
          have : evalFX hC (MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (1 : BaseField)) = 1 := by simp
          rw [this, map_one]
        rw [← h1]
        exact Finset.le_sup (f := fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
          (evalFX hC p)) h0_mem
      · have hnn : 0 ≤ dR := poleDivOfSet_nonneg hC _ v
        have hpos : 0 < (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m =>
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
              (evalFX hC (MvPolynomial.monomial m 1)))).toNat) := by
          dsimp only [dR] at hd0 hnn; rw [poleDiv4Cap, poleDivOfSet_apply] at hd0 hnn; omega
        have hneM : (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.Nonempty :=
          ⟨0, (Support4Cap_finite _ _ _ _ _).mem_toFinset.mpr (zero_mem_Support4Cap _ _ _ _ _)⟩
        obtain ⟨m, hm_fin, hmax⟩ := Finset.exists_max_image
          (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset
          (fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hneM
        have hm_eq : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
            (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m' =>
              (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
                (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) :=
          le_antisymm
            (Finset.le_sup (f := fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
              (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
            (Finset.sup_le hmax)
        have hm_ne : evalFX hC (MvPolynomial.monomial m (1 : BaseField)) ≠ 0 := fun h0 => by
          have hord0 : Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v 0 = 0 := by simp [Place.ord]
          rw [h0, hord0] at hm_eq; simp at hm_eq; omega
        have hdR_eq : dR = -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial m 1)) := by
          dsimp only [dR]; rw [poleDiv4Cap, poleDivOfSet_apply, ← hm_eq]; omega
        have hm_bz := (Support4Cap_finite _ _ _ _ _).mem_toFinset.mp hm_fin
        have hm_sh : m ∈ ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 :=
          ⟨hm_bz.2.2.2.2, hm_bz.2.2.1, hm_bz.2.1, hm_bz.2.2.2.1, hm_bz.1⟩
        have hmem_img : MvPolynomial.monomial m (1 : BaseField) ∈
            (ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
              (fun m' => MvPolynomial.monomial m' (1 : BaseField)) :=
          Finset.mem_image.mpr ⟨m,
            (ShiftedBasis.support4Cap_finite _ _ _ _ _).mem_toFinset.mpr hm_sh, rfl⟩
        rw [hdR_eq, ← Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hm_ne]
        exact Finset.le_sup (f := fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
          (evalFX hC p)) hmem_img
  have hexp_eq : WithZero.exp dL = WithZero.exp dR := by
    rw [← hLHS, ← hRHS]
    exact hsup_eq
  exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)

private lemma shiftedMobile_spans_FX {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobileFinset hC a b).image (toFX L (CurveK4 C hC)) :
        Finset (FiberX L (CurveK4 C hC))) : Set (FiberX L (CurveK4 C hC))) = ⊤ := by
  rw [eq_top_iff, ← support4Cap3_spans_curveK hC]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm_sh : embed3 m ∈ ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 := by
    have h1 := hm.1; have h2 := hm.2.1; have h3 := hm.2.2.1; have h4 := hm.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [embed3]
    · exact h4
    · exact h2
    · exact h1
    · exact h3
  have hmem_span : MvPolynomial.monomial (embed3 m) (1 : BaseField) ∈
      Submodule.span BaseField (shiftedPolyFinset L0 a b : Set Poly4) := by
    rw [shiftedPolyFinset, shiftedGen_span_eq_support4Cap_span hdet hC.chamber.2.1]
    exact Submodule.subset_span ⟨embed3 m, hm_sh, rfl⟩
  change evalFX hC (MvPolynomial.monomial (embed3 m) (1 : BaseField)) ∈ _
  refine Submodule.span_induction
    (p := fun q _ => evalFX hC q ∈ Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobileFinset hC a b).image (toFX L (CurveK4 C hC)) :
        Finset (FiberX L (CurveK4 C hC))) : Set (FiberX L (CurveK4 C hC))))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c q _ hq => by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, evalFX_C]
      let cRF : RatFunc (RatFunc L) := algebraMap (RatFunc L) (RatFunc (RatFunc L))
        (baseFieldEquivRatFunc c)
      have hsm : algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c) *
          evalFX hC q = cRF • evalFX hC q := by
        rw [Algebra.smul_def]
        congr 1
      rw [hsm]
      exact Submodule.smul_mem _ cRF hq) hmem_span
  intro q hq
  by_cases hq0 : CurveK4.fromPoly4 C hC q = 0
  · change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC q) ∈ _
    rw [hq0, map_zero]; exact Submodule.zero_mem _
  · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨CurveK4.fromPoly4 C hC q,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq), hq0⟩, rfl⟩))

private lemma shiftedMobile_spans_FZ {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC a b
    Submodule.span (RatFunc (RatFunc L))
      ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))) : Finset (FiberZ L (CurveK4 C hC))) :
        Set (FiberZ L (CurveK4 C hC))) = ⊤ := by
  dsimp only
  let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC a b
  let eXZ : FiberX L (CurveK4 C hC) ≃+* FiberZ L (CurveK4 C hC) := RingEquiv.refl (CurveK4 C hC)
  rw [eq_top_iff]
  intro y _
  have hy_mem : eXZ.symm y ∈ Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobileFinset hC a b).image (toFX L (CurveK4 C hC)) :
        Finset (FiberX L (CurveK4 C hC))) : Set (FiberX L (CurveK4 C hC))) := by
    rw [shiftedMobile_spans_FX hC hdet]; trivial
  have hmem := Submodule.span_induction
    (p := fun z _ => eXZ z ∈ Submodule.span (RatFunc (RatFunc L))
      ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))) : Finset (FiberZ L (CurveK4 C hC))) :
        Set (FiberZ L (CurveK4 C hC))))
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun (r : RatFunc (RatFunc L)) z _ hz => by
      let r' : RatFunc (RatFunc L) :=
        K0Field.equivRatFunc L (swapK0 L ((K0Field.equivRatFunc L).symm r))
      have hsmul : eXZ (r • z) = r' • eXZ z := by
        let zK : CurveK4 C hC := (toFX L (CurveK4 C hC)).symm z
        let r0 : K0Field L := (K0Field.equivRatFunc L).symm r
        have hr' : (K0Field.equivRatFunc L).symm r' = swapK0 L r0 := AlgEquiv.symm_apply_apply _ _
        change algebraMap (K0Field L) (CurveK4 C hC) r0 * zK =
          algebraMap (K0Field L) (CurveK4 C hC) (swapK0 L ((K0Field.equivRatFunc L).symm r')) * zK
        rw [hr', swapK0_swapK0]
      rw [hsmul]
      exact Submodule.smul_mem _ r' hz) hy_mem
  rwa [eXZ.apply_symm_apply] at hmem

/-- `z`-fiber pushforward bound for the shifted mobile system:
`0 ≤ deg Δ_Z` and `deg (diffDiv FiberZ) ≤ 2 * deg Δ_Z`. -/
private lemma shiftedMobile_Z_bound {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC a b
    let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty :=
      (shiftedMobileFinset_nonempty hC hdet).image _
    let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
      (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
    0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z ∧
    Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z := by
  dsimp only
  let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC a b
  have hneS : (shiftedMobileFinset hC a b).Nonempty := shiftedMobileFinset_nonempty hC hdet
  let S_Z : Finset (FiberZ L (CurveK4 C hC)) := S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))
  have hneZ : S_Z.Nonempty := hneS.image _
  let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_Z hneZ
  obtain ⟨m₀, hm₀⟩ := hneS
  have hm₀_ne : m₀ ≠ 0 := shiftedMobileFinset_ne_zero hC a b hm₀
  let y₀ : FiberZ L (CurveK4 C hC) := toFX L (SwapK L (CurveK4 C hC)) m₀
  have hy₀_mem : y₀ ∈ S_Z := Finset.mem_image_of_mem _ hm₀
  have hy₀_ne : y₀ ≠ 0 :=
    (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
      (toFX L (SwapK L (CurveK4 C hC))).injective).mpr hm₀_ne
  have hS_Z_ne : ∀ y ∈ S_Z, y ≠ 0 := fun y hy => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    exact (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
      (toFX L (SwapK L (CurveK4 C hC))).injective).mpr (shiftedMobileFinset_ne_zero hC a b hm)
  let S_div : Finset (FiberZ L (CurveK4 C hC)) := S_Z.image (· / y₀)
  have h1_div : (1 : FiberZ L (CurveK4 C hC)) ∈ S_div :=
    Finset.mem_image.mpr ⟨y₀, hy₀_mem, div_self hy₀_ne⟩
  have hne_div : S_div.Nonempty := ⟨1, h1_div⟩
  let Δ_Z' := poleDivMobileCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_div hne_div
  have hΔ_shift : Δ_Z + principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) y₀ = Δ_Z' := by
    ext v
    dsimp only [Δ_Z, Δ_Z']
    rw [Finsupp.add_apply, mobileDivCurve_apply, principalDiv_apply _ _ hy₀_ne v,
      poleDivMobileCurve_apply]
    have hord_div : ∀ y ∈ S_Z,
        -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y / y₀) =
          -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y +
          Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y₀ := fun y hy => by
      rw [Place.ord_div (RatFunc L) (FiberZ L (CurveK4 C hC)) v (hS_Z_ne y hy) hy₀_ne]; ring
    apply le_antisymm
    · rw [← le_sub_iff_add_le]
      refine Finset.sup'_le _ _ fun y hy => ?_
      have hmem : y / y₀ ∈ S_div := Finset.mem_image_of_mem _ hy
      have hle := Finset.le_sup' (f := fun u =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v u)) hmem
      have hmax := le_max_right (0 : ℤ)
        (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y / y₀))
      have hd := hord_div y hy
      omega
    · refine Finset.sup'_le _ _ fun u hu => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      rw [hord_div y hy]
      refine max_le ?_ ?_
      · have hle := Finset.le_sup' (f := fun x =>
          -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy₀_mem
        omega
      · have hle := Finset.le_sup' (f := fun x =>
          -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy
        omega
  have hdeg_eq : Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z =
      Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z' := by
    have h := congr_arg (Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))) hΔ_shift
    rw [Divisor.deg_add, deg_principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) hy₀_ne,
      add_zero] at h
    exact h
  have hΔ_Z'_nn : 0 ≤ Δ_Z' := fun v => by
    dsimp only [Δ_Z']; rw [poleDivMobileCurve_apply]
    exact le_trans (le_max_left 0 _)
      (Finset.le_sup' (f := fun m =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v m)) h1_div)
  have hdeg_nn : 0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z := by
    rw [hdeg_eq]
    have h := Divisor.deg_mono (RatFunc L) (FiberZ L (CurveK4 C hC)) hΔ_Z'_nn
    rwa [Divisor.deg_zero] at h
  have hS_div_rr : (S_div : Set (FiberZ L (CurveK4 C hC))) ⊆
      (rrSpace (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z' : Set (FiberZ L (CurveK4 C hC))) := by
    intro u hu v
    have hu_fin : u ∈ S_div := Finset.mem_coe.mp hu
    by_cases hu0 : u = 0
    · rw [hu0, map_zero]; exact bot_le
    · rw [Place.val_le_exp_iff (RatFunc L) (FiberZ L (CurveK4 C hC)) v hu0]
      dsimp only [Δ_Z']; rw [poleDivMobileCurve_apply]
      have hle := Finset.le_sup' (f := fun z =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v z)) hu_fin
      omega
  have hS_div_spans : Submodule.span (RatFunc (RatFunc L))
      (S_div : Set (FiberZ L (CurveK4 C hC))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hzy₀ : z * y₀ ∈ Submodule.span (RatFunc (RatFunc L))
        (S_Z : Set (FiberZ L (CurveK4 C hC))) := by
      rw [shiftedMobile_spans_FZ hC hdet]; trivial
    have hdiv_mem : (z * y₀) / y₀ ∈ Submodule.span (RatFunc (RatFunc L))
        (S_div : Set (FiberZ L (CurveK4 C hC))) := by
      refine Submodule.span_induction
        (p := fun w _ => w / y₀ ∈ Submodule.span (RatFunc (RatFunc L))
          (S_div : Set (FiberZ L (CurveK4 C hC))))
        (fun w hw => Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))))
        (by rw [zero_div]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => by rw [add_div]; exact Submodule.add_mem _ ha hb)
        (fun r w _ hw => by
          rw [Algebra.smul_def, mul_div_assoc, ← Algebra.smul_def]
          exact Submodule.smul_mem _ r hw) hzy₀
    rwa [mul_div_cancel_right₀ z hy₀_ne] at hdiv_mem
  have htame_FZ : ringChar (RatFunc L) = 0 ∨
      Module.finrank (RatFunc (RatFunc L)) (FiberZ L (CurveK4 C hC)) < ringChar (RatFunc L) := by
    rw [FiberX.ringChar_ratFunc L]
    change ringChar L = 0 ∨ Module.finrank (K0Field L) (SwapK L (CurveK4 C hC)) < ringChar L
    rw [(SwapK.finrank_eq L (CurveK4 C hC)).2]
    exact CurveK4.tame_K0 C hC
  have hG_le := ConstFiber.different_deg_le_two_mul_deg_of_span_tame
    (RatFunc L) (FiberZ L (CurveK4 C hC)) htame_FZ hS_div_rr hS_div_spans
  rw [← hdeg_eq] at hG_le
  exact ⟨hdeg_nn, hG_le⟩

/-! ## Section 4: `G > 0` Regime via Shifted Basis Dichotomy & Core Mode 1 Hodge Bound -/

private lemma isolated_jet_22J_7014_G_pos (keepZ keep : Bool)
    {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K} (F : P1.FamilyAt 178818 M Γ)
    (hoh_lo : 216 ≤ M.overhead) (hoh_hi : M.overhead ≤ 4612)
    {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 178818 (131071 + M.overhead.toNat) L0 C)
    (hkeepZ : keepZ = true ∨ L0.2.1 = 0)
    (hkeep : keep = true ∨ L0.2.2.1 = 0)
    (hG_pos : 0 < Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))))
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (filteredJet keepZ keep M F γ) f = 0)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (filteredJet keepZ keep M F γ) p))) < 1) :
    let k_deg : ℕ := 131071 + M.overhead.toNat
    let ε : ℚ := 1 - (1000 * (lamMode1 178818 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
    (Γ_C.card : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) := by
  dsimp only
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let ε : ℚ := 1 - (1000 * (lamMode1 178818 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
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
      178818 ≤ S_γ.card ∧ ∀ i ∈ S_γ, (liftPoly (F.scalar γ)).eval (nodeL i) = wordL i := by
    intro γ hγ
    refine ⟨(F.mark γ (hΓ_sub hγ)).bad.agreement, fun i hi => ?_⟩
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
  have hkT : k_deg < 178818 := by dsimp only [k_deg]; omega
  have hpos_gap : 0 < 2 ^ 18 + k_deg - 2 * 178818 := by dsimp only [k_deg]; omega
  obtain ⟨B, hBranchA | hBranchB⟩ :=
    shifted_basis_dichotomy (n := 2 ^ 18) (k := k_deg) (T := 178818) hnode_inj wordL hkT hpos_gap
  · -- **Branch A (`rowWt k_deg B.a < 178818`):** unique decoder -> `Γ_C.card ≤ 1 ≤ (89/10) * a`!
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
  · -- **Branch B (`178818 ≤ rowWt k_deg B.a`):** shifted 4-cap mobile system + Core Mode 1 Hodge!
    obtain ⟨_, _, _, hB_factor⟩ := hBranchB
    have hdet : B.a.1 * B.b.2 - B.a.2 * B.b.1 ≠ 0 := B.det_ne_zero
    let S_fin := shiftedMobileFinset hC B.a B.b
    have hne_S : S_fin.Nonempty := shiftedMobileFinset_nonempty hC hdet
    have h0_S : ∀ m ∈ S_fin, m ≠ 0 := fun _ hm => shiftedMobileFinset_ne_zero hC B.a B.b hm
    have hmiss_bound := mobile4Cap_missing_lifts_bound keepZ keep M F hC Γ_C v_of hv_under hv_le hv_lt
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
      unfold P1.ModelAt.label at hlbl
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
            (MvPolynomial.aeval (filteredJet keepZ keep M F γ) (MvPolynomial.X (R := BaseField) (3 : Fin 4))) =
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
    have hlam_eq : (2 ^ 18 + k_deg - 2 * 178818) * (L0.1 - L0.2.1) + k_deg * L0.2.1 =
        lamMode1 178818 k_deg L0 := rfl
    have hpoly_lift : ∀ γ ∈ Γ_rat, ∃ g : L[X],
        (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i γ).1, IsLocalRing.residue (C_i γ).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
        (∀ m ∈ S_fin, ∃ (q : L[X]) (hmC : m ∈ (C_i γ).1) (hXC : Xk L (CurveK4 C hC) ∈ (C_i γ).1),
          q.natDegree ≤ lamMode1 178818 k_deg L0 ∧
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
      · -- Nonvanishing residue witness `m₀ ∈ S_fin` using `B.a.1 * B.b.2 - B.a.2 * B.b.1 ≠ 0`!
        have hor : B.a.1 * sL + B.a.2 ≠ 0 ∨ B.b.1 * sL + B.b.2 ≠ 0 := by
          by_contra hboth; push Not at hboth
          apply hdet
          calc B.a.1 * B.b.2 - B.a.2 * B.b.1
              = B.a.1 * (B.b.1 * sL + B.b.2) - B.b.1 * (B.a.1 * sL + B.a.2) := by ring
            _ = 0 := by rw [hboth.1, hboth.2]; ring
        have hwit : ∃ (idx : ℕ × ℕ × ℕ × ℕ) (p : L[X]),
            idx ∈ shiftedIndex L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 ∧
            p ≠ 0 ∧
            MvPolynomial.aeval (filteredJet keepZ keep M F γ) (shiftedGen B.a B.b L0.1 L0.2.1 idx) =
              algebraMap L[X] BaseField p := by
          rcases hor with ha_ne | hb_ne
          · refine ⟨(L0.1 - L0.2.1, 0, 0, 0), (B.a.1 * sL + B.a.2) ^ (L0.1 - L0.2.1),
              mem_shiftedIndex.mpr ⟨le_rfl, by simp, by simp, by simp⟩,
              pow_ne_zero _ ha_ne, ?_⟩
            have hev := shiftedGen_aeval_jet B.a B.b L0.1 L0.2.1 (L0.1 - L0.2.1, 0, 0, 0) sL
              (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
            rw [eval_shift_selected keepZ keep M F γ _ _ _ _ _ (Or.inr rfl) (Or.inr rfl)]
            simpa [jetPoint, sL, hasse2] using hev
          · refine ⟨(0, 0, 0, 0), (B.b.1 * sL + B.b.2) ^ (L0.1 - L0.2.1),
              mem_shiftedIndex.mpr ⟨Nat.zero_le _, by simp, by simp, by simp⟩,
              pow_ne_zero _ hb_ne, ?_⟩
            have hev := shiftedGen_aeval_jet B.a B.b L0.1 L0.2.1 (0, 0, 0, 0) sL
              (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
            rw [eval_shift_selected keepZ keep M F γ _ _ _ _ _ (Or.inr rfl) (Or.inr rfl)]
            simpa [jetPoint, sL, hasse2] using hev
        obtain ⟨idx, p, hidx, hp_ne, hev_eq⟩ := hwit
        let P_idx : Poly4 := shiftedGen B.a B.b L0.1 L0.2.1 idx
        let m₀ : CurveK4 C hC := CurveK4.fromPoly4 C hC P_idx
        have hm₀_ne : m₀ ≠ 0 := by
          intro h0
          have hmemC : P_idx ∈ C := by
            rw [← CurveK4.ker_fromPoly4 C hC, RingHom.mem_ker]; exact h0
          have hev0 : MvPolynomial.aeval (filteredJet keepZ keep M F γ) P_idx = 0 := hΓ_vanish γ hγC P_idx hmemC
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
      · -- Scaled polynomial factorization with `g = (subVanishPoly nodeL S_γ)^(L0.1 - L0.2.1)`!
        intro m hm
        obtain ⟨P_idx, hP_poly, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hP_poly
        obtain ⟨hi, hrjl, _, _⟩ := mem_shiftedIndex.mp hidx
        obtain ⟨q, hq_eq, hq_deg⟩ :=
          hB_factor hS_card (hsL_deg γ hγC) hS_match hi hrjl
        have hev_eq : MvPolynomial.aeval (filteredJet keepZ keep M F γ) (shiftedGen B.a B.b L0.1 L0.2.1 idx) =
            algebraMap L[X] BaseField (g * q) := by
          have hev := shiftedGen_aeval_jet B.a B.b L0.1 L0.2.1 idx sL
            (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
          have hdim : keep = true ∨ idx.2.2.2 = 0 := by
            have := (mem_shiftedIndex.mp hidx).2.2.2
            rcases hkeep with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
          have hdZ : keepZ = true ∨ idx.2.2.1 = 0 := by
            rcases hkeepZ with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
          rw [eval_shift_selected keepZ keep M F γ _ _ _ _ _ hdZ hdim]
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
    have heps_char : 1000 * lamMode1 178818 k_deg L0 < 129 * ringChar L := by
      rw [ringChar_L]; exact hC.eps_pos
    have hcore := core_mode1_surface_bound hnoX hnoZ (CurveK4.tame_K0 C hC) hnef hAA hBB hAB_pos
      hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (lamMode1 178818 k_deg L0)
      heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
    rw [hcard_split, ringChar_L] at hcore
    rw [← ha_cast]
    dsimp only [k_deg, ε] at hcore ⊢
    simpa using hcore

/-! ## Section 5: Master Mode 1 Theorem `isolated_jet_22J_7014` -/

/-- **Theorem 22.J (Mode 1, 4-Cap, `IsolatedJet22JSpec7014`):**
For every anchored model/family `(M, F)` at `T = 178818` (`H = 35579`, `216 ≤ M.overhead ≤ 4612`),
every generically isolated non-vertical nonconstant-value curve `C` satisfying
`IsolatedCurve22J_7014`, and every subset `Γ_C ⊆ Γ` of shifts whose assigned jet points lie on `C`,
`10000 * Γ_C.card ≤ Kcost1 178818 (131071 + M.overhead.toNat) L0 * deg4Cap C L0`. -/
theorem filtered_jet_7054 (keepZ keep : Bool) :
  ∀ {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178818 M Γ),
    216 ≤ M.overhead → M.overhead ≤ 4612 →
    ∀ (L0 : Cap4) (C : Ideal Poly4),
      (keepZ = true ∨ L0.2.1 = 0) →
      (keep = true ∨ L0.2.2.1 = 0) →
      IsolatedCurve22J_7014 178818 (131071 + M.overhead.toNat) L0 C →
      ∀ (Γ_C : Finset K),
        Γ_C ⊆ Γ →
        (∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (filteredJet keepZ keep M F γ) f = 0) →
        ((10000 * Γ_C.card : ℕ) : ℚ) ≤
          (Kcost1 178818 (131071 + M.overhead.toNat) L0 : ℚ) * deg4Cap C L0 := by
  intro u del M Γ F hoh_lo hoh_hi L0 C hkeepZ hkeep hC Γ_C hΓ_sub hΓ_vanish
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
            (baseFieldEquivRatFunc (MvPolynomial.aeval (filteredJet keepZ keep M F γ) p))) < 1) :=
    fun γ hγ => exists_finPlace_of_jetPoint hC (filteredJet keepZ keep M F γ) (hΓ_vanish γ hγ)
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
        (baseFieldEquivRatFunc (MvPolynomial.aeval (filteredJet keepZ keep M F γ) p))) < 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.2
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let ε : ℚ := 1 - (1000 * (lamMode1 178818 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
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
            (MvPolynomial.aeval (filteredJet keepZ keep M F γ) (MvPolynomial.X (R := BaseField) (3 : Fin 4))) =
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
            (MvPolynomial.aeval (filteredJet keepZ keep M F γ) (MvPolynomial.X (R := BaseField) (0 : Fin 4))) =
            algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ))) = _
          exact baseFieldEquivRatFunc_algebraMap _
        rw [h0] at h; exact h
      have h89 := card_le_mode1_mul_deg_poleDiv4Cap_of_G_eq_zero M F hoh_lo hoh_hi hC hG0
        Γ_C hΓ_sub (fun γ => Sum.inl (v_of γ)) hv_z hv_Y
      exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
    · exact isolated_jet_22J_7014_G_pos keepZ keep M F hoh_lo hoh_hi hC hkeepZ hkeep
        (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hΓ_sub hΓ_vanish v_of hv_under hv_le hv_lt
  rw [deg4Cap_eq_poleDiv4Cap_deg hC]
  have hK := scaled_max_le_Kcost1 178818 k_deg L0 hC.eps_pos
  calc ((10000 * Γ_C.card : ℕ) : ℚ)
      = (10000 : ℚ) * (Γ_C.card : ℚ) := by push_cast; ring
    _ ≤ (10000 : ℚ) * (max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ)) :=
        mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
    _ = ((10000 : ℚ) * max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2)) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) :=
        (mul_assoc _ _ _).symm
    _ ≤ (Kcost1 178818 k_deg L0 : ℚ) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) :=
        mul_le_mul_of_nonneg_right hK hdeg_nn

theorem selected_jet_7034 (keep : Bool) :
  ∀ {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178818 M Γ),
    216 ≤ M.overhead → M.overhead ≤ 4612 →
    ∀ (L0 : Cap4) (C : Ideal Poly4),
      (keep = true ∨ L0.2.2.1 = 0) →
      IsolatedCurve22J_7014 178818 (131071 + M.overhead.toNat) L0 C →
      ∀ (Γ_C : Finset K),
        Γ_C ⊆ Γ →
        (∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (selectedJet keep M F γ) f = 0) →
        ((10000 * Γ_C.card : ℕ) : ℚ) ≤
          (Kcost1 178818 (131071 + M.overhead.toNat) L0 : ℚ) * deg4Cap C L0 := by
  intro u del M Γ F hlo hhi L0 C hkeep
  exact filtered_jet_7054 true keep M F hlo hhi L0 C (Or.inl rfl) hkeep

theorem isolated_jet_22J_7014 : Koala7014.IsolatedJet22J.IsolatedJet22JSpec7014 := by
  intro u del M Γ F hlo hhi L0 C hc
  exact selected_jet_7034 true M F hlo (hhi.trans (by decide)) L0 C (Or.inl rfl) hc

end
end Koala7014.IsolatedJet22J
