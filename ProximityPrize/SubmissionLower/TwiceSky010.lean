-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.OverlapBasis
import ProximityPrize.SubmissionLower.TwiceSkyQuartz
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzLifts -/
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
lemma fieldHom_injective {E₁ E₂ : Type*} [Field E₁] [Field E₂] (f : E₁ →+* E₂) :
    Function.Injective f := fun a b h => by
  by_contra hne
  have h1 := congr_arg f (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
  rw [map_mul, map_sub, map_one, h, sub_self, zero_mul] at h1
  exact zero_ne_one h1
lemma exists_finPlace_of_jetPoint {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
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
lemma toFX_aeval_Xk {K' : Type*} [Field K'] [Algebra L K']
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
lemma residue_eq_aeval_of_place_val_lt {K' : Type*} [Field K'] [Algebra L K']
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
lemma residue_aeval_ne_zero_of_ne_zero {K' : Type*} [Field K'] [Algebra L K']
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
def mobile4CapFinset {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) : Finset (CurveK4 C hC) :=
  (((Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset).image
    fun m => CurveK4.fromPoly4 C hC (MvPolynomial.monomial m (1 : BaseField))).filter (· ≠ 0)
lemma exists_exp_of_mem_mobile4CapFinset {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {x : CurveK4 C hC} (hx : x ∈ mobile4CapFinset hC) :
    ∃ e ∈ Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
      x = CurveK4.fromPoly4 C hC (MvPolynomial.monomial e (1 : BaseField)) := by
  obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  exact ⟨e, (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp he, hEq.symm⟩
lemma mobile4Cap_spans_FX {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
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
lemma mobile4Cap_missing_lifts_bound (keep : Keep)
    (M : Model) {Γ : Finset K} (F : Family M Γ)
    {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4} (hC : IsolatedCurve22J_7014 T k L0 C)
    (Γ_C : Finset K)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p))) < 1) :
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
    unfold Model.label at h2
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
            (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.monomial e (1 : BaseField))), ?_⟩
          rw [hs_eq]; exact hv_lt γ hγC (MvPolynomial.monomial e 1)
      · left
        intro i
        obtain ⟨e, _, hs_eq⟩ := hs_exp i
        rw [hs_eq]
        exact (hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
          (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
  rwa [hT_card] at hbound
end
end Quartz71.Curve
end

/- QuartzMobile -/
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



abbrev ShortFrame (L0 : Cap4) (Q : Finset Poly4) : Prop :=
  Submodule.span BaseField (Q : Set Poly4) =
    Submodule.span BaseField ((fun m => MvPolynomial.monomial m (1 : BaseField)) ''
      Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0)

lemma ShortFrame.one {L0 : Cap4} {Q : Finset Poly4} (h : ShortFrame L0 Q) :
    (1 : Poly4) ∈ Submodule.span BaseField (Q : Set Poly4) := by
  rw [h]
  refine Submodule.subset_span ⟨0, ?_, ?_⟩
  · simp [Koala7014.ShiftedBasis.Support4Cap]
  · exact (congr_fun (MvPolynomial.monomial_zero' (R := BaseField) (σ := Fin 4)) 1).trans
      (map_one MvPolynomial.C)

lemma ShortFrame.exists_nonzero {L0 : Cap4} {Q : Finset Poly4} (h : ShortFrame L0 Q)
    (x : Fin 4 → BaseField) :
    ∃ P ∈ Q, MvPolynomial.aeval x P ≠ 0 := by
  by_contra! h0
  have hh : MvPolynomial.aeval x (1 : Poly4) = 0 := by
    refine Submodule.span_induction (p := fun p _ => MvPolynomial.aeval x p = 0)
      (fun p hp => h0 p hp) (map_zero _)
      (fun _ _ _ _ hx hy => by rw [map_add,hx,hy,add_zero])
      (fun c p _ hp => by rw [map_smul,hp,smul_zero]) h.one
  exact one_ne_zero ((map_one _).symm.trans hh)

lemma ShortFrame.selected {L0 : Cap4} {Q : Finset Poly4} (h : ShortFrame L0 Q)
    (htd : L0.2.1 ≤ L0.1) {keep : Keep} (hk : Admissible keep L0)
    (M : Model) {Γ : Finset K} (F : Family M Γ) (γ : K)
    (P : Poly4) (hP : P ∈ Q) :
    MvPolynomial.aeval (selectedJet keep M F γ) P = MvPolynomial.aeval (jetPoint M F γ) P := by
  have hm : P ∈ Submodule.span BaseField (Q : Set Poly4) := Submodule.subset_span hP
  rw [h,←shiftedGen_span_eq_support4Cap_span (a:=((1,0) : L[X] × L[X]))
    (b:=(0,1)) (by simp) htd] at hm
  refine Submodule.span_induction (p := fun p _ => MvPolynomial.aeval (selectedJet keep M F γ) p =
    MvPolynomial.aeval (jetPoint M F γ) p) ?_ (by simp)
    (fun _ _ _ _ hx hy => by rw [map_add,map_add,hx,hy])
    (fun c p _ hp => by rw [map_smul,map_smul,hp]) hm
  intro p hp
  obtain ⟨idx,hidx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_,hjl,_,hl⟩ := mem_shiftedIndex.mp hidx
  exact eval_shift_selected keep M F γ _ _ _ _ _
    ⟨hk.1.imp_right (fun h => by omega), hk.2.imp_right (fun h => by omega)⟩

lemma ShortFrame.sup_val {L0 : Cap4} {Q : Finset Poly4}
    {E Γ₀ : Type*} [Field E] [Algebra BaseField E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (hv_const : ∀ c : BaseField, c ≠ 0 → v (algebraMap BaseField E c) = 1)
    (φ : Poly4 →ₐ[BaseField] E) (h : ShortFrame L0 Q) :
    Q.sup (fun p => v (φ p)) =
      ((Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
        (fun m => MvPolynomial.monomial m (1 : BaseField))).sup (fun p => v (φ p)) := by
  apply Koala7014.ShiftedBasis.sup_val_eq_of_span_eq v hv_const φ
  rw [h,Finset.coe_image,Set.Finite.coe_toFinset]

theorem short_frame {h : ℕ}
    {nodeL wordL : Fin (2^18) → L} (hnode : Function.Injective nodeL)
    {L0 : Cap4} (htd : L0.2.1 ≤ L0.1) {keep : Keep} (hk : Admissible keep L0)
    (M : Model) {Γ : Finset K} (F : Family M Γ) {Γ_C : Finset K} (hs : Γ_C ⊆ Γ)
    (hd : ∀ γ ∈ Γ_C, (liftPoly (F.scalar γ)).natDegree ≤ 131071+h)
    (he : ∀ (γ : K) (hγ : γ ∈ Γ_C),
      let S : Finset (Fin (2^18)) := (F.mark γ (hs hγ)).bad.support
      178363 ≤ S.card ∧ ∀ i ∈ S, (liftPoly (F.scalar γ)).eval (nodeL i) = wordL i) :
    ∃ Q : Finset Poly4, ShortFrame L0 Q ∧
      ∀ γ ∈ Γ_C, ∃ g : L[X], ∀ p ∈ Q, ∃ q : L[X],
        q.natDegree ≤ lamMode1 178363 (131071+h) L0 ∧
        MvPolynomial.aeval (selectedJet keep M F γ) p = algebraMap L[X] BaseField (g*q) := by
  let A (γ : K) : Finset (Fin 262144) :=
    if hγ : γ ∈ Γ_C then (F.mark γ (hs hγ)).bad.support else ∅
  have ha (γ : K) (hγ : γ ∈ Γ_C) : 178363 ≤ (A γ).card := by
    rw [show A γ = _ from dif_pos hγ]
    exact (he γ hγ).1
  have hv : Set.InjOn (fun γ => liftPoly (F.scalar γ)) Γ_C := by
    intro x hx y hy e
    exact F.distinct (hs hx) (hs hy) (Polynomial.map_injective (algebraMap K L)
      (algebraMap K L).injective e)
  have he' (γ : K) (hγ : γ ∈ Γ_C) :
      ∀ i ∈ A γ, (liftPoly (F.scalar γ)).eval (nodeL i) = wordL i := by
    rw [show A γ = _ from dif_pos hγ]
    exact (he γ hγ).2
  obtain ⟨Q,hQ,huse⟩ := Koala7014.ShiftedBasis.Compression.balanced
    (u:=L0.2.2.1) (w:=L0.2.2.2) htd hnode ha he' hv hd
  refine ⟨Q,hQ,fun γ hγ => ?_⟩
  obtain ⟨g,hg⟩ := huse γ hγ
    (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
  refine ⟨g,fun p hp => ?_⟩
  obtain ⟨q,hq,hq'⟩ := hg p hp
  refine ⟨q,hq',?_⟩
  rw [ShortFrame.selected (L0:=L0) hQ htd hk M F γ p hp]
  exact hq

def shiftedMobileFinset {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) (Q : Finset Poly4) : Finset (CurveK4 C hC) :=
  ((Q).image (CurveK4.fromPoly4 C hC)).filter (· ≠ 0)
lemma shiftedMobileFinset_ne_zero {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) (Q : Finset Poly4) {x : CurveK4 C hC}
    (hx : x ∈ shiftedMobileFinset hC Q) : x ≠ 0 :=
  (Finset.mem_filter.mp hx).2
lemma shiftedMobileFinset_nonempty {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {Q : Finset Poly4}
    (hdet : ShortFrame L0 Q) :
    (shiftedMobileFinset hC Q).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall0 : ∀ p ∈ Q, CurveK4.fromPoly4 C hC p = 0 := by
    intro p hp
    by_contra hne
    have hmem : CurveK4.fromPoly4 C hC p ∈ shiftedMobileFinset hC Q :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hne⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have h1_mem : (1 : Poly4) ∈ Submodule.span BaseField (Q : Set Poly4) :=
    ShortFrame.one hdet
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
lemma mobileDivCurve_shifted_eq_poleDiv4Cap {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {Q : Finset Poly4}
    (hdet : ShortFrame L0 Q) :
    let S_fin := shiftedMobileFinset hC Q
    let hne : (S_fin.image (toFX L (CurveK4 C hC))).Nonempty :=
      (shiftedMobileFinset_nonempty hC hdet).image _
    mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
      (S_fin.image (toFX L (CurveK4 C hC))) hne = poleDiv4Cap hC := by
  dsimp only
  let S_fin := shiftedMobileFinset hC Q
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
  have hsup_eq := ShortFrame.sup_val
    (Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v) hv_const φ hdet
  let dL : ℤ := mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
    (S_fin.image (toFX L (CurveK4 C hC))) hne v
  let dR : ℤ := poleDiv4Cap hC v
  have hLHS : (Q).sup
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
      have hx0 : x ≠ 0 := shiftedMobileFinset_ne_zero hC Q hx_S
      obtain ⟨p, hp_poly, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
      have hev_ne : evalFX hC p ≠ 0 :=
        (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hx0
      have hdL_eq : dL = -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p) := hy_eq
      rw [hdL_eq, ← Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne]
      exact Finset.le_sup (f := fun q => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC q)) hp_poly
  have hRHS : ((Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
      (fun m => MvPolynomial.monomial m (1 : BaseField))).sup
      (fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
      WithZero.exp dR := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      have hm_sh := (Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp hm
      have hm_bz : m ∈ Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 :=
        ⟨hm_sh.2.2.2.2, hm_sh.2.2.1, hm_sh.2.1, hm_sh.2.2.2.1, hm_sh.1⟩
      exact monomial_mem_rrSpace_poleDivOfSet hC hm_bz v
    · by_cases hd0 : dR = 0
      · rw [hd0, WithZero.exp_zero]
        have h0_mem : MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (1 : BaseField) ∈
            (Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
              (fun m => MvPolynomial.monomial m (1 : BaseField)) :=
          Finset.mem_image.mpr ⟨0,
            (Koala7014.ShiftedBasis.support4Cap_finite _ _ _ _ _).mem_toFinset.mpr
              (by simp [Koala7014.ShiftedBasis.Support4Cap]), rfl⟩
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
        have hm_sh : m ∈ Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 :=
          ⟨hm_bz.2.2.2.2, hm_bz.2.2.1, hm_bz.2.1, hm_bz.2.2.2.1, hm_bz.1⟩
        have hmem_img : MvPolynomial.monomial m (1 : BaseField) ∈
            (Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
              (fun m' => MvPolynomial.monomial m' (1 : BaseField)) :=
          Finset.mem_image.mpr ⟨m,
            (Koala7014.ShiftedBasis.support4Cap_finite _ _ _ _ _).mem_toFinset.mpr hm_sh, rfl⟩
        rw [hdR_eq, ← Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hm_ne]
        exact Finset.le_sup (f := fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
          (evalFX hC p)) hmem_img
  have hexp_eq : WithZero.exp dL = WithZero.exp dR := by
    rw [← hLHS, ← hRHS]
    exact hsup_eq
  exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)
lemma shiftedMobile_spans_FX {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {Q : Finset Poly4}
    (hdet : ShortFrame L0 Q) :
    Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)) :
        Finset (FiberX L (CurveK4 C hC))) : Set (FiberX L (CurveK4 C hC))) = ⊤ := by
  rw [eq_top_iff, ← support4Cap3_spans_curveK hC]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm_sh : embed3 m ∈ Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 := by
    have h1 := hm.1; have h2 := hm.2.1; have h3 := hm.2.2.1; have h4 := hm.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [embed3]
    · exact h4
    · exact h2
    · exact h1
    · exact h3
  have hmem_span : MvPolynomial.monomial (embed3 m) (1 : BaseField) ∈
      Submodule.span BaseField (Q : Set Poly4) := by
    rw [hdet]
    exact Submodule.subset_span ⟨embed3 m, hm_sh, rfl⟩
  change evalFX hC (MvPolynomial.monomial (embed3 m) (1 : BaseField)) ∈ _
  refine Submodule.span_induction
    (p := fun q _ => evalFX hC q ∈ Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)) :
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
lemma shiftedMobile_spans_FZ {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {Q : Finset Poly4}
    (hdet : ShortFrame L0 Q) :
    let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC Q
    Submodule.span (RatFunc (RatFunc L))
      ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))) : Finset (FiberZ L (CurveK4 C hC))) :
        Set (FiberZ L (CurveK4 C hC))) = ⊤ := by
  dsimp only
  let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC Q
  let eXZ : FiberX L (CurveK4 C hC) ≃+* FiberZ L (CurveK4 C hC) := RingEquiv.refl (CurveK4 C hC)
  rw [eq_top_iff]
  intro y _
  have hy_mem : eXZ.symm y ∈ Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)) :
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
lemma shiftedMobile_Z_bound {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {Q : Finset Poly4}
    (hdet : ShortFrame L0 Q) :
    let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC Q
    let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty :=
      (shiftedMobileFinset_nonempty hC hdet).image _
    let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
      (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
    0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z ∧
    Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z := by
  dsimp only
  let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC Q
  have hneS : (shiftedMobileFinset hC Q).Nonempty := shiftedMobileFinset_nonempty hC hdet
  let S_Z : Finset (FiberZ L (CurveK4 C hC)) := S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))
  have hneZ : S_Z.Nonempty := hneS.image _
  let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_Z hneZ
  obtain ⟨m₀, hm₀⟩ := hneS
  have hm₀_ne : m₀ ≠ 0 := shiftedMobileFinset_ne_zero hC Q hm₀
  let y₀ : FiberZ L (CurveK4 C hC) := toFX L (SwapK L (CurveK4 C hC)) m₀
  have hy₀_mem : y₀ ∈ S_Z := Finset.mem_image_of_mem _ hm₀
  have hy₀_ne : y₀ ≠ 0 :=
    (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
      (toFX L (SwapK L (CurveK4 C hC))).injective).mpr hm₀_ne
  have hS_Z_ne : ∀ y ∈ S_Z, y ≠ 0 := fun y hy => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    exact (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
      (toFX L (SwapK L (CurveK4 C hC))).injective).mpr (shiftedMobileFinset_ne_zero hC Q hm)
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
end
end Quartz71.Curve
end
end Twice
