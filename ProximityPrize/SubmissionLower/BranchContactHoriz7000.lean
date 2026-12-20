import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Length
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.PointBlowup7000
import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.SurfaceCanonical7000
import ProximityPrize.SubmissionLower.SmoothAdjunction7000
import ProximityPrize.SubmissionLower.EmbeddedSNC7000
import ProximityPrize.SubmissionLower.CurveFiberDeg7000
import ProximityPrize.SubmissionLower.TameJung7000
import ProximityPrize.SubmissionLower.BranchContactCore7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Curve Different, Blowup Adjunction Defect & Separable Horizontal Contact (`BranchContactHoriz7000`)

Wild/tame 1D Dedekind different lower bound, blowup intersection-length transfer, adjunction defect
`Δ_adj ≥ 0`, local-intersection-preserving curve resolution, and the separable horizontal contact
bound `∑_i D_j · C_i ≤ D_j · (R + D)`.
-/

namespace BranchContactHoriz7000

noncomputable section

open scoped BigOperators Classical Polynomial
open IsLocalRing IsDedekindDomain
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000
open SurfaceInter7000 SurfaceCanonical7000 SmoothAdjunction7000 EmbeddedSNC7000
open CurveFiberDeg7000 TameJung7000 BranchContactCore7000

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

section CurveDiffAndAdjunction

private lemma ramificationIdx_sub_one_le_differentIdeal_count
    {A E B L : Type*} [CommRing A] [IsDedekindDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
    [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra A B] [Algebra E L] [Algebra A L] [IsScalarTower A E L] [IsScalarTower A B L]
    [IsIntegralClosure B A L] [Module.Finite A B] [Module.IsTorsionFree A B]
    [FiniteDimensional E L] [Algebra.IsSeparable E L]
    (p : HeightOneSpectrum A) (P : HeightOneSpectrum B) [P.asIdeal.LiesOver p.asIdeal] :
    P.asIdeal.ramificationIdx A - 1 ≤
      (UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count P.asIdeal := by
  let : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
  have : IsScalarTower A (FractionRing A) (FractionRing B) :=
    FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    CurveRR7000.isSeparable_fractionRing (A := A) (E := E) (B := B) (L := L)
  have hp' : p.asIdeal.map (algebraMap A B) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr p.ne_bot
  obtain ⟨Q, _, hmap_eq⟩ := Ideal.eq_prime_pow_mul_coprime hp' P.asIdeal
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p.asIdeal P.asIdeal hp'] at hmap_eq
  have hdvd1 : P.asIdeal ^ (P.asIdeal.ramificationIdx A - 1) ∣ differentIdeal A B :=
    pow_sub_one_dvd_differentIdeal A P.asIdeal (P.asIdeal.ramificationIdx A) p.ne_bot ⟨Q, hmap_eq⟩
  have hdiff_ne : differentIdeal A B ≠ ⊥ := by
    intro hbot
    have h0 : ((differentIdeal A B : Ideal B) : FractionalIdeal (nonZeroDivisors B) L) = 0 := by simp [hbot]
    rw [coeIdeal_differentIdeal A E L B, inv_eq_zero] at h0
    exact FractionalIdeal.dual_ne_zero A E (one_ne_zero : (1 : FractionalIdeal (nonZeroDivisors B) L) ≠ 0) h0
  have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero _ P.ne_bot) hdiff_ne).mp hdvd1
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible P.prime.irreducible,
    normalize_eq, Multiset.nsmul_singleton] at hle
  simpa using Multiset.le_iff_count.mp hle P.asIdeal

omit [IsAlgClosed C] in
/-- **Dedekind Different Lower Bound (Tame OR Wild!)**:
In any finite separable extension `L / RatFunc C` (`[IsAlgClosed C]`), for EVERY place `v`:
`Place.ramificationIdx C L v - 1 ≤ diffDiv C L v`! -/
theorem ramificationIdx_sub_one_le_diffDiv {L : Type*} [Field L] [Algebra C L]
    [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra C[X] L] [IsScalarTower C[X] (RatFunc C) L] [IsScalarTower C C[X] L]
    [Algebra (CurveRR7000.InftyRing C) L]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
    [IsScalarTower C (CurveRR7000.InftyRing C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    (v : CurveRR7000.Place C L) :
    (CurveRR7000.Place.ramificationIdx C L v : ℤ) - 1 ≤ CurveRR7000.diffDiv C L v := by
  have he_pos : 1 ≤ CurveRR7000.Place.ramificationIdx C L v := CurveRR7000.Place.ramificationIdx_pos C L v
  have hnat : CurveRR7000.Place.ramificationIdx C L v - 1 ≤ CurveRR7000.diffOrder C L v := by
    cases v with
    | inl w =>
      have hunder_ne : w.asIdeal.under C[X] ≠ ⊥ := by
        intro hbot
        have : Algebra.IsIntegral C[X] (CurveRR7000.O_fin C L) := IsIntegralClosure.isIntegral_algebra C[X] L
        exact w.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
      let p : HeightOneSpectrum C[X] := ⟨w.asIdeal.under C[X], inferInstance, hunder_ne⟩
      have : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
      exact ramificationIdx_sub_one_le_differentIdeal_count
        (A := C[X]) (E := RatFunc C) (B := CurveRR7000.O_fin C L) (L := L) p w
    | inr w =>
      have := CurveRR7000.inftyPlace_liesOver C L w
      exact ramificationIdx_sub_one_le_differentIdeal_count
        (A := CurveRR7000.InftyRing C) (E := RatFunc C) (B := CurveRR7000.O_inf C L) (L := L)
        (CurveRR7000.inftyMaxIdeal C) w
  rw [CurveRR7000.diffDiv_apply]
  have hz : ((CurveRR7000.Place.ramificationIdx C L v - 1 : ℕ) : ℤ) ≤ (CurveRR7000.diffOrder C L v : ℤ) :=
    Int.ofNat_le.mpr hnat
  omega

omit [IsAlgClosed C] in
/-- **Characteristic-Free 1D Different Lower Bound** (tame OR wild!):
- for every `c : C`, `1 ≤ ord_v(X - c) → ord_v(X - c) - 1 ≤ diffDiv C L v`;
- `1 ≤ ord_v(X⁻¹) → ord_v(X⁻¹) - 1 ≤ diffDiv C L v`. -/
theorem diffDiv_ge_ord_sub_one {L : Type*} [Field L] [Algebra C L]
    [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra C[X] L] [IsScalarTower C[X] (RatFunc C) L] [IsScalarTower C C[X] L]
    [Algebra (CurveRR7000.InftyRing C) L]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
    [IsScalarTower C (CurveRR7000.InftyRing C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    (v : CurveRR7000.Place C L) :
    (∀ c : C, 1 ≤ CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L c) →
      CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L c) - 1 ≤
        CurveRR7000.diffDiv C L v) ∧
    (1 ≤ CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹) →
      CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹) - 1 ≤
        CurveRR7000.diffDiv C L v) := by
  have hmain := ramificationIdx_sub_one_le_diffDiv (C := C) (L := L) v
  constructor
  · intro c hpos
    cases v with
    | inl w =>
      have hsub_eq : algebraMap (RatFunc C) L RatFunc.X - algebraMap C L c =
          algebraMap C[X] L (Polynomial.X - Polynomial.C c) := by
        rw [map_sub, IsScalarTower.algebraMap_apply C[X] (RatFunc C) L,
          IsScalarTower.algebraMap_apply C C[X] L]; rfl
      have hinj_CX : Function.Injective (algebraMap C[X] L) := by
        rw [IsScalarTower.algebraMap_eq C[X] (RatFunc C) L]
        exact (algebraMap (RatFunc C) L).injective.comp (IsFractionRing.injective C[X] (RatFunc C))
      have hsub_ne : algebraMap C[X] L (Polynomial.X - Polynomial.C c) ≠ 0 :=
        (map_ne_zero_iff _ hinj_CX).mpr (Polynomial.X_sub_C_ne_zero c)
      have hval_lt : w.valuation L (algebraMap C[X] L (Polynomial.X - Polynomial.C c)) < 1 := by
        have h := CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inl w) (hsub_eq.symm ▸ hsub_ne)
        change w.valuation L _ = _ at h
        rw [hsub_eq] at h hpos; rw [h, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      have hmem_p : Polynomial.X - Polynomial.C c ∈ w.asIdeal.under C[X] := by
        rw [Ideal.mem_under, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
          ← HeightOneSpectrum.valuation_of_algebraMap (K := L)]
        change w.valuation L (algebraMap (CurveRR7000.O_fin C L) L
          (algebraMap C[X] (CurveRR7000.O_fin C L) (Polynomial.X - Polynomial.C c))) < 1
        rw [← IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C L) L]
        exact hval_lt
      have hp_max : (Ideal.span ({Polynomial.X - Polynomial.C c} : Set C[X])).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C c)
      have hunder_eq : w.asIdeal.under C[X] = Ideal.span ({Polynomial.X - Polynomial.C c} : Set C[X]) :=
        (hp_max.eq_of_le (Ideal.IsPrime.comap _).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hmem_p)).symm
      have hmap_ne : (w.asIdeal.under C[X]).map (algebraMap C[X] (CurveRR7000.O_fin C L)) ≠ ⊥ := by
        rw [hunder_eq, Ideal.map_span, Set.image_singleton]
        intro hbot
        have h0 : algebraMap C[X] (CurveRR7000.O_fin C L) (Polynomial.X - Polynomial.C c) = 0 :=
          Ideal.span_singleton_eq_bot.mp hbot
        exact hsub_ne (by rw [IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C L) L, h0, map_zero])
      have hord_eq : CurveRR7000.Place.ord C L (Sum.inl w) (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L c) =
          (CurveRR7000.Place.ramificationIdx C L (Sum.inl w) : ℤ) := by
        have h1 := CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inl w) (hsub_eq.symm ▸ hsub_ne)
        change w.valuation L _ = _ at h1
        conv_lhs at h1 =>
          rw [hsub_eq, IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C L) L,
            HeightOneSpectrum.valuation_of_algebraMap,
            w.intValuation_if_neg (fun h0 => hsub_ne (by rw [IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C L) L, h0, map_zero]))]
        have hspan_eq : Ideal.span ({algebraMap C[X] (CurveRR7000.O_fin C L) (Polynomial.X - Polynomial.C c)} : Set _) =
            (w.asIdeal.under C[X]).map (algebraMap C[X] (CurveRR7000.O_fin C L)) := by
          rw [hunder_eq, Ideal.map_span, Set.image_singleton]
        rw [hspan_eq, Ideal.count_associates_factors_eq hmap_ne w.isPrime w.ne_bot,
          ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (w.asIdeal.under C[X]) w.asIdeal hmap_ne] at h1
        have hinj := WithZero.exp_inj.mp h1
        change -(w.asIdeal.ramificationIdx C[X] : ℤ) =
          - CurveRR7000.Place.ord C L (Sum.inl w) (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L c) at hinj
        have hram : CurveRR7000.Place.ramificationIdx C L (Sum.inl w) = w.asIdeal.ramificationIdx C[X] := rfl
        omega
      rw [hord_eq]; exact hmain
    | inr w =>
      -- At an infinite place `w`, `ord_w(X - c) = ord_w(X) < 0`, contradicting `1 ≤ ord_w(X - c)`!
      exfalso
      have hX_inv_lt : w.valuation L (algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹) < 1 := by
        have h1 : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹ =
            algebraMap (CurveRR7000.InftyRing C) L (CurveRR7000.tInv C) :=
          (IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (RatFunc C) L (CurveRR7000.tInv C)).symm
        rw [h1, IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) L,
          HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
        have := CurveRR7000.inftyPlace_liesOver C L w
        have ht : CurveRR7000.tInv C ∈ (CurveRR7000.inftyMaxIdeal C).asIdeal := by
          rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := RatFunc C)]
          change (CurveRR7000.inftyMaxIdeal C).valuation (RatFunc C) (RatFunc.X : RatFunc C)⁻¹ < 1
          rw [CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal, CurveRR7000.inftyVal_X_inv]
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
        rw [Ideal.LiesOver.over (P := w.asIdeal) (p := (CurveRR7000.inftyMaxIdeal C).asIdeal)] at ht
        exact ht
      have hX_gt1 : 1 < w.valuation L (algebraMap (RatFunc C) L RatFunc.X) := by
        rw [map_inv₀, map_inv₀] at hX_inv_lt
        have hX0 : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap (RatFunc C) L).injective).mpr RatFunc.X_ne_zero
        have hv0 : w.valuation L (algebraMap (RatFunc C) L RatFunc.X) ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr hX0
        exact (inv_lt_one₀ (WithZero.pos_iff_ne_zero.mpr hv0)).mp hX_inv_lt
      have hc_le1 : w.valuation L (algebraMap C L c) ≤ 1 := by
        rcases eq_or_ne c 0 with rfl | hc0
        · simp
        · exact le_of_eq (CurveRR7000.Place.val_algebraMap_F C L (Sum.inr w) hc0)
      have hsub_gt1 : 1 < w.valuation L (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L c) := by
        have hne : w.valuation L (algebraMap (RatFunc C) L RatFunc.X) ≠ w.valuation L (-algebraMap C L c) := by
          rw [Valuation.map_neg]; exact ne_of_gt (lt_of_le_of_lt hc_le1 hX_gt1)
        rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val _ hne, Valuation.map_neg,
          max_eq_left (le_of_lt (lt_of_le_of_lt hc_le1 hX_gt1))]
        exact hX_gt1
      have hsub_ne : algebraMap (RatFunc C) L RatFunc.X - algebraMap C L c ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hsub_gt1; exact not_lt_of_ge zero_le hsub_gt1
      have hval := CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inr w) hsub_ne
      change w.valuation L _ = _ at hval
      rw [hval, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hsub_gt1
      omega
  · intro hpos
    cases v with
    | inl w =>
      exfalso
      have hX_le1 : w.valuation L (algebraMap (RatFunc C) L RatFunc.X) ≤ 1 := by
        have : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C) =
            algebraMap (CurveRR7000.O_fin C L) L (algebraMap C[X] (CurveRR7000.O_fin C L) Polynomial.X) := by
          rw [← IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C L) L,
            IsScalarTower.algebraMap_apply C[X] (RatFunc C) L]; rfl
        rw [this]; exact w.valuation_le_one _
      have hX0 : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (RatFunc C) L).injective).mpr RatFunc.X_ne_zero
      have hXinv0 : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹ ≠ 0 := by
        rw [map_inv₀]; exact inv_ne_zero hX0
      have hval := CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inl w) hXinv0
      change w.valuation L _ = _ at hval
      have hlt : w.valuation L (algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹) < 1 := by
        rw [hval, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      rw [map_inv₀, map_inv₀] at hlt
      have hgt : 1 < w.valuation L (algebraMap (RatFunc C) L RatFunc.X) :=
        (inv_lt_one₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hX0))).mp hlt
      exact not_lt_of_ge hX_le1 hgt
    | inr w =>
      have hX0 : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (RatFunc C) L).injective).mpr RatFunc.X_ne_zero
      have h1 : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹ =
          algebraMap (CurveRR7000.InftyRing C) L (CurveRR7000.tInv C) :=
        (IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (RatFunc C) L (CurveRR7000.tInv C)).symm
      have hord_eq : CurveRR7000.Place.ord C L (Sum.inr w) (algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹) =
          (CurveRR7000.Place.ramificationIdx C L (Sum.inr w) : ℤ) := by
        have ht_ne : algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) (CurveRR7000.tInv C) ≠ 0 := fun h0 => by
          have : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹ = 0 := by
            rw [h1, IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) L, h0, map_zero]
          rw [map_inv₀] at this; exact inv_ne_zero hX0 this
        have hXinv0 : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹ ≠ 0 := by
          rw [map_inv₀]; exact inv_ne_zero hX0
        have hval := CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inr w) hXinv0
        change w.valuation L _ = _ at hval
        conv_lhs at hval =>
          rw [h1, IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) L,
            HeightOneSpectrum.valuation_of_algebraMap, w.intValuation_if_neg ht_ne]
        have hmax_span : (CurveRR7000.inftyMaxIdeal C).asIdeal = Ideal.span ({CurveRR7000.tInv C} : Set _) := by
          ext u; rw [Ideal.mem_span_singleton]
          have hiff : u ∈ (CurveRR7000.inftyMaxIdeal C).asIdeal ↔ CurveRR7000.inftyVal C u.1 ≤ WithZero.exp (-1) := by
            rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := RatFunc C)]
            change (CurveRR7000.inftyMaxIdeal C).valuation (RatFunc C) u.1 < 1 ↔ _
            rw [CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal]
            constructor
            · intro hlt
              by_cases hu0 : u.1 = 0
              · rw [hu0, map_zero]; exact zero_le
              · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (((CurveRR7000.inftyVal C).ne_zero_iff).mpr hu0)
                rw [← hm] at hlt ⊢
                have h2 : Multiplicative.toAdd m < 0 := WithZero.coe_lt_coe.mp hlt
                exact WithZero.coe_le_coe.mpr (show Multiplicative.toAdd m ≤ -1 by omega)
            · intro hle; exact lt_of_le_of_lt hle (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
          rw [hiff]; constructor
          · intro hle
            have hq : u.1 * RatFunc.X ∈ CurveRR7000.InftyRing C := by
              change CurveRR7000.inftyVal C (u.1 * RatFunc.X) ≤ 1
              rw [map_mul, CurveRR7000.inftyVal_X]
              have h2 := mul_le_mul_right hle (WithZero.exp (1 : ℤ))
              rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero] at h2
              rwa [mul_comm]
            refine ⟨⟨u.1 * RatFunc.X, hq⟩, Subtype.ext ?_⟩
            change u.1 = (RatFunc.X : RatFunc C)⁻¹ * (u.1 * RatFunc.X)
            have hX0' : (RatFunc.X : RatFunc C) ≠ 0 := RatFunc.X_ne_zero
            rw [← mul_assoc, mul_comm (RatFunc.X : RatFunc C)⁻¹, mul_assoc, inv_mul_cancel₀ hX0', mul_one]
          · rintro ⟨q, rfl⟩
            change CurveRR7000.inftyVal C ((RatFunc.X : RatFunc C)⁻¹ * q.1) ≤ WithZero.exp (-1)
            rw [map_mul, CurveRR7000.inftyVal_X_inv]; exact mul_le_of_le_one_right' q.2
        have hspan_eq : Ideal.span ({algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) (CurveRR7000.tInv C)} : Set _) =
            (CurveRR7000.inftyMaxIdeal C).asIdeal.map (algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L)) := by
          rw [hmax_span, Ideal.map_span, Set.image_singleton]
        have hmap_ne : (CurveRR7000.inftyMaxIdeal C).asIdeal.map (algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L)) ≠ ⊥ := by
          rw [← hspan_eq]; intro hbot; exact ht_ne (Ideal.span_singleton_eq_bot.mp hbot)
        have := CurveRR7000.inftyPlace_liesOver C L w
        rw [hspan_eq, Ideal.count_associates_factors_eq hmap_ne w.isPrime w.ne_bot,
          ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (CurveRR7000.inftyMaxIdeal C).asIdeal w.asIdeal hmap_ne] at hval
        have hinj := WithZero.exp_inj.mp hval
        change -(w.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) : ℤ) =
          - CurveRR7000.Place.ord C L (Sum.inr w) (algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹) at hinj
        have hram : CurveRR7000.Place.ramificationIdx C L (Sum.inr w) = w.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) := rfl
        omega
      rw [hord_eq]; exact hmain

variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Public version of the exact local-intersection blowup drop for two distinct prime divisors `C₁ ≠ C₂`. -/
lemma sum_localInter_strictTransform_over_pt (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {C₁ C₂ : S.toProjModel.PrimeDiv} (hne : C₁ ≠ C₂) :
    let S' := blowupPoint S P
    let hdom := blowupPoint_dominates S P
    let C_st₁ := strictTransform S' S hdom C₁
    let C_st₂ := strictTransform S' S hdom C₂
    let E := excDiv S P
    let hne' : C_st₁ ≠ C_st₂ := fun h => hne (strictTransform_injective S' S hdom h)
    ∑ Q ∈ ((finite_common_closedPt S' hne').toFinset).filter (fun Q => Q.onDiv E),
      localInter S' Q C_st₁ C_st₂ + multAt P.1 (localEq S P C₁) * multAt P.1 (localEq S P C₂) =
      localInter S P C₁ C₂ := by
  dsimp only
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let C_st₁ := strictTransform S' S hdom C₁
  let C_st₂ := strictTransform S' S hdom C₂
  let E := excDiv S P
  have hne' : C_st₁ ≠ C_st₂ := fun h => hne (strictTransform_injective S' S hdom h)
  have hglob : (primeInterDistinct S' C_st₁ C_st₂ : ℤ) =
      (primeInterDistinct S C₁ C₂ : ℤ) -
        (multAt P.1 (localEq S P C₁) : ℤ) * (multAt P.1 (localEq S P C₂) : ℤ) := by
    have h := inter_strictTransform S P C₁ C₂
    dsimp only at h
    rw [inter_single_single S' C_st₁ C_st₂, one_mul, one_mul, primeInter_of_ne S' hne',
      inter_single_single S C₁ C₂, one_mul, one_mul, primeInter_of_ne S hne] at h
    exact h
  have hglob_nat : primeInterDistinct S' C_st₁ C_st₂ +
      multAt P.1 (localEq S P C₁) * multAt P.1 (localEq S P C₂) = primeInterDistinct S C₁ C₂ := by omega
  let T' := (finite_common_closedPt S' hne').toFinset
  let T := (finite_common_closedPt S hne).toFinset
  have hsplit' : primeInterDistinct S' C_st₁ C_st₂ =
      (∑ Q ∈ T'.filter (fun Q => Q.onDiv E), localInter S' Q C_st₁ C_st₂) +
      (∑ Q ∈ T'.filter (fun Q => ¬ Q.onDiv E), localInter S' Q C_st₁ C_st₂) := by
    unfold primeInterDistinct; rw [dite_eq_right hne']
    exact (Finset.sum_filter_add_sum_filter_not T' (fun Q : S'.toProjModel.ClosedPt => Q.onDiv E) _).symm
  have hsplit : primeInterDistinct S C₁ C₂ =
      localInter S P C₁ C₂ + ∑ R ∈ T.erase P, localInter S R C₁ C₂ := by
    by_cases hP_in : P ∈ T
    · unfold primeInterDistinct; rw [dite_eq_right hne]
      exact (Finset.add_sum_erase T (fun R => localInter S R C₁ C₂) hP_in).symm
    · have hnot : ¬ (P.onDiv C₁ ∧ P.onDiv C₂) := fun h => hP_in ((finite_common_closedPt S hne).mem_toFinset.mpr h)
      have hloc0 : localInter S P C₁ C₂ = 0 := by
        by_contra h0; exact hnot ((localInter_pos_iff S P hne).mp (by omega))
      rw [hloc0, zero_add, Finset.erase_eq_of_notMem hP_in]
      unfold primeInterDistinct; rw [dite_eq_right hne]
  have hoff_eq : ∑ Q ∈ T'.filter (fun Q => ¬ Q.onDiv E), localInter S' Q C_st₁ C_st₂ =
      ∑ R ∈ T.erase P, localInter S R C₁ C₂ := by
    refine Finset.sum_bij (fun Q _ => mapClosedPt hdom Q) ?_ ?_ ?_ ?_
    · intro Q hQ
      have hQT' : Q ∈ T' := (Finset.mem_filter.mp hQ).1
      have hQ_notE : ¬ Q.onDiv E := (Finset.mem_filter.mp hQ).2
      have hne_P : mapClosedPt hdom Q ≠ P := by
        intro hmap
        have hP_le : P.1 ≤ Q.1 := by have h := mapClosedPt_le hdom Q; rwa [congr_arg Subtype.val hmap] at h
        have hdomPQ : ProjModel.IsDominatedBy P.1 Q.1 := ProjModel.ClosedPt.isDominatedBy_of_closedPt P Q hP_le
        obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
        obtain ⟨k, m', hm', hQ_eq⟩ := Q.2
        have hk_le : (blowupPointModel S P).affineChart k ≤ Q.1 :=
          hQ_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
        obtain ⟨_, hQ_loc⟩ := Q.eq_locSubalgebra_of_le k hk_le
        rcases blowupPointModel_over_P_eq_chart_loc S P hmax Q.1 hdomPQ k hk_le hQ_loc with
          ⟨_, hu_in, hEq⟩ | ⟨_, hv_in, hEq⟩
        · apply hQ_notE; change Q.1 ≤ E.1; rw [excDiv_val_eq_excDVR S P hmax, hEq]
          rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h), rfl⟩
        · apply hQ_notE; have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rw [hmax, Set.pair_comm]
          change Q.1 ≤ E.1; rw [excDiv_val_eq_excDVR S P hmax', hEq]
          rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h), rfl⟩
      have hQ1 : Q.1 = (mapClosedPt hdom Q).1 :=
        (blowupPoint_iso_off_pt S P (mapClosedPt hdom Q) hne_P).1 Q (mapClosedPt_le hdom Q)
      obtain ⟨hQ1on, hQ2on⟩ := (finite_common_closedPt S' hne').mem_toFinset.mp hQT'
      refine Finset.mem_erase.mpr ⟨hne_P, (finite_common_closedPt S hne).mem_toFinset.mpr ⟨?_, ?_⟩⟩
      · change (mapClosedPt hdom Q).1 ≤ C₁.1; rw [← hQ1, ← strictTransform_val S' S hdom C₁]; exact hQ1on
      · change (mapClosedPt hdom Q).1 ≤ C₂.1; rw [← hQ1, ← strictTransform_val S' S hdom C₂]; exact hQ2on
    · intro Q₁ hQ₁ Q₂ hQ₂ hEq
      have hQ₁_notE : ¬ Q₁.onDiv E := (Finset.mem_filter.mp hQ₁).2
      have hne_P : mapClosedPt hdom Q₁ ≠ P := by
        intro hmap
        have hP_le : P.1 ≤ Q₁.1 := by have h := mapClosedPt_le hdom Q₁; rwa [congr_arg Subtype.val hmap] at h
        have hdomPQ : ProjModel.IsDominatedBy P.1 Q₁.1 := ProjModel.ClosedPt.isDominatedBy_of_closedPt P Q₁ hP_le
        obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
        obtain ⟨k, m', hm', hQ_eq⟩ := Q₁.2
        have hk_le : (blowupPointModel S P).affineChart k ≤ Q₁.1 :=
          hQ_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
        obtain ⟨_, hQ_loc⟩ := Q₁.eq_locSubalgebra_of_le k hk_le
        rcases blowupPointModel_over_P_eq_chart_loc S P hmax Q₁.1 hdomPQ k hk_le hQ_loc with
          ⟨_, hu_in, hEq'⟩ | ⟨_, hv_in, hEq'⟩
        · apply hQ₁_notE; change Q₁.1 ≤ E.1; rw [excDiv_val_eq_excDVR S P hmax, hEq']
          rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h), rfl⟩
        · apply hQ₁_notE; have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rw [hmax, Set.pair_comm]
          change Q₁.1 ≤ E.1; rw [excDiv_val_eq_excDVR S P hmax', hEq']
          rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h), rfl⟩
      have h1 := (blowupPoint_iso_off_pt S P (mapClosedPt hdom Q₁) hne_P).1 Q₁ (mapClosedPt_le hdom Q₁)
      have h2 := (blowupPoint_iso_off_pt S P (mapClosedPt hdom Q₂) (hEq ▸ hne_P)).1 Q₂ (mapClosedPt_le hdom Q₂)
      exact Subtype.ext (h1.trans (by rw [hEq]; exact h2.symm))
    · intro R hR
      obtain ⟨hne_P, hRT⟩ := Finset.mem_erase.mp hR
      obtain ⟨hR1, hR2⟩ := (finite_common_closedPt S hne).mem_toFinset.mp hRT
      obtain ⟨Q, hQ1⟩ := (blowupPoint_iso_off_pt S P R hne_P).2
      have hQmap : mapClosedPt hdom Q = R := mapClosedPt_eq_of_le hdom (hQ1 ▸ le_rfl)
      have hQ_notE : ¬ Q.onDiv E := fun hQE => hne_P (hQmap.symm.trans (mapClosedPt_eq_of_onDiv_excDiv S P Q hQE))
      have hQ_T' : Q ∈ T' := (finite_common_closedPt S' hne').mem_toFinset.mpr
        ⟨by change Q.1 ≤ C_st₁.1; rw [hQ1, strictTransform_val S' S hdom C₁]; exact hR1,
         by change Q.1 ≤ C_st₂.1; rw [hQ1, strictTransform_val S' S hdom C₂]; exact hR2⟩
      exact ⟨Q, Finset.mem_filter.mpr ⟨hQ_T', hQ_notE⟩, hQmap⟩
    · intro Q hQ
      have hQ_notE : ¬ Q.onDiv E := (Finset.mem_filter.mp hQ).2
      have hne_P : mapClosedPt hdom Q ≠ P := by
        intro hmap
        have hP_le : P.1 ≤ Q.1 := by have h := mapClosedPt_le hdom Q; rwa [congr_arg Subtype.val hmap] at h
        have hdomPQ : ProjModel.IsDominatedBy P.1 Q.1 := ProjModel.ClosedPt.isDominatedBy_of_closedPt P Q hP_le
        obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
        obtain ⟨k, m', hm', hQ_eq⟩ := Q.2
        have hk_le : (blowupPointModel S P).affineChart k ≤ Q.1 :=
          hQ_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
        obtain ⟨_, hQ_loc⟩ := Q.eq_locSubalgebra_of_le k hk_le
        rcases blowupPointModel_over_P_eq_chart_loc S P hmax Q.1 hdomPQ k hk_le hQ_loc with
          ⟨_, hu_in, hEq⟩ | ⟨_, hv_in, hEq⟩
        · apply hQ_notE; change Q.1 ≤ E.1; rw [excDiv_val_eq_excDVR S P hmax, hEq]
          rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h), rfl⟩
        · apply hQ_notE; have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rw [hmax, Set.pair_comm]
          change Q.1 ≤ E.1; rw [excDiv_val_eq_excDVR S P hmax', hEq]
          rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h), rfl⟩
      have hQ1 := (blowupPoint_iso_off_pt S P (mapClosedPt hdom Q) hne_P).1 Q (mapClosedPt_le hdom Q)
      exact localInter_congr_subalg hQ1 (strictTransform_val S' S hdom C₁) (strictTransform_val S' S hdom C₂)
  dsimp only [S', hdom, C_st₁, C_st₂, E, T', T] at hglob_nat hsplit' hsplit hoff_eq ⊢
  omega

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Single-blowup preservation of local intersection length against `D_j`:
for any `a ∈ P.1` (`a ≠ 0`, `S.ordVal D_j a = 0`), summing `localInterLength Q.1 a (localEq S' Q D_st)`
over all `Q ∈ D_st ∩ E` equals `localInterLength P.1 a (localEq S P D_j)`! -/
lemma sum_localInterLength_blowupPoint (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (D_j : S.toProjModel.PrimeDiv) (hPD : P.onDiv D_j)
    {a : P.1} (ha0 : a ≠ 0) (ha_ord : S.ordVal D_j a.1 = 0) :
    let S' := blowupPoint S P
    let hdom := blowupPoint_dominates S P
    let D_st := strictTransform S' S hdom D_j
    let overP := (finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).toFinset
    (∑ Q ∈ overP.attach,
      (LocalSurface2D7000.localInterLength Q.1.1
        ⟨a.1, (mapClosedPt_eq_of_onDiv_excDiv S P Q.1 ((finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).mem_toFinset.mp Q.2).2 ▸ mapClosedPt_le hdom Q.1) a.2⟩
        (localEq S' Q.1 D_st) : ℤ)) =
      (LocalSurface2D7000.localInterLength P.1 a (localEq S P D_j) : ℤ) := by
  dsimp only
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let D_st := strictTransform S' S hdom D_j
  let E := excDiv S P
  let overP := (finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).toFinset
  have ha1 : a.1 ≠ 0 := fun h => ha0 (Subtype.ext h)
  let T : Finset S.toProjModel.PrimeDiv := ((S.principalDiv_finite_support ha1).toFinset).filter fun W => P.onDiv W
  have hD_not_T : D_j ∉ T := fun h => (S.principalDiv_finite_support ha1).mem_toFinset.mp (Finset.mem_filter.mp h).1 ha_ord
  have hT_ord_nn : ∀ W ∈ T, 0 ≤ S.ordVal W a.1 := fun W hW =>
    (dvrOrd_nonneg_iff W.1 ha1).mpr ((Finset.mem_filter.mp hW).2 a.2)
  let T' : Finset S'.toProjModel.PrimeDiv := insert E (T.image (strictTransform S' S hdom))
  have hQ_expand : ∀ Q : {Q // Q ∈ overP},
      (LocalSurface2D7000.localInterLength Q.1.1
        ⟨a.1, (mapClosedPt_eq_of_onDiv_excDiv S P Q.1 ((finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).mem_toFinset.mp Q.2).2 ▸ mapClosedPt_le hdom Q.1) a.2⟩
        (localEq S' Q.1 D_st) : ℤ) =
        S'.ordVal E a.1 * (localInter S' Q.1 E D_st : ℤ) +
        ∑ W ∈ T, S.ordVal W a.1 * (localInter S' Q.1 (strictTransform S' S hdom W) D_st : ℤ) := by
    intro Q
    obtain ⟨hQ_Dst, hQ_E⟩ := (finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).mem_toFinset.mp Q.2
    have hP_le_Q : P.1 ≤ Q.1.1 := mapClosedPt_eq_of_onDiv_excDiv S P Q.1 hQ_E ▸ mapClosedPt_le hdom Q.1
    let aQ : Q.1.1 := ⟨a.1, hP_le_Q a.2⟩
    have haQ0 : aQ ≠ 0 := fun h => ha1 (congr_arg Subtype.val h)
    have haQ_ord : S'.ordVal D_st aQ.1 = 0 := by
      rw [ordVal_congr_subalg (strictTransform_val S' S hdom D_j)]; exact ha_ord
    have hT' : ∀ W' : S'.toProjModel.PrimeDiv, Q.1.onDiv W' → S'.ordVal W' aQ.1 ≠ 0 → W' ∈ T' := by
      intro W' hQW' hord
      by_cases hWE : W' = E
      · subst hWE; exact Finset.mem_insert_self _ _
      · obtain ⟨W, rfl⟩ := exists_strictTransform_preimage_of_ne_excDiv S P hWE
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
        · rw [(S.principalDiv_finite_support ha1).mem_toFinset]
          rwa [ordVal_congr_subalg (strictTransform_val S' S hdom W)] at hord
        · change P.1 ≤ W.1; rw [← strictTransform_val S' S hdom W]; exact hP_le_Q.trans hQW'
    rw [localInterLength_eq_sum_ordVal S' Q.1 D_st hQ_Dst haQ0 haQ_ord T' hT']
    have hE_not_im : E ∉ T.image (strictTransform S' S hdom) := by
      intro hmem; obtain ⟨W, _, hEq⟩ := Finset.mem_image.mp hmem
      exact (strictTransform_ne_excDiv S P W) hEq
    rw [Finset.sum_insert hE_not_im, Finset.sum_image (fun W₁ _ W₂ _ h => strictTransform_injective S' S hdom h)]
    congr 1
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [ordVal_congr_subalg (strictTransform_val S' S hdom W)]
  -- Express `S'.ordVal E a.1 = multAt P.1 a = ∑ W ∈ T, S.ordVal W a.1 * multAt P.1 (localEq S P W)`!
  have hordE_eq : S'.ordVal E a.1 = ∑ W ∈ T, S.ordVal W a.1 * (multAt P.1 (localEq S P W) : ℤ) := by
    rw [ordVal_excDiv_eq_multAt S P ha0]
    obtain ⟨u, hu⟩ := eq_unit_mul_prod_localEq S P ha0
    -- Compute `multAt P.1 a` using multiplicativity `ordVal E (x * y) = ordVal E x + ordVal E y`!
    have h1 : S'.ordVal E a.1 = S'.ordVal E (u : P.1).1 +
        ∑ W ∈ T, (S.ordVal W a.1).toNat * S'.ordVal E (localEq S P W).1 := by
      have hprod_ne : ∀ s : Finset S.toProjModel.PrimeDiv,
          (∏ W ∈ s, (localEq S P W).1 ^ (S.ordVal W a.1).toNat) ≠ 0 := fun s =>
        Finset.prod_ne_zero_iff.mpr fun W _ => pow_ne_zero _ (fun h => localEq_ne_zero S P W (Subtype.ext h))
      have hu_ne : (u : P.1).1 ≠ 0 := fun h0 => by
        have h1' : (u : P.1) * (u⁻¹ : P.1ˣ).1 = 1 := Units.mul_inv u
        have h2 := congr_arg Subtype.val h1'; rw [Subalgebra.coe_mul, h0, zero_mul] at h2; exact zero_ne_one h2
      have hcoe : a.1 = (u : P.1).1 * ∏ W ∈ T, (localEq S P W).1 ^ (S.ordVal W a.1).toNat := by
        have h := congr_arg Subtype.val hu
        simpa [T, Subalgebra.coe_mul, Subalgebra.coe_prod, Subalgebra.coe_pow] using h
      conv_lhs => rw [hcoe]
      rw [ordVal_mul S' E hu_ne (hprod_ne T)]
      congr 1
      have hsum_prod : ∀ s : Finset S.toProjModel.PrimeDiv,
          S'.ordVal E (∏ W ∈ s, (localEq S P W).1 ^ (S.ordVal W a.1).toNat) =
            ∑ W ∈ s, (S.ordVal W a.1).toNat * S'.ordVal E (localEq S P W).1 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [ordVal_one]
        | insert W s hWs ih =>
          rw [Finset.prod_insert hWs, Finset.sum_insert hWs,
            ordVal_mul S' E (pow_ne_zero _ (fun h => localEq_ne_zero S P W (Subtype.ext h))) (hprod_ne s),
            ordVal_pow S' E (fun h => localEq_ne_zero S P W (Subtype.ext h)), ih]
      exact hsum_prod T
    have hu_ord0 : S'.ordVal E (u : P.1).1 = 0 := by
      rw [ordVal_excDiv_eq_multAt S P (by intro h0; have := u.mul_inv; rw [h0, zero_mul] at this; exact zero_ne_one this),
        (multAt_eq_zero_iff_isUnit (by intro h0; have := u.mul_inv; rw [h0, zero_mul] at this; exact zero_ne_one this)).mpr u.isUnit]
      rfl
    rw [ordVal_excDiv_eq_multAt S P ha0] at h1
    rw [h1, hu_ord0, zero_add]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [ordVal_excDiv_eq_multAt S P (localEq_ne_zero S P W), Int.toNat_of_nonneg (hT_ord_nn W hW)]
  -- Sum `hQ_expand` over `Q ∈ overP.attach` and watch `mult_P(W) * mult_P(D_j)` cancel!
  rw [Finset.sum_congr rfl (fun Q _ => hQ_expand Q), Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hsum_E : ∑ Q ∈ overP.attach, (localInter S' Q.1 E D_st : ℤ) = (multAt P.1 (localEq S P D_j) : ℤ) := by
    have h1 := inter_strictTransform_excDiv S P D_j
    rw [inter_single_single S' D_st E, one_mul, one_mul, primeInter_of_ne S' (strictTransform_ne_excDiv S P D_j)] at h1
    rw [← h1]
    unfold primeInterDistinct; rw [dite_eq_right (strictTransform_ne_excDiv S P D_j), Nat.cast_sum, ← Finset.sum_attach overP]
    refine Finset.sum_congr rfl fun Q _ => by rw [localInter_comm]
  rw [hsum_E, hordE_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [localInterLength_eq_sum_ordVal S P D_j hPD ha0 ha_ord T (fun W hPW hne =>
    Finset.mem_filter.mpr ⟨(S.principalDiv_finite_support ha1).mem_toFinset.mpr hne, hPW⟩)]
  refine Finset.sum_congr rfl fun W hW => ?_
  have hWD : W ≠ D_j := fun hEq => hD_not_T (hEq ▸ hW)
  have hdrop := sum_localInter_strictTransform_over_pt S P hWD
  have hsum_W : ∑ Q ∈ overP.attach, (localInter S' Q.1 (strictTransform S' S hdom W) D_st : ℤ) =
      (localInter S P W D_j : ℤ) - (multAt P.1 (localEq S P W) : ℤ) * (multAt P.1 (localEq S P D_j) : ℤ) := by
    have hne' : strictTransform S' S hdom W ≠ strictTransform S' S hdom D_j :=
      fun h => hWD (strictTransform_injective S' S hdom h)
    have hsub : ((finite_common_closedPt S' hne').toFinset).filter
        (fun Q => Q.onDiv E) ⊆ overP := fun Q hQ => by
      obtain ⟨hQ_WD, hQ_E⟩ := Finset.mem_filter.mp hQ
      have hQ_D := ((finite_common_closedPt S' hne').mem_toFinset.mp hQ_WD).2
      exact (finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).mem_toFinset.mpr ⟨hQ_D, hQ_E⟩
    have hsum_nat : ∑ Q ∈ overP, localInter S' Q (strictTransform S' S hdom W) D_st =
        ∑ Q ∈ ((finite_common_closedPt S' hne').toFinset).filter
          (fun Q => Q.onDiv E), localInter S' Q (strictTransform S' S hdom W) D_st := by
      symm; refine Finset.sum_subset hsub fun Q hQ hnot => ?_
      obtain ⟨hQ_D, hQ_E⟩ := (finite_common_closedPt S' (strictTransform_ne_excDiv S P D_j)).mem_toFinset.mp hQ
      have hnotW : ¬ Q.onDiv (strictTransform S' S hdom W) := fun hQW =>
        hnot (Finset.mem_filter.mpr ⟨(finite_common_closedPt S' hne').mem_toFinset.mpr ⟨hQW, hQ_D⟩, hQ_E⟩)
      exact localInter_eq_zero_of_not_onDiv_left S' Q hnotW D_st
    have hcast_eq : (∑ x ∈ overP.attach, (localInter S' x.1 (strictTransform S' S hdom W) D_st : ℤ)) =
        ((∑ Q ∈ overP, localInter S' Q (strictTransform S' S hdom W) D_st : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; exact Finset.sum_attach overP (fun Q => (localInter S' Q (strictTransform S' S hdom W) D_st : ℤ))
    rw [hcast_eq, hsum_nat, Nat.cast_sum]
    have hdropZ : (∑ Q ∈ ((finite_common_closedPt S' (fun h => hWD (strictTransform_injective S' S hdom h))).toFinset).filter
        (fun Q => Q.onDiv E), (localInter S' Q (strictTransform S' S hdom W) D_st : ℤ)) +
        (multAt P.1 (localEq S P W) : ℤ) * (multAt P.1 (localEq S P D_j) : ℤ) = (localInter S P W D_j : ℤ) := by
      exact_mod_cast hdrop
    linarith
  rw [← Finset.mul_sum, hsum_W]; ring

/-- **Blowup Adjunction Defect** `Δ_glob(S, D_j) := (K_S + D_j) · D_j - (2 g(L_j) - 2)` relative to
any separating curve basis on `L_j = ResidueField D_j.1`. -/
def adjunctionDefect (S : SmoothProjSurface C K) (D_j : S.toProjModel.PrimeDiv)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)] : ℤ :=
  inter S (canonicalDiv S + Finsupp.single D_j 1) (Finsupp.single D_j 1) -
    (2 * (CurveRR7000.genus C (IsLocalRing.ResidueField D_j.1) : ℤ) - 2)

/-- `adjunctionDefect S D_j ≥ 0` for EVERY prime divisor `D_j` on `S` (smooth OR singular!),
proved by induction on `totalDelta S D_j` via `blowup_adjunction_drop` and
`smooth_adjunction_eq_two_genus_sub_two`! -/
theorem adjunctionDefect_nonneg (S : SmoothProjSurface C K) (D_j : S.toProjModel.PrimeDiv)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)] :
    0 ≤ adjunctionDefect S D_j := by
  let L := IsLocalRing.ResidueField D_j.1
  suffices ∀ (n : ℕ) (S' : SmoothProjSurface C K) (D' : S'.toProjModel.PrimeDiv),
      D'.1 = D_j.1 → totalDelta S' D' ≤ n →
      2 * (CurveRR7000.genus C L : ℤ) - 2 ≤
        inter S' (canonicalDiv S' + Finsupp.single D' 1) (Finsupp.single D' 1) by
    have h := this (totalDelta S D_j) S D_j rfl le_rfl
    dsimp only [L] at h
    unfold adjunctionDefect; omega
  intro n
  induction n with
  | zero =>
    intro S' D' hEq h0
    have hsm : IsSmoothCurve S' D' := fun P hP => by
      apply multAt_eq_one_of_deltaLocal_eq_zero S' D' P hP
      by_contra hd_ne0
      have hmem : P ∈ (finite_singular_pts S' D').toFinset :=
        (finite_singular_pts S' D').mem_toFinset.mpr ⟨hP, hd_ne0⟩
      have hle : deltaLocal S' D' P hP ≤ totalDelta S' D' := by
        unfold totalDelta
        have hterm := Finset.single_le_sum
          (f := fun Q : S'.toProjModel.ClosedPt => if hQ : Q.onDiv D' then deltaLocal S' D' Q hQ else 0)
          (fun _ _ => Nat.zero_le _) hmem
        rwa [dite_eq_left hP] at hterm
      omega
    -- Transport the `RatFunc C`-algebra structure along `D'.1 = D_j.1`!
    cases D' with
    | mk R' hR' =>
      dsimp only at hEq; subst hEq
      exact le_of_eq (smooth_adjunction_eq_two_genus_sub_two S' ⟨D_j.1, hR'⟩ hsm).symm
  | succ k ih =>
    intro S' D' hEq hle
    by_cases hsm : IsSmoothCurve S' D'
    · cases D' with
      | mk R' hR' =>
        dsimp only at hEq; subst hEq
        exact le_of_eq (smooth_adjunction_eq_two_genus_sub_two S' ⟨D_j.1, hR'⟩ hsm).symm
    · unfold IsSmoothCurve at hsm; push Not at hsm
      obtain ⟨P, hP, hne1⟩ := hsm
      have hpos : 1 ≤ multAt P.1 (localEq S' P D') :=
        (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S' P D')).mpr
          (IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S' P D' hP ▸ (primeDiv_comap_height_one S' P D' hP).1).ne_top
            (Ideal.subset_span rfl))
      have hm2 : 2 ≤ multAt P.1 (localEq S' P D') := by omega
      have hdrop_delta : totalDelta (blowupPoint S' P)
          (strictTransform (blowupPoint S' P) S' (blowupPoint_dominates S' P) D') ≤ k := by
        have := totalDelta_blowup_lt S' D' P hP hm2; omega
      have hih := ih (blowupPoint S' P) _ ((strictTransform_val _ _ _ D').trans hEq) hdrop_delta
      have hdrop_adj := blowup_adjunction_drop S' P D'
      have hm_nn : (0 : ℤ) ≤ (multAt P.1 (localEq S' P D') : ℤ) * ((multAt P.1 (localEq S' P D') : ℤ) - 1) := by
        have : (1 : ℤ) ≤ (multAt P.1 (localEq S' P D') : ℤ) := by exact_mod_cast hpos
        nlinarith
      linarith

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Blowing up preserves `NoBasePt S f` for any `f : K`! -/
lemma noBasePt_blowupPoint (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt) {f : K}
    (hno : NoBasePt S f) :
    NoBasePt (blowupPoint S P) f := fun Q => by
  have hle : (mapClosedPt (blowupPoint_dominates S P) Q).1 ≤ Q.1 := mapClosedPt_le _ Q
  rcases hno (mapClosedPt (blowupPoint_dominates S P) Q) with h1 | h2
  · exact Or.inl (hle h1)
  · exact Or.inr (hle h2)

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Pulling back `poleDiv S f` under `blowupPoint S P` equals `poleDiv (blowupPoint S P) f`
whenever `NoBasePt S f`! -/
lemma poleDiv_blowupPoint_eq_pullbackDiv (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    {f : K} (hf0 : f ≠ 0) (hno : NoBasePt S f) :
    poleDiv (blowupPoint S P) f = pullbackDiv (blowupPoint S P) S (poleDiv S f) := by
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let E := excDiv S P
  ext D'
  by_cases hDE : D' = E
  · subst hDE
    rcases hno P with hfP | hfinvP
    · -- `f ∈ P.1`: `poleDiv S f` does not pass through `P`, and `S'.ordVal E f ≥ 0`!
      have hordE_nn : 0 ≤ S'.ordVal E f := by
        have hP_le_E : P.1 ≤ E.1 := by
          obtain ⟨Q, hQE⟩ := ProjModel.PrimeDiv.exists_closedPt_onDiv S'.toProjModel E
          exact (mapClosedPt_eq_of_onDiv_excDiv S P Q hQE ▸ mapClosedPt_le hdom Q).trans hQE
        exact (dvrOrd_nonneg_iff E.1 hf0).mpr (hP_le_E hfP)
      have hLHS : poleDiv S' f E = 0 := by rw [poleDiv_apply]; omega
      have hRHS : pullbackDiv S' S (poleDiv S f) E = 0 := by
        have hnot : ∀ W ∈ (poleDiv S f).support, ¬ P.onDiv W := fun W hW hPW => by
          have hne := Finsupp.mem_support_iff.mp hW; rw [poleDiv_apply] at hne
          have hnn : 0 ≤ S.ordVal W f := (dvrOrd_nonneg_iff W.1 hf0).mpr (hPW hfP)
          omega
        conv_lhs => rw [← Finsupp.sum_single (poleDiv S f)]
        rw [Finsupp.sum, map_sum, div_finset_sum_apply]
        refine Finset.sum_eq_zero fun W hW => ?_
        rw [show Finsupp.single W (poleDiv S f W) = poleDiv S f W • Finsupp.single W 1 from by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, Finsupp.smul_apply,
          pullbackDiv_single_of_not_onDiv S P (hnot W hW),
          Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S P W).symm, smul_zero]
      rw [hLHS, hRHS]
    · -- `f⁻¹ ∈ P.1`: `zeroDiv S f` does not pass through `P`!
      have hnot : ∀ W ∈ (zeroDiv S f).support, ¬ P.onDiv W := fun W hW hPW => by
        have hne := Finsupp.mem_support_iff.mp hW; rw [zeroDiv_apply] at hne
        have hnn : 0 ≤ S.ordVal W f⁻¹ := (dvrOrd_nonneg_iff W.1 (inv_ne_zero hf0)).mpr (hPW hfinvP)
        rw [ordVal_inv S W hf0] at hnn; omega
      have hzd_pull : pullbackDiv S' S (zeroDiv S f) E = 0 := by
        conv_lhs => rw [← Finsupp.sum_single (zeroDiv S f)]
        rw [Finsupp.sum, map_sum, div_finset_sum_apply]
        refine Finset.sum_eq_zero fun W hW => ?_
        rw [show Finsupp.single W (zeroDiv S f W) = zeroDiv S f W • Finsupp.single W 1 from by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, Finsupp.smul_apply,
          pullbackDiv_single_of_not_onDiv S P (hnot W hW),
          Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S P W).symm, smul_zero]
      have hordE_le : S'.ordVal E f ≤ 0 := by
        have hP_le_E : P.1 ≤ E.1 := by
          obtain ⟨Q, hQE⟩ := ProjModel.PrimeDiv.exists_closedPt_onDiv S'.toProjModel E
          exact (mapClosedPt_eq_of_onDiv_excDiv S P Q hQE ▸ mapClosedPt_le hdom Q).trans hQE
        have hnn : 0 ≤ S'.ordVal E f⁻¹ := (dvrOrd_nonneg_iff E.1 (inv_ne_zero hf0)).mpr (hP_le_E hfinvP)
        rw [ordVal_inv S' E hf0] at hnn; omega
      have hprin := principalDiv_eq_zeroDiv_sub_poleDiv S hf0
      have hpull_prin := pullbackDiv_principalDiv S' S f
      have h1 : pullbackDiv S' S (poleDiv S f) E = - S'.ordVal E f := by
        have hsub : poleDiv S f = zeroDiv S f - S.principalDiv f := by rw [hprin]; abel
        rw [hsub, map_sub, Finsupp.sub_apply, hzd_pull, hpull_prin, S'.principalDiv_apply hf0]; ring
      rw [h1, poleDiv_apply]; change max 0 (-S'.ordVal E f) = -S'.ordVal E f; omega
  · obtain ⟨D, rfl⟩ := exists_strictTransform_preimage_of_ne_excDiv S P hDE
    rw [pullbackDiv_apply_strictTransform S P (poleDiv S f) D, poleDiv_apply, poleDiv_apply,
      ordVal_congr_subalg (strictTransform_val S' S hdom D)]

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Helper: under any single blowup `S' = blowupPoint S P`, if `NoBasePt S f`, then
`poleDiv S' f · D_st = poleDiv S f · D`. -/
lemma inter_poleDiv_strictTransform_eq (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    {f : K} (hf0 : f ≠ 0) (hno : NoBasePt S f) (D : S.toProjModel.PrimeDiv) :
    inter (blowupPoint S P) (poleDiv (blowupPoint S P) f)
      (Finsupp.single (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D) 1) =
    inter S (poleDiv S f) (Finsupp.single D 1) := by
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  rw [poleDiv_blowupPoint_eq_pullbackDiv S P hf0 hno]
  have hst : Finsupp.single (strictTransform S' S hdom D) 1 =
      pullbackDiv S' S (Finsupp.single D 1) - (multAt P.1 (localEq S P D) : ℤ) • Finsupp.single (excDiv S P) 1 := by
    rw [blowupPoint_pullback_prime S P D]; abel
  rw [hst, map_sub, map_zsmul, inter_pullback S P, inter_pullback_excDiv S P, smul_zero, sub_zero]

/-- **Multi-Blowup Local-Intersection Pushforward to Smooth Curve**:
Any prime divisor `D_j` on `S` (`NoBasePt S z0`) admits a smooth resolution `S' → S` (by iterated
point blowups) preserving `NoBasePt S z0`, `B · D_st = B · D_j`, `(K_{S'} + D_st) · D_st ≤ (K_S + D_j) · D_j`,
and such that at EVERY closed point `P ∈ D_j` and EVERY nonzero `a ∈ P.1` (`ord_{D_j}(a) = 0`),
the finite set `overP` of closed points `Q ∈ D_st` mapping to `P` satisfies
`∑ Q ∈ overP, localInterLength Q.1 a (localEq S' Q D_st) = localInterLength P.1 a (localEq S P D_j)`! -/
theorem exists_smooth_res_preserving_localInter (S : SmoothProjSurface C K)
    (D_j : S.toProjModel.PrimeDiv) (hnoZ : NoBasePt S (zk C K)) :
    ∃ (S' : SmoothProjSurface C K) (hdom : Dominates S'.toProjModel S.toProjModel),
      let D_st := strictTransform S' S hdom D_j
      IsSmoothCurve S' D_st ∧
      NoBasePt S' (zk C K) ∧
      inter S' (poleDivZ S') (Finsupp.single D_st 1) = inter S (poleDivZ S) (Finsupp.single D_j 1) ∧
      inter S' (canonicalDiv S' + Finsupp.single D_st 1) (Finsupp.single D_st 1) ≤
        inter S (canonicalDiv S + Finsupp.single D_j 1) (Finsupp.single D_j 1) ∧
      (∀ (P : S.toProjModel.ClosedPt) (_hPD : P.onDiv D_j),
        ∃ (overP : Finset {Q : S'.toProjModel.ClosedPt // Q.onDiv D_st ∧ mapClosedPt hdom Q = P}),
          (∀ (Q : S'.toProjModel.ClosedPt) (hQ : Q.onDiv D_st ∧ mapClosedPt hdom Q = P), ⟨Q, hQ⟩ ∈ overP) ∧
          (∀ (a : P.1), a ≠ 0 → S.ordVal D_j a.1 = 0 →
            ∑ Q ∈ overP,
              (LocalSurface2D7000.localInterLength Q.1.1
                ⟨a.1, (Q.2.2 ▸ mapClosedPt_le hdom Q.1) a.2⟩
                (localEq S' Q.1 D_st) : ℤ) =
              (LocalSurface2D7000.localInterLength P.1 a (localEq S P D_j) : ℤ))) := by
  suffices ∀ (n : ℕ) (S : SmoothProjSurface C K) (D_j : S.toProjModel.PrimeDiv),
      totalDelta S D_j ≤ n → NoBasePt S (zk C K) →
      ∃ (S' : SmoothProjSurface C K) (hdom : Dominates S'.toProjModel S.toProjModel),
        let D_st := strictTransform S' S hdom D_j
        IsSmoothCurve S' D_st ∧
        NoBasePt S' (zk C K) ∧
        inter S' (poleDivZ S') (Finsupp.single D_st 1) = inter S (poleDivZ S) (Finsupp.single D_j 1) ∧
        inter S' (canonicalDiv S' + Finsupp.single D_st 1) (Finsupp.single D_st 1) ≤
          inter S (canonicalDiv S + Finsupp.single D_j 1) (Finsupp.single D_j 1) ∧
        (∀ (P : S.toProjModel.ClosedPt) (_hPD : P.onDiv D_j),
          ∃ (overP : Finset {Q : S'.toProjModel.ClosedPt // Q.onDiv D_st ∧ mapClosedPt hdom Q = P}),
            (∀ (Q : S'.toProjModel.ClosedPt) (hQ : Q.onDiv D_st ∧ mapClosedPt hdom Q = P), ⟨Q, hQ⟩ ∈ overP) ∧
            (∀ (a : P.1), a ≠ 0 → S.ordVal D_j a.1 = 0 →
              ∑ Q ∈ overP,
                (LocalSurface2D7000.localInterLength Q.1.1
                  ⟨a.1, (Q.2.2 ▸ mapClosedPt_le hdom Q.1) a.2⟩
                  (localEq S' Q.1 D_st) : ℤ) =
                (LocalSurface2D7000.localInterLength P.1 a (localEq S P D_j) : ℤ))) by
    exact this (totalDelta S D_j) S D_j le_rfl hnoZ
  -- Base helper when `IsSmoothCurve S D_j`: use `S' = S, hdom = refl`!
  have hbase : ∀ (S : SmoothProjSurface C K) (D_j : S.toProjModel.PrimeDiv),
      IsSmoothCurve S D_j → NoBasePt S (zk C K) →
      ∃ (S' : SmoothProjSurface C K) (hdom : Dominates S'.toProjModel S.toProjModel),
        let D_st := strictTransform S' S hdom D_j
        IsSmoothCurve S' D_st ∧ NoBasePt S' (zk C K) ∧
        inter S' (poleDivZ S') (Finsupp.single D_st 1) = inter S (poleDivZ S) (Finsupp.single D_j 1) ∧
        inter S' (canonicalDiv S' + Finsupp.single D_st 1) (Finsupp.single D_st 1) ≤
          inter S (canonicalDiv S + Finsupp.single D_j 1) (Finsupp.single D_j 1) ∧
        (∀ (P : S.toProjModel.ClosedPt) (_hPD : P.onDiv D_j),
          ∃ (overP : Finset {Q : S'.toProjModel.ClosedPt // Q.onDiv D_st ∧ mapClosedPt hdom Q = P}),
            (∀ (Q : S'.toProjModel.ClosedPt) (hQ : Q.onDiv D_st ∧ mapClosedPt hdom Q = P), ⟨Q, hQ⟩ ∈ overP) ∧
            (∀ (a : P.1), a ≠ 0 → S.ordVal D_j a.1 = 0 →
              ∑ Q ∈ overP,
                (LocalSurface2D7000.localInterLength Q.1.1
                  ⟨a.1, (Q.2.2 ▸ mapClosedPt_le hdom Q.1) a.2⟩
                  (localEq S' Q.1 D_st) : ℤ) =
                (LocalSurface2D7000.localInterLength P.1 a (localEq S P D_j) : ℤ))) := by
    intro S D_j hsm hnoZ
    have hst_eq : strictTransform S S (Dominates.refl S.toProjModel) D_j = D_j :=
      Subtype.ext (strictTransform_val S S (Dominates.refl S.toProjModel) D_j)
    refine ⟨S, Dominates.refl S.toProjModel, ?_, hnoZ, by rw [hst_eq], by rw [hst_eq], ?_⟩
    · rwa [hst_eq]
    · intro P hPD
      have hmap_self : mapClosedPt (Dominates.refl S.toProjModel) P = P :=
        mapClosedPt_eq_of_le (Dominates.refl S.toProjModel) le_rfl
      refine ⟨{⟨P, hst_eq.symm ▸ hPD, hmap_self⟩}, ?_, ?_⟩
      · intro Q ⟨hQD, hmapQ⟩
        have hQP : Q = P := by
          have h1 : mapClosedPt (Dominates.refl S.toProjModel) Q = Q :=
            mapClosedPt_eq_of_le (Dominates.refl S.toProjModel) le_rfl
          exact h1.symm.trans hmapQ
        subst hQP; exact Finset.mem_singleton_self _
      · intro a _ _
        rw [Finset.sum_singleton]
        exact congr_arg (fun D => (LocalSurface2D7000.localInterLength P.1 a (localEq S P D) : ℤ)) hst_eq
  intro n
  induction n with
  | zero =>
    intro S D_j h0 hnoZ
    have hsm : IsSmoothCurve S D_j := fun P hP => by
      apply multAt_eq_one_of_deltaLocal_eq_zero S D_j P hP
      by_contra hd_ne0
      have hmem : P ∈ (finite_singular_pts S D_j).toFinset :=
        (finite_singular_pts S D_j).mem_toFinset.mpr ⟨hP, hd_ne0⟩
      have hle : deltaLocal S D_j P hP ≤ totalDelta S D_j := by
        unfold totalDelta
        have hterm := Finset.single_le_sum
          (f := fun Q : S.toProjModel.ClosedPt => if hQ : Q.onDiv D_j then deltaLocal S D_j Q hQ else 0)
          (fun _ _ => Nat.zero_le _) hmem
        rwa [dite_eq_left hP] at hterm
      omega
    exact hbase S D_j hsm hnoZ
  | succ k ih =>
    intro S D_j hle hnoZ
    by_cases hsm : IsSmoothCurve S D_j
    · exact hbase S D_j hsm hnoZ
    · unfold IsSmoothCurve at hsm; push Not at hsm
      obtain ⟨P₀, hP₀, hne1⟩ := hsm
      have hpos : 1 ≤ multAt P₀.1 (localEq S P₀ D_j) :=
        (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S P₀ D_j)).mpr
          (IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P₀ D_j hP₀ ▸ (primeDiv_comap_height_one S P₀ D_j hP₀).1).ne_top
            (Ideal.subset_span rfl))
      have hm2 : 2 ≤ multAt P₀.1 (localEq S P₀ D_j) := by omega
      let S₁ := blowupPoint S P₀
      let hdom₁ := blowupPoint_dominates S P₀
      let D₁ := strictTransform S₁ S hdom₁ D_j
      have hdrop_delta : totalDelta S₁ D₁ ≤ k := by
        dsimp only [S₁, hdom₁, D₁]; have := totalDelta_blowup_lt S D_j P₀ hP₀ hm2; omega
      have hnoZ₁ : NoBasePt S₁ (zk C K) := noBasePt_blowupPoint S P₀ hnoZ
      obtain ⟨S', hdom₂, hsm', hnoZ', hB', hadj', hover₂⟩ := ih S₁ D₁ hdrop_delta hnoZ₁
      let hdom : Dominates S'.toProjModel S.toProjModel := Dominates.trans hdom₂ hdom₁
      have hD_eq : strictTransform S' S hdom D_j = strictTransform S' S₁ hdom₂ D₁ :=
        Subtype.ext ((strictTransform_val S' S hdom D_j).trans
          ((strictTransform_val S₁ S hdom₁ D_j).symm.trans (strictTransform_val S' S₁ hdom₂ D₁).symm))
      have hmap_comp : ∀ Q : S'.toProjModel.ClosedPt,
          mapClosedPt hdom Q = mapClosedPt hdom₁ (mapClosedPt hdom₂ Q) := fun Q =>
        mapClosedPt_eq_of_le hdom ((mapClosedPt_le hdom₁ _).trans (mapClosedPt_le hdom₂ Q))
      refine ⟨S', hdom, hD_eq ▸ hsm', hnoZ', ?_, ?_, ?_⟩
      · rw [hD_eq, hB', ← poleDiv_z0_eq S₁, ← poleDiv_z0_eq S]
        exact inter_poleDiv_strictTransform_eq S P₀ zk_ne_zero hnoZ D_j
      · rw [hD_eq]
        have hdrop := blowup_adjunction_drop S P₀ D_j
        have hm_nn : (0 : ℤ) ≤ (multAt P₀.1 (localEq S P₀ D_j) : ℤ) * ((multAt P₀.1 (localEq S P₀ D_j) : ℤ) - 1) := by
          have : (1 : ℤ) ≤ (multAt P₀.1 (localEq S P₀ D_j) : ℤ) := by exact_mod_cast hpos
          nlinarith
        linarith
      · intro P hPD
        by_cases hPP₀ : P = P₀
        · subst P
          let over₁ := (finite_common_closedPt S₁ (strictTransform_ne_excDiv S P₀ D_j)).toFinset
          have hstep2 : ∀ R : {R // R ∈ over₁},
              ∃ overR : Finset {Q : S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S₁ hdom₂ D₁) ∧ mapClosedPt hdom₂ Q = R.1},
                (∀ (Q : S'.toProjModel.ClosedPt) (hQ : Q.onDiv (strictTransform S' S₁ hdom₂ D₁) ∧ mapClosedPt hdom₂ Q = R.1), ⟨Q, hQ⟩ ∈ overR) ∧
                (∀ (a : R.1.1), a ≠ 0 → S₁.ordVal D₁ a.1 = 0 →
                  ∑ Q ∈ overR, (LocalSurface2D7000.localInterLength Q.1.1
                    ⟨a.1, (Q.2.2 ▸ mapClosedPt_le hdom₂ Q.1) a.2⟩
                    (localEq S' Q.1 (strictTransform S' S₁ hdom₂ D₁)) : ℤ) =
                  (LocalSurface2D7000.localInterLength R.1.1 a (localEq S₁ R.1 D₁) : ℤ)) := fun R =>
            hover₂ R.1 ((finite_common_closedPt S₁ (strictTransform_ne_excDiv S P₀ D_j)).mem_toFinset.mp R.2).1
          let liftQ : ∀ R : {R // R ∈ over₁},
              {Q : S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S₁ hdom₂ D₁) ∧ mapClosedPt hdom₂ Q = R.1} →
              {Q : S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S hdom D_j) ∧ mapClosedPt hdom Q = P₀} :=
            fun R Q => ⟨Q.1, hD_eq.symm ▸ Q.2.1, by
              rw [hmap_comp, Q.2.2]
              exact mapClosedPt_eq_of_onDiv_excDiv S P₀ R.1
                ((finite_common_closedPt S₁ (strictTransform_ne_excDiv S P₀ D_j)).mem_toFinset.mp R.2).2⟩
          let overP : Finset {Q : S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S hdom D_j) ∧ mapClosedPt hdom Q = P₀} :=
            over₁.attach.biUnion fun R => ((hstep2 R).choose).image (liftQ R)
          refine ⟨overP, ?_, ?_⟩
          · intro Q ⟨hQD', hQmap⟩
            let R := mapClosedPt hdom₂ Q
            have hR_map : mapClosedPt hdom₁ R = P₀ := (hmap_comp Q).symm.trans hQmap
            have hR_D₁ : R.onDiv D₁ := by
              change R.1 ≤ D₁.1; rw [← strictTransform_val S' S₁ hdom₂ D₁]
              exact (mapClosedPt_le hdom₂ Q).trans (hD_eq ▸ hQD')
            have hR_E : R.onDiv (excDiv S P₀) := by
              have hP_le : P₀.1 ≤ R.1 := hR_map ▸ mapClosedPt_le hdom₁ R
              have hdomPR : ProjModel.IsDominatedBy P₀.1 R.1 := ProjModel.ClosedPt.isDominatedBy_of_closedPt P₀ R hP_le
              obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P₀.1)
              obtain ⟨j, m', hm', hR_eq⟩ := R.2
              have hj_le : (blowupPointModel S P₀).affineChart j ≤ R.1 :=
                hR_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P₀).affineChart j) m' hm'.isPrime
              obtain ⟨_, hR_loc⟩ := R.eq_locSubalgebra_of_le j hj_le
              rcases blowupPointModel_over_P_eq_chart_loc S P₀ hmax R.1 hdomPR j hj_le hR_loc with
                ⟨_, hu_in, hEq⟩ | ⟨_, hv_in, hEq⟩
              · change R.1 ≤ (excDiv S P₀).1; rw [excDiv_val_eq_excDVR S P₀ hmax, hEq]
                rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs ((Ideal.span_singleton_le_iff_mem _).mpr hu_in h), rfl⟩
              · have hmax' : maximalIdeal P₀.1 = Ideal.span ({v, u} : Set P₀.1) := by rw [hmax, Set.pair_comm]
                change R.1 ≤ (excDiv S P₀).1; rw [excDiv_val_eq_excDVR S P₀ hmax', hEq]
                rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs ((Ideal.span_singleton_le_iff_mem _).mpr hv_in h), rfl⟩
            have hR_mem : R ∈ over₁ := (finite_common_closedPt S₁ (strictTransform_ne_excDiv S P₀ D_j)).mem_toFinset.mpr ⟨hR_D₁, hR_E⟩
            refine Finset.mem_biUnion.mpr ⟨⟨R, hR_mem⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ?_⟩
            exact ⟨⟨Q, hD_eq ▸ hQD', rfl⟩, (hstep2 ⟨R, hR_mem⟩).choose_spec.1 Q ⟨hD_eq ▸ hQD', rfl⟩, Subtype.ext rfl⟩
          · intro a ha0 ha_ord
            have hdisj : (over₁.attach : Set {R // R ∈ over₁}).PairwiseDisjoint (fun R => ((hstep2 R).choose).image (liftQ R)) := by
              intro R₁ _ R₂ _ hne
              change Disjoint (((hstep2 R₁).choose).image (liftQ R₁)) (((hstep2 R₂).choose).image (liftQ R₂))
              rw [Finset.disjoint_left]
              intro Q hQ₁ hQ₂
              obtain ⟨Q₁, _, hEq₁⟩ := Finset.mem_image.mp hQ₁
              obtain ⟨Q₂, _, hEq₂⟩ := Finset.mem_image.mp hQ₂
              have hQ12 : Q₁.1 = Q₂.1 := (congr_arg (fun x => x.1) hEq₁).trans (congr_arg (fun x => x.1) hEq₂).symm
              apply hne; apply Subtype.ext
              exact Q₁.2.2.symm.trans ((congr_arg (mapClosedPt hdom₂) hQ12).trans Q₂.2.2)
            rw [Finset.sum_biUnion hdisj]
            have hstep1 := sum_localInterLength_blowupPoint S P₀ D_j hPD ha0 ha_ord
            rw [← hstep1]
            refine Finset.sum_congr rfl fun R _ => ?_
            have hinj : Function.Injective (liftQ R) := fun Q₁ Q₂ h => Subtype.ext (congr_arg (fun x => x.1) h)
            rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
            let aR : R.1.1 := ⟨a.1, (mapClosedPt_eq_of_onDiv_excDiv S P₀ R.1
              ((finite_common_closedPt S₁ (strictTransform_ne_excDiv S P₀ D_j)).mem_toFinset.mp R.2).2 ▸
                mapClosedPt_le hdom₁ R.1) a.2⟩
            have haR0 : aR ≠ 0 := fun h => ha0 (Subtype.ext (congr_arg (fun x => x.1) h))
            have haR_ord : S₁.ordVal D₁ aR.1 = 0 := by
              rw [ordVal_congr_subalg (strictTransform_val S₁ S hdom₁ D_j)]; exact ha_ord
            have h2 := (hstep2 R).choose_spec.2 aR haR0 haR_ord
            rw [← h2]
            refine Finset.sum_congr rfl fun Q _ => ?_
            dsimp only [liftQ]; congr 1
            exact congr_arg (LocalSurface2D7000.localInterLength Q.1.1 _) (by rw [hD_eq])
        · -- `P ≠ P₀`: unique preimage `R₀` on `S₁` with `R₀.1 = P.1`!
          obtain ⟨R₀, hR₀_eq⟩ := (blowupPoint_iso_off_pt S P₀ P hPP₀).2
          have hR₀_map : mapClosedPt hdom₁ R₀ = P := mapClosedPt_eq_of_le hdom₁ (hR₀_eq ▸ le_rfl)
          have hR₀_D₁ : R₀.onDiv D₁ := by
            change R₀.1 ≤ D₁.1; rw [hR₀_eq, strictTransform_val S₁ S hdom₁ D_j]; exact hPD
          obtain ⟨overR, hoverR_all, hoverR_sum⟩ := hover₂ R₀ hR₀_D₁
          let liftQ : {Q : S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S₁ hdom₂ D₁) ∧ mapClosedPt hdom₂ Q = R₀} →
              {Q : S'.toProjModel.ClosedPt // Q.onDiv (strictTransform S' S hdom D_j) ∧ mapClosedPt hdom Q = P} :=
            fun Q => ⟨Q.1, hD_eq.symm ▸ Q.2.1, by rw [hmap_comp, Q.2.2, hR₀_map]⟩
          refine ⟨overR.image liftQ, ?_, ?_⟩
          · intro Q ⟨hQD', hQmap⟩
            have hR_eq : mapClosedPt hdom₂ Q = R₀ := by
              have hmap1 : mapClosedPt hdom₁ (mapClosedPt hdom₂ Q) = P := (hmap_comp Q).symm.trans hQmap
              have h1 := (blowupPoint_iso_off_pt S P₀ P hPP₀).1 (mapClosedPt hdom₂ Q) (hmap1 ▸ mapClosedPt_le hdom₁ _)
              exact Subtype.ext (h1.trans hR₀_eq.symm)
            exact Finset.mem_image.mpr ⟨⟨Q, hD_eq ▸ hQD', hR_eq⟩, hoverR_all Q ⟨hD_eq ▸ hQD', hR_eq⟩, Subtype.ext rfl⟩
          · intro a ha0 ha_ord
            have hinj : Function.Injective liftQ := fun Q₁ Q₂ h => Subtype.ext (congr_arg (fun x => x.1) h)
            rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
            let aR : R₀.1 := ⟨a.1, hR₀_eq.symm ▸ a.2⟩
            have haR0 : aR ≠ 0 := fun h => ha0 (Subtype.ext (show a.1 = 0 from congr_arg Subtype.val h))
            have haR_ord : S₁.ordVal D₁ aR.1 = 0 := by
              rw [ordVal_congr_subalg (strictTransform_val S₁ S hdom₁ D_j)]; exact ha_ord
            have h2 := hoverR_sum aR haR0 haR_ord
            have hlen_eq : LocalSurface2D7000.localInterLength R₀.1 aR (localEq S₁ R₀ D₁) =
                LocalSurface2D7000.localInterLength P.1 a (localEq S P D_j) := by
              have hlen_congr : ∀ (A B : Subalgebra C K) (hAB : A = B) (I₁ : Ideal A) (I₂ : Ideal B),
                  (∀ x : K, (∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ I₁) ↔ (∃ h : x ∈ B, (⟨x, h⟩ : B) ∈ I₂)) →
                  Module.length A (A ⧸ I₁) = Module.length B (B ⧸ I₂) := by
                intro A B hAB; subst hAB; intro I₁ I₂ hiff
                have hI : I₁ = I₂ := by
                  ext ⟨x, hx⟩; constructor
                  · intro h1; obtain ⟨_, h2⟩ := (hiff x).mp ⟨hx, h1⟩; exact h2
                  · intro h2; obtain ⟨_, h1⟩ := (hiff x).mpr ⟨hx, h2⟩; exact h1
                rw [hI]
              unfold LocalSurface2D7000.localInterLength
              apply congr_arg ENat.toNat
              apply hlen_congr R₀.1 P.1 hR₀_eq
              have hD1 : D₁.1 = D_j.1 := strictTransform_val S₁ S hdom₁ D_j
              have hmem_D_iff : ∀ x : K, (∃ h : x ∈ R₀.1, (⟨x, h⟩ : R₀.1) ∈ Ideal.span ({localEq S₁ R₀ D₁} : Set R₀.1)) ↔
                  (∃ h : x ∈ P.1, (⟨x, h⟩ : P.1) ∈ Ideal.span ({localEq S P D_j} : Set P.1)) := by
                intro x
                rw [← localEq_span_of_onDiv S₁ R₀ D₁ hR₀_D₁, ← localEq_span_of_onDiv S P D_j hPD]
                have h_m_iff : ∀ (A B : Subalgebra C K) [IsLocalRing A] [IsLocalRing B] (hAB : A = B) (y : K),
                    (∃ h : y ∈ A, (⟨y, h⟩ : A) ∈ maximalIdeal A) ↔ (∃ h : y ∈ B, (⟨y, h⟩ : B) ∈ maximalIdeal B) := by
                  intro A B _ _ hAB; subst hAB; intro y; rfl
                constructor
                · rintro ⟨hxR, hxm⟩
                  refine ⟨hR₀_eq ▸ hxR, ?_⟩
                  obtain ⟨_, hm⟩ := (h_m_iff D₁.1 D_j.1 hD1 x).mp ⟨hR₀_D₁ hxR, hxm⟩
                  exact hm
                · rintro ⟨hxP, hxm⟩
                  refine ⟨hR₀_eq.symm ▸ hxP, ?_⟩
                  obtain ⟨_, hm⟩ := (h_m_iff D₁.1 D_j.1 hD1 x).mpr ⟨hPD hxP, hxm⟩
                  exact hm
              intro x
              rw [PointBlowup7000.span_pair_eq_sup, PointBlowup7000.span_pair_eq_sup]
              constructor
              · rintro ⟨hxR, hmem⟩
                obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.mp hmem
                obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu₁
                obtain ⟨hu₂P, hu₂'⟩ := (hmem_D_iff u₂.1).mp ⟨u₂.2, hu₂⟩
                refine ⟨hR₀_eq ▸ hxR, Submodule.mem_sup.mpr ⟨⟨r.1, hR₀_eq ▸ r.2⟩ * a,
                  Ideal.mem_span_singleton.mpr ⟨⟨r.1, hR₀_eq ▸ r.2⟩, by ring⟩,
                  ⟨u₂.1, hu₂P⟩, hu₂', Subtype.ext (by
                    have := congr_arg Subtype.val hu_eq
                    simpa [aR, mul_comm] using this)⟩⟩
              · rintro ⟨hxP, hmem⟩
                obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.mp hmem
                obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu₁
                obtain ⟨hu₂R, hu₂'⟩ := (hmem_D_iff u₂.1).mpr ⟨u₂.2, hu₂⟩
                refine ⟨hR₀_eq.symm ▸ hxP, Submodule.mem_sup.mpr ⟨⟨r.1, hR₀_eq.symm ▸ r.2⟩ * aR,
                  Ideal.mem_span_singleton.mpr ⟨⟨r.1, hR₀_eq.symm ▸ r.2⟩, by ring⟩,
                  ⟨u₂.1, hu₂R⟩, hu₂', Subtype.ext (by
                    have := congr_arg Subtype.val hu_eq
                    simpa [aR, mul_comm] using this)⟩⟩
            rw [← hlen_eq, ← h2]
            refine Finset.sum_congr rfl fun Q _ => ?_
            dsimp only [liftQ]; congr 1
            exact congr_arg (LocalSurface2D7000.localInterLength Q.1.1 _) (by rw [hD_eq])

/-- **Separable Horizontal Contact Bound**:
If `D_j ∈ (horizDifferent S).support` and `L_j = ResidueField D_j.1` is finite separable over
`C(zbar)`, then for ANY finite family of distinct unramified shifts `z : I → C` with rational lift
graphs `C_i : I → S.PrimeDiv` (NO size guard needed!),
`∑ i ∈ I, D_j · C_i ≤ D_j · (R + D)`! -/
theorem separable_horizontal_contact {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    {D_j : S.toProjModel.PrimeDiv} (hDj_supp : D_j ∈ (horizDifferent S).support)
    (hDj_z0 : S.ordVal D_j (zk C K) = 0)
    (hDj_zhoriz : ∀ c : C, S.ordVal D_j (zk C K - algebraMap C K c) = 0)
    (hzbar_nc : IsLocalRing.residue D_j.1 ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩ ∉
      Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
    (hfin_z : FiniteDimensional (RatFunc C) (LxOf hzbar_nc))
    (hsep_z : Algebra.IsSeparable (RatFunc C) (LxOf hzbar_nc))
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (hunr : ∀ i ∈ I, IsUnramifiedShift S (z i)) :
    ∑ i ∈ I, inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
      inter S (Finsupp.single D_j 1) (differentDiv S + redHorizDifferent S) := by
  let L := IsLocalRing.ResidueField D_j.1
  let : Algebra (RatFunc C) L := (ratFuncHomOfTrans hzbar_nc).toRingHom.toAlgebra
  have : IsScalarTower C (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun c => ((ratFuncHomOfTrans hzbar_nc).commutes c).symm
  let : Algebra C[X] L := ((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
  have : IsScalarTower C[X] (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C C[X] L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
    rw [← IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  let : Algebra (CurveRR7000.InftyRing C) L :=
    ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
  have : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C (CurveRR7000.InftyRing C) L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c =
      algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C)
        (algebraMap C (CurveRR7000.InftyRing C) c))
    rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
      ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  have : FiniteDimensional (RatFunc C) L := hfin_z
  have : Algebra.IsSeparable (RatFunc C) L := hsep_z
  -- Resolve `D_j` smoothly via `exists_smooth_res_preserving_localInter`!
  obtain ⟨S', hdom, hsm', hnoZ', hB', hadj', hover⟩ := exists_smooth_res_preserving_localInter S D_j hnoZ
  let D_st := strictTransform S' S hdom D_j
  have hD_val : D_st.1 = D_j.1 := strictTransform_val S' S hdom D_j
  -- Transport `smooth_place_bijection` along `D_st.1 = D_j.1`!
  have hplace_bij_aux : ∀ (D' : S'.toProjModel.PrimeDiv) (hD : D'.1 = D_j.1), IsSmoothCurve S' D' →
      ∃ e : {Q : S'.toProjModel.ClosedPt // Q.onDiv D'} ≃ CurveRR7000.Place C L,
        ∀ (Q : {Q : S'.toProjModel.ClosedPt // Q.onDiv D'}) (a : Q.1.1),
          a ≠ 0 → S'.ordVal D' a.1 = 0 →
          (LocalSurface2D7000.localInterLength Q.1.1 a (localEq S' Q.1 D') : ℤ) =
            CurveRR7000.Place.ord C L (e Q) (IsLocalRing.residue D_j.1 ⟨a.1, hD ▸ Q.2 a.2⟩) := by
    intro D' hD hsmD
    cases D' with
    | mk R' hR' =>
      dsimp only at hD; subst hD
      obtain ⟨e, _, hlen⟩ := SmoothAdjunction7000.smooth_place_bijection S' ⟨D_j.1, hR'⟩ hsmD
      exact ⟨e, hlen⟩
  obtain ⟨e, he_len⟩ := hplace_bij_aux D_st hD_val hsm'
  -- Also `deg(diffDiv C L) = 2 g(L) - 2 + 2 (B · D_j)`!
  have hBD_eq : inter S (poleDivZ S) (Finsupp.single D_j 1) = (Module.finrank (RatFunc C) L : ℤ) := by
    obtain ⟨hzbar_nc', _, hdeg_z⟩ := inter_poleDiv_single_horiz_eq_finrank S (BranchContactCore7000.zk_notMem_range (C := C) (K := K))
      hnoZ hDj_z0 hDj_zhoriz
    rw [poleDiv_z0_eq S] at hdeg_z
    exact hdeg_z
  have hdeg_diff : CurveRR7000.Divisor.deg C L (CurveRR7000.diffDiv C L) =
      2 * (CurveRR7000.genus C L : ℤ) - 2 + 2 * inter S (poleDivZ S) (Finsupp.single D_j 1) := by
    rw [hBD_eq]
    exact CurveRR7000.riemannHurwitz_different C L
  -- For each `i ∈ I`, `D_j ≠ C_i i`, and for every `P ∈ C_i ∩ D_j` and every `Q ∈ overP`:
  -- `ord_{e Q}(u|_{D_j}) ≤ ord_{e Q}(zbar - z_i) - 1 ≤ diffDiv C L (e Q)`!
  have hDj_ne_C : ∀ i ∈ I, D_j ≠ C_i i := fun i hi hEq => by
    subst hEq
    have hne := Finsupp.mem_support_iff.mp hDj_supp; rw [horizDifferent_apply] at hne
    rw [ratLiftGraph_inter_B_eq_zero hnoZ (hG i hi), ite_eq_right (by omega)] at hne; exact hne rfl
  have hDj_R_pos : 1 ≤ differentDiv S D_j := by
    have hne := Finsupp.mem_support_iff.mp hDj_supp; rw [horizDifferent_apply] at hne
    have hnn := div_nonneg_apply (differentDiv_nonneg S) D_j
    by_cases hB : 0 < inter S (poleDivZ S) (Finsupp.single D_j 1)
    · rw [ite_eq_left hB] at hne; omega
    · rw [ite_eq_right hB] at hne; exact (hne rfl).elim
  -- Collect for each `i ∈ I` the finset `V_i` of places `e Q` lying over `P ∈ C_i i ∩ D_j`!
  have hper_i : ∀ i ∈ I,
      ∃ V_i : Finset (CurveRR7000.Place C L),
        (∀ v ∈ V_i, 1 ≤ CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z i))) ∧
        inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
          ∑ v ∈ V_i, CurveRR7000.diffDiv C L v := by
    intro i hi
    have hne : D_j ≠ C_i i := hDj_ne_C i hi
    let pts := (finite_common_closedPt S hne).toFinset
    have hper_P : ∀ P : {P // P ∈ pts},
        ∃ V_P : Finset (CurveRR7000.Place C L),
          (∀ v ∈ V_P, 1 ≤ CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z i)) ∧
            mapClosedPt hdom (e.symm v).1 = P.1) ∧
          (localInter S P.1 D_j (C_i i) : ℤ) ≤ ∑ v ∈ V_P, CurveRR7000.diffDiv C L v := by
      intro P
      obtain ⟨hPD, hPC⟩ := (finite_common_closedPt S hne).mem_toFinset.mp P.2
      obtain ⟨x, hx_form, hmax⟩ := ratLiftGraph_local_x_param hnoX (hG i hi) P.1 hPC
      have hRC0 : differentDiv S (C_i i) = 0 := isUnramifiedShift_differentDiv_zero (hG i hi) (hunr i hi)
      obtain ⟨_, hderZ_u_ne0, hinv_mem, hord_R, g, hg_val, hDu_g, hDu_eq, _⟩ :=
        ratLiftGraph_unramified_local_eq hnoZ (hG i hi) hRC0 P.1 hPC hx_form hmax
      set u : P.1.1 := localEq S P.1 (C_i i)
      -- Since `differentDiv S D_j ≥ 1`, `rP = (derZ u)⁻¹ ∈ m_P`, so `g = rP - u * D_u g ∈ m_P`!
      have hg_mP : g ∈ maximalIdeal P.1.1 := by
        have hrP_ord : 1 ≤ S.ordVal D_j (derZ C K u.1)⁻¹ := by rw [hord_R D_j hPD]; exact hDj_R_pos
        have hrP_m : (⟨(derZ C K u.1)⁻¹, hinv_mem⟩ : P.1.1) ∈ maximalIdeal P.1.1 := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
          have hpos : 0 < S.ordVal D_j (derZ C K u.1)⁻¹ := by omega
          have hne0 : (derZ C K u.1)⁻¹ ≠ 0 := inv_ne_zero hderZ_u_ne0
          exact (IsLocalRing.mem_maximalIdeal _).mp ((dvrOrd_pos_iff D_j.1 hne0).mp hpos).2
            (hu.map (Subalgebra.inclusion hPD).toRingHom)
        have hu_m : u ∈ maximalIdeal P.1.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
        have hgeq : g = ⟨(derZ C K u.1)⁻¹, hinv_mem⟩ - u * ⟨derZ C K g.1 / derZ C K u.1, hDu_g⟩ :=
          Subtype.ext (by change g.1 = (derZ C K u.1)⁻¹ - u.1 * (derZ C K g.1 / derZ C K u.1); linear_combination -hDu_eq)
        rw [hgeq]; exact (maximalIdeal P.1.1).sub_mem hrP_m ((maximalIdeal P.1.1).mul_mem_right _ hu_m)
      have hu_ne0 : u ≠ 0 := localEq_ne_zero S P.1 (C_i i)
      have hu_ordD : S.ordVal D_j u.1 = 0 := ordVal_localEq_ne S P.1 hPD hne.symm
      have hg_ne0 : g ≠ 0 := fun h0 => by
        have h0' : g.1 = 0 := congr_arg Subtype.val h0
        exact zk_sub_const_ne_zero (z i) (by rw [hg_val, h0', mul_zero])
      have hg_ordD : S.ordVal D_j g.1 = 0 := by
        have h1 : S.ordVal D_j (zk C K - algebraMap C K (z i)) = S.ordVal D_j u.1 + S.ordVal D_j g.1 := by
          rw [hg_val, ordVal_mul S D_j (fun h => hu_ne0 (Subtype.ext h)) (fun h => hg_ne0 (Subtype.ext h))]
        rw [hDj_zhoriz (z i), hu_ordD, zero_add] at h1; exact h1.symm
      obtain ⟨overP, hoverP_all, hoverP_sum⟩ := hover P.1 hPD
      let toV : {Q : S'.toProjModel.ClosedPt // Q.onDiv D_st ∧ mapClosedPt hdom Q = P.1} → CurveRR7000.Place C L :=
        fun Q => e ⟨Q.1, Q.2.1⟩
      have htoV_inj : Function.Injective toV := fun Q₁ Q₂ h =>
        Subtype.ext (congr_arg (fun x => x.1) (e.injective h))
      refine ⟨overP.image toV, ?_, ?_⟩
      · intro v hv
        obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hv
        have hP_le_Q : P.1.1 ≤ Q.1.1 :=
          (le_of_eq (congr_arg (fun x => x.1) Q.2.2).symm).trans (mapClosedPt_le hdom Q.1)
        have hdomPQ : ProjModel.IsDominatedBy P.1.1 Q.1.1 := ProjModel.ClosedPt.isDominatedBy_of_closedPt P.1 Q.1 hP_le_Q
        let uQ : Q.1.1 := ⟨u.1, hP_le_Q u.2⟩
        let gQ : Q.1.1 := ⟨g.1, hP_le_Q g.2⟩
        let zQ : Q.1.1 := ⟨zk C K - algebraMap C K (z i), hP_le_Q (P.1.1.mul_mem u.2 g.2 |> fun h => hg_val.symm ▸ h)⟩
        have hzQ_ne0 : zQ ≠ 0 := fun h => zk_sub_const_ne_zero (z i) (congr_arg Subtype.val h)
        have hzQ_ord0 : S'.ordVal D_st zQ.1 = 0 := by rw [ordVal_congr_subalg hD_val]; exact hDj_zhoriz (z i)
        have hgQ_mQ : gQ ∈ maximalIdeal Q.1.1 := hdomPQ.2 g hg_mP
        have hzQ_mQ : zQ ∈ maximalIdeal Q.1.1 := by
          have heq : zQ = uQ * gQ := Subtype.ext hg_val
          rw [heq]; exact (maximalIdeal Q.1.1).mul_mem_left uQ hgQ_mQ
        have hlen_zQ : 1 ≤ LocalSurface2D7000.localInterLength Q.1.1 zQ (localEq S' Q.1 D_st) := by
          have hI_le : Ideal.span ({zQ, localEq S' Q.1 D_st} : Set Q.1.1) ≤ maximalIdeal Q.1.1 := by
            rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
            exact ⟨hzQ_mQ, IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S' Q.1 D_st Q.2.1 ▸ (primeDiv_comap_height_one S' Q.1 D_st Q.2.1).1).ne_top
              (Ideal.subset_span rfl)⟩
          have hcop : ∀ (p : Ideal Q.1.1) [p.IsPrime], p.height = 1 → ¬ (zQ ∈ p ∧ localEq S' Q.1 D_st ∈ p) :=
            coprime_localEq_of_ordVal_zero S' D_st Q.2.1 hzQ_ne0 hzQ_ord0
          have hne_top : Ideal.span ({zQ, localEq S' Q.1 D_st} : Set Q.1.1) ≠ ⊤ := fun htop =>
            (IsLocalRing.maximalIdeal.isMaximal Q.1.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
          have hlen_ne : Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({zQ, localEq S' Q.1 D_st} : Set Q.1.1)) ≠ ⊤ :=
            LocalSurface2D7000.length_quotient_span_pair_ne_top hzQ_ne0 hcop
          have hnt : Nontrivial (Q.1.1 ⧸ Ideal.span ({zQ, localEq S' Q.1 D_st} : Set Q.1.1)) :=
            Ideal.Quotient.nontrivial_iff.mpr hne_top
          have hne0 : Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({zQ, localEq S' Q.1 D_st} : Set Q.1.1)) ≠ 0 :=
            ne_of_gt (Module.length_pos_iff.mpr hnt)
          have htoNat : (Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({zQ, localEq S' Q.1 D_st} : Set Q.1.1))).toNat ≠ 0 :=
            fun h0 => hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
          unfold LocalSurface2D7000.localInterLength; omega
        have hord_zQ := he_len ⟨Q.1, Q.2.1⟩ zQ hzQ_ne0 hzQ_ord0
        dsimp only at hord_zQ
        have hzk_in : zk C K ∈ D_j.1 := (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)
        have hres_eq : IsLocalRing.residue D_j.1 ⟨zQ.1, hD_val ▸ Q.2.1 zQ.2⟩ =
            algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z i) := by
          have h1 : algebraMap (RatFunc C) L RatFunc.X =
              IsLocalRing.residue D_j.1 ⟨zk C K, hzk_in⟩ := by
            change ratFuncHomOfTrans hzbar_nc RatFunc.X = _
            exact ratFuncHomOfTrans_X hzbar_nc
          rw [h1]
          change IsLocalRing.residue D_j.1 (⟨zk C K, hzk_in⟩ - algebraMap C D_j.1 (z i)) = _
          rw [map_sub]; rfl
        rw [hres_eq] at hord_zQ
        have hlen_zQ_Z : (1 : ℤ) ≤ (LocalSurface2D7000.localInterLength Q.1.1 zQ (localEq S' Q.1 D_st) : ℤ) :=
          by exact_mod_cast hlen_zQ
        refine ⟨by dsimp only [toV]; omega, ?_⟩
        dsimp only [toV]; rw [e.symm_apply_apply]; exact Q.2.2
      · rw [Finset.sum_image (fun _ _ _ _ h => htoV_inj h)]
        have hloc_comm : (localInter S P.1 D_j (C_i i) : ℤ) =
            (LocalSurface2D7000.localInterLength P.1.1 u (localEq S P.1 D_j) : ℤ) := by
          unfold localInter; rw [LocalSurface2D7000.localInterLength_comm]
        rw [hloc_comm, ← hoverP_sum u hu_ne0 hu_ordD]
        refine Finset.sum_le_sum fun Q _ => ?_
        have hP_le_Q : P.1.1 ≤ Q.1.1 :=
          (le_of_eq (congr_arg (fun x => x.1) Q.2.2).symm).trans (mapClosedPt_le hdom Q.1)
        have hdomPQ : ProjModel.IsDominatedBy P.1.1 Q.1.1 := ProjModel.ClosedPt.isDominatedBy_of_closedPt P.1 Q.1 hP_le_Q
        let uQ : Q.1.1 := ⟨u.1, hP_le_Q u.2⟩
        let gQ : Q.1.1 := ⟨g.1, hP_le_Q g.2⟩
        let zQ : Q.1.1 := ⟨zk C K - algebraMap C K (z i), hP_le_Q (hg_val.symm ▸ P.1.1.mul_mem u.2 g.2)⟩
        have huQ0 : uQ ≠ 0 := fun h => hu_ne0 (Subtype.ext (show u.1 = 0 from congr_arg Subtype.val h))
        have hgQ0 : gQ ≠ 0 := fun h => hg_ne0 (Subtype.ext (show g.1 = 0 from congr_arg Subtype.val h))
        have hzQ0 : zQ ≠ 0 := fun h => zk_sub_const_ne_zero (z i) (congr_arg Subtype.val h)
        have huQ_ord : S'.ordVal D_st uQ.1 = 0 := by rw [ordVal_congr_subalg hD_val]; exact hu_ordD
        have hgQ_ord : S'.ordVal D_st gQ.1 = 0 := by rw [ordVal_congr_subalg hD_val]; exact hg_ordD
        have hzQ_ord : S'.ordVal D_st zQ.1 = 0 := by rw [ordVal_congr_subalg hD_val]; exact hDj_zhoriz (z i)
        have hord_u := he_len ⟨Q.1, Q.2.1⟩ uQ huQ0 huQ_ord
        have hord_g := he_len ⟨Q.1, Q.2.1⟩ gQ hgQ0 hgQ_ord
        have hord_z := he_len ⟨Q.1, Q.2.1⟩ zQ hzQ0 hzQ_ord
        dsimp only at hord_u hord_g hord_z
        have hgQ_pos : 1 ≤ LocalSurface2D7000.localInterLength Q.1.1 gQ (localEq S' Q.1 D_st) := by
          have hgQ_mQ : gQ ∈ maximalIdeal Q.1.1 := hdomPQ.2 g hg_mP
          have hI_le : Ideal.span ({gQ, localEq S' Q.1 D_st} : Set Q.1.1) ≤ maximalIdeal Q.1.1 := by
            rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
            exact ⟨hgQ_mQ, IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S' Q.1 D_st Q.2.1 ▸ (primeDiv_comap_height_one S' Q.1 D_st Q.2.1).1).ne_top
              (Ideal.subset_span rfl)⟩
          have hcop : ∀ (p : Ideal Q.1.1) [p.IsPrime], p.height = 1 → ¬ (gQ ∈ p ∧ localEq S' Q.1 D_st ∈ p) :=
            coprime_localEq_of_ordVal_zero S' D_st Q.2.1 hgQ0 hgQ_ord
          have hne_top : Ideal.span ({gQ, localEq S' Q.1 D_st} : Set Q.1.1) ≠ ⊤ := fun htop =>
            (IsLocalRing.maximalIdeal.isMaximal Q.1.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
          have hlen_ne : Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({gQ, localEq S' Q.1 D_st} : Set Q.1.1)) ≠ ⊤ :=
            LocalSurface2D7000.length_quotient_span_pair_ne_top hgQ0 hcop
          have hnt : Nontrivial (Q.1.1 ⧸ Ideal.span ({gQ, localEq S' Q.1 D_st} : Set Q.1.1)) :=
            Ideal.Quotient.nontrivial_iff.mpr hne_top
          have hne0 : Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({gQ, localEq S' Q.1 D_st} : Set Q.1.1)) ≠ 0 :=
            ne_of_gt (Module.length_pos_iff.mpr hnt)
          have htoNat : (Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({gQ, localEq S' Q.1 D_st} : Set Q.1.1))).toNat ≠ 0 :=
            fun h0 => hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
          unfold LocalSurface2D7000.localInterLength; omega
        have hres_u0 : IsLocalRing.residue D_j.1 ⟨uQ.1, hD_val ▸ Q.2.1 uQ.2⟩ ≠ 0 := fun h0 => by
          have hpos : 0 < S.ordVal D_j u.1 :=
            (dvrOrd_pos_iff D_j.1 (fun h => hu_ne0 (Subtype.ext h))).mpr ⟨hD_val ▸ Q.2.1 uQ.2, Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
          omega
        have hres_g0 : IsLocalRing.residue D_j.1 ⟨gQ.1, hD_val ▸ Q.2.1 gQ.2⟩ ≠ 0 := fun h0 => by
          have hpos : 0 < S.ordVal D_j g.1 :=
            (dvrOrd_pos_iff D_j.1 (fun h => hg_ne0 (Subtype.ext h))).mpr ⟨hD_val ▸ Q.2.1 gQ.2, Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
          omega
        have hres_mul : IsLocalRing.residue D_j.1 ⟨zQ.1, hD_val ▸ Q.2.1 zQ.2⟩ =
            IsLocalRing.residue D_j.1 ⟨uQ.1, hD_val ▸ Q.2.1 uQ.2⟩ *
              IsLocalRing.residue D_j.1 ⟨gQ.1, hD_val ▸ Q.2.1 gQ.2⟩ := by
          rw [← map_mul]; congr 1; exact Subtype.ext hg_val
        have hord_add : CurveRR7000.Place.ord C L (toV Q) (IsLocalRing.residue D_j.1 ⟨zQ.1, hD_val ▸ Q.2.1 zQ.2⟩) =
            CurveRR7000.Place.ord C L (toV Q) (IsLocalRing.residue D_j.1 ⟨uQ.1, hD_val ▸ Q.2.1 uQ.2⟩) +
            CurveRR7000.Place.ord C L (toV Q) (IsLocalRing.residue D_j.1 ⟨gQ.1, hD_val ▸ Q.2.1 gQ.2⟩) := by
          rw [hres_mul]; exact CurveRR7000.Place.ord_mul C L (toV Q) hres_u0 hres_g0
        have hzk_in : zk C K ∈ D_j.1 := (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)
        have hres_z_eq : IsLocalRing.residue D_j.1 ⟨zQ.1, hD_val ▸ Q.2.1 zQ.2⟩ =
            algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z i) := by
          have h1 : algebraMap (RatFunc C) L RatFunc.X =
              IsLocalRing.residue D_j.1 ⟨zk C K, hzk_in⟩ :=
            ratFuncHomOfTrans_X hzbar_nc
          rw [h1]; change IsLocalRing.residue D_j.1 (⟨zk C K, hzk_in⟩ - algebraMap C D_j.1 (z i)) = _
          rw [map_sub]; rfl
        have hgQ_pos_Z : (1 : ℤ) ≤ (LocalSurface2D7000.localInterLength Q.1.1 gQ (localEq S' Q.1 D_st) : ℤ) :=
          by exact_mod_cast hgQ_pos
        have hdiff_ge := (diffDiv_ge_ord_sub_one (C := C) (L := L) (toV Q)).1 (z i) (by
          dsimp only [toV] at hord_add ⊢; rw [← hres_z_eq]; omega)
        rw [← hres_z_eq] at hdiff_ge
        change (LocalSurface2D7000.localInterLength Q.1.1 uQ (localEq S' Q.1 D_st) : ℤ) ≤ _
        rw [hord_u]; dsimp only [toV] at hord_add hdiff_ge ⊢; omega
    let V_i := pts.attach.biUnion fun P => (hper_P P).choose
    refine ⟨V_i, ?_, ?_⟩
    · intro v hv
      obtain ⟨P, _, hvP⟩ := Finset.mem_biUnion.mp hv
      exact ((hper_P P).choose_spec.1 v hvP).1
    · have hdisjP : (pts.attach : Set {P // P ∈ pts}).PairwiseDisjoint (fun P => (hper_P P).choose) := by
        intro P₁ _ P₂ _ hneP
        change Disjoint ((hper_P P₁).choose) ((hper_P P₂).choose)
        rw [Finset.disjoint_left]; intro v hv₁ hv₂
        have h1 := ((hper_P P₁).choose_spec.1 v hv₁).2
        have h2 := ((hper_P P₂).choose_spec.1 v hv₂).2
        exact hneP (Subtype.ext (h1.symm.trans h2))
      rw [Finset.sum_biUnion hdisjP, inter_single_single S D_j (C_i i), one_mul, one_mul, primeInter_of_ne S hne]
      unfold primeInterDistinct; rw [dite_eq_right hne, Nat.cast_sum, ← Finset.sum_attach pts]
      exact Finset.sum_le_sum fun P _ => (hper_P P).choose_spec.2
  -- Sum over all `i ∈ I` (pairwise disjoint `V_i`, since `z i ≠ z j` forces `ord_v(X - z i) ≥ 1` and `ord_v(X - z j) ≥ 1` impossible!)
  let V_all : Finset (CurveRR7000.Place C L) := I.attach.biUnion fun i => (hper_i i.1 i.2).choose
  have hdisjI : (I.attach : Set {i // i ∈ I}).PairwiseDisjoint (fun i => (hper_i i.1 i.2).choose) := by
    intro i _ j _ hne
    change Disjoint ((hper_i i.1 i.2).choose) ((hper_i j.1 j.2).choose)
    rw [Finset.disjoint_left]; intro v hvi hvj
    have hzi : 1 ≤ CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z i.1)) :=
      (hper_i i.1 i.2).choose_spec.1 v hvi
    have hzj : 1 ≤ CurveRR7000.Place.ord C L v (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z j.1)) :=
      (hper_i j.1 j.2).choose_spec.1 v hvj
    have hz_ne : z i.1 ≠ z j.1 := fun h => hne (Subtype.ext (hz_inj i.2 j.2 h))
    have hne_i : algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z i.1) ≠ 0 := by
      intro h0
      have h1 : algebraMap (RatFunc C) L RatFunc.X = algebraMap C L (z i.1) := sub_eq_zero.mp h0
      exact hzbar_nc ⟨z i.1, (ratFuncHomOfTrans_X hzbar_nc).symm.trans h1 |>.symm⟩
    have hne_j : algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z j.1) ≠ 0 := by
      intro h0
      have h1 : algebraMap (RatFunc C) L RatFunc.X = algebraMap C L (z j.1) := sub_eq_zero.mp h0
      exact hzbar_nc ⟨z j.1, (ratFuncHomOfTrans_X hzbar_nc).symm.trans h1 |>.symm⟩
    have hvi_lt : CurveRR7000.Place.val C L v (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z i.1)) < 1 := by
      rw [CurveRR7000.Place.val_eq_exp_neg_ord C L v hne_i, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have hvj_lt : CurveRR7000.Place.val C L v (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z j.1)) < 1 := by
      rw [CurveRR7000.Place.val_eq_exp_neg_ord C L v hne_j, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have hdiff_lt : CurveRR7000.Place.val C L v (algebraMap C L (z j.1 - z i.1)) < 1 := by
      have hrew : algebraMap C L (z j.1 - z i.1) =
          (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z i.1)) -
          (algebraMap (RatFunc C) L RatFunc.X - algebraMap C L (z j.1)) := by rw [map_sub]; ring
      rw [hrew]; exact (Valuation.map_sub _ _ _).trans_lt (max_lt hvi_lt hvj_lt)
    rw [CurveRR7000.Place.val_algebraMap_F C L v (sub_ne_zero.mpr hz_ne.symm)] at hdiff_lt
    exact lt_irrefl 1 hdiff_lt
  have hsum_le_diff : ∑ i ∈ I, inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
      CurveRR7000.Divisor.deg C L (CurveRR7000.diffDiv C L) := by
    calc ∑ i ∈ I, inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1)
        = ∑ i ∈ I.attach, inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i.1) 1) := (Finset.sum_attach I _).symm
      _ ≤ ∑ i ∈ I.attach, ∑ v ∈ (hper_i i.1 i.2).choose, CurveRR7000.diffDiv C L v :=
            Finset.sum_le_sum fun i _ => (hper_i i.1 i.2).choose_spec.2
      _ = ∑ v ∈ V_all, CurveRR7000.diffDiv C L v := (Finset.sum_biUnion hdisjI).symm
      _ ≤ ∑ v ∈ V_all ∪ (CurveRR7000.diffDiv C L).support, CurveRR7000.diffDiv C L v :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun v _ _ => CurveRR7000.diffDiv_nonneg C L v)
      _ = CurveRR7000.Divisor.deg C L (CurveRR7000.diffDiv C L) := by
            unfold CurveRR7000.Divisor.deg; rw [Finsupp.sum]
            rw [← Finset.sum_subset Finset.subset_union_right (fun v _ hnot => by
              rw [Finsupp.notMem_support_iff.mp hnot])]
            refine Finset.sum_congr rfl fun v _ => by
              rw [CurveRR7000.Place.deg_eq_one_of_isAlgClosed C L v, Nat.cast_one, mul_one]
  -- Combine `deg(diffDiv) = 2g - 2 + 2 B · D_j ≤ (K_S + D_j + 2 B) · D_j ≤ (R + D) · D_j`!
  have hdef_nn : 0 ≤ adjunctionDefect S D_j := adjunctionDefect_nonneg S D_j
  unfold adjunctionDefect at hdef_nn
  have hAD_nn : 0 ≤ inter S (poleDivX S) (Finsupp.single D_j 1) := by
    rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range D_j
  have hDsub_nn : 0 ≤ inter S (Finsupp.single D_j 1) (redHorizDifferent S - Finsupp.single D_j 1) := by
    have heff : 0 ≤ redHorizDifferent S - Finsupp.single D_j 1 := fun W => by
      rw [Finsupp.zero_apply, Finsupp.sub_apply, redHorizDifferent_apply]
      by_cases hW : W = D_j
      · subst hW; rw [ite_eq_left hDj_supp, Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hW]; split_ifs <;> omega
    have hdisj : Disjoint (Finsupp.single D_j (1 : ℤ)).support (redHorizDifferent S - Finsupp.single D_j 1).support :=
      Finset.disjoint_of_subset_left Finsupp.support_single_subset
        (Finset.disjoint_singleton_left.mpr fun hmem => by
          have hne := Finsupp.mem_support_iff.mp hmem
          rw [Finsupp.sub_apply, redHorizDifferent_apply, ite_eq_left hDj_supp, Finsupp.single_eq_same, sub_self] at hne
          exact hne rfl)
    exact inter_nonneg_of_effective_disjoint (Finsupp.single_nonneg.mpr (by omega)) heff hdisj
  have hRHS_eq : inter S (Finsupp.single D_j 1) (differentDiv S + redHorizDifferent S) =
      inter S (canonicalDiv S + Finsupp.single D_j 1) (Finsupp.single D_j 1) +
      2 * inter S (poleDivZ S) (Finsupp.single D_j 1) +
      2 * inter S (poleDivX S) (Finsupp.single D_j 1) +
      inter S (Finsupp.single D_j 1) (redHorizDifferent S - Finsupp.single D_j 1) := by
    unfold differentDiv
    simp only [map_add, map_sub, map_zsmul, LinearMap.add_apply, smul_eq_mul,
      inter_comm S (Finsupp.single D_j 1) (canonicalDiv S),
      inter_comm S (Finsupp.single D_j 1) (poleDivX S),
      inter_comm S (Finsupp.single D_j 1) (poleDivZ S)]
    ring
  linarith


end CurveDiffAndAdjunction

end
end BranchContactHoriz7000
