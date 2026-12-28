import ProximityPrize.SubmissionLower.LegacyPart058

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart059
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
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

  have hordE_eq : S'.ordVal E a.1 = ∑ W ∈ T, S.ordVal W a.1 * (multAt P.1 (localEq S P W) : ℤ) := by
    rw [ordVal_excDiv_eq_multAt S P ha0]
    obtain ⟨u, hu⟩ := eq_unit_mul_prod_localEq S P ha0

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
lemma noBasePt_blowupPoint (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt) {f : K}
    (hno : NoBasePt S f) :
    NoBasePt (blowupPoint S P) f := fun Q => by
  have hle : (mapClosedPt (blowupPoint_dominates S P) Q).1 ≤ Q.1 := mapClosedPt_le _ Q
  rcases hno (mapClosedPt (blowupPoint_dominates S P) Q) with h1 | h2
  · exact Or.inl (hle h1)
  · exact Or.inr (hle h2)
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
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
    ·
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
    ·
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
        ·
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

  obtain ⟨S', hdom, hsm', hnoZ', hB', hadj', hover⟩ := exists_smooth_res_preserving_localInter S D_j hnoZ
  let D_st := strictTransform S' S hdom D_j
  have hD_val : D_st.1 = D_j.1 := strictTransform_val S' S hdom D_j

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

  have hBD_eq : inter S (poleDivZ S) (Finsupp.single D_j 1) = (Module.finrank (RatFunc C) L : ℤ) := by
    obtain ⟨hzbar_nc', _, hdeg_z⟩ := inter_poleDiv_single_horiz_eq_finrank S (BranchContactCore7000.zk_notMem_range (C := C) (K := K))
      hnoZ hDj_z0 hDj_zhoriz
    rw [poleDiv_z0_eq S] at hdeg_z
    exact hdeg_z
  have hdeg_diff : CurveRR7000.Divisor.deg C L (CurveRR7000.diffDiv C L) =
      2 * (CurveRR7000.genus C L : ℤ) - 2 + 2 * inter S (poleDivZ S) (Finsupp.single D_j 1) := by
    rw [hBD_eq]
    exact CurveRR7000.riemannHurwitz_different C L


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
end
end UnitLegacyPart059

section UnitLegacyPart061
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace BranchContactChain7000
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open PointBlowup7000 SurfaceCanonical7000 SmoothAdjunction7000
open BranchContactCore7000 BranchContactHoriz7000
section PolyRoot
theorem poly_exists_deriv_root_not_root {C : Type*} [Field C] [IsAlgClosed C]
    {p : ℕ} (_ : p.Prime) [CharP C p]
    {φ : C[X]} (hφ_ne0 : φ ≠ 0) (hφ_deg : φ.natDegree < p)
    {w₀ : C} (hw₀_ne0 : w₀ ≠ 0) (hφ0 : φ.eval 0 = 0) (hφw₀ : φ.eval w₀ = 0) :
    ∃ w₁ : C, φ.eval w₁ ≠ 0 ∧ φ.derivative.eval w₁ = 0 := by
  have hsplit : φ.Splits := IsAlgClosed.splits φ
  have hfac : φ = Polynomial.C φ.leadingCoeff * (φ.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
    hsplit.eq_prod_roots
  let s : Finset C := φ.roots.toFinset
  let e : C → ℕ := fun a => φ.roots.count a
  have hs_mem : ∀ a : C, a ∈ s ↔ φ.eval a = 0 := fun a => by
    simp only [s, Multiset.mem_toFinset, Polynomial.mem_roots hφ_ne0, Polynomial.IsRoot.def]
  have he_pos : ∀ a ∈ s, 1 ≤ e a := fun a ha =>
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
  have h0_s : (0 : C) ∈ s := (hs_mem 0).mpr hφ0
  have hw₀_s : w₀ ∈ s := (hs_mem w₀).mpr hφw₀
  have hs_card : 2 ≤ s.card := by
    have hsub : ({0, w₀} : Finset C) ⊆ s := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact h0_s; exact hw₀_s
    calc 2 = ({0, w₀} : Finset C).card := (Finset.card_pair hw₀_ne0.symm).symm
      _ ≤ s.card := Finset.card_le_card hsub
  have hsum_e : ∑ a ∈ s, e a = φ.natDegree := by
    have hcard : φ.roots.card = φ.natDegree := hsplit.natDegree_eq_card_roots.symm
    rw [← hcard]; exact (Multiset.toFinset_sum_count_eq φ.roots)
  have hprod_eq : (φ.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod =
      ∏ a ∈ s, (Polynomial.X - Polynomial.C a) ^ (e a) :=
    Finset.prod_multiset_map_count φ.roots _
  have hφ_prod : φ = Polynomial.C φ.leadingCoeff * ∏ a ∈ s, (Polynomial.X - Polynomial.C a) ^ (e a) := by
    conv_lhs => rw [hfac, hprod_eq]

  let Q : C[X] := ∑ a ∈ s, Polynomial.C (e a : C) * ∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)

  have hder_eq : φ.derivative =
      Polynomial.C φ.leadingCoeff * (∏ a ∈ s, (Polynomial.X - Polynomial.C a) ^ (e a - 1)) * Q := by
    have hder_prod : ∀ (t : Finset C) (f : C → C[X]),
        (∏ a ∈ t, f a).derivative = ∑ a ∈ t, (f a).derivative * ∏ b ∈ t.erase a, f b := by
      intro t f
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.prod_cons, Polynomial.derivative_mul, ih, Finset.sum_cons, Finset.erase_cons,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        have hba : b ≠ a := fun h => ha (h ▸ hb)
        rw [Finset.cons_eq_insert, Finset.erase_insert_of_ne hba.symm,
          Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
        ring
    conv_lhs => rw [hφ_prod]
    rw [Polynomial.derivative_C_mul, hder_prod s (fun a => (Polynomial.X - Polynomial.C a) ^ (e a)),
      mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hea : 1 ≤ e a := he_pos a ha
    rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one]
    have hsplit_s : ∏ b ∈ s, (Polynomial.X - Polynomial.C b) ^ (e b - 1) =
        (Polynomial.X - Polynomial.C a) ^ (e a - 1) * ∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b) ^ (e b - 1) :=
      (Finset.mul_prod_erase s _ ha).symm
    have hsplit_er : ∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b) ^ (e b) =
        (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b) ^ (e b - 1)) *
        (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b hb => ?_
      have heb : 1 ≤ e b := he_pos b (Finset.mem_of_mem_erase hb)
      rw [← pow_succ, Nat.sub_add_cancel heb]
    rw [hsplit_s, hsplit_er]; ring

  have hQ_coeff : Q.coeff (s.card - 1) = (φ.natDegree : C) := by
    dsimp only [Q]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have hmon : ∀ a ∈ s, (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)).coeff (s.card - 1) = 1 := fun a ha => by
      have hcard_er : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
      have hmonic : (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C b
      have hdeg : (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)).natDegree = s.card - 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)]
        simp [hcard_er]
      rw [← hdeg, hmonic.coeff_natDegree]
    calc ∑ a ∈ s, (e a : C) * (∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)).coeff (s.card - 1)
        = ∑ a ∈ s, (e a : C) * 1 := Finset.sum_congr rfl fun a ha => by rw [hmon a ha]
      _ = ((∑ a ∈ s, e a : ℕ) : C) := by simp
      _ = (φ.natDegree : C) := by rw [hsum_e]
  have hdeg_pos : 0 < φ.natDegree := by
    have : 2 ≤ ∑ a ∈ s, e a := by
      calc 2 ≤ s.card := hs_card
        _ = ∑ _ ∈ s, 1 := by simp
        _ ≤ ∑ a ∈ s, e a := Finset.sum_le_sum fun a ha => he_pos a ha
    omega
  have hdeg_ne0 : (φ.natDegree : C) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff C p φ.natDegree]
    exact Nat.not_dvd_of_pos_of_lt hdeg_pos hφ_deg
  have hQ_ne0 : Q ≠ 0 := fun h0 => hdeg_ne0 (by rw [← hQ_coeff, h0, Polynomial.coeff_zero])
  have hQ_deg : 1 ≤ Q.natDegree := by
    have hle : s.card - 1 ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero (by rwa [hQ_coeff])
    omega
  obtain ⟨w₁, hw₁⟩ := IsAlgClosed.exists_root Q (by
    rw [Polynomial.degree_eq_natDegree hQ_ne0]; exact Nat.cast_ne_zero.mpr (by omega))
  rw [Polynomial.IsRoot.def] at hw₁
  refine ⟨w₁, ?_, ?_⟩
  · intro hφw₁
    have hw₁_s : w₁ ∈ s := (hs_mem w₁).mpr hφw₁
    have hQ_eval : Q.eval w₁ = (e w₁ : C) * ∏ b ∈ s.erase w₁, (w₁ - b) := by
      dsimp only [Q]
      change (Polynomial.evalRingHom w₁) (∑ a ∈ s, _) = _
      rw [map_sum, Finset.sum_eq_single w₁]
      · simp [Polynomial.eval_prod]
      · intro a ha haw₁
        change (Polynomial.C (e a : C) * ∏ b ∈ s.erase a, (Polynomial.X - Polynomial.C b)).eval w₁ = 0
        rw [Polynomial.eval_mul, Polynomial.eval_prod,
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨haw₁.symm, hw₁_s⟩) (by simp), mul_zero]
      · intro hnot; exact absurd hw₁_s hnot
    have he_lt : e w₁ < p := by
      have : e w₁ ≤ ∑ a ∈ s, e a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw₁_s
      omega
    have he_ne0 : (e w₁ : C) ≠ 0 := by
      rw [ne_eq, CharP.cast_eq_zero_iff C p (e w₁)]
      exact Nat.not_dvd_of_pos_of_lt (he_pos w₁ hw₁_s) he_lt
    have hprod_ne0 : ∏ b ∈ s.erase w₁, (w₁ - b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
    exact mul_ne_zero he_ne0 hprod_ne0 (hQ_eval.symm.trans hw₁)
  · rw [hder_eq, Polynomial.eval_mul, hw₁, mul_zero]
end PolyRoot
section DerivBlowup
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
omit [IsAlgClosed C] in
lemma der_mem_locSubalgebra_of_mem {B : Subalgebra C K} {q : Ideal B} [q.IsPrime]
    (D : Derivation C K K) (hD : ∀ b : B, D b.1 ∈ B) :
    ∀ f : locSubalgebra B q, D f.1 ∈ locSubalgebra B q := by
  intro f
  obtain ⟨a, s, hs, hf⟩ := f.2
  have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q.zero_mem)
  have hdiv : D (a.1 / s.1) = (s.1 * D a.1 - a.1 * D s.1) / (s.1 * s.1) := by
    rw [div_eq_mul_inv, D.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hs0]; ring
  rw [hf, hdiv]
  refine ⟨s * ⟨D a.1, hD a⟩ - a * ⟨D s.1, hD s⟩, s * s,
    (inferInstance : q.IsPrime).mul_notMem hs hs, ?_⟩
  push_cast; rfl
lemma blowupChartQuotHom_der_eq_derivative (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {x u : P.1}
    (hmax : maximalIdeal P.1 = Ideal.span ({x, u} : Set P.1))
    (D : Derivation C K K)
    (hDP : ∀ a : P.1, ∃ b : P.1, D a.1 = x.1 * b.1)
    (hDw : D (u.1 / x.1) = 1) :
    (∀ f : blowupChartSubalg P x u, D f.1 ∈ blowupChartSubalg P x u) ∧
    (∀ (f : blowupChartSubalg P x u) (hfD : D f.1 ∈ blowupChartSubalg P x u),
      blowupChartQuotHom S P hmax ⟨D f.1, hfD⟩ = (blowupChartQuotHom S P hmax f).derivative) := by
  let B := blowupChartSubalg P x u
  let xB : B := ⟨x.1, le_blowupChartSubalg P x u x.2⟩
  let wB : B := ⟨u.1 / x.1, div_mem_blowupChartSubalg P x u⟩
  have hB_mem : ∀ F : P.1[X], D (blowupChartPolyHom P x u F).1 ∈ B ∧
      ∀ hD : D (blowupChartPolyHom P x u F).1 ∈ B,
        blowupChartQuotHom S P hmax ⟨D (blowupChartPolyHom P x u F).1, hD⟩ =
          (blowupChartQuotHom S P hmax (blowupChartPolyHom P x u F)).derivative := by
    intro F
    induction F using Polynomial.induction_on' with
    | add F₁ F₂ h₁ h₂ =>
      have hm : D (blowupChartPolyHom P x u (F₁ + F₂)).1 ∈ B := by
        rw [map_add, Subalgebra.coe_add, map_add]; exact B.add_mem h₁.1 h₂.1
      refine ⟨hm, fun hD => ?_⟩
      have hsum : (⟨D (blowupChartPolyHom P x u (F₁ + F₂)).1, hD⟩ : B) =
          ⟨D (blowupChartPolyHom P x u F₁).1, h₁.1⟩ + ⟨D (blowupChartPolyHom P x u F₂).1, h₂.1⟩ := by
        apply Subtype.ext; dsimp only; rw [map_add, Subalgebra.coe_add, map_add]; rfl
      rw [hsum, map_add, h₁.2 h₁.1, h₂.2 h₂.1, map_add, map_add, Polynomial.derivative_add]
    | monomial n a =>
      have hpoly_val : (blowupChartPolyHom P x u (Polynomial.monomial n a)).1 = a.1 * (u.1 / x.1) ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
        simp [blowupChartPolyHom]
      obtain ⟨b, hb⟩ := hDP a
      have hder_val : D (a.1 * (u.1 / x.1) ^ n) =
          x.1 * b.1 * (u.1 / x.1) ^ n + a.1 * (n : K) * (u.1 / x.1) ^ (n - 1) := by
        rw [D.leibniz, D.leibniz_pow, hDw, hb, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, mul_one]; ring
      have hm : D (blowupChartPolyHom P x u (Polynomial.monomial n a)).1 ∈ B := by
        rw [hpoly_val, hder_val]
        exact B.add_mem (B.mul_mem (B.mul_mem xB.2 (le_blowupChartSubalg P x u b.2)) (pow_mem wB.2 n))
          (B.mul_mem (B.mul_mem (le_blowupChartSubalg P x u a.2) (B.natCast_mem n)) (pow_mem wB.2 (n - 1)))
      refine ⟨hm, fun hD => ?_⟩
      have hterm1 : blowupChartQuotHom S P hmax (xB * ⟨b.1, le_blowupChartSubalg P x u b.2⟩ * wB ^ n) = 0 := by
        have hx0 : blowupChartQuotHom S P hmax xB = 0 := by
          rw [← RingHom.mem_ker, blowupChartQuotHom_ker S P hmax]
          exact Ideal.subset_span rfl
        rw [map_mul, map_mul, hx0, zero_mul, zero_mul]
      have hEqB : (⟨D (blowupChartPolyHom P x u (Polynomial.monomial n a)).1, hD⟩ : B) =
          xB * ⟨b.1, le_blowupChartSubalg P x u b.2⟩ * wB ^ n +
            ⟨a.1, le_blowupChartSubalg P x u a.2⟩ * (n : B) * wB ^ (n - 1) := by
        apply Subtype.ext; dsimp only; rw [hpoly_val, hder_val]; push_cast; rfl
      rw [hEqB, map_add, hterm1, zero_add, map_mul, map_mul, map_pow, map_natCast,
        blowupChartQuotHom_of_mem_P S P hmax a, blowupChartQuotHom_tB S P hmax]
      rw [blowupChartQuotHom_comp_polyHom S P hmax, Polynomial.map_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
      change Polynomial.C (P.ev a) * (n : C[X]) * Polynomial.X ^ (n - 1) =
        Polynomial.C (P.ev a * (n : C)) * Polynomial.X ^ (n - 1)
      rw [Polynomial.C_mul, map_natCast]
  refine ⟨fun f => ?_, fun f hfD => ?_⟩
  · obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P x u f
    exact (hB_mem F).1
  · obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P x u f
    exact (hB_mem F).2 hfD
end DerivBlowup
section BlowupChain
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
lemma localInterLength_of_associated {R : Type*} [CommRing R] {f₁ f₂ : R} (g : R)
    (h : Associated f₁ f₂) :
    LocalSurface2D7000.localInterLength R f₁ g = LocalSurface2D7000.localInterLength R f₂ g := by
  unfold LocalSurface2D7000.localInterLength
  obtain ⟨u, rfl⟩ := h
  have hsp1 : Ideal.span ({f₁} : Set R) = Ideal.span ({f₁ * (u : R)} : Set R) := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨(u⁻¹ : Rˣ).1, by rw [mul_assoc, Units.mul_inv, mul_one]⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨u, rfl⟩
  have hsp : Ideal.span ({f₁, g} : Set R) = Ideal.span ({f₁ * (u : R), g} : Set R) := by
    rw [span_pair_eq_sup, span_pair_eq_sup, hsp1]
  rw [hsp]
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma blowup_param_zero_pt_spec (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {x u : P.1}
    (hmax : maximalIdeal P.1 = Ideal.span ({x, u} : Set P.1))
    (D_u : S.toProjModel.PrimeDiv) (hPu : P.onDiv D_u)
    (hDu_eq : (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom = Ideal.span ({u} : Set P.1)) :
    let S' := blowupPoint S P
    let hdom := blowupPoint_dominates S P
    let Ds := strictTransform S' S hdom D_u
    let E := excDiv S P
    let B := blowupChartSubalg P x u
    ∃ (P₀ : S'.toProjModel.ClosedPt) (hB_le : B ≤ P₀.1)
      (_ : ∃ (hQ : (Ideal.span ({(⟨x.1, le_blowupChartSubalg P x u x.2⟩ : B),
          ⟨u.1 / x.1, div_mem_blowupChartSubalg P x u⟩} : Set B)).IsMaximal),
        P₀.1 = @locSubalgebra C K _ _ _ B _ hQ.isPrime)
      (hP₀_Ds : P₀.onDiv Ds) (hP₀_E : P₀.onDiv E),
      let x₀ : P₀.1 := ⟨x.1, hB_le (le_blowupChartSubalg P x u x.2)⟩
      let w₀ : P₀.1 := ⟨u.1 / x.1, hB_le (div_mem_blowupChartSubalg P x u)⟩
      mapClosedPt hdom P₀ = P ∧
      maximalIdeal P₀.1 = Ideal.span ({x₀, w₀} : Set P₀.1) ∧
      (∀ Q : S'.toProjModel.ClosedPt, (Q.onDiv Ds ∧ Q.onDiv E) ↔ Q = P₀) ∧
      ((maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom = Ideal.span ({x₀} : Set P₀.1)) ∧
      ((maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom = Ideal.span ({w₀} : Set P₀.1)) := by
  dsimp only
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let Ds := strictTransform S' S hdom D_u
  let E := excDiv S P
  let B := blowupChartSubalg P x u
  let xB : B := ⟨x.1, le_blowupChartSubalg P x u x.2⟩
  let wB : B := ⟨u.1 / x.1, div_mem_blowupChartSubalg P x u⟩
  have hQ_eq0 : Ideal.span ({xB, wB - algebraMap C B 0} : Set B) = Ideal.span ({xB, wB} : Set B) := by
    rw [map_zero, sub_zero]
  obtain ⟨hQ0, P₀, hP₀_eq, hP_le_P₀⟩ := blowupChart_closedPt_exists S P hmax 0
  have hQ : (Ideal.span ({xB, wB} : Set B)).IsMaximal := hQ_eq0 ▸ hQ0
  have hP₀_loc : P₀.1 = @locSubalgebra C K _ _ _ B (Ideal.span ({xB, wB} : Set B)) hQ.isPrime := by
    rw [hP₀_eq]; congr 1
  have hB_le : B ≤ P₀.1 := by
    rw [hP₀_loc]; exact @le_locSubalgebra C K _ _ _ B (Ideal.span ({xB, wB} : Set B)) hQ.isPrime
  let x₀ : P₀.1 := ⟨x.1, hB_le xB.2⟩
  let w₀ : P₀.1 := ⟨u.1 / x.1, hB_le wB.2⟩
  have hx0 : x ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax).1
  have hx1 : x.1 ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have hmax_swap : maximalIdeal P.1 = Ideal.span ({u, x} : Set P.1) := by rw [hmax, Set.pair_comm]
  have hu0 : u ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_swap).1
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)

  have hmax₀ : maximalIdeal P₀.1 = Ideal.span ({x₀, w₀} : Set P₀.1) := by
    have : (Ideal.span ({xB, wB} : Set B)).IsPrime := hQ.isPrime
    apply le_antisymm
    · intro f hf
      have hf_loc : f.1 ∈ @locSubalgebra C K _ _ _ B (Ideal.span ({xB, wB} : Set B)) hQ.isPrime :=
        hP₀_loc ▸ f.2
      obtain ⟨a, s, hs, hf_eq⟩ := hf_loc
      have ha_in : a ∈ Ideal.span ({xB, wB} : Set B) := by
        by_contra ha_not
        have hinv_mem : f.1⁻¹ ∈ P₀.1 :=
          (Set.ext_iff.mp (congr_arg SetLike.coe hP₀_loc) f.1⁻¹).mpr (by
            rw [hf_eq, inv_div]
            exact ⟨s, a, ha_not, rfl⟩)
        have hunit : IsUnit f := isUnit_iff_exists_inv.mpr ⟨⟨f.1⁻¹, hinv_mem⟩, Subtype.ext (by
          change f.1 * f.1⁻¹ = 1
          rw [hf_eq]
          have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by rw [show a = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
          exact mul_inv_cancel₀ (div_ne_zero ha0 hs0))⟩
        exact ((IsLocalRing.mem_maximalIdeal _).mp hf) hunit
      rw [Ideal.mem_span_pair] at ha_in
      obtain ⟨c₁, c₂, hc⟩ := ha_in
      have hc1_mem : c₁.1 / s.1 ∈ P₀.1 := hP₀_loc.symm ▸ ⟨c₁, s, hs, rfl⟩
      have hc2_mem : c₂.1 / s.1 ∈ P₀.1 := hP₀_loc.symm ▸ ⟨c₂, s, hs, rfl⟩
      rw [Ideal.mem_span_pair]
      refine ⟨⟨c₁.1 / s.1, hc1_mem⟩, ⟨c₂.1 / s.1, hc2_mem⟩, ?_⟩
      apply Subtype.ext
      have hcoe := congr_arg Subtype.val hc
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul] at hcoe
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, hf_eq, ← hcoe]
      change (c₁.1 / s.1) * x.1 + (c₂.1 / s.1) * (u.1 / x.1) = (c₁.1 * x.1 + c₂.1 * (u.1 / x.1)) / s.1
      ring
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      have hnot_unit : ∀ b : B, b ∈ Ideal.span ({xB, wB} : Set B) →
          (⟨b.1, hB_le b.2⟩ : P₀.1) ∈ maximalIdeal P₀.1 := fun b hb => by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        obtain ⟨inv, hinv⟩ := hu.exists_right_inv
        have hinv_loc : inv.1 ∈ @locSubalgebra C K _ _ _ B (Ideal.span ({xB, wB} : Set B)) hQ.isPrime :=
          hP₀_loc ▸ inv.2
        obtain ⟨a, s, hs, hinv_eq⟩ := hinv_loc
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
        have h1 : b.1 * (a.1 / s.1) = 1 := by
          have := congr_arg Subtype.val hinv; rwa [Subalgebra.coe_mul, hinv_eq] at this
        have hs_eq : s = b * a := Subtype.ext (by
          rw [Subalgebra.coe_mul]; field_simp [hs0] at h1; exact h1.symm)
        exact hs (hs_eq ▸ Ideal.mul_mem_right a _ hb)
      exact ⟨hnot_unit xB (Ideal.subset_span (Set.mem_insert _ _)),
        hnot_unit wB (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩

  have hP₀_E : P₀.onDiv E := by
    change P₀.1 ≤ E.1
    rw [excDiv_val_eq_excDVR S P hmax, hP₀_loc]
    rintro y ⟨a, s, hs, rfl⟩
    refine ⟨a, s, fun hmem => hs ?_, rfl⟩
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmem

  have hmap₀ : mapClosedPt hdom P₀ = P := mapClosedPt_eq_of_onDiv_excDiv S P P₀ hP₀_E


  have hDs_val : Ds.1 = D_u.1 := strictTransform_val S' S hdom D_u
  have hx_not_Du : x ∉ (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom := by
    rw [hDu_eq]
    exact (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_swap).2.2.1
  have hu_in_Du : u ∈ (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom := by
    rw [hDu_eq]; exact Ideal.subset_span rfl
  have hx_unit_Du : IsUnit (⟨x.1, hPu x.2⟩ : D_u.1) := by
    by_contra hnu; exact hx_not_Du ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hw_in_Du : u.1 / x.1 ∈ D_u.1 := by
    rw [div_eq_mul_inv]
    exact D_u.1.mul_mem (hPu u.2) (inv_mem_of_notMem_maximalIdeal_pt (x := (⟨x.1, hPu x.2⟩ : D_u.1)) hx_not_Du)
  have hB_poly_Du : ∀ F : P.1[X], (blowupChartPolyHom P x u F).1 ∈ D_u.1 := fun F => by
    induction F using Polynomial.induction_on' with
    | add F₁ F₂ h₁ h₂ => rw [map_add, Subalgebra.coe_add]; exact D_u.1.add_mem h₁ h₂
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
      have hc : (blowupChartPolyHom P x u (Polynomial.C a)).1 = a.1 := by simp [blowupChartPolyHom]
      have hx_ev : (blowupChartPolyHom P x u Polynomial.X).1 = u.1 / x.1 := by simp [blowupChartPolyHom]
      rw [hc, hx_ev]
      exact D_u.1.mul_mem (hPu a.2) (pow_mem hw_in_Du n)
  have hB_le_Du : B ≤ D_u.1 := by
    intro y hy
    obtain ⟨F, hF⟩ := blowupChartPolyHom_surjective P x u ⟨y, hy⟩
    have hyEq : y = (blowupChartPolyHom P x u F).1 := (congr_arg Subtype.val hF).symm
    rw [hyEq]; exact hB_poly_Du F
  have hw_mDu : (⟨u.1 / x.1, hw_in_Du⟩ : D_u.1) ∈ maximalIdeal D_u.1 := by
    have hmul : (⟨u.1 / x.1, hw_in_Du⟩ : D_u.1) * ⟨x.1, hPu x.2⟩ = ⟨u.1, hPu u.2⟩ :=
      Subtype.ext (by dsimp only; exact div_mul_cancel₀ u.1 hx1)
    by_contra hnm
    have h1 : (⟨u.1, hPu u.2⟩ : D_u.1) ∈ nonunits D_u.1 := (IsLocalRing.mem_maximalIdeal _).mp hu_in_Du
    rw [← hmul] at h1
    have hw_unit : IsUnit (⟨u.1 / x.1, hw_in_Du⟩ : D_u.1) := by
      by_contra hnu; exact hnm ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    exact h1 (hw_unit.mul hx_unit_Du)
  have hP₀_Ds : P₀.onDiv Ds := by
    change P₀.1 ≤ Ds.1; rw [hDs_val, hP₀_loc]
    rintro y ⟨a, s, hs, rfl⟩

    have hs_not_mDu : (⟨s.1, hB_le_Du s.2⟩ : D_u.1) ∉ maximalIdeal D_u.1 := by
      intro hsm
      apply hs

      obtain ⟨F, hF⟩ := blowupChartPolyHom_surjective P x u s
      have hs0 : P.ev (F.coeff 0) = 0 := by
        obtain ⟨G, hG⟩ : ∃ G : P.1[X], F = Polynomial.C (F.coeff 0) + Polynomial.X * G :=
          ⟨F.divX, (Polynomial.X_mul_divX_add F).symm.trans (add_comm _ _)⟩
        have hs_eq : (⟨s.1, hB_le_Du s.2⟩ : D_u.1) =
            ⟨(F.coeff 0).1, hPu (F.coeff 0).2⟩ + ⟨u.1 / x.1, hw_in_Du⟩ * ⟨(blowupChartPolyHom P x u G).1, hB_le_Du (blowupChartPolyHom P x u G).2⟩ := by
          apply Subtype.ext; dsimp only
          rw [← hF, hG, map_add, map_mul]; simp [blowupChartPolyHom]
        have hf0_mDu : (⟨(F.coeff 0).1, hPu (F.coeff 0).2⟩ : D_u.1) ∈ maximalIdeal D_u.1 := by
          have := (maximalIdeal D_u.1).sub_mem hsm
            ((maximalIdeal D_u.1).mul_mem_right
              ⟨(blowupChartPolyHom P x u G).1, hB_le_Du (blowupChartPolyHom P x u G).2⟩ hw_mDu)
          rwa [hs_eq, add_sub_cancel_right] at this
        have hf0_mP : F.coeff 0 ∈ maximalIdeal P.1 := by
          have : F.coeff 0 ∈ (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom := hf0_mDu
          rw [hDu_eq] at this
          exact (Ideal.span_singleton_le_iff_mem _).mpr (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) this
        exact (ProjModel.ClosedPt.ev_eq_zero_iff P (F.coeff 0)).mpr hf0_mP

      have hq0 : (blowupChartQuotHom S P hmax s).eval 0 = 0 := by
        rw [← hF, blowupChartQuotHom_comp_polyHom S P hmax, ← Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.coeff_map]; exact hs0
      have hdvdX : Polynomial.X ∣ blowupChartQuotHom S P hmax s := by
        rw [← sub_zero Polynomial.X, ← Polynomial.C_0, Polynomial.dvd_iff_isRoot]; exact hq0
      obtain ⟨q, hq⟩ := hdvdX
      obtain ⟨b, hb⟩ := blowupChartQuotHom_surjective S P hmax q
      have hker : s - wB * b ∈ RingHom.ker (blowupChartQuotHom S P hmax) := by
        rw [RingHom.mem_ker, map_sub, map_mul, blowupChartQuotHom_tB S P hmax, hb, hq, sub_self]
      rw [blowupChartQuotHom_ker S P hmax, Ideal.mem_span_singleton] at hker
      obtain ⟨c, hc⟩ := hker
      have hs_rew : s = xB * c + wB * b := eq_add_of_sub_eq hc
      rw [hs_rew]
      exact (Ideal.span ({xB, wB} : Set B)).add_mem
        ((Ideal.span _).mul_mem_right c (Ideal.subset_span (Set.mem_insert _ _)))
        ((Ideal.span _).mul_mem_right b (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    rw [div_eq_mul_inv]
    exact D_u.1.mul_mem (hB_le_Du a.2) (inv_mem_of_notMem_maximalIdeal_pt (x := (⟨s.1, hB_le_Du s.2⟩ : D_u.1)) hs_not_mDu)

  have huniq : ∀ Q : S'.toProjModel.ClosedPt, (Q.onDiv Ds ∧ Q.onDiv E) ↔ Q = P₀ := by
    obtain ⟨_, P₁, hP₁_iff, _⟩ := strictTransform_param_meets_excDiv_unique S P hmax_swap D_u hPu hDu_eq
    have hEq : P₀ = P₁ := (hP₁_iff P₀).mp ⟨hP₀_Ds, hP₀_E⟩
    subst hEq; exact hP₁_iff

  have hx₀_prime : Prime x₀ := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax₀).2.1
  have hw₀_prime : Prime w₀ :=
    (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (by rwa [Set.pair_comm] : maximalIdeal P₀.1 = Ideal.span ({w₀, x₀} : Set P₀.1))).2.1
  have hE_eq : (maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom = Ideal.span ({x₀} : Set P₀.1) := by
    have hht := primeDiv_comap_height_one S' P₀ E hP₀_E
    have hne0 : x₀ ≠ 0 := fun h0 => hx1 (congr_arg Subtype.val h0)
    have hx_in : x₀ ∈ (maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom := by
      have hord : 0 < S'.ordVal E x.1 := by
        rw [ordVal_excDiv_eq_multAt S P hx0]
        have : 1 ≤ multAt P.1 x := (multAt_pos_iff_mem_maximalIdeal hx0).mpr
          (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
        omega
      exact ((dvrOrd_pos_iff E.1 hx1).mp hord).2
    have hle : Ideal.span ({x₀} : Set P₀.1) ≤ (maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom :=
      (Ideal.span_singleton_le_iff_mem _).mpr hx_in
    have hsp_prime : (Ideal.span ({x₀} : Set P₀.1)).IsPrime := (Ideal.span_singleton_prime hne0).mpr hx₀_prime
    have hsp_ne_bot : Ideal.span ({x₀} : Set P₀.1) ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hne0
    have := hht.1
    exact (LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
      (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hht.1.ne_top) hht.2.2.1) hle).symm
  have hDs_eq : (maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom = Ideal.span ({w₀} : Set P₀.1) := by
    have hht := primeDiv_comap_height_one S' P₀ Ds hP₀_Ds
    have hne0 : w₀ ≠ 0 := fun h0 => div_ne_zero hu1 hx1 (congr_arg Subtype.val h0)
    have hw_in : w₀ ∈ (maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom := by
      have hord_Du : 0 < S.ordVal D_u (u.1 / x.1) :=
        (dvrOrd_pos_iff D_u.1 (div_ne_zero hu1 hx1)).mpr ⟨hw_in_Du, hw_mDu⟩
      have hord_Ds : 0 < S'.ordVal Ds (u.1 / x.1) := by
        rwa [ordVal_congr_subalg hDs_val]
      exact ((dvrOrd_pos_iff Ds.1 (div_ne_zero hu1 hx1)).mp hord_Ds).2
    have hle : Ideal.span ({w₀} : Set P₀.1) ≤ (maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom :=
      (Ideal.span_singleton_le_iff_mem _).mpr hw_in
    have hsp_prime : (Ideal.span ({w₀} : Set P₀.1)).IsPrime := (Ideal.span_singleton_prime hne0).mpr hw₀_prime
    have hsp_ne_bot : Ideal.span ({w₀} : Set P₀.1) ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hne0
    have := hht.1
    exact (LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
      (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hht.1.ne_top) hht.2.2.1) hle).symm
  exact ⟨P₀, hB_le, ⟨hQ, hP₀_loc⟩, hP₀_Ds, hP₀_E, hmap₀, hmax₀, huniq, hE_eq, hDs_eq⟩
structure BlowupChainData (S0 : SmoothProjSurface C K)
    (D0 C0 : S0.toProjModel.PrimeDiv) (P0 : S0.toProjModel.ClosedPt)
    (z_i : C) (x0 u0 g0 : P0.1) where
  r : ℕ
  hr_pos : 1 ≤ r
  S_prev : SmoothProjSurface C K
  hdom_prev : Dominates S_prev.toProjModel S0.toProjModel
  P_prev : S_prev.toProjModel.ClosedPt
  hP_prev_map : mapClosedPt hdom_prev P_prev = P0
  hP_prev_D : P_prev.onDiv (strictTransform S_prev S0 hdom_prev D0)
  hP_prev_C : P_prev.onDiv (strictTransform S_prev S0 hdom_prev C0)
  x_prev : P_prev.1
  u_prev : P_prev.1
  hx_prev : x_prev.1 = x0.1
  hu_prev : u_prev.1 = u0.1 / x0.1 ^ (r - 1)
  hmax_prev : maximalIdeal P_prev.1 = Ideal.span ({x_prev, u_prev} : Set P_prev.1)
  hC_prev_eq : (maximalIdeal (strictTransform S_prev S0 hdom_prev C0).1).comap
      (Subalgebra.inclusion hP_prev_C).toRingHom = Ideal.span ({u_prev} : Set P_prev.1)
  P_end : (blowupPoint S_prev P_prev).toProjModel.ClosedPt
  hP_end_C : P_end.onDiv (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
    (strictTransform S_prev S0 hdom_prev C0))
  hP_end_E : P_end.onDiv (excDiv S_prev P_prev)
  hP_end_not_D : ¬ P_end.onDiv (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
    (strictTransform S_prev S0 hdom_prev D0))
  hP_end_uniq : ∀ Q : (blowupPoint S_prev P_prev).toProjModel.ClosedPt,
    (Q.onDiv (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
      (strictTransform S_prev S0 hdom_prev C0)) ∧ Q.onDiv (excDiv S_prev P_prev)) ↔ Q = P_end
  hP_end_loc : ∃ (hQ : (Ideal.span ({(⟨x_prev.1, le_blowupChartSubalg P_prev x_prev u_prev x_prev.2⟩ : blowupChartSubalg P_prev x_prev u_prev),
      ⟨u_prev.1 / x_prev.1, div_mem_blowupChartSubalg P_prev x_prev u_prev⟩} : Set (blowupChartSubalg P_prev x_prev u_prev))).IsMaximal),
    P_end.1 = @locSubalgebra C K _ _ _ (blowupChartSubalg P_prev x_prev u_prev) _ hQ.isPrime
  hdrop_ge_all_of_m2 :
    2 ≤ multAt P_prev.1 (localEq S_prev P_prev (strictTransform S_prev S0 hdom_prev D0)) →
    (localInter S0 P0 D0 C0 : ℤ) ≤
      inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) -
      inter (blowupPoint S_prev P_prev)
        (canonicalDiv (blowupPoint S_prev P_prev) +
          Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
            (strictTransform S_prev S0 hdom_prev D0)) 1)
        (Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
          (strictTransform S_prev S0 hdom_prev D0)) 1)
  hdrop_ge_sub_one_of_tang :
    multAt P_prev.1 (localEq S_prev P_prev (strictTransform S_prev S0 hdom_prev D0)) = 1 →
    2 ≤ LocalSurface2D7000.localInterLength P_prev.1 x_prev
      (localEq S_prev P_prev (strictTransform S_prev S0 hdom_prev D0)) →
    (localInter S0 P0 D0 C0 : ℤ) ≤
      inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) -
      inter (blowupPoint S_prev P_prev)
        (canonicalDiv (blowupPoint S_prev P_prev) +
          Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
            (strictTransform S_prev S0 hdom_prev D0)) 1)
        (Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
          (strictTransform S_prev S0 hdom_prev D0)) 1) + 1
  n_r : ℕ
  hn_r_pos : 1 ≤ n_r
  hn_r_le : n_r ≤ localInter S0 P0 D0 C0 + LocalSurface2D7000.localInterLength P0.1 g0 u0
  Φ_r : blowupChartSubalg P_prev x_prev u_prev
  hΦ_val : zk C K - algebraMap C K z_i = x0.1 ^ n_r * Φ_r.1
  hordE_Φ : (blowupPoint S_prev P_prev).ordVal (excDiv S_prev P_prev) Φ_r.1 = 0
  hφ_ne0 : blowupChartQuotHom S_prev P_prev hmax_prev Φ_r ≠ 0
  hφ_deg : (blowupChartQuotHom S_prev P_prev hmax_prev Φ_r).natDegree ≤ n_r
  hφ_zero : (blowupChartQuotHom S_prev P_prev hmax_prev Φ_r).eval 0 = 0
  hDw_Φ_mem : x0.1 ^ r * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r ∈ blowupChartSubalg P_prev x_prev u_prev
  hDw_Φ_quot : blowupChartQuotHom S_prev P_prev hmax_prev ⟨x0.1 ^ r * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r, hDw_Φ_mem⟩ =
    (blowupChartQuotHom S_prev P_prev hmax_prev Φ_r).derivative
  hW_inter_ge : ∀ W0 : S0.toProjModel.PrimeDiv, W0 ≠ D0 →
    (∃ Q : (blowupPoint S_prev P_prev).toProjModel.ClosedPt, Q.onDiv (excDiv S_prev P_prev) ∧
      Q.onDiv (strictTransform (blowupPoint S_prev P_prev) S0
        ((blowupPoint_dominates S_prev P_prev).trans hdom_prev) W0)) →
    localInter S0 P0 D0 C0 ≤ localInter S0 P0 W0 D0
  hiso_off_P0 : ∀ Q : S0.toProjModel.ClosedPt, Q ≠ P0 →
    ∃ Q' : (blowupPoint S_prev P_prev).toProjModel.ClosedPt,
      Q'.1 = Q.1 ∧ mapClosedPt ((blowupPoint_dominates S_prev P_prev).trans hdom_prev) Q' = Q
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma strictTransform_trans (S₂ S₁ S0 : SmoothProjSurface C K)
    (h21 : Dominates S₂.toProjModel S₁.toProjModel)
    (h10 : Dominates S₁.toProjModel S0.toProjModel)
    (D : S0.toProjModel.PrimeDiv) :
    strictTransform S₂ S₁ h21 (strictTransform S₁ S0 h10 D) =
      strictTransform S₂ S0 (h21.trans h10) D := by
  apply Subtype.ext
  rw [strictTransform_val S₂ S₁ h21, strictTransform_val S₁ S0 h10, strictTransform_val S₂ S0]
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma mapClosedPt_trans {S₂ S₁ S0 : ProjModel C K}
    (h21 : Dominates S₂ S₁) (h10 : Dominates S₁ S0) (Q : S₂.ClosedPt) :
    mapClosedPt (h21.trans h10) Q = mapClosedPt h10 (mapClosedPt h21 Q) := by
  have hle : (mapClosedPt h10 (mapClosedPt h21 Q)).1 ≤ Q.1 :=
    (mapClosedPt_le h10 (mapClosedPt h21 Q)).trans (mapClosedPt_le h21 Q)
  exact mapClosedPt_unique (mapClosedPt_le (h21.trans h10) Q) hle
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma blowup_step_g_factor (S_k : SmoothProjSurface C K)
    (P_k : S_k.toProjModel.ClosedPt) (C_k : S_k.toProjModel.PrimeDiv) (hPk_C : P_k.onDiv C_k)
    {x_k u_k g_k : P_k.1}
    (hmax_k : maximalIdeal P_k.1 = Ideal.span ({x_k, u_k} : Set P_k.1))
    (hCk_eq : (maximalIdeal C_k.1).comap (Subalgebra.inclusion hPk_C).toRingHom = Ideal.span ({u_k} : Set P_k.1))
    (hg_k_ne0 : g_k ≠ 0) (hg_k_ord : S_k.ordVal C_k g_k.1 = 0)
    (P' : (blowupPoint S_k P_k).toProjModel.ClosedPt)
    (hB_le : blowupChartSubalg P_k x_k u_k ≤ P'.1)
    (hP'_C : P'.onDiv (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) C_k))
    (hP'_E : P'.onDiv (excDiv S_k P_k))
    (hmax' : maximalIdeal P'.1 = Ideal.span ({(⟨x_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k x_k.2)⟩ : P'.1),
      ⟨u_k.1 / x_k.1, hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩} : Set P'.1))
    (hP'_uniq : ∀ Q : (blowupPoint S_k P_k).toProjModel.ClosedPt,
      (Q.onDiv (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) C_k) ∧
        Q.onDiv (excDiv S_k P_k)) ↔ Q = P')
    (hC'_eq : (maximalIdeal (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) C_k).1).comap
      (Subalgebra.inclusion hP'_C).toRingHom =
        Ideal.span ({(⟨u_k.1 / x_k.1, hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩ : P'.1)} : Set P'.1)) :
    let S' := blowupPoint S_k P_k
    let hdom_step := blowupPoint_dominates S_k P_k
    let C' := strictTransform S' S_k hdom_step C_k
    let E' := excDiv S_k P_k
    let B := blowupChartSubalg P_k x_k u_k
    let c_k := multAt P_k.1 g_k
    ∃ hg'_mem_B : g_k.1 / x_k.1 ^ c_k ∈ B,
      S'.ordVal E' (g_k.1 / x_k.1 ^ c_k) = 0 ∧
      S'.ordVal C' (g_k.1 / x_k.1 ^ c_k) = 0 ∧
      c_k + LocalSurface2D7000.localInterLength P'.1
          ⟨g_k.1 / x_k.1 ^ c_k, hB_le hg'_mem_B⟩
          ⟨u_k.1 / x_k.1, hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩ =
        LocalSurface2D7000.localInterLength P_k.1 g_k u_k ∧
      (blowupChartQuotHom S_k P_k hmax_k ⟨g_k.1 / x_k.1 ^ c_k, hg'_mem_B⟩).natDegree ≤ c_k := by
  dsimp only
  let S' := blowupPoint S_k P_k
  let hdom_step := blowupPoint_dominates S_k P_k
  let C' := strictTransform S' S_k hdom_step C_k
  let E' := excDiv S_k P_k
  let B := blowupChartSubalg P_k x_k u_k
  let c_k := multAt P_k.1 g_k
  let x' : P'.1 := ⟨x_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k x_k.2)⟩
  let u' : P'.1 := ⟨u_k.1 / x_k.1, hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩
  have hx_k0 : x_k ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_k).1
  have hx_k1 : x_k.1 ≠ 0 := fun h => hx_k0 (Subtype.ext h)
  have hu_k0 : u_k ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
    (by rw [hmax_k, Set.pair_comm])).1
  have hu_k1 : u_k.1 ≠ 0 := fun h => hu_k0 (Subtype.ext h)
  have hg_k1 : g_k.1 ≠ 0 := fun h => hg_k_ne0 (Subtype.ext h)
  have hgk_in_span : g_k ∈ Ideal.span ({x_k, u_k} : Set P_k.1) ^ c_k := hmax_k ▸ mem_pow_multAt hg_k_ne0
  obtain ⟨a_hom, ha_hom⟩ := (mem_pow_span_pair_iff_exists_homog x_k u_k c_k g_k).mp hgk_in_span
  have hdiv_eq : g_k.1 / x_k.1 ^ c_k = ∑ j : Fin (c_k + 1), (a_hom j).1 * (u_k.1 / x_k.1) ^ (j : ℕ) := by
    have hcoe : g_k.1 = ∑ j : Fin (c_k + 1), (a_hom j).1 * x_k.1 ^ (c_k - (j : ℕ)) * u_k.1 ^ (j : ℕ) := by
      have h1 := congr_arg (Subalgebra.val P_k.1) ha_hom
      rw [map_sum] at h1
      exact h1.trans (Finset.sum_congr rfl fun j _ => rfl)
    rw [hcoe, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← div_eq_mul_inv]
    have hj : (j : ℕ) ≤ c_k := Nat.lt_succ_iff.mp j.2
    have hpow_sp : x_k.1 ^ c_k = x_k.1 ^ (c_k - (j : ℕ)) * x_k.1 ^ (j : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [div_pow, hpow_sp]; field_simp [pow_ne_zero _ hx_k1]
  have hg'_mem_B : g_k.1 / x_k.1 ^ c_k ∈ B := by
    rw [hdiv_eq]
    exact B.sum_mem fun j _ => B.mul_mem (le_blowupChartSubalg P_k x_k u_k (a_hom j).2)
      (pow_mem (div_mem_blowupChartSubalg P_k x_k u_k) (j : ℕ))
  let g'B : B := ⟨g_k.1 / x_k.1 ^ c_k, hg'_mem_B⟩
  let g' : P'.1 := ⟨g_k.1 / x_k.1 ^ c_k, hB_le hg'_mem_B⟩
  have hg'_ord_E : S'.ordVal E' g'.1 = 0 := by
    have hord_x : S'.ordVal E' x_k.1 = 1 := by
      rw [ordVal_excDiv_eq_multAt S_k P_k hx_k0]
      exact_mod_cast (param_left_multAt_one hmax_k).2
    have hord_g : S'.ordVal E' g_k.1 = (c_k : ℤ) := ordVal_excDiv_eq_multAt S_k P_k hg_k_ne0
    change S'.ordVal E' (g_k.1 / x_k.1 ^ c_k) = 0
    rw [ordVal_div S' E' hg_k1 (pow_ne_zero c_k hx_k1),
      ordVal_pow S' E' hx_k1, hord_g, hord_x, mul_one, sub_self]
  have hg'_ord_C : S'.ordVal C' g'.1 = 0 := by
    have hx_ordC : S_k.ordVal C_k x_k.1 = 0 := by
      have hx_nn : 0 ≤ S_k.ordVal C_k x_k.1 := (dvrOrd_nonneg_iff C_k.1 hx_k1).mpr (hPk_C x_k.2)
      by_contra hne0
      have hpos : 0 < S_k.ordVal C_k x_k.1 := by omega
      have hm : x_k ∈ (maximalIdeal C_k.1).comap (Subalgebra.inclusion hPk_C).toRingHom :=
        ((dvrOrd_pos_iff C_k.1 hx_k1).mp hpos).2
      rw [hCk_eq] at hm
      exact (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
        (by rw [hmax_k, Set.pair_comm])).2.2.1 hm
    rw [ordVal_congr_subalg (strictTransform_val S' S_k hdom_step C_k)]
    change S_k.ordVal C_k (g_k.1 / x_k.1 ^ c_k) = 0
    rw [ordVal_div S_k C_k hg_k1 (pow_ne_zero c_k hx_k1),
      ordVal_pow S_k C_k hx_k1, hg_k_ord, hx_ordC, mul_zero, sub_zero]
  have hlen_eq : c_k + LocalSurface2D7000.localInterLength P'.1 g' u' =
      LocalSurface2D7000.localInterLength P_k.1 g_k u_k := by
    have hblow := sum_localInterLength_blowupPoint S_k P_k C_k hPk_C hg_k_ne0 hg_k_ord
    dsimp only at hblow
    let overC := (finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).toFinset
    have hP'_mem : P' ∈ overC :=
      (finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).mem_toFinset.mpr ⟨hP'_C, hP'_E⟩
    have hsum_one : ∑ Q ∈ overC.attach,
        (LocalSurface2D7000.localInterLength Q.1.1
          ⟨g_k.1, (mapClosedPt_eq_of_onDiv_excDiv S_k P_k Q.1
            ((finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).mem_toFinset.mp Q.2).2 ▸
              mapClosedPt_le hdom_step Q.1) g_k.2⟩
          (localEq S' Q.1 C') : ℤ) =
        (LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩
          (localEq S' P' C') : ℤ) := by
      rw [Finset.sum_eq_single ⟨P', hP'_mem⟩]
      · intro Q _ hQP
        exfalso; apply hQP; apply Subtype.ext
        exact (hP'_uniq Q.1).mp ((finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).mem_toFinset.mp Q.2)
      · intro hnot; exact absurd (Finset.mem_attach overC ⟨P', hP'_mem⟩) hnot
    rw [hsum_one] at hblow
    have hass_k : Associated (localEq S_k P_k C_k) u_k :=
      Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S_k P_k C_k hPk_C).symm.trans hCk_eq)
    have hass' : Associated (localEq S' P' C') u' :=
      Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S' P' C' hP'_C).symm.trans hC'_eq)
    have hlen_k : LocalSurface2D7000.localInterLength P_k.1 g_k (localEq S_k P_k C_k) =
        LocalSurface2D7000.localInterLength P_k.1 g_k u_k := by
      rw [LocalSurface2D7000.localInterLength_comm, localInterLength_of_associated g_k hass_k,
        LocalSurface2D7000.localInterLength_comm]
    have hlen' : LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩
        (localEq S' P' C') =
        LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩ u' := by
      rw [LocalSurface2D7000.localInterLength_comm, localInterLength_of_associated _ hass',
        LocalSurface2D7000.localInterLength_comm]
    rw [hlen_k, hlen'] at hblow
    have hx'_ne0 : x' ≠ 0 := fun h => hx_k1 (congr_arg Subtype.val h)
    have hu'_ne0 : u' ≠ 0 := fun h => div_ne_zero hu_k1 hx_k1 (congr_arg Subtype.val h)
    have hg'_ne0 : g' ≠ 0 := fun h =>
      hg_k1 ((div_eq_zero_iff.mp (congr_arg Subtype.val h : g_k.1 / x_k.1 ^ c_k = 0)).resolve_right
        (pow_ne_zero c_k hx_k1))
    have hmul_P' : (⟨g_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩ : P'.1) = x' ^ c_k * g' := by
      apply Subtype.ext; push_cast
      change g_k.1 = x_k.1 ^ c_k * (g_k.1 / x_k.1 ^ c_k)
      rw [mul_div_cancel₀ _ (pow_ne_zero c_k hx_k1)]
    have hcop_x' : ∀ (p : Ideal P'.1) [p.IsPrime], p.height = 1 → ¬ (x' ∈ p ∧ u' ∈ p) := by
      intro p hp hht ⟨hx_p, hu_p⟩
      have hle : maximalIdeal P'.1 ≤ p := by
        rw [hmax', Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨hx_p, hu_p⟩
      have heq : p = maximalIdeal P'.1 := le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top) hle
      exact ((IsSmoothLocal2D.height_eq_one_iff p).mp hht).2 heq
    have hcop_g' : ∀ (p : Ideal P'.1) [p.IsPrime], p.height = 1 → ¬ (g' ∈ p ∧ u' ∈ p) := by
      intro p hp hht ⟨hg_p, hu_p⟩
      have hu'_p : localEq S' P' C' ∈ p := by
        obtain ⟨v, hv⟩ := hass'.symm
        rw [← hv]; exact p.mul_mem_right _ hu_p
      exact coprime_localEq_of_ordVal_zero S' C' hP'_C hg'_ne0 hg'_ord_C p hht ⟨hg_p, hu'_p⟩
    have hlen_xu : LocalSurface2D7000.localInterLength P'.1 x' u' = 1 :=
      LocalSurface2D7000.localInterLength_params hmax'
    have hlen_xpow : ∀ m : ℕ, LocalSurface2D7000.localInterLength P'.1 (x' ^ m) u' = m := by
      intro m
      induction m with
      | zero => rw [pow_zero]; exact LocalSurface2D7000.localInterLength_unit_left P'.1 isUnit_one u'
      | succ m ihm =>
        rw [pow_succ, LocalSurface2D7000.localInterLength_mul_left
          (pow_ne_zero m hx'_ne0) hx'_ne0 hu'_ne0
          (fun p hp hht ⟨hxm, hu_p⟩ => hcop_x' p hht ⟨hp.mem_of_pow_mem m hxm, hu_p⟩) hcop_x',
          ihm, hlen_xu]
    have hmul_len : LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩ u' =
        c_k + LocalSurface2D7000.localInterLength P'.1 g' u' := by
      rw [hmul_P', LocalSurface2D7000.localInterLength_mul_left
        (pow_ne_zero c_k hx'_ne0) hg'_ne0 hu'_ne0
        (fun p hp hht ⟨hxm, hu_p⟩ => hcop_x' p hht ⟨hp.mem_of_pow_mem c_k hxm, hu_p⟩) hcop_g',
        hlen_xpow c_k]
    rw [hmul_len] at hblow; omega
  have hdeg_g' : (blowupChartQuotHom S_k P_k hmax_k g'B).natDegree ≤ c_k := by
    have hg'B_sum : g'B = ∑ j : Fin (c_k + 1),
        (⟨(a_hom j).1, le_blowupChartSubalg P_k x_k u_k (a_hom j).2⟩ : B) *
        (⟨u_k.1 / x_k.1, div_mem_blowupChartSubalg P_k x_k u_k⟩ : B) ^ (j : ℕ) := by
      apply Subtype.ext
      change g_k.1 / x_k.1 ^ c_k = (Subalgebra.val B) (∑ j : Fin (c_k + 1), _)
      rw [map_sum, hdiv_eq]
      exact Finset.sum_congr rfl fun j _ => rfl
    rw [hg'B_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    rw [map_mul, map_pow, blowupChartQuotHom_of_mem_P S_k P_k hmax_k (a_hom j),
      blowupChartQuotHom_tB S_k P_k hmax_k]
    exact (Polynomial.natDegree_C_mul_X_pow_le (P_k.ev (a_hom j)) (j : ℕ)).trans (Nat.lt_succ_iff.mp j.2)
  exact ⟨hg'_mem_B, hg'_ord_E, hg'_ord_C, hlen_eq, hdeg_g'⟩
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma blowup_step_mult_and_tang_le (S_k : SmoothProjSurface C K)
    (P_k : S_k.toProjModel.ClosedPt) (D_k : S_k.toProjModel.PrimeDiv)
    (P' : (blowupPoint S_k P_k).toProjModel.ClosedPt)
    (hP'_E : P'.onDiv (excDiv S_k P_k))
    (hP'_D : P'.onDiv (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) D_k))
    {x' u' : P'.1} (hmax' : maximalIdeal P'.1 = Ideal.span ({x', u'} : Set P'.1))
    (hE'_eq : (maximalIdeal (excDiv S_k P_k).1).comap (Subalgebra.inclusion hP'_E).toRingHom =
      Ideal.span ({x'} : Set P'.1)) :
    let S' := blowupPoint S_k P_k
    let D' := strictTransform S' S_k (blowupPoint_dominates S_k P_k) D_k
    let m_k := multAt P_k.1 (localEq S_k P_k D_k)
    multAt P'.1 (localEq S' P' D') ≤ m_k ∧
      LocalSurface2D7000.localInterLength P'.1 x' (localEq S' P' D') ≤ m_k := by
  dsimp only
  let S' := blowupPoint S_k P_k
  let D' := strictTransform S' S_k (blowupPoint_dominates S_k P_k) D_k
  let E' := excDiv S_k P_k
  let m_k := multAt P_k.1 (localEq S_k P_k D_k)
  have hE'D'_inter : inter S' (Finsupp.single E' 1) (Finsupp.single D' 1) = (m_k : ℤ) := by
    have hpb := blowupPoint_pullback_prime S_k P_k D_k
    have hD'eq : Finsupp.single D' 1 =
        pullbackDiv S' S_k (Finsupp.single D_k 1) - (m_k : ℤ) • Finsupp.single E' 1 := by
      rw [hpb]; abel
    rw [hD'eq, map_sub, map_smul, inter_comm S' (Finsupp.single E' 1),
      inter_pullback_excDiv S_k P_k, inter_excDiv_self S_k P_k]
    simp
  have hloc_le : (localInter S' P' E' D' : ℤ) ≤ inter S' (Finsupp.single E' 1) (Finsupp.single D' 1) := by
    rw [inter_single_single, one_mul, one_mul, primeInter_of_ne S' (strictTransform_ne_excDiv S_k P_k D_k).symm]
    unfold primeInterDistinct
    rw [dite_eq_right (strictTransform_ne_excDiv S_k P_k D_k).symm, Nat.cast_sum]
    have hle_nat := Finset.single_le_sum (f := fun Q => localInter S' Q E' D')
      (fun _ _ => Nat.zero_le _)
      ((finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k D_k).symm).mem_toFinset.mpr ⟨hP'_E, hP'_D⟩)
    exact_mod_cast hle_nat
  have hlen_ge : multAt P'.1 (localEq S' P' D') ≤ localInter S' P' E' D' := by
    have hmultE' : multAt P'.1 (localEq S' P' E') = 1 :=
      (strictTransform_param_meets_excDiv_unique S' P' hmax' E' hP'_E hE'_eq).1
    have hdropED := sum_localInter_strictTransform_over_pt S' P'
      (strictTransform_ne_excDiv S_k P_k D_k).symm
    dsimp only [E', D', S'] at hdropED hmultE' ⊢
    rw [hmultE', one_mul] at hdropED; omega
  have hassE : Associated (localEq S' P' E') x' :=
    Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S' P' E' hP'_E).symm.trans hE'_eq)
  have hlen_eq : LocalSurface2D7000.localInterLength P'.1 x' (localEq S' P' D') = localInter S' P' E' D' := by
    unfold localInter; rw [localInterLength_of_associated _ hassE]
  exact ⟨by dsimp only [S', D', m_k] at hlen_ge hloc_le hE'D'_inter ⊢; omega,
    by dsimp only [S', D', m_k] at hlen_eq hloc_le hE'D'_inter ⊢; omega⟩
theorem exists_blowup_chain_along_ratLiftGraph (S0 : SmoothProjSurface C K)
    {D0 C0 : S0.toProjModel.PrimeDiv} (hDC0 : D0 ≠ C0)
    (P0 : S0.toProjModel.ClosedPt) (hPD0 : P0.onDiv D0) (hPC0 : P0.onDiv C0)
    {z_i : C} {x0 u0 g0 : P0.1}
    (hmax0 : maximalIdeal P0.1 = Ideal.span ({x0, u0} : Set P0.1))
    (hC0_eq : (maximalIdeal C0.1).comap (Subalgebra.inclusion hPC0).toRingHom = Ideal.span ({u0} : Set P0.1))
    (hzk_eq : zk C K - algebraMap C K z_i = u0.1 * g0.1)
    (hg0_ord : S0.ordVal C0 g0.1 = 0)
    (hderZ_x0 : derZ C K x0.1 = 0) (hderZ_u0 : derZ C K u0.1 ≠ 0)
    (hDu0_mem : ∀ a : P0.1, derZ C K a.1 / derZ C K u0.1 ∈ P0.1) :
    Nonempty (BlowupChainData S0 D0 C0 P0 z_i x0 u0 g0) := by
  have hx0_ne0 : x0 ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax0).1
  have hx01 : x0.1 ≠ 0 := fun h => hx0_ne0 (Subtype.ext h)
  have hmax0_swap : maximalIdeal P0.1 = Ideal.span ({u0, x0} : Set P0.1) := by rw [hmax0, Set.pair_comm]
  have hu0_ne0 : u0 ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax0_swap).1
  have hu01 : u0.1 ≠ 0 := fun h => hu0_ne0 (Subtype.ext h)
  have hg0_ne0 : g0 ≠ 0 := fun h0 =>
    zk_sub_const_ne_zero z_i (by rw [hzk_eq, show g0.1 = 0 from congr_arg Subtype.val h0, mul_zero])
  have hg01 : g0.1 ≠ 0 := fun h => hg0_ne0 (Subtype.ext h)

  have hlen_g0_u0 : LocalSurface2D7000.localInterLength P0.1 g0 (localEq S0 P0 C0) =
      LocalSurface2D7000.localInterLength P0.1 g0 u0 := by
    have hass : Associated (localEq S0 P0 C0) u0 :=
      Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S0 P0 C0 hPC0).symm.trans hC0_eq)
    rw [LocalSurface2D7000.localInterLength_comm, localInterLength_of_associated g0 hass,
      LocalSurface2D7000.localInterLength_comm]

  let Du : Derivation C K K := (derZ C K u0.1)⁻¹ • derZ C K
  have hDu_apply : ∀ y : K, Du y = derZ C K y / derZ C K u0.1 := fun y => by
    dsimp only [Du]; rw [smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hDu_x0 : Du x0.1 = 0 := by rw [hDu_apply, hderZ_x0, zero_div]
  have hDu_u0 : Du u0.1 = 1 := by rw [hDu_apply, div_self hderZ_u0]
  have hDu_P0 : ∀ a : P0.1, Du a.1 ∈ P0.1 := fun a => by rw [hDu_apply]; exact hDu0_mem a

  suffices ∀ (N : ℕ) (k : ℕ) (S_k : SmoothProjSurface C K) (hdom_k : Dominates S_k.toProjModel S0.toProjModel)
      (P_k : S_k.toProjModel.ClosedPt) (hPk_map : mapClosedPt hdom_k P_k = P0)
      (hPk_D : P_k.onDiv (strictTransform S_k S0 hdom_k D0))
      (hPk_C : P_k.onDiv (strictTransform S_k S0 hdom_k C0))
      (x_k u_k g_k : P_k.1) (hx_k : x_k.1 = x0.1) (hu_k : u_k.1 = u0.1 / x0.1 ^ k)
      (hmax_k : maximalIdeal P_k.1 = Ideal.span ({x_k, u_k} : Set P_k.1))
      (hCk_eq : (maximalIdeal (strictTransform S_k S0 hdom_k C0).1).comap
        (Subalgebra.inclusion hPk_C).toRingHom = Ideal.span ({u_k} : Set P_k.1))
      (c_sum : ℕ) (hzk_k : zk C K - algebraMap C K z_i = x0.1 ^ (k + c_sum) * (u_k.1 * g_k.1))
      (hg_k_ord : S_k.ordVal (strictTransform S_k S0 hdom_k C0) g_k.1 = 0)
      (hcsum_le : c_sum + LocalSurface2D7000.localInterLength P_k.1 g_k u_k =
        LocalSurface2D7000.localInterLength P0.1 g0 u0)
      (hDu_k : ∀ a : P_k.1, x0.1 ^ k * Du a.1 ∈ P_k.1)
      (I_k : ℕ) (hI_eq : I_k + localInter S_k P_k (strictTransform S_k S0 hdom_k D0)
        (strictTransform S_k S0 hdom_k C0) = localInter S0 P0 D0 C0)
      (hI_le_k : k ≤ I_k)
      (hprev_inv : (k = 0 ∧ I_k = 0 ∧
          inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) =
            inter S_k (canonicalDiv S_k + Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)
              (Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)) ∨
        ∃ m_last : ℕ, 1 ≤ m_last ∧
          multAt P_k.1 (localEq S_k P_k (strictTransform S_k S0 hdom_k D0)) ≤ m_last ∧
          LocalSurface2D7000.localInterLength P_k.1 x_k
            (localEq S_k P_k (strictTransform S_k S0 hdom_k D0)) ≤ m_last ∧
          (2 ≤ m_last → (I_k : ℤ) ≤
            inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) -
            inter S_k (canonicalDiv S_k + Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)
              (Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)))
      (hW_ge : ∀ W0 : S0.toProjModel.PrimeDiv, W0 ≠ D0 →
        P_k.onDiv (strictTransform S_k S0 hdom_k W0) →
        I_k + localInter S_k P_k (strictTransform S_k S0 hdom_k W0)
          (strictTransform S_k S0 hdom_k D0) ≤ localInter S0 P0 W0 D0)
      (hiso_k : ∀ Q : S0.toProjModel.ClosedPt, Q ≠ P0 →
        ∃ Q' : S_k.toProjModel.ClosedPt, Q'.1 = Q.1 ∧ mapClosedPt hdom_k Q' = Q)
      (hN : localInter S_k P_k (strictTransform S_k S0 hdom_k D0) (strictTransform S_k S0 hdom_k C0) ≤ N),
      Nonempty (BlowupChainData S0 D0 C0 P0 z_i x0 u0 g0) by
    have hdom0 : Dominates S0.toProjModel S0.toProjModel := Dominates.refl _
    have hD0_st : strictTransform S0 S0 hdom0 D0 = D0 := Subtype.ext (strictTransform_val S0 S0 hdom0 D0)
    have hC0_st : strictTransform S0 S0 hdom0 C0 = C0 := Subtype.ext (strictTransform_val S0 S0 hdom0 C0)
    have hmap_refl : ∀ Q : S0.toProjModel.ClosedPt, mapClosedPt hdom0 Q = Q := fun Q =>
      mapClosedPt_unique (mapClosedPt_le hdom0 Q) le_rfl
    have hC0_eq_st : (maximalIdeal (strictTransform S0 S0 hdom0 C0).1).comap
        (Subalgebra.inclusion (hC0_st.symm ▸ hPC0)).toRingHom = Ideal.span ({u0} : Set P0.1) := by
      have hgen : ∀ (C' : S0.toProjModel.PrimeDiv) (hEq : C' = C0) (hP' : P0.onDiv C'),
          (maximalIdeal C'.1).comap (Subalgebra.inclusion hP').toRingHom = Ideal.span ({u0} : Set P0.1) := by
        rintro _ rfl _; exact hC0_eq
      exact hgen _ hC0_st _
    exact this (localInter S0 P0 D0 C0) 0 S0 hdom0 P0 (hmap_refl P0)
      (hD0_st.symm ▸ hPD0) (hC0_st.symm ▸ hPC0) x0 u0 g0 rfl (by simp) hmax0
      hC0_eq_st 0 (by simp [hzk_eq])
      (by rw [hC0_st]; exact hg0_ord) (by simp) (fun a => by simp [hDu_P0 a])
      0 (by rw [hD0_st, hC0_st, zero_add]) le_rfl
      (Or.inl ⟨rfl, rfl, by rw [hD0_st]⟩)
      (fun W0 _ _ => by
        have hW0_st : strictTransform S0 S0 hdom0 W0 = W0 := Subtype.ext (strictTransform_val S0 S0 hdom0 W0)
        rw [zero_add, hW0_st, hD0_st])
      (fun Q _ => ⟨Q, rfl, hmap_refl Q⟩) (by rw [hD0_st, hC0_st])
  intro N
  induction N with
  | zero =>
    intro k S_k hdom_k P_k _ hPk_D hPk_C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN0

    exfalso
    have hDC_k : strictTransform S_k S0 hdom_k D0 ≠ strictTransform S_k S0 hdom_k C0 :=
      fun h => hDC0 (strictTransform_injective S_k S0 hdom_k h)
    have hpos : 0 < localInter S_k P_k (strictTransform S_k S0 hdom_k D0) (strictTransform S_k S0 hdom_k C0) :=
      (localInter_pos_iff S_k P_k hDC_k).mpr ⟨hPk_D, hPk_C⟩
    omega
  | succ N ih =>
    intro k S_k hdom_k P_k hPk_map hPk_D hPk_C x_k u_k g_k hx_k hu_k hmax_k hCk_eq
      c_sum hzk_k hg_k_ord hcsum_le hDu_k I_k hI_eq hI_le_k hprev_inv hW_ge hiso_k hN
    let D_k := strictTransform S_k S0 hdom_k D0
    let C_k := strictTransform S_k S0 hdom_k C0
    have hDC_k : D_k ≠ C_k := fun h => hDC0 (strictTransform_injective S_k S0 hdom_k h)
    let S' := blowupPoint S_k P_k
    let hdom_step := blowupPoint_dominates S_k P_k
    let hdom' := hdom_step.trans hdom_k
    let D' := strictTransform S' S_k hdom_step D_k
    let C' := strictTransform S' S_k hdom_step C_k
    let E' := excDiv S_k P_k
    have hD'_tr : D' = strictTransform S' S0 hdom' D0 := strictTransform_trans S' S_k S0 hdom_step hdom_k D0
    have hC'_tr : C' = strictTransform S' S0 hdom' C0 := strictTransform_trans S' S_k S0 hdom_step hdom_k C0

    obtain ⟨P', hB_le, hP'_loc, hP'_C, hP'_E, hP'_map_k, hmax', hP'_uniq, hE'_eq, hC'_eq⟩ :=
      blowup_param_zero_pt_spec S_k P_k hmax_k C_k hPk_C hCk_eq
    let B := blowupChartSubalg P_k x_k u_k
    let x' : P'.1 := ⟨x_k.1, hB_le (le_blowupChartSubalg P_k x_k u_k x_k.2)⟩
    let u' : P'.1 := ⟨u_k.1 / x_k.1, hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩
    have hx'_eq : x'.1 = x0.1 := hx_k
    have hu'_eq : u'.1 = u0.1 / x0.1 ^ (k + 1) := by
      change u_k.1 / x_k.1 = u0.1 / x0.1 ^ (k + 1)
      rw [hu_k, hx_k, div_div, pow_succ]
    have hP'_map : mapClosedPt hdom' P' = P0 := by
      rw [mapClosedPt_trans hdom_step hdom_k P', hP'_map_k, hPk_map]

    let m_k : ℕ := multAt P_k.1 (localEq S_k P_k D_k)
    have hm_k_pos : 1 ≤ m_k := (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_k P_k D_k)).mpr
      (IsLocalRing.le_maximalIdeal
        (localEq_span_of_onDiv S_k P_k D_k hPk_D ▸ (primeDiv_comap_height_one S_k P_k D_k hPk_D).1).ne_top
        (Ideal.subset_span rfl))
    have hmult_Ck : multAt P_k.1 (localEq S_k P_k C_k) = 1 :=
      (strictTransform_param_meets_excDiv_unique S_k P_k (by rw [hmax_k, Set.pair_comm]) C_k hPk_C hCk_eq).1
    have hDC_drop : localInter S_k P_k D_k C_k = m_k + localInter S' P' D' C' := by
      have hsum := sum_localInter_strictTransform_over_pt S_k P_k hDC_k
      dsimp only at hsum
      rw [hmult_Ck, mul_one] at hsum
      have hterm : ∑ Q ∈ ((finite_common_closedPt S' (fun h => hDC_k (strictTransform_injective S' S_k hdom_step h))).toFinset).filter
          (fun Q => Q.onDiv E'), localInter S' Q D' C' = localInter S' P' D' C' := by
        by_cases hP'D : P'.onDiv D'
        · rw [Finset.sum_eq_single P']
          · intro Q hQ hQP'
            obtain ⟨hQDC, hQE⟩ := Finset.mem_filter.mp hQ
            obtain ⟨_, hQC⟩ :=
              (finite_common_closedPt S' (fun h => hDC_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mp hQDC
            exact absurd ((hP'_uniq Q).mp ⟨hQC, hQE⟩) hQP'
          · intro hnot
            exfalso; apply hnot
            exact Finset.mem_filter.mpr
              ⟨(finite_common_closedPt S' (fun h => hDC_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mpr
                ⟨hP'D, hP'_C⟩, hP'_E⟩
        · rw [localInter_eq_zero_of_not_onDiv_left S' P' hP'D, Finset.sum_eq_zero]
          intro Q hQ
          obtain ⟨hQDC, hQE⟩ := Finset.mem_filter.mp hQ
          obtain ⟨hQD, hQC⟩ :=
            (finite_common_closedPt S' (fun h => hDC_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mp hQDC
          have hQP' : Q = P' := (hP'_uniq Q).mp ⟨hQC, hQE⟩
          exact absurd (hQP' ▸ hQD) hP'D
      rw [hterm] at hsum; omega

    have hadj_drop :
        inter S_k (canonicalDiv S_k + Finsupp.single D_k 1) (Finsupp.single D_k 1) =
          inter S' (canonicalDiv S' + Finsupp.single D' 1) (Finsupp.single D' 1) +
            (m_k : ℤ) * ((m_k : ℤ) - 1) :=
      blowup_adjunction_drop S_k P_k D_k

    have hg_k_ne0 : g_k ≠ 0 := fun h0 =>
      zk_sub_const_ne_zero z_i (by rw [hzk_k, show g_k.1 = 0 from congr_arg Subtype.val h0, mul_zero, mul_zero])
    have hg_k1 : g_k.1 ≠ 0 := fun h => hg_k_ne0 (Subtype.ext h)
    let c_k : ℕ := multAt P_k.1 g_k
    obtain ⟨hg'_mem_B, hg'_ord_E, hg'_ord_C, hlen_step, hdeg_g'⟩ :=
      blowup_step_g_factor S_k P_k C_k hPk_C hmax_k hCk_eq hg_k_ne0 hg_k_ord P' hB_le hP'_C hP'_E hmax' hP'_uniq hC'_eq
    let g'B : B := ⟨g_k.1 / x_k.1 ^ c_k, hg'_mem_B⟩
    let g' : P'.1 := ⟨g_k.1 / x_k.1 ^ c_k, hB_le hg'_mem_B⟩
    have hzk' : zk C K - algebraMap C K z_i = x0.1 ^ (k + 1 + (c_sum + c_k)) * (u'.1 * g'.1) := by
      rw [hzk_k]; change _ = x0.1 ^ (k + 1 + (c_sum + c_k)) * ((u_k.1 / x_k.1) * (g_k.1 / x_k.1 ^ c_k))
      rw [hx_k]
      have hexp : k + 1 + (c_sum + c_k) = (k + c_sum) + (1 + c_k) := by omega
      have hpow : x0.1 ^ (k + 1 + (c_sum + c_k)) = x0.1 ^ (k + c_sum) * (x0.1 * x0.1 ^ c_k) := by
        rw [hexp, pow_add, pow_add x0.1 1 c_k, pow_one]
      rw [hpow]
      field_simp [hx01, pow_ne_zero c_k hx01]
    have hcsum'_le : (c_sum + c_k) + LocalSurface2D7000.localInterLength P'.1 g' u' =
        LocalSurface2D7000.localInterLength P0.1 g0 u0 := by
      dsimp only [g', u', c_k] at hlen_step ⊢; omega

    let D_next : Derivation C K K := (x0.1 ^ (k + 1)) • Du
    have hDnext_P : ∀ a : P_k.1, ∃ b : P_k.1, D_next a.1 = x_k.1 * b.1 := fun a => by
      refine ⟨⟨x0.1 ^ k * Du a.1, hDu_k a⟩, ?_⟩
      dsimp only [D_next]; rw [smul_apply, smul_eq_mul, hx_k, pow_succ']; ring
    have hDnext_w : D_next (u_k.1 / x_k.1) = 1 := by
      dsimp only [D_next]; rw [smul_apply, smul_eq_mul, hu_k, hx_k, div_div, ← pow_succ]
      rw [div_eq_mul_inv, Du.leibniz, Derivation.leibniz_inv, Du.leibniz_pow, hDu_x0, hDu_u0]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_zero]
      field_simp [pow_ne_zero (k + 1) hx01]; simp
    have hDnext_B_and_quot := blowupChartQuotHom_der_eq_derivative S_k P_k hmax_k D_next hDnext_P hDnext_w
    have hDu_next : ∀ a : P'.1, x0.1 ^ (k + 1) * Du a.1 ∈ P'.1 := fun a => by
      obtain ⟨hQ, hloc⟩ := hP'_loc
      have := hQ.isPrime
      have ha_loc : a.1 ∈ @locSubalgebra C K _ _ _ (blowupChartSubalg P_k x_k u_k) _ hQ.isPrime :=
        (Set.ext_iff.mp (congr_arg SetLike.coe hloc) a.1).mp a.2
      have hmem := der_mem_locSubalgebra_of_mem D_next hDnext_B_and_quot.1 ⟨a.1, ha_loc⟩
      have heq : D_next a.1 = x0.1 ^ (k + 1) * Du a.1 := by
        dsimp only [D_next]; rw [smul_apply, smul_eq_mul]
      exact (Set.ext_iff.mp (congr_arg SetLike.coe hloc) (x0.1 ^ (k + 1) * Du a.1)).mpr (heq ▸ hmem)

    have hiso' : ∀ Q : S0.toProjModel.ClosedPt, Q ≠ P0 →
        ∃ Q' : S'.toProjModel.ClosedPt, Q'.1 = Q.1 ∧ mapClosedPt hdom' Q' = Q := by
      intro Q hQne
      obtain ⟨Qk, hQk_eq, hQk_map⟩ := hiso_k Q hQne
      have hQk_ne : Qk ≠ P_k := fun h => hQne (hQk_map.symm.trans (h ▸ hPk_map))
      obtain ⟨Q', hQ'_eq⟩ := (blowupPoint_iso_off_pt S_k P_k Qk hQk_ne).2
      refine ⟨Q', hQ'_eq.trans hQk_eq, ?_⟩
      rw [mapClosedPt_trans hdom_step hdom_k Q',
        mapClosedPt_unique (mapClosedPt_le hdom_step Q') (le_of_eq hQ'_eq.symm), hQk_map]

    by_cases hP'D : P'.onDiv D'
    ·
      have hN' : localInter S' P' D' C' ≤ N := by dsimp only [D_k, C_k] at hDC_drop; omega

      have hprev_inv' : ∃ m_last : ℕ, 1 ≤ m_last ∧
          multAt P'.1 (localEq S' P' D') ≤ m_last ∧
          LocalSurface2D7000.localInterLength P'.1 x' (localEq S' P' D') ≤ m_last ∧
          (2 ≤ m_last → ((I_k + m_k : ℕ) : ℤ) ≤
            inter S0 (canonicalDiv S0 + Finsupp.single D0 1) (Finsupp.single D0 1) -
            inter S' (canonicalDiv S' + Finsupp.single D' 1) (Finsupp.single D' 1)) := by
        have hmt := blowup_step_mult_and_tang_le S_k P_k D_k P' hP'_E hP'D hmax' hE'_eq
        refine ⟨m_k, hm_k_pos, hmt.1, hmt.2, ?_⟩
        intro hm2
        have hmk_sq : (m_k : ℤ) ≤ (m_k : ℤ) * ((m_k : ℤ) - 1) := by
          have : (2 : ℤ) ≤ (m_k : ℤ) := by exact_mod_cast hm2
          nlinarith
        rcases hprev_inv with ⟨_, hIk0, hadj0⟩ | ⟨m_last, _, hm_le, _, himp⟩
        · push_cast; rw [hIk0, Nat.cast_zero, zero_add]; linarith
        · have hIk_le := himp (le_trans hm2 hm_le)
          push_cast; linarith

      have hW_ge' : ∀ W0 : S0.toProjModel.PrimeDiv, W0 ≠ D0 →
          P'.onDiv (strictTransform S' S0 hdom' W0) →
          (I_k + m_k) + localInter S' P' (strictTransform S' S0 hdom' W0) (strictTransform S' S0 hdom' D0) ≤
            localInter S0 P0 W0 D0 := by
        intro W0 hWD0 hP'W
        let W_k := strictTransform S_k S0 hdom_k W0
        let W' := strictTransform S' S_k hdom_step W_k
        have hW'_tr : W' = strictTransform S' S0 hdom' W0 := strictTransform_trans S' S_k S0 hdom_step hdom_k W0
        rw [← hW'_tr] at hP'W
        rw [← hW'_tr, ← hD'_tr]
        have hPk_W : P_k.onDiv W_k := by
          change P_k.1 ≤ W_k.1
          rw [← strictTransform_val S' S_k hdom_step W_k]
          exact (hP'_map_k ▸ mapClosedPt_le hdom_step P').trans hP'W
        have hWD_k : W_k ≠ D_k := fun h => hWD0 (strictTransform_injective S_k S0 hdom_k h)
        have hW_mult : 1 ≤ multAt P_k.1 (localEq S_k P_k W_k) :=
          (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_k P_k W_k)).mpr
            (IsLocalRing.le_maximalIdeal
              (localEq_span_of_onDiv S_k P_k W_k hPk_W ▸ (primeDiv_comap_height_one S_k P_k W_k hPk_W).1).ne_top
              (Ideal.subset_span rfl))
        have hdropW := sum_localInter_strictTransform_over_pt S_k P_k hWD_k
        dsimp only at hdropW
        have hP'_le_sum : localInter S' P' W' D' ≤
            ∑ Q ∈ ((finite_common_closedPt S' (fun h => hWD_k (strictTransform_injective S' S_k hdom_step h))).toFinset).filter
              (fun Q => Q.onDiv E'), localInter S' Q W' D' :=
          Finset.single_le_sum (f := fun Q => localInter S' Q W' D') (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr
              ⟨(finite_common_closedPt S' (fun h => hWD_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mpr
                ⟨hP'W, hP'D⟩, hP'_E⟩)
        have hmul_ge : m_k ≤ multAt P_k.1 (localEq S_k P_k W_k) * m_k := Nat.le_mul_of_pos_left m_k hW_mult
        have hle_WD : m_k + localInter S' P' W' D' ≤ localInter S_k P_k W_k D_k := by
          dsimp only [m_k, S', hdom_step, W', D', E'] at hdropW hP'_le_sum hmul_ge ⊢
          omega
        have hihW := hW_ge W0 hWD0 hPk_W
        dsimp only [W_k, D_k] at hle_WD
        omega
      have hC'_eq_st : (maximalIdeal (strictTransform S' S0 hdom' C0).1).comap
          (Subalgebra.inclusion (hC'_tr ▸ hP'_C)).toRingHom = Ideal.span ({u'} : Set P'.1) := by
        have hgen : ∀ (C'' : S'.toProjModel.PrimeDiv) (hEq : C' = C'') (hP'' : P'.onDiv C''),
            (maximalIdeal C''.1).comap (Subalgebra.inclusion hP'').toRingHom = Ideal.span ({u'} : Set P'.1) := by
          rintro _ rfl _; exact hC'_eq
        exact hgen _ hC'_tr _
      exact ih (k + 1) S' hdom' P' hP'_map (hD'_tr ▸ hP'D) (hC'_tr ▸ hP'_C)
        x' u' g' hx'_eq hu'_eq hmax' hC'_eq_st
        (c_sum + c_k) hzk' (by rw [← hC'_tr]; exact hg'_ord_C) hcsum'_le hDu_next
        (I_k + m_k) (by rw [← hD'_tr, ← hC'_tr]; dsimp only [D_k, C_k] at hDC_drop; omega) (by omega)
        (Or.inr (by rwa [← hD'_tr])) hW_ge' hiso' (by rw [← hD'_tr, ← hC'_tr]; exact hN')
    ·
      have hloc_end : localInter S' P' D' C' = 0 := localInter_eq_zero_of_not_onDiv_left S' P' hP'D C'
      have hI_final : I_k + m_k = localInter S0 P0 D0 C0 := by dsimp only [D_k, C_k] at hDC_drop; omega

      let n_r : ℕ := k + 1 + (c_sum + c_k)
      let Φ_r : B := ⟨u_k.1 / x_k.1, div_mem_blowupChartSubalg P_k x_k u_k⟩ * g'B
      have hΦ_val : zk C K - algebraMap C K z_i = x0.1 ^ n_r * Φ_r.1 := hzk'
      have hn_r_pos : 1 ≤ n_r := by omega
      have hn_r_le : n_r ≤ localInter S0 P0 D0 C0 + LocalSurface2D7000.localInterLength P0.1 g0 u0 := by omega
      have hu'_ord_E : S'.ordVal E' (u_k.1 / x_k.1) = 0 := by
        have hu_k0 : u_k ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
          (by rw [hmax_k, Set.pair_comm])).1
        have hx_k0 : x_k ≠ 0 := (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_k).1
        rw [ordVal_div S' E' (fun h => hu_k0 (Subtype.ext h)) (fun h => hx_k0 (Subtype.ext h)),
          ordVal_excDiv_eq_multAt S_k P_k hu_k0, ordVal_excDiv_eq_multAt S_k P_k hx_k0,
          (param_left_multAt_one (by rw [hmax_k, Set.pair_comm])).2, (param_left_multAt_one hmax_k).2, sub_self]
      have hordE_Φ : S'.ordVal E' Φ_r.1 = 0 := by
        have hu'_ne0 : u_k.1 / x_k.1 ≠ 0 :=
          div_ne_zero (fun h => (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
            (by rw [hmax_k, Set.pair_comm])).1 (Subtype.ext h)) (hx_k.symm ▸ hx01)
        have hg'_ne0 : g'B.1 ≠ 0 := div_ne_zero hg_k1 (pow_ne_zero c_k (hx_k.symm ▸ hx01))
        change S'.ordVal E' ((u_k.1 / x_k.1) * g'B.1) = 0
        rw [ordVal_mul S' E' hu'_ne0 hg'_ne0, hu'_ord_E, hg'_ord_E, add_zero]
      have hφ_ne0 : blowupChartQuotHom S_k P_k hmax_k Φ_r ≠ 0 := by
        intro h0
        have hker : Φ_r ∈ RingHom.ker (blowupChartQuotHom S_k P_k hmax_k) := h0
        rw [blowupChartQuotHom_ker S_k P_k hmax_k, Ideal.mem_span_singleton] at hker
        obtain ⟨c, hc⟩ := hker
        have hΦ_ne0 : Φ_r.1 ≠ 0 := fun h => zk_sub_const_ne_zero z_i (by rw [hΦ_val, h, mul_zero])
        have hΦ_eq_xc : Φ_r.1 = x_k.1 * c.1 := by
          have h1 := congr_arg Subtype.val hc; exact h1
        have hc_ne0 : c.1 ≠ 0 := fun h => hΦ_ne0 (by rw [hΦ_eq_xc, h, mul_zero])
        have hord_c : 0 ≤ S'.ordVal E' c.1 := (dvrOrd_nonneg_iff E'.1 hc_ne0).mpr (by
          rw [excDiv_val_eq_excDVR S_k P_k hmax_k]
          exact @le_locSubalgebra C K _ _ _ B _ (blowupChart_excIdeal_prime S_k P_k hmax_k).1 c.1 c.2)
        have hord_x : S'.ordVal E' x_k.1 = 1 := by
          rw [ordVal_excDiv_eq_multAt S_k P_k (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_k).1]
          exact_mod_cast (param_left_multAt_one hmax_k).2
        have hord_mul : S'.ordVal E' Φ_r.1 = S'.ordVal E' x_k.1 + S'.ordVal E' c.1 := by
          rw [hΦ_eq_xc]
          exact ordVal_mul S' E' (hx_k.symm ▸ hx01) hc_ne0
        omega
      have hφ_zero : (blowupChartQuotHom S_k P_k hmax_k Φ_r).eval 0 = 0 := by
        dsimp only [Φ_r]
        rw [map_mul, blowupChartQuotHom_tB S_k P_k hmax_k, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
      have hφ_deg : (blowupChartQuotHom S_k P_k hmax_k Φ_r).natDegree ≤ n_r := by
        have hdeg_Φ : (blowupChartQuotHom S_k P_k hmax_k Φ_r).natDegree ≤ 1 + c_k := by
          dsimp only [Φ_r]; rw [map_mul, blowupChartQuotHom_tB S_k P_k hmax_k]
          calc (Polynomial.X * blowupChartQuotHom S_k P_k hmax_k g'B).natDegree
              ≤ Polynomial.X.natDegree + (blowupChartQuotHom S_k P_k hmax_k g'B).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 1 + c_k := by rw [Polynomial.natDegree_X]; dsimp only [g'B, c_k] at hdeg_g' ⊢; omega
        omega

      have hDnext_Φ : D_next Φ_r.1 = x0.1 ^ (k + 1) * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r := by
        have hΦ_div : Φ_r.1 = (zk C K - algebraMap C K z_i) * (x0.1 ^ n_r)⁻¹ := by
          rw [← div_eq_mul_inv]; exact eq_div_of_mul_eq (pow_ne_zero n_r hx01) (by rw [mul_comm, ← hΦ_val])
        rw [hΦ_div]
        dsimp only [D_next]; rw [smul_apply, smul_eq_mul, hDu_apply]
        rw [(derZ C K).leibniz, Derivation.leibniz_inv, (derZ C K).leibniz_pow, hderZ_x0,
          map_sub, derZ_z0, Derivation.map_algebraMap, sub_zero]
        simp only [smul_eq_mul, nsmul_eq_mul, mul_zero]
        field_simp [hderZ_u0, pow_ne_zero n_r hx01]; simp
      have hDw_Φ_mem : x0.1 ^ (k + 1) * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r ∈ B :=
        hDnext_Φ ▸ hDnext_B_and_quot.1 Φ_r
      have hDw_Φ_quot : blowupChartQuotHom S_k P_k hmax_k
          ⟨x0.1 ^ (k + 1) * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r, hDw_Φ_mem⟩ =
          (blowupChartQuotHom S_k P_k hmax_k Φ_r).derivative := by
        have hsub : (⟨x0.1 ^ (k + 1) * (derZ C K u0.1)⁻¹ / x0.1 ^ n_r, hDw_Φ_mem⟩ : B) =
            ⟨D_next Φ_r.1, hDnext_B_and_quot.1 Φ_r⟩ := Subtype.ext hDnext_Φ.symm
        rw [hsub]; exact hDnext_B_and_quot.2 Φ_r (hDnext_B_and_quot.1 Φ_r)
      refine ⟨{
        r := k + 1
        hr_pos := Nat.succ_pos k
        S_prev := S_k
        hdom_prev := hdom_k
        P_prev := P_k
        hP_prev_map := hPk_map
        hP_prev_D := hPk_D
        hP_prev_C := hPk_C
        x_prev := x_k
        u_prev := u_k
        hx_prev := hx_k
        hu_prev := by simpa using hu_k
        hmax_prev := hmax_k
        hC_prev_eq := hCk_eq
        P_end := P'
        hP_end_C := hP'_C
        hP_end_E := hP'_E
        hP_end_not_D := hP'D
        hP_end_uniq := hP'_uniq
        hP_end_loc := hP'_loc
        hdrop_ge_all_of_m2 := fun hm2 => by
          have hmk_sq : (m_k : ℤ) ≤ (m_k : ℤ) * ((m_k : ℤ) - 1) := by
            have : (2 : ℤ) ≤ (m_k : ℤ) := by exact_mod_cast hm2
            nlinarith
          rcases hprev_inv with ⟨_, hIk0, hadj0⟩ | ⟨m_last, _, hm_le, _, himp⟩
          · have hloc_eq : (localInter S0 P0 D0 C0 : ℤ) = (m_k : ℤ) := by omega
            linarith
          · have hIk_le := himp (le_trans hm2 hm_le)
            have hloc_eq : (localInter S0 P0 D0 C0 : ℤ) = (I_k : ℤ) + (m_k : ℤ) := by exact_mod_cast hI_final.symm
            linarith
        hdrop_ge_sub_one_of_tang := fun hm1 htang => by
          have hmk1 : m_k = 1 := hm1
          have hmk0 : (m_k : ℤ) * ((m_k : ℤ) - 1) = 0 := by rw [hmk1]; ring
          rcases hprev_inv with ⟨_, hIk0, hadj0⟩ | ⟨m_last, _, _, hlen_le, himp⟩
          · have hloc_eq : (localInter S0 P0 D0 C0 : ℤ) = 1 := by omega
            linarith
          · have hIk_le := himp (le_trans htang hlen_le)
            have hloc_eq : (localInter S0 P0 D0 C0 : ℤ) = (I_k : ℤ) + 1 := by
              have : localInter S0 P0 D0 C0 = I_k + 1 := by omega
              exact_mod_cast this
            linarith
        n_r := n_r
        hn_r_pos := hn_r_pos
        hn_r_le := hn_r_le
        Φ_r := Φ_r
        hΦ_val := hΦ_val
        hordE_Φ := hordE_Φ
        hφ_ne0 := hφ_ne0
        hφ_deg := hφ_deg
        hφ_zero := hφ_zero
        hDw_Φ_mem := hDw_Φ_mem
        hDw_Φ_quot := hDw_Φ_quot
        hW_inter_ge := fun W0 hWD0 ⟨Q, hQE, hQW⟩ => by
          let W_k := strictTransform S_k S0 hdom_k W0
          let W' := strictTransform S' S_k hdom_step W_k
          have hW'_tr : W' = strictTransform S' S0 hdom' W0 := strictTransform_trans S' S_k S0 hdom_step hdom_k W0
          rw [← hW'_tr] at hQW
          have hQ_map : mapClosedPt hdom_step Q = P_k := mapClosedPt_eq_of_onDiv_excDiv S_k P_k Q hQE
          have hPk_W : P_k.onDiv W_k := by
            change P_k.1 ≤ W_k.1
            rw [← strictTransform_val S' S_k hdom_step W_k]
            exact (hQ_map ▸ mapClosedPt_le hdom_step Q).trans hQW
          have hWD_k : W_k ≠ D_k := fun h => hWD0 (strictTransform_injective S_k S0 hdom_k h)
          have hW_mult : 1 ≤ multAt P_k.1 (localEq S_k P_k W_k) :=
            (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_k P_k W_k)).mpr
              (IsLocalRing.le_maximalIdeal
                (localEq_span_of_onDiv S_k P_k W_k hPk_W ▸ (primeDiv_comap_height_one S_k P_k W_k hPk_W).1).ne_top
                (Ideal.subset_span rfl))
          have hdropW := sum_localInter_strictTransform_over_pt S_k P_k hWD_k
          dsimp only at hdropW
          have hmul_ge : m_k ≤ multAt P_k.1 (localEq S_k P_k W_k) * m_k := Nat.le_mul_of_pos_left m_k hW_mult
          have hle_WD : m_k ≤ localInter S_k P_k W_k D_k := by
            dsimp only [m_k] at hmul_ge ⊢
            omega
          have hihW := hW_ge W0 hWD0 hPk_W
          dsimp only [W_k, D_k] at hle_WD
          omega
        hiso_off_P0 := hiso'
      }⟩
end BlowupChain
end
end BranchContactChain7000
end
end UnitLegacyPart061

section UnitLegacyPart064
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace CoreMode0Hodge7000
open SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000 SurfaceCanonical7000
open CurveFiberDeg7000 TameJung7000 P2CechHodge7000
open BranchContactCore7000 BranchContactHoriz7000 MobileSystem7000
open scoped BigOperators Classical Polynomial
noncomputable section
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
  [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
section HodgeWrapper
theorem hodge_perp_comb_nonpos {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (M : S.Div)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (w : ι → ℚ) :
    let A := poleDivX S
    let B := poleDivZ S
    let d : ℚ := (inter S A B : ℚ)
    let x : ℚ := (inter S M B : ℚ) / d
    (inter S M M : ℚ) - 2 * (inter S M A : ℚ) * x +
      2 * ∑ i ∈ I, w i * ((inter S M (Finsupp.single (C_i i) 1) : ℚ) - x) -
      ∑ i ∈ I, (w i) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i) 1) : ℚ) ≤ 0 := by
  dsimp only
  let A := poleDivX S
  let B := poleDivZ S
  let d : ℚ := (inter S A B : ℚ)
  have hd_pos : (0 : ℚ) < d := Int.cast_pos.mpr hAB
  have hd_ne0 : d ≠ 0 := ne_of_gt hd_pos
  let x : ℚ := (inter S M B : ℚ) / d
  let Wsum : ℚ := ∑ i : {j // j ∈ I}, w i.1
  let uA : ℚ := -x
  let uB : ℚ := -((inter S M A : ℚ) + Wsum) / d

  let Idx := Fin 3 ⊕ {j // j ∈ I}
  let coeff : Idx → ℚ := fun t => match t with
    | Sum.inl 0 => 1
    | Sum.inl 1 => uA
    | Sum.inl 2 => uB
    | Sum.inr i => w i.1
  let divs : Idx → S.Div := fun t => match t with
    | Sum.inl 0 => M
    | Sum.inl 1 => A
    | Sum.inl 2 => B
    | Sum.inr i => Finsupp.single (C_i i.1) 1
  have hCA : ∀ i : {j // j ∈ I}, inter S (Finsupp.single (C_i i.1) 1) A = 1 := fun i => by
    rw [inter_comm]; exact (hG i.1 i.2).2
  have hCB : ∀ i : {j // j ∈ I}, inter S (Finsupp.single (C_i i.1) 1) B = 0 := fun i => by
    rw [inter_comm]; exact ratLiftGraph_inter_B_eq_zero hnoZ (hG i.1 i.2)
  have hCC : ∀ i j : {k // k ∈ I},
      inter S (Finsupp.single (C_i i.1) 1) (Finsupp.single (C_i j.1) 1) =
        if i = j then -(inter S (differentDiv S) (Finsupp.single (C_i i.1) 1)) else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]
      have hadj := (ratLiftGraph_adjunction hnoX hnoZ (hG i.1 i.2)).2
      linarith
    · rw [ite_eq_right hij]
      have hne_z : z i.1 ≠ z j.1 := fun h => hij (Subtype.ext (hz_inj i.2 j.2 h))
      exact (ratLiftGraph_disjoint hnoZ hne_z (hG i.1 i.2) (hG j.1 j.2)).2.2
  have hAA' : inter S A A = 0 := hAA
  have hBB' : inter S B B = 0 := hBB
  have hBA' : inter S B A = inter S A B := inter_comm S B A
  have hd_eq : (inter S A B : ℚ) = d := rfl
  have hperpA : ∑ t : Idx, coeff t * (inter S (divs t) A : ℚ) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    dsimp only [coeff, divs]
    simp only [hAA', hBA', hCA, Int.cast_zero, Int.cast_one, mul_zero, mul_one, one_mul, add_zero]
    rw [hd_eq]
    have hW : ∑ x : {j // j ∈ I}, w x.1 = Wsum := rfl
    rw [hW]; dsimp only [uB]; field_simp [hd_ne0]; ring
  have hperpB : ∑ t : Idx, coeff t * (inter S (divs t) B : ℚ) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    dsimp only [coeff, divs]
    simp only [hBB', hCB, Int.cast_zero, mul_zero, one_mul, add_zero, Finset.sum_const_zero]
    rw [hd_eq]; dsimp only [uA, x]; field_simp [hd_ne0]; ring
  have hform := P2CechHodge7000.hodge_perp_AB_form_nonpos S A B hAA hBB hAB coeff divs hperpA hperpB

  have hexp : ∑ t : Idx, ∑ s : Idx, coeff t * coeff s * (inter S (divs t) (divs s) : ℚ) =
      (inter S M M : ℚ) - 2 * (inter S M A : ℚ) * x +
      2 * ∑ i ∈ I, w i * ((inter S M (Finsupp.single (C_i i) 1) : ℚ) - x) -
      ∑ i ∈ I, (w i) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i) 1) : ℚ) := by
    have hinner_gen : ∀ (c0 : ℚ) (D0 : S.Div),
        ∑ s : Idx, c0 * coeff s * (inter S D0 (divs s) : ℚ) =
        c0 * ((inter S D0 M : ℚ) +
          uA * (inter S D0 A : ℚ) +
          uB * (inter S D0 B : ℚ) +
          ∑ i : {j // j ∈ I}, w i.1 * (inter S D0 (Finsupp.single (C_i i.1) 1) : ℚ)) := fun c0 D0 => by
      rw [Fintype.sum_sum_type, Fin.sum_univ_three]
      dsimp only [coeff, divs]
      rw [mul_add, mul_add, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    have hinner_inr : ∀ i : {j // j ∈ I},
        ∑ s : Idx, coeff (Sum.inr i) * coeff s * (inter S (divs (Sum.inr i)) (divs s) : ℚ) =
        w i.1 * ((inter S M (Finsupp.single (C_i i.1) 1) : ℚ) + uA) -
        (w i.1) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i.1) 1) : ℚ) := fun i => by
      rw [Fintype.sum_sum_type, Fin.sum_univ_three]
      dsimp only [coeff, divs]
      simp only [hCA, hCB, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero,
        inter_comm S (Finsupp.single (C_i i.1) 1) M]
      have hdiag : ∑ j : {k // k ∈ I}, w i.1 * w j.1 *
          (inter S (Finsupp.single (C_i i.1) 1) (Finsupp.single (C_i j.1) 1) : ℚ) =
          -(w i.1) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i.1) 1) : ℚ) := by
        rw [Finset.sum_eq_single i]
        · rw [hCC i i, ite_eq_left rfl, Int.cast_neg]; ring
        · intro j _ hji; rw [hCC i j, ite_eq_right hji.symm, Int.cast_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hdiag]; ring
    rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    simp_rw [hinner_inr, hinner_gen]
    dsimp only [coeff, divs]
    simp only [hAA', hBB', hBA', inter_comm S A M, inter_comm S B M,
      inter_comm S A (Finsupp.single (C_i _) 1), inter_comm S B (Finsupp.single (C_i _) 1),
      hCA, hCB, Int.cast_zero, Int.cast_one, mul_zero, mul_one, one_mul, add_zero,
      Finset.sum_const_zero, Finset.sum_sub_distrib]
    have hsum_att1 : ∑ i : {j // j ∈ I}, w i.1 * (inter S M (Finsupp.single (C_i i.1) 1) : ℚ) =
        ∑ i ∈ I, w i * (inter S M (Finsupp.single (C_i i) 1) : ℚ) := by
      rw [← Finset.sum_attach I fun i => w i * (inter S M (Finsupp.single (C_i i) 1) : ℚ)]; rfl
    have hsum_att2 : ∑ i : {j // j ∈ I}, (w i.1) ^ 2 *
        (inter S (differentDiv S) (Finsupp.single (C_i i.1) 1) : ℚ) =
        ∑ i ∈ I, (w i) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i) 1) : ℚ) := by
      rw [← Finset.sum_attach I fun i => (w i) ^ 2 * (inter S (differentDiv S) (Finsupp.single (C_i i) 1) : ℚ)]; rfl
    have hsum_att3 : ∑ i : {j // j ∈ I}, w i.1 * ((inter S M (Finsupp.single (C_i i.1) 1) : ℚ) + uA) =
        ∑ i ∈ I, w i * (inter S M (Finsupp.single (C_i i) 1) : ℚ) + uA * Wsum := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_att1]
      dsimp only [Wsum]; ring
    have hsum_rhs : ∑ i ∈ I, w i * ((inter S M (Finsupp.single (C_i i) 1) : ℚ) - x) =
        ∑ i ∈ I, w i * (inter S M (Finsupp.single (C_i i) 1) : ℚ) - x * Wsum := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hW : ∑ i ∈ I, w i = Wsum := by rw [← Finset.sum_attach I w]; rfl
      rw [hW]; ring
    rw [hsum_att1, hsum_att2, hsum_att3, hsum_rhs]
    have hMB : (inter S M B : ℚ) = x * d := by dsimp only [x]; field_simp [hd_ne0]
    have hd_eq : (inter S A B : ℚ) = d := rfl
    have huA_eq : uA = -x := rfl
    rw [hd_eq, hMB, huA_eq]; ring
  linarith
lemma horiz_different_self_inter_bounds {S : SmoothProjSurface C K}
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1)) :
    let R := differentDiv S
    let D := redHorizDifferent S
    let E := vertDifferent S
    (0 ≤ inter S R R) ∧
    (inter S D D ≤ inter S R R) ∧
    (inter S R D ≤ inter S R R) ∧
    (inter S D (poleDivX S) ≤ inter S R (poleDivX S) - inter S E (poleDivX S)) ∧
    (inter S D (poleDivZ S) ≤ inter S R (poleDivZ S)) ∧
    (0 ≤ inter S D (poleDivZ S)) := by
  dsimp only
  let R := differentDiv S
  let R_h := horizDifferent S
  let D := redHorizDifferent S
  let E := vertDifferent S
  have hR_nn : 0 ≤ R := differentDiv_nonneg S
  have hE_nn : 0 ≤ E := vertDifferent_nonneg S
  have hD_nn : 0 ≤ D := redHorizDifferent_nonneg S
  have hRh_sub_D : 0 ≤ R_h - D := fun W => by
    change (0 : ℤ) ≤ R_h W - D W
    have hle : D W ≤ R_h W := redHorizDifferent_le_horizDifferent S W
    omega
  have hR_split : R = R_h + E := differentDiv_eq_horiz_add_vert S
  have hnef_eff : ∀ F : S.Div, 0 ≤ F → 0 ≤ inter S R F := fun F hF => by
    conv_rhs => rw [← Finsupp.sum_single F]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W _ => ?_
    rw [show Finsupp.single W (F W) = (F W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    exact mul_nonneg (div_nonneg_apply hF W) (hnef W)
  have hRR_nn : 0 ≤ inter S R R := hnef_eff R hR_nn
  have hRE_nn : 0 ≤ inter S R E := hnef_eff E hE_nn
  have hR_Rh_sub_D : 0 ≤ inter S R (R_h - D) := hnef_eff (R_h - D) hRh_sub_D

  have hED_nn : 0 ≤ inter S E D := by
    refine inter_nonneg_of_effective_disjoint hE_nn hD_nn (Finset.disjoint_left.mpr fun W hWE hWD => ?_)
    have hneE := Finsupp.mem_support_iff.mp hWE
    rw [vertDifferent_apply] at hneE
    have hW_Rh : W ∈ R_h.support := redHorizDifferent_support S ▸ hWD
    have hneRh := Finsupp.mem_support_iff.mp hW_Rh
    rw [horizDifferent_apply] at hneRh
    have hBpos : 0 < inter S (poleDivZ S) (Finsupp.single W 1) := by
      by_contra hle; rw [ite_eq_right hle] at hneRh; exact hneRh rfl
    rw [ite_eq_right (not_not.mpr hBpos)] at hneE
    exact hneE rfl

  have hRD_Dj_nn : ∀ D_j ∈ D.support, 0 ≤ inter S (R + D) (Finsupp.single D_j 1) := fun D_j hDj => by
    have hDj_Rh : D_j ∈ R_h.support := redHorizDifferent_support S ▸ hDj
    have hB_pos : 0 < inter S (poleDivZ S) (Finsupp.single D_j 1) := by
      have hne := Finsupp.mem_support_iff.mp hDj_Rh
      rw [horizDifferent_apply] at hne
      by_contra hle; rw [ite_eq_right hle] at hne; exact hne rfl
    have hA_nn : 0 ≤ inter S (poleDivX S) (Finsupp.single D_j 1) := by
      rw [← poleDiv_X0_eq S]
      exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range D_j

    have hadj_ge : (-2 : ℤ) ≤ inter S (canonicalDiv S + Finsupp.single D_j 1) (Finsupp.single D_j 1) := by
      obtain ⟨ψ, hfin, hsep⟩ := SmoothAdjunction7000.exists_separating_curve_basis S D_j
      let : Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1) := ψ.toRingHom.toAlgebra
      have : IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1) :=
        IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
      let : Algebra C[X] (IsLocalRing.ResidueField D_j.1) :=
        ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap C[X] (RatFunc C))).toAlgebra
      have : IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1) :=
        IsScalarTower.of_algebraMap_eq fun c => by
          change algebraMap C (IsLocalRing.ResidueField D_j.1) c =
            algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1) (algebraMap C[X] (RatFunc C) (Polynomial.C c))
          rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply C C[X] (RatFunc C),
            ← IsScalarTower.algebraMap_apply C (RatFunc C)]
      let : Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1) :=
        ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp
          (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
      have : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1) :=
        IsScalarTower.of_algebraMap_eq fun c => by
          change algebraMap C (IsLocalRing.ResidueField D_j.1) c =
            algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)
              (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
          rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
            ← IsScalarTower.algebraMap_apply C (RatFunc C)]
      have : FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1) := hfin
      have : Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1) := hsep
      have hdef := adjunctionDefect_nonneg S D_j
      unfold adjunctionDefect at hdef; omega

    have hDsub_nn : 0 ≤ D - Finsupp.single D_j 1 := fun W => by
      change (0 : ℤ) ≤ D W - Finsupp.single D_j 1 W
      by_cases hWD : W = D_j
      · subst hWD; rw [Finsupp.single_eq_same, redHorizDifferent_apply, ite_eq_left hDj_Rh, sub_self]
      · rw [Finsupp.single_eq_of_ne hWD, sub_zero]; exact div_nonneg_apply hD_nn W
    have hDsub_inter : 0 ≤ inter S (D - Finsupp.single D_j 1) (Finsupp.single D_j 1) := by
      refine inter_nonneg_of_effective_disjoint hDsub_nn (Finsupp.single_nonneg.mpr (by omega))
        (Finset.disjoint_right.mpr fun W hW => ?_)
      have hEq : W = D_j := Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
      subst hEq
      rw [Finsupp.notMem_support_iff, Finsupp.sub_apply, redHorizDifferent_apply,
        ite_eq_left hDj_Rh, Finsupp.single_eq_same, sub_self]
    have hsplit : R + D = (canonicalDiv S + Finsupp.single D_j 1) +
        (2 : ℤ) • poleDivX S + (2 : ℤ) • poleDivZ S + (D - Finsupp.single D_j 1) := by
      dsimp only [R]; unfold differentDiv; abel
    rw [hsplit]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp only [map_add, LinearMap.add_apply] at hadj_ge
    linarith

  have hprod_nn : 0 ≤ inter S (R + D) (R_h - D) := by
    conv_rhs => rw [← Finsupp.sum_single (R_h - D)]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W hW => ?_
    have hW_D : W ∈ D.support := by
      rw [redHorizDifferent_support S, Finsupp.mem_support_iff]
      intro h0
      have hne := Finsupp.mem_support_iff.mp hW
      rw [Finsupp.sub_apply, h0, redHorizDifferent_apply,
        ite_eq_right (Finsupp.notMem_support_iff.mpr h0), sub_zero] at hne
      exact hne rfl
    rw [show Finsupp.single W ((R_h - D) W) = ((R_h - D) W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    exact mul_nonneg (div_nonneg_apply hRh_sub_D W) (hRD_Dj_nn W hW_D)
  have hDD_le : inter S D D ≤ inter S R R := by
    have h1 : inter S (R + D) (R_h - D) = inter S R R - inter S R E - inter S E D - inter S D D := by
      have hRh_eq : R_h = R - E := by rw [hR_split]; abel
      rw [hRh_eq]
      simp only [map_add, map_sub, LinearMap.add_apply, inter_comm S D R]
      rw [inter_comm S D E]
      ring
    linarith
  have hRD_le : inter S R D ≤ inter S R R := by
    have h1 : inter S R (R_h - D) = inter S R R - inter S R E - inter S R D := by
      have hRh_eq : R_h = R - E := by rw [hR_split]; abel
      rw [hRh_eq]; simp only [map_sub]
    linarith

  have hA_eff : ∀ F : S.Div, 0 ≤ F → 0 ≤ inter S F (poleDivX S) := fun F hF => by
    rw [inter_comm]; conv_rhs => rw [← Finsupp.sum_single F]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W _ => ?_
    rw [show Finsupp.single W (F W) = (F W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    refine mul_nonneg (div_nonneg_apply hF W) ?_
    rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range W
  have hB_eff : ∀ F : S.Div, 0 ≤ F → 0 ≤ inter S F (poleDivZ S) := fun F hF => by
    rw [inter_comm]; conv_rhs => rw [← Finsupp.sum_single F]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W _ => ?_
    rw [show Finsupp.single W (F W) = (F W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    refine mul_nonneg (div_nonneg_apply hF W) ?_
    rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.zk_notMem_range W
  have hDA_le : inter S D (poleDivX S) ≤ inter S R (poleDivX S) - inter S E (poleDivX S) := by
    have hnn := hA_eff (R_h - D) hRh_sub_D
    have h1 : inter S (R_h - D) (poleDivX S) =
        inter S R (poleDivX S) - inter S E (poleDivX S) - inter S D (poleDivX S) := by
      have hRh_eq : R_h = R - E := by rw [hR_split]; abel
      rw [hRh_eq]; simp only [map_sub, LinearMap.sub_apply]
    linarith
  have hDB_le : inter S D (poleDivZ S) ≤ inter S R (poleDivZ S) := by
    have hnn1 := hB_eff (R_h - D) hRh_sub_D
    have hnn2 := hB_eff E hE_nn
    have h1 : inter S R (poleDivZ S) = inter S (R_h - D) (poleDivZ S) +
        inter S D (poleDivZ S) + inter S E (poleDivZ S) := by
      have hsplit2 : R = (R_h - D) + D + E := by rw [hR_split]; abel
      rw [hsplit2]; simp only [map_add, LinearMap.add_apply]
    linarith
  exact ⟨hRR_nn, hDD_le, hRD_le, hDA_le, hDB_le, hB_eff D hD_nn⟩
end HodgeWrapper
end
end CoreMode0Hodge7000
end
end UnitLegacyPart064
