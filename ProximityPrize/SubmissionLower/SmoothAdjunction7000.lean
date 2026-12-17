import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nakayama
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.PointBlowup7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.SurfaceCanonical7000
import ProximityPrize.SubmissionLower.SurfaceInter7000

set_option Elab.async false
set_option autoImplicit false

/-!
# 1D Different-Derivation Identity and Smooth Surface Adjunction (`SmoothAdjunction7000`)

This module proves:
1. **Characteristic-free 1D Different-Derivation Theorem (`ord_der_uniformizer_eq_neg_canonicalDiv`)**:
   On any 1D separable algebraic function field `L / RatFunc C` over an algebraically closed field
   `C` (tame OR wild!), for every place `v : CurveRR7000.Place C L` and every uniformizer `z_v`
   of `v`, `- Place.ord C L v (d_t z_v) = CurveRR7000.canonicalDiv C L v`.
   Proved directly from CRT, Nakayama, Mathlib's `conductor_mul_differentIdeal`, and 1D Krull
   intersection, with zero completions and zero Kahler differentials.
2. **Smooth Surface Adjunction (`smooth_adjunction_eq_two_genus_sub_two`, `smooth_adjunction_ge_neg_two`)**:
   On any smooth projective surface `S` over `K / K0Field C`, for any smooth prime divisor `C₀`
   (`∀ P, P.onDiv C₀ → multAt P.1 (localEq S P C₀) = 1`), the Poincaré residue gives
   `(K_S + C₀) · C₀ = 2 g(C₀) - 2 ≥ -2`.
-/

namespace SmoothAdjunction7000

open IsDedekindDomain IsLocalRing
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000
open SurfaceInter7000 SurfaceCanonical7000
open scoped Polynomial

/-! ### Section 1: Characteristic-Free 1D Different-Derivation Identity -/

section CurveDifferentDerivation

/-- Surjectivity of `C → B ⧸ v` for any height-one prime `v` of a finite `A`-algebra `B`
lying over a prime `p` with `A ⧸ p ≃ C` and `C` algebraically closed. -/
private lemma exists_const_sub_mem_prime {C A B : Type*} [Field C] [IsAlgClosed C]
    [CommRing A] [CommRing B] [Algebra C A] [Algebra C B] [Algebra A B] [IsScalarTower C A B]
    [Module.Finite A B]
    {p : Ideal A} (ev_p : A →ₐ[C] C) (hker : RingHom.ker ev_p.toRingHom = p)
    {v : Ideal B} [v.IsMaximal] (hover : v.under A = p) :
    ∀ b : B, ∃ c : C, b - algebraMap C B c ∈ v := by
  -- Every `b ∈ B` is integral over `A`, so its image in `B ⧸ v` is integral over `C = A ⧸ p`:
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  intro b
  obtain ⟨f, hf_monic, hfb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  let fC : C[X] := f.map ev_p.toRingHom
  have hfC_monic : fC.Monic := hf_monic.map ev_p.toRingHom
  -- Show `aeval (mk v b) fC = 0` in the field `B ⧸ v`!
  have haeval0 : Polynomial.aeval (Ideal.Quotient.mk v b) fC = 0 := by
    have h1 : Ideal.Quotient.mk v (Polynomial.aeval b f) = 0 := by
      rw [Polynomial.aeval_def, hfb, map_zero]
    have hcoeff : ∀ a : A, Ideal.Quotient.mk v (algebraMap A B a) =
        algebraMap C (B ⧸ v) (ev_p a) := fun a => by
      have ha_sub : a - algebraMap C A (ev_p a) ∈ p := by
        rw [← hker, RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ev_p.commutes]
        exact sub_self _
      have hb_sub : algebraMap A B a - algebraMap C B (ev_p a) ∈ v := by
        have h2 : a - algebraMap C A (ev_p a) ∈ v.under A := hover.symm ▸ ha_sub
        rw [Ideal.mem_under, map_sub, ← IsScalarTower.algebraMap_apply C A B] at h2
        exact h2
      have h0 : Ideal.Quotient.mk v (algebraMap A B a - algebraMap C B (ev_p a)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hb_sub
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have heq : ∀ g : A[X], Polynomial.aeval (Ideal.Quotient.mk v b) (g.map ev_p.toRingHom) =
        Ideal.Quotient.mk v (Polynomial.aeval b g) := by
      intro g
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ ih₁ ih₂ =>
        rw [Polynomial.map_add, map_add, map_add, map_add, ih₁, ih₂]
      | monomial n a =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
          map_mul, map_pow, hcoeff a]
        rfl
    rw [heq f, h1]
  let : Field (B ⧸ v) := Ideal.Quotient.field v
  have hx_int : IsIntegral C (Ideal.Quotient.mk v b) := ⟨fC, hfC_monic, haeval0⟩
  have hx_alg : IsAlgebraic C (Ideal.Quotient.mk v b) := hx_int.isAlgebraic
  -- Since `C` is algebraically closed, `minpoly C (mk v b)` splits into linear factors, so `mk v b ∈ range (algebraMap C (B ⧸ v))`!
  have hmin_ne : minpoly C (Ideal.Quotient.mk v b) ≠ 0 := minpoly.ne_zero hx_int
  have hmin_deg : (minpoly C (Ideal.Quotient.mk v b)).degree ≠ 0 :=
    ne_of_gt (minpoly.degree_pos hx_int)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly C (Ideal.Quotient.mk v b)) hmin_deg
  have hdvd : Polynomial.X - Polynomial.C c ∣ minpoly C (Ideal.Quotient.mk v b) :=
    Polynomial.dvd_iff_isRoot.mpr hc
  have hirr := minpoly.irreducible hx_int
  have hlin_irr : Irreducible (Polynomial.X - Polynomial.C c) := Polynomial.irreducible_X_sub_C c
  obtain ⟨u, hu⟩ := hdvd
  have hu_unit : IsUnit u := (hirr.isUnit_or_isUnit hu).resolve_left hlin_irr.not_isUnit
  have h0 : Polynomial.aeval (Ideal.Quotient.mk v b) (Polynomial.X - Polynomial.C c) *
      Polynomial.aeval (Ideal.Quotient.mk v b) u = 0 := by
    rw [← map_mul, ← hu, minpoly.aeval]
  have hu_ne : Polynomial.aeval (Ideal.Quotient.mk v b) u ≠ 0 := by
    obtain ⟨u', hu'⟩ := hu_unit
    intro hzero
    have h1 := congr_arg (Polynomial.aeval (Ideal.Quotient.mk v b)) (show u * (u'⁻¹ : C[X]ˣ).1 = 1 by
      rw [← hu']; exact Units.mul_inv u')
    rw [map_mul, map_one, hzero, zero_mul] at h1
    exact zero_ne_one h1
  have hroot : Polynomial.aeval (Ideal.Quotient.mk v b) (Polynomial.X - Polynomial.C c) = 0 :=
    (mul_eq_zero.mp h0).resolve_right hu_ne
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
  refine ⟨c, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub]
  exact hroot

/-- From `C → B ⧸ v` surjective, the inertia degree `v.inertiaDeg A` equals `1`. -/
private lemma inertiaDeg_eq_one_of_surj {C A B : Type*} [Field C] [IsAlgClosed C]
    [CommRing A] [CommRing B] [Algebra C A] [Algebra C B] [Algebra A B] [IsScalarTower C A B]
    [Module.Finite A B]
    {p : Ideal A} [p.IsMaximal] (ev_p : A →ₐ[C] C) (hker : RingHom.ker ev_p.toRingHom = p)
    {v : Ideal B} [v.IsMaximal] (hover : v.under A = p) :
    v.inertiaDeg A = 1 := by
  have : v.LiesOver p := ⟨hover.symm⟩
  have hsurj_C := exists_const_sub_mem_prime ev_p hker hover
  have hfin_Ap : FiniteDimensional C (A ⧸ p) ∧ Module.finrank C (A ⧸ p) = 1 := by
    let eA : C ≃ₗ[C] (A ⧸ p) := LinearEquiv.ofBijective (Algebra.linearMap C (A ⧸ p))
      ⟨fun c₁ c₂ h => by
        have h0 : algebraMap C A (c₁ - c₂) ∈ p := by
          rw [map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr h)
        rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev_p.commutes] at h0
        exact sub_eq_zero.mp h0,
       fun q => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        refine ⟨ev_p a, ?_⟩
        symm
        apply Ideal.Quotient.eq.mpr
        rw [← hker, RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ev_p.commutes]
        exact sub_self _⟩
    exact ⟨Module.Finite.equiv eA, by rw [← eA.finrank_eq, Module.finrank_self]⟩
  have : FiniteDimensional C (A ⧸ p) := hfin_Ap.1
  have hfin_Bv : Module.finrank C (B ⧸ v) = 1 := by
    let eB : C ≃ₗ[C] (B ⧸ v) := LinearEquiv.ofBijective (Algebra.linearMap C (B ⧸ v))
      ⟨fun c₁ c₂ h => by
        by_contra hne
        have hu : IsUnit (c₁ - c₂) := (sub_ne_zero.mpr hne).isUnit
        have hmem : algebraMap C B (c₁ - c₂) ∈ v := by
          rw [map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr h)
        exact (Ideal.IsMaximal.ne_top ‹v.IsMaximal›) (Ideal.eq_top_of_isUnit_mem v hmem (hu.map _)),
       fun q => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨c, hc⟩ := hsurj_C b
        exact ⟨c, (Ideal.Quotient.eq.mpr hc).symm⟩⟩
    rw [← eB.finrank_eq, Module.finrank_self]
  have hmul := (CurveRR7000.finrank_quotient_eq_mul_inertiaDeg C p v).2
  rw [hfin_Ap.2, hfin_Bv, one_mul] at hmul
  exact hmul.symm

/-- Polynomial expansion modulo `v ^ k` at a height-one prime `v` of `B` with uniformizer `y_v`
and residue field `C`. -/
private lemma exists_poly_mod_prime_pow {C B L : Type*} [Field C] [CommRing B] [IsDedekindDomain B]
    [Field L] [Algebra C B] [Algebra C L] [Algebra B L] [IsScalarTower C B L] [IsFractionRing B L]
    (v : HeightOneSpectrum B)
    (hsurj : ∀ b : B, ∃ c : C, b - algebraMap C B c ∈ v.asIdeal)
    {y_v : B} (hy_mem : y_v ∈ v.asIdeal) (hy_not2 : y_v ∉ v.asIdeal ^ 2) :
    ∀ (k : ℕ) (b : B), ∃ f : C[X], b - Polynomial.aeval y_v f ∈ v.asIdeal ^ k := by
  have hy_val : v.valuation L (algebraMap B L y_v) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    have hle1 : v.intValuation y_v ≤ WithZero.exp (-1) := by
      have h := (HeightOneSpectrum.intValuation_le_pow_iff_mem v y_v 1).mpr (by simpa using hy_mem)
      simpa using h
    have hnot2 : ¬ v.intValuation y_v ≤ WithZero.exp (-2) := by
      intro h
      exact hy_not2 ((HeightOneSpectrum.intValuation_le_pow_iff_mem v y_v 2).mp (by simpa using h))
    have hy0 : y_v ≠ 0 := fun h0 => hy_not2 (h0 ▸ Ideal.zero_mem _)
    have hv0 : v.intValuation y_v ≠ 0 := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := L), ne_eq, Valuation.zero_iff]
      exact (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hy0
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hv0
    rw [← hm] at hle1 hnot2 ⊢
    have hm1 : (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := rfl
    have hm2 : (WithZero.exp (-2) : WithZero (Multiplicative ℤ)) = WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := rfl
    rw [hm1, WithZero.coe_le_coe] at hle1
    rw [hm2, WithZero.coe_le_coe] at hnot2
    have hle1' : Multiplicative.toAdd m ≤ -1 := hle1
    have hnot2' : ¬ Multiplicative.toAdd m ≤ -2 := hnot2
    have heq : m = Multiplicative.ofAdd (-1 : ℤ) :=
      Multiplicative.toAdd.injective (by simpa using (show Multiplicative.toAdd m = -1 by omega))
    rw [heq]; rfl
  have hy0 : y_v ≠ 0 := fun h0 => hy_not2 (h0 ▸ Ideal.zero_mem _)
  intro k
  induction k with
  | zero => intro b; exact ⟨0, by simp⟩
  | succ k ih =>
    intro b
    obtain ⟨f, hf⟩ := ih b
    set r : B := b - Polynomial.aeval y_v f
    have hquot : ∃ (w t : B), t ∉ v.asIdeal ∧ t * r = w * y_v ^ k := by
      by_cases hr0 : r = 0
      · exact ⟨0, 1, fun h => v.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), by simp [hr0]⟩
      · have hvk_dvd_y : v.asIdeal ^ k ∣ Ideal.span ({y_v ^ k} : Set B) :=
          Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hy_mem k))
        obtain ⟨J, hJ⟩ := hvk_dvd_y
        have hJ_not : ¬ v.asIdeal ∣ J := by
          intro hvd
          obtain ⟨J', rfl⟩ := hvd
          have hpow1 : v.asIdeal ^ (k + 1) ∣ Ideal.span ({y_v ^ k} : Set B) :=
            ⟨J', by rw [hJ, pow_succ]; ring⟩
          have hy_in : y_v ^ k ∈ v.asIdeal ^ (k + 1) :=
            (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hpow1)
          have hvle : v.valuation L (algebraMap B L (y_v ^ k)) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
            rw [HeightOneSpectrum.valuation_of_algebraMap]
            exact (HeightOneSpectrum.intValuation_le_pow_iff_mem v (y_v ^ k) (k + 1)).mpr hy_in
          rw [map_pow, map_pow, hy_val, ← WithZero.exp_nsmul, WithZero.exp_le_exp] at hvle
          simp only [nsmul_eq_mul, mul_neg, mul_one, Nat.cast_add, Nat.cast_one] at hvle
          omega
        -- Since `¬ v ∣ J`, `∃ t ∈ J, t ∉ v.asIdeal`!
        have hJ_nle : ¬ J ≤ v.asIdeal := fun h => hJ_not (Ideal.dvd_iff_le.mpr h)
        obtain ⟨t, htJ, ht_notv⟩ : ∃ t ∈ J, t ∉ v.asIdeal := by
          by_contra h; push Not at h; exact hJ_nle h
        -- Then `t * r ∈ J * v^k = Ideal.span {y_v^k}`!
        have htr_mem : t * r ∈ Ideal.span ({y_v ^ k} : Set B) := by
          have h1 : t * r ∈ J * v.asIdeal ^ k := Ideal.mul_mem_mul htJ hf
          rwa [mul_comm, ← hJ] at h1
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp htr_mem
        exact ⟨w, t, ht_notv, by rw [hw, mul_comm]⟩
    obtain ⟨w, t, ht_notv, htr_eq⟩ := hquot
    obtain ⟨a_t, ha_t⟩ := hsurj t
    obtain ⟨a_w, ha_w⟩ := hsurj w
    have ha_t0 : a_t ≠ 0 := fun h0 => by
      rw [h0, map_zero, sub_zero] at ha_t; exact ht_notv ha_t
    let c₀ : C := a_w / a_t
    have hmem_succ : r - algebraMap C B c₀ * y_v ^ k ∈ v.asIdeal ^ (k + 1) := by
      have hmul : algebraMap C B a_t * (r - algebraMap C B c₀ * y_v ^ k) =
          (algebraMap C B a_t - t) * r + (w - algebraMap C B a_w) * y_v ^ k := by
        have hc : algebraMap C B a_t * algebraMap C B c₀ = algebraMap C B a_w := by
          rw [← map_mul, mul_div_cancel₀ _ ha_t0]
        linear_combination htr_eq - y_v ^ k * hc
      have hprod_mem : algebraMap C B a_t * (r - algebraMap C B c₀ * y_v ^ k) ∈ v.asIdeal ^ (k + 1) := by
        rw [hmul, pow_succ']
        refine Ideal.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_mul (by simpa using v.asIdeal.neg_mem ha_t) hf
        · exact Ideal.mul_mem_mul ha_w (Ideal.pow_mem_pow hy_mem k)
      have hinv := Ideal.mul_mem_left (v.asIdeal ^ (k + 1)) (algebraMap C B a_t⁻¹) hprod_mem
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha_t0, map_one, one_mul] at hinv
    refine ⟨f + Polynomial.monomial k c₀, ?_⟩
    rw [map_add, Polynomial.aeval_monomial]
    have hEq : b - (Polynomial.aeval y_v f + algebraMap C B c₀ * y_v ^ k) =
        r - algebraMap C B c₀ * y_v ^ k := by dsimp only [r]; ring
    rw [hEq]
    exact hmem_succ

/-- 1D Krull-Intersection invariance: for a `C`-derivation `D_L` of `L` extending `D_A : A → A`,
the `v₀`-valuation of `D_L z` is the SAME for all uniformizers `z` of `v₀`! -/
private lemma valuation_der_uniformizer_indep {C A E B L : Type*}
    [Field C] [IsAlgClosed C]
    [CommRing A] [IsDedekindDomain A] [Algebra C A]
    [Field E] [Algebra C E] [Algebra A E] [IsScalarTower C A E] [IsFractionRing A E]
    [CommRing B] [IsDedekindDomain B] [Algebra C B] [Algebra A B] [IsScalarTower C A B]
    [Field L] [Algebra C L] [Algebra B L] [Algebra E L] [Algebra A L]
    [IsScalarTower C B L] [IsScalarTower C E L] [IsScalarTower C A L]
    [IsScalarTower A E L] [IsScalarTower A B L]
    [IsFractionRing B L] [Module.Finite A B]
    (D_A : Derivation C A A) (D_L : Derivation C L L)
    (hext : ∀ a : A, D_L (algebraMap A L a) = algebraMap A L (D_A a))
    (v₀ : HeightOneSpectrum B)
    (hsurj : ∀ b : B, ∃ c : C, b - algebraMap C B c ∈ v₀.asIdeal)
    {y z : L} (hy : v₀.valuation L y = WithZero.exp (-1))
    (hz : v₀.valuation L z = WithZero.exp (-1)) :
    v₀.valuation L (D_L z) = v₀.valuation L (D_L y) := by
  classical
  -- Step 1: Find nonzero `s ∈ B` such that `s • D_L` preserves `B` (since `B` is finite over `A` and `D_L` preserves `A`)!
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  have hden : ∀ b : B, ∃ t : B, t ≠ 0 ∧ algebraMap B L t * D_L (algebraMap B L b) ∈
      Set.range (algebraMap B L) := by
    intro b
    obtain ⟨a, t, ht', hEq⟩ := IsFractionRing.div_surjective (A := B) (D_L (algebraMap B L b))
    have ht : t ≠ 0 := nonZeroDivisors.ne_zero ht'
    have htL : algebraMap B L t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr ht
    refine ⟨t, ht, a, ?_⟩
    rw [← hEq, mul_div_cancel₀ _ htL]
  let s : B := ∏ b ∈ S, (hden b).choose
  have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => (hden b).choose_spec.1
  have hsL0 : algebraMap B L s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hs0
  have hsB : ∀ b : B, ∃ d : B, algebraMap B L s * D_L (algebraMap B L b) = algebraMap B L d := by
    let M : Submodule A B :=
      { carrier := { b : B | algebraMap B L s * D_L (algebraMap B L b) ∈ Set.range (algebraMap B L) }
        add_mem' := fun {b₁ b₂} ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ => ⟨d₁ + d₂, by
          rw [map_add, map_add, map_add, mul_add, h₁, h₂]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun a {b} ⟨d, hd⟩ => by
          refine ⟨s * (D_A a • b) + a • d, ?_⟩
          rw [map_add, map_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul]
          simp_rw [← IsScalarTower.algebraMap_apply A B L]
          rw [D_L.leibniz, smul_eq_mul, smul_eq_mul, hext a, hd]
          ring }
    have hS_sub : (S : Set B) ⊆ M := by
      intro b hb
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun b => (hden b).choose) hb
      obtain ⟨d, hd⟩ := (hden b).choose_spec.2
      refine ⟨q * d, ?_⟩
      dsimp only [s]
      rw [hq, map_mul, map_mul]
      linear_combination algebraMap B L q * hd
    have hM_top : M = ⊤ := eq_top_iff.mpr (hS ▸ Submodule.span_le.mpr hS_sub)
    intro b
    obtain ⟨d, hd⟩ := show b ∈ M from hM_top ▸ trivial
    exact ⟨d, hd.symm⟩
  -- Step 2: Let `V := (v₀.valuation L).valuationSubring`. Then `s • D_L` maps `V` into `V`!
  let V : ValuationSubring L := (v₀.valuation L).valuationSubring
  have hB_le_V : ∀ b : B, algebraMap B L b ∈ V := fun b => by
    change v₀.valuation L (algebraMap B L b) ≤ 1
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact v₀.intValuation_le_one b
  -- Express any `x ∈ V` as `a / t` with `a, t ∈ B` and `t ∉ v₀.asIdeal`:
  have hV_quot : ∀ x : V, ∃ a t : B, t ∉ v₀.asIdeal ∧ x.1 = algebraMap B L a / algebraMap B L t := by
    intro x
    obtain ⟨a₀, t₀, ht₀', hEq⟩ := IsFractionRing.div_surjective (A := B) x.1
    have ht₀ : t₀ ≠ 0 := nonZeroDivisors.ne_zero ht₀'
    by_cases ha₀ : a₀ = 0
    · refine ⟨0, 1, fun h => v₀.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), ?_⟩
      rw [← hEq, ha₀]; simp
    · -- Cancel the `v₀`-power from `Ideal.span {a₀}` and `Ideal.span {t₀}`:
      have hx_le : v₀.valuation L x.1 ≤ 1 := x.2
      have hle_val : v₀.intValuation a₀ ≤ v₀.intValuation t₀ := by
        rw [← hEq, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.valuation_of_algebraMap] at hx_le
        have ht0v : v₀.intValuation t₀ ≠ 0 := v₀.intValuation_ne_zero' ⟨t₀, ht₀'⟩
        exact (div_le_one₀ (zero_lt_iff.mpr ht0v)).mp hx_le
      set k := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({t₀} : Set B))).count v₀.asIdeal
      have ht_pow : v₀.asIdeal ^ k ∣ Ideal.span ({t₀} : Set B) := by
        have hne : Ideal.span ({t₀} : Set B) ≠ ⊥ := fun h => ht₀ (Ideal.span_singleton_eq_bot.mp h)
        rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k v₀.ne_bot) hne,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible v₀.prime.irreducible,
          normalize_eq, Multiset.nsmul_singleton, Multiset.le_iff_count]
        intro q
        by_cases hqv : q = v₀.asIdeal
        · subst hqv; simp [k]
        · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hqv)]; exact Nat.zero_le _
      obtain ⟨J, hJ⟩ := ht_pow
      have hJ_not : ¬ v₀.asIdeal ∣ J := by
        intro hvd
        obtain ⟨J', rfl⟩ := hvd
        have hpow1 : v₀.asIdeal ^ (k + 1) ∣ Ideal.span ({t₀} : Set B) :=
          ⟨J', by rw [hJ, pow_succ]; ring⟩
        have hne : Ideal.span ({t₀} : Set B) ≠ ⊥ := fun h => ht₀ (Ideal.span_singleton_eq_bot.mp h)
        have hle_cnt : k + 1 ≤ k := by
          have := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
            (pow_ne_zero (k + 1) v₀.ne_bot) hne).mp hpow1
          have hc := Multiset.count_le_of_le v₀.asIdeal this
          rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
            UniqueFactorizationMonoid.normalizedFactors_irreducible v₀.prime.irreducible,
            normalize_eq, Multiset.count_singleton_self, mul_one] at hc
          exact hc
        omega
      have ha_pow : v₀.asIdeal ^ k ∣ Ideal.span ({a₀} : Set B) := by
        have ht_in : t₀ ∈ v₀.asIdeal ^ k := (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp ⟨J, hJ⟩)
        have ht_le : v₀.intValuation t₀ ≤ WithZero.exp (-(k : ℤ)) :=
          (HeightOneSpectrum.intValuation_le_pow_iff_mem v₀ t₀ k).mpr ht_in
        have ha_in : a₀ ∈ v₀.asIdeal ^ k :=
          (HeightOneSpectrum.intValuation_le_pow_iff_mem v₀ a₀ k).mp (hle_val.trans ht_le)
        exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha_in)
      have hJ_nle : ¬ J ≤ v₀.asIdeal := fun h => hJ_not (Ideal.dvd_iff_le.mpr h)
      obtain ⟨t, htJ, ht_notv⟩ : ∃ t ∈ J, t ∉ v₀.asIdeal := by
        by_contra h; push Not at h; exact hJ_nle h
      have hta_mem : t * a₀ ∈ Ideal.span ({t₀} : Set B) := by
        have ha_in : a₀ ∈ v₀.asIdeal ^ k := (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp ha_pow)
        have h1 : t * a₀ ∈ J * v₀.asIdeal ^ k := Ideal.mul_mem_mul htJ ha_in
        rwa [mul_comm, ← hJ] at h1
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hta_mem
      have htL : algebraMap B L t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr
        (fun h0 => ht_notv (h0 ▸ v₀.asIdeal.zero_mem))
      have ht₀L : algebraMap B L t₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr ht₀
      refine ⟨a, t, ht_notv, ?_⟩
      rw [← hEq, div_eq_div_iff ht₀L htL, ← map_mul, ← map_mul]
      exact congr_arg (algebraMap B L) (by rw [mul_comm a₀ t, ha, mul_comm])
  -- Now `s • D_L` preserves `V`!
  have hV_der : ∀ x : V, algebraMap B L s * D_L x.1 ∈ V := by
    intro x
    obtain ⟨a, t, ht_notv, hx_eq⟩ := hV_quot x
    obtain ⟨da, hda⟩ := hsB a
    obtain ⟨dt, hdt⟩ := hsB t
    have ht0 : t ≠ 0 := fun h0 => ht_notv (h0 ▸ v₀.asIdeal.zero_mem)
    have htL : algebraMap B L t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr ht0
    have hval_t : v₀.valuation L (algebraMap B L t) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_eq_one_iff.mpr ht_notv
    have hEq : algebraMap B L s * D_L x.1 =
        algebraMap B L (da * t - a * dt) / (algebraMap B L t) ^ 2 := by
      rw [hx_eq, D_L.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_sub, map_mul, map_mul,
        ← hda, ← hdt]
      field_simp [htL]
    change v₀.valuation L (algebraMap B L s * D_L x.1) ≤ 1
    rw [hEq, map_div₀, map_pow, hval_t, one_pow, div_one]
    exact hB_le_V _
  let : Algebra C V :=
    ((algebraMap C L).codRestrict V.toSubring fun c => by
      rw [IsScalarTower.algebraMap_apply C B L]; exact hB_le_V _).toAlgebra
  have : IsScalarTower C V L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let D_V : Derivation C V V :=
    { toFun := fun x => ⟨algebraMap B L s * D_L x.1, hV_der x⟩
      map_add' := fun x y => Subtype.ext (by
        change algebraMap B L s * D_L (x.1 + y.1) =
          algebraMap B L s * D_L x.1 + algebraMap B L s * D_L y.1
        rw [map_add, mul_add])
      map_smul' := fun c x => Subtype.ext (by
        change algebraMap B L s * D_L (algebraMap C L c * x.1) = algebraMap C L c * (algebraMap B L s * D_L x.1)
        rw [D_L.leibniz, smul_eq_mul, smul_eq_mul, D_L.map_algebraMap, mul_zero, add_zero]; ring)
      map_one_eq_zero' := Subtype.ext (by change algebraMap B L s * D_L 1 = 0; simp)
      leibniz' := fun x y => Subtype.ext (by
        change algebraMap B L s * D_L (x.1 * y.1) =
          x.1 * (algebraMap B L s * D_L y.1) + y.1 * (algebraMap B L s * D_L x.1)
        rw [D_L.leibniz, smul_eq_mul, smul_eq_mul]; ring) }
  -- Step 3: Show `D_V x ∈ Ideal.span {D_V w}` for ANY uniformizer `w : V` and ANY `x : V`!
  have : IsDiscreteValuationRing V := by
    have hDVR : ∀ u : V, u ∈ maximalIdeal V ↔ v₀.valuation L u.1 < 1 := fun u => by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      constructor
      · intro hnu
        by_contra hnot
        have h1 : v₀.valuation L u.1 = 1 := le_antisymm u.2 (not_lt.mp hnot)
        have hu0 : u.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
        have hinv : u.1⁻¹ ∈ V := by change v₀.valuation L u.1⁻¹ ≤ 1; rw [map_inv₀, h1, inv_one]
        exact hnu (isUnit_iff_exists_inv.mpr ⟨⟨u.1⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hu0)⟩)
      · intro hlt hu
        obtain ⟨w, hw⟩ := hu
        have h1 : u.1 * (w⁻¹ : Vˣ).1.1 = 1 := congr_arg (fun a : V => a.1)
          (show u * (w⁻¹ : Vˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
        have h2 := congr_arg (v₀.valuation L) h1
        rw [map_mul, map_one] at h2
        have h3 : v₀.valuation L u.1 * v₀.valuation L (w⁻¹ : Vˣ).1.1 < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_right' (w⁻¹ : Vˣ).1.2) hlt
        rw [h2] at h3
        exact lt_irrefl 1 h3
    let yV : V := ⟨y, by change v₀.valuation L y ≤ 1; rw [hy, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega⟩
    have hyV0 : yV ≠ 0 := fun h0 => by
      have h1 : y = 0 := congr_arg Subtype.val h0
      rw [h1, map_zero] at hy; exact WithZero.exp_ne_zero hy.symm
    have hmax_V : maximalIdeal V = Ideal.span ({yV} : Set V) := by
      ext u
      rw [hDVR, Ideal.mem_span_singleton]
      constructor
      · intro hlt
        have hle : v₀.valuation L u.1 ≤ WithZero.exp (-1) := by
          by_cases hu0 : u.1 = 0
          · rw [hu0, map_zero]; exact zero_le
          · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (((v₀.valuation L).ne_zero_iff).mpr hu0)
            rw [← hm] at hlt ⊢
            have hlt' : Multiplicative.toAdd m < 0 := (WithZero.coe_lt_coe).mp hlt
            have hle' : Multiplicative.toAdd m ≤ -1 := by omega
            exact (WithZero.coe_le_coe).mpr hle'
        have hdiv_mem : u.1 / y ∈ V := by
          change v₀.valuation L (u.1 / y) ≤ 1
          rw [map_div₀, hy]
          exact (div_le_one₀ WithZero.exp_pos).mpr hle
        refine ⟨⟨u.1 / y, hdiv_mem⟩, Subtype.ext ?_⟩
        have hy0 : y ≠ 0 := fun h0 => hyV0 (Subtype.ext h0)
        change u.1 = y * (u.1 / y); field_simp [hy0]
      · rintro ⟨q, rfl⟩
        change v₀.valuation L (y * q.1) < 1
        rw [map_mul, hy]
        have hlt1 : (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) < 1 := by
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
        exact lt_of_le_of_lt (mul_le_of_le_one_right' q.2) hlt1
    have : IsPrincipalIdealRing V := by
      refine ⟨fun I => ?_⟩
      by_cases hI : I = ⊥
      · exact ⟨0, by rw [hI]; simp⟩
      · have hex_nat : ∃ n : ℕ, ∃ u : V, u ∈ I ∧ u ≠ 0 ∧ v₀.valuation L u.1 = WithZero.exp (-(n : ℤ)) := by
          obtain ⟨u, huI, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
          have hu10 : u.1 ≠ 0 := fun h => hu0 (Subtype.ext h)
          obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (((v₀.valuation L).ne_zero_iff).mpr hu10)
          have hle0 : Multiplicative.toAdd m ≤ 0 := by
            have h := u.2; change v₀.valuation L u.1 ≤ 1 at h; rw [← hm] at h
            exact (WithZero.coe_le_coe).mp h
          refine ⟨(- Multiplicative.toAdd m).toNat, u, huI, hu0, ?_⟩
          rw [← hm, Int.toNat_of_nonneg (by omega), neg_neg]
          exact congr_arg WithZero.coe (Multiplicative.toAdd.injective (by simp))
        let n := Nat.find hex_nat
        obtain ⟨u, huI, hu0, hu_val⟩ := Nat.find_spec hex_nat
        refine ⟨u, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr huI)⟩
        intro w hwI
        rw [Ideal.mem_span_singleton]
        by_cases hw0 : w = 0
        · exact ⟨0, by simp [hw0]⟩
        · have hw10 : w.1 ≠ 0 := fun h => hw0 (Subtype.ext h)
          obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (((v₀.valuation L).ne_zero_iff).mpr hw10)
          have hle0 : Multiplicative.toAdd m ≤ 0 := by
            have h := w.2; change v₀.valuation L w.1 ≤ 1 at h; rw [← hm] at h
            exact (WithZero.coe_le_coe).mp h
          have hmin : n ≤ (- Multiplicative.toAdd m).toNat := by
            apply Nat.find_min' hex_nat
            refine ⟨w, hwI, hw0, ?_⟩
            rw [← hm, Int.toNat_of_nonneg (by omega), neg_neg]
            exact congr_arg WithZero.coe (Multiplicative.toAdd.injective (by simp))
          have hle_val : v₀.valuation L w.1 ≤ v₀.valuation L u.1 := by
            rw [← hm, hu_val]
            have hlt' : Multiplicative.toAdd m ≤ -(n : ℤ) := by omega
            exact (WithZero.coe_le_coe).mpr hlt'
          have hdiv : w.1 / u.1 ∈ V := by
            change v₀.valuation L (w.1 / u.1) ≤ 1
            rw [map_div₀]
            exact (div_le_one₀ (zero_lt_iff.mpr (((v₀.valuation L).ne_zero_iff).mpr (fun h => hu0 (Subtype.ext h))))).mpr hle_val
          refine ⟨⟨w.1 / u.1, hdiv⟩, Subtype.ext ?_⟩
          change w.1 = u.1 * (w.1 / u.1)
          field_simp [show u.1 ≠ 0 from fun h => hu0 (Subtype.ext h)]
    exact (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime V).mpr
      ⟨inferInstance, ⟨maximalIdeal V,
        ⟨fun hbot => hyV0 (Ideal.span_singleton_eq_bot.mp (hmax_V.symm.trans hbot)),
         (IsLocalRing.maximalIdeal.isMaximal V).isPrime⟩,
        fun q ⟨hq_ne0, hq_prime⟩ => by
          obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal q
          have hq_span : q = Ideal.span ({g} : Set V) := hg
          subst hq_span
          have hg0 : g ≠ 0 := fun h0 => hq_ne0 (by rw [h0, Ideal.span_singleton_zero])
          have hg_m : g ∈ maximalIdeal V := IsLocalRing.le_maximalIdeal hq_prime.ne_top (Ideal.subset_span rfl)
          rw [hmax_V, Ideal.mem_span_singleton] at hg_m
          obtain ⟨q', hq'⟩ := hg_m
          have hmem_q : yV * q' ∈ Ideal.span ({g} : Set V) := by rw [← hq']; exact Ideal.subset_span rfl
          have hy_in_q : yV ∈ Ideal.span ({g} : Set V) := by
            rcases hq_prime.mem_or_mem hmem_q with hyq | hq'q
            · exact hyq
            · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hq'q
              have h1 : g * (1 - yV * r) = 0 := by
                have h2 : g = yV * (g * r) := by conv_lhs => rw [hq', hr]
                linear_combination h2
              have h1u : 1 - yV * r = 0 := (mul_eq_zero.mp h1).resolve_left hg0
              have hunit : IsUnit yV := isUnit_iff_exists_inv.mpr ⟨r, by linear_combination -h1u⟩
              exact absurd hunit ((IsLocalRing.mem_maximalIdeal yV).mp (hmax_V.symm ▸ Ideal.subset_span rfl))
          exact le_antisymm (IsLocalRing.le_maximalIdeal hq_prime.ne_top)
            (hmax_V.symm ▸ (Ideal.span_singleton_le_iff_mem _).mpr hy_in_q)⟩⟩
  -- Residue field of `V` is `C`:
  have hV_res : ∀ x : V, ∃ c : C, x - algebraMap C V c ∈ maximalIdeal V := by
    intro x
    obtain ⟨a, t, ht_notv, hx_eq⟩ := hV_quot x
    obtain ⟨ca, hca⟩ := hsurj a
    obtain ⟨ct, hct⟩ := hsurj t
    have hct0 : ct ≠ 0 := fun h0 => ht_notv (by rw [h0, map_zero, sub_zero] at hct; exact hct)
    refine ⟨ca / ct, ?_⟩
    have hsub_val : v₀.valuation L (x.1 - algebraMap C L (ca / ct)) < 1 := by
      have ht0 : t ≠ 0 := fun h0 => ht_notv (h0 ▸ v₀.asIdeal.zero_mem)
      have htL : algebraMap B L t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr ht0
      have hctL : algebraMap C L ct ≠ 0 := (map_ne_zero_iff _ (algebraMap C L).injective).mpr hct0
      have h1 : x.1 - algebraMap C L (ca / ct) =
          (algebraMap B L (a - algebraMap C B ca) * algebraMap C L ct -
           algebraMap B L (t - algebraMap C B ct) * algebraMap C L ca) /
          (algebraMap B L t * algebraMap C L ct) := by
        rw [hx_eq, map_div₀, map_sub, map_sub, ← IsScalarTower.algebraMap_apply C B L,
          ← IsScalarTower.algebraMap_apply C B L]
        field_simp [htL, hctL]; ring
      rw [h1, map_div₀, map_mul]
      have hvt : v₀.valuation L (algebraMap B L t) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact HeightOneSpectrum.intValuation_eq_one_iff.mpr ht_notv
      have hvct : v₀.valuation L (algebraMap C L ct) = 1 := by
        have hle1 : v₀.valuation L (algebraMap C L ct) ≤ 1 := by
          rw [IsScalarTower.algebraMap_apply C B L]; exact hB_le_V _
        have hle2 : v₀.valuation L (algebraMap C L ct⁻¹) ≤ 1 := by
          rw [IsScalarTower.algebraMap_apply C B L]; exact hB_le_V _
        rw [map_inv₀, map_inv₀] at hle2
        refine le_antisymm hle1 ?_
        by_contra hlt; push Not at hlt
        have hgt : 1 < (v₀.valuation L (algebraMap C L ct))⁻¹ :=
          (one_lt_inv₀ (zero_lt_iff.mpr (((v₀.valuation L).ne_zero_iff).mpr hctL))).mpr hlt
        exact not_lt_of_ge hle2 hgt
      rw [hvt, hvct, mul_one, div_one]
      have hva : v₀.valuation L (algebraMap B L (a - algebraMap C B ca)) < 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v₀ _).mpr hca
      have hvt' : v₀.valuation L (algebraMap B L (t - algebraMap C B ct)) < 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v₀ _).mpr hct
      have hvca : v₀.valuation L (algebraMap C L ca) ≤ 1 := by
        rw [IsScalarTower.algebraMap_apply C B L]; exact hB_le_V _
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt
        (by rw [map_mul, hvct, mul_one]; exact hva)
        (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hvca) hvt'))
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu; obtain ⟨w, hw⟩ := hu
    have h1 : (x - algebraMap C V (ca / ct)).1 * (w⁻¹ : Vˣ).1.1 = 1 := congr_arg (fun a : V => a.1)
      (show (x - algebraMap C V (ca / ct)) * (w⁻¹ : Vˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    have h2 := congr_arg (v₀.valuation L) h1
    rw [map_mul, map_one] at h2
    have h3 : v₀.valuation L (x.1 - algebraMap C L (ca / ct)) * v₀.valuation L (w⁻¹ : Vˣ).1.1 < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' (w⁻¹ : Vˣ).1.2) hsub_val
    change v₀.valuation L (x.1 - algebraMap C L (ca / ct)) * v₀.valuation L (w⁻¹ : Vˣ).1.1 = 1 at h2
    rw [h2] at h3; exact lt_irrefl 1 h3
  -- 1D chain rule mod `m_V^n` + Krull Intersection for ANY uniformizer `w : V`!
  have hdiv_unif : ∀ (w : V), v₀.valuation L w.1 = WithZero.exp (-1) →
      ∀ x : V, D_V x ∈ Ideal.span ({D_V w} : Set V) := by
    intro w hw_val x
    have hmax_w : maximalIdeal V = Ideal.span ({w} : Set V) := by
      ext u
      constructor
      · intro hu
        have hlt : v₀.valuation L u.1 < 1 := by
          by_contra hnot
          have h1 : v₀.valuation L u.1 = 1 := le_antisymm u.2 (not_lt.mp hnot)
          have hu0 : u.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
          have hinv : u.1⁻¹ ∈ V := by change v₀.valuation L u.1⁻¹ ≤ 1; rw [map_inv₀, h1, inv_one]
          exact (IsLocalRing.mem_maximalIdeal _).mp hu
            (isUnit_iff_exists_inv.mpr ⟨⟨u.1⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hu0)⟩)
        have hle : v₀.valuation L u.1 ≤ WithZero.exp (-1) := by
          by_cases hu0 : u.1 = 0
          · rw [hu0, map_zero]; exact zero_le
          · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (((v₀.valuation L).ne_zero_iff).mpr hu0)
            rw [← hm] at hlt ⊢
            have hlt' : Multiplicative.toAdd m < 0 := (WithZero.coe_lt_coe).mp hlt
            have hle' : Multiplicative.toAdd m ≤ -1 := by omega
            exact (WithZero.coe_le_coe).mpr hle'
        have hdiv_mem : u.1 / w.1 ∈ V := by
          change v₀.valuation L (u.1 / w.1) ≤ 1; rw [map_div₀, hw_val]
          exact (div_le_one₀ WithZero.exp_pos).mpr hle
        rw [Ideal.mem_span_singleton]
        refine ⟨⟨u.1 / w.1, hdiv_mem⟩, Subtype.ext ?_⟩
        have hw0 : w.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hw_val; exact WithZero.exp_ne_zero hw_val.symm
        change u.1 = w.1 * (u.1 / w.1); field_simp [hw0]
      · rw [Ideal.mem_span_singleton]
        rintro ⟨q, rfl⟩
        have hw_m : w ∈ maximalIdeal V := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu; obtain ⟨u', hu'⟩ := hu
          have h1 : w.1 * (u'⁻¹ : Vˣ).1.1 = 1 := congr_arg (fun a : V => a.1)
            (show w * (u'⁻¹ : Vˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u')
          have h2 := congr_arg (v₀.valuation L) h1
          rw [map_mul, map_one, hw_val] at h2
          have hlt1 : (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
          have h3 : (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) * v₀.valuation L (u'⁻¹ : Vˣ).1.1 < 1 :=
            lt_of_le_of_lt (mul_le_of_le_one_right' (u'⁻¹ : Vˣ).1.2) hlt1
          rw [h2] at h3; exact lt_irrefl 1 h3
        exact (maximalIdeal V).mul_mem_right q hw_m
    have hpoly : ∀ n : ℕ, ∃ F : C[X], x - Polynomial.aeval w F ∈ maximalIdeal V ^ n := by
      intro n
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨F, hF⟩ := ih
        rw [hmax_w, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hF
        obtain ⟨q, hq⟩ := hF
        obtain ⟨c₀, hc₀⟩ := hV_res q
        refine ⟨F + Polynomial.monomial k c₀, ?_⟩
        rw [map_add, Polynomial.aeval_monomial]
        have hEq : x - (Polynomial.aeval w F + algebraMap C V c₀ * w ^ k) =
            (q - algebraMap C V c₀) * w ^ k := by
          linear_combination hq
        rw [hEq, pow_succ']
        exact Ideal.mul_mem_mul hc₀ (Ideal.pow_mem_pow (hmax_w.symm ▸ Ideal.subset_span rfl) k)
    let I : Ideal V := Ideal.span ({D_V w} : Set V)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hkrull : (⨅ n : ℕ, (maximalIdeal V ^ n) • (⊤ : Submodule V (V ⧸ I))) = ⊥ :=
      Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal V) (IsLocalRing.maximalIdeal.isMaximal V).ne_top
    rw [← Submodule.mem_bot (R := V), ← hkrull, Submodule.mem_iInf]
    intro n
    obtain ⟨F, hF⟩ := hpoly (n + 1)
    set r : V := x - Polynomial.aeval w F
    have hDr : D_V r ∈ maximalIdeal V ^ n := derivation_mem_pow_of_mem_pow_succ D_V (maximalIdeal V) n hF
    have hDF : D_V (Polynomial.aeval w F) = Polynomial.aeval w F.derivative * D_V w := by
      have h := derivation_aeval_eq (0 : Derivation C C C) D_V (fun c => by simp) F w
      have h0 : polyCoeffDer (0 : Derivation C C C) F = 0 := by ext i; rw [coeff_polyCoeffDer]; simp
      rw [h0, map_zero, zero_add] at h; exact h
    have hmk : Ideal.Quotient.mk I (D_V x) = D_V r • Ideal.Quotient.mk I (1 : V) := by
      have hx_eq : x = Polynomial.aeval w F + r := by dsimp only [r]; ring
      have hI : D_V (Polynomial.aeval w F) ∈ I := by
        rw [hDF]; exact Ideal.mul_mem_left I _ (Ideal.subset_span rfl)
      rw [hx_eq, map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hI, zero_add]
      change Ideal.Quotient.mk I (D_V r) = Ideal.Quotient.mk I (D_V r * 1)
      rw [mul_one]
    rw [hmk]
    exact Submodule.smul_mem_smul hDr trivial
  let yV : V := ⟨y, by change v₀.valuation L y ≤ 1; rw [hy, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega⟩
  let zV : V := ⟨z, by change v₀.valuation L z ≤ 1; rw [hz, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega⟩
  obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton.mp (hdiv_unif yV hy zV)
  obtain ⟨q₂, hq₂⟩ := Ideal.mem_span_singleton.mp (hdiv_unif zV hz yV)
  have h1 : algebraMap B L s * D_L z = (algebraMap B L s * D_L y) * q₁.1 := congr_arg Subtype.val hq₁
  have h2 : algebraMap B L s * D_L y = (algebraMap B L s * D_L z) * q₂.1 := congr_arg Subtype.val hq₂
  have hv1 : v₀.valuation L (algebraMap B L s * D_L z) ≤ v₀.valuation L (algebraMap B L s * D_L y) := by
    rw [h1, map_mul]; exact mul_le_of_le_one_right' q₁.2
  have hv2 : v₀.valuation L (algebraMap B L s * D_L y) ≤ v₀.valuation L (algebraMap B L s * D_L z) := by
    rw [h2, map_mul]; exact mul_le_of_le_one_right' q₂.2
  have hEq := le_antisymm hv1 hv2
  rw [map_mul, map_mul] at hEq
  exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr hsL0) hEq

/-- **Abstract 1D Different-Derivation Theorem (tame AND wild, any characteristic)**:
If `p = (u₀)` is a maximal ideal of `A` with `A / p ≃ C`, `D_A : Derivation C A A` satisfies
`D_A u₀ = 1`, `v₀ : HeightOneSpectrum B` lies over `p`, and `z` is any uniformizer of `v₀` in `L`,
then `v₀.valuation L (extDerivation (fracDer D_A) z) = WithZero.exp (diffOrder(v₀))`! -/
theorem valuation_der_uniformizer_eq_different {C A E B L : Type*}
    [Field C] [IsAlgClosed C]
    [CommRing A] [IsDedekindDomain A] [IsPrincipalIdealRing A] [Algebra C A]
    [Field E] [Algebra C E] [Algebra A E] [IsScalarTower C A E] [IsFractionRing A E]
    [CommRing B] [IsDedekindDomain B] [Algebra C B] [Algebra A B] [IsScalarTower C A B]
    [Field L] [Algebra C L] [Algebra B L] [Algebra E L] [Algebra A L]
    [IsScalarTower C B L] [IsScalarTower C E L] [IsScalarTower C A L]
    [IsScalarTower A E L] [IsScalarTower A B L]
    [IsFractionRing B L] [IsIntegralClosure B A L] [Module.Finite A B] [Module.IsTorsionFree A B]
    [FiniteDimensional E L] [Algebra.IsSeparable E L]
    (p : HeightOneSpectrum A) (u₀ : A) (hp_span : p.asIdeal = Ideal.span ({u₀} : Set A))
    (ev_p : A →ₐ[C] C) (hker : RingHom.ker ev_p.toRingHom = p.asIdeal)
    (D_A : Derivation C A A) (hDu₀ : D_A u₀ = 1)
    (v₀ : HeightOneSpectrum B) (hover₀ : v₀.asIdeal.under A = p.asIdeal)
    {z : L} (hz : v₀.valuation L z = WithZero.exp (-1)) :
    v₀.valuation L (extDerivation (L := L) (fracDer (L := E) D_A) z) =
      WithZero.exp ((UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count v₀.asIdeal : ℤ) := by
  classical
  let D_E : Derivation C E E := fracDer (L := E) D_A
  let D_L : Derivation C L L := extDerivation (L := L) D_E
  have hDL_A : ∀ a : A, D_L (algebraMap A L a) = algebraMap A L (D_A a) := fun a => by
    rw [IsScalarTower.algebraMap_apply A E L, extDerivation_algebraMap, fracDer_algebraMap,
      ← IsScalarTower.algebraMap_apply A E L]
  have hpB_ne0 : p.asIdeal.map (algebraMap A B) ≠ ⊥ := by
    intro hbot
    exact p.ne_bot ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).mp hbot)
  have hu₀_ne0 : u₀ ≠ 0 := fun h0 => p.ne_bot (by rw [hp_span, h0, Ideal.span_singleton_zero])
  -- Collect the finite set `S_over` of all height-one primes of `B` lying over `p`:
  let S_over : Finset (HeightOneSpectrum B) :=
    (UniqueFactorizationMonoid.normalizedFactors (p.asIdeal.map (algebraMap A B))).toFinset.attach.image
      (fun q : { I : Ideal B // I ∈ (UniqueFactorizationMonoid.normalizedFactors (p.asIdeal.map (algebraMap A B))).toFinset } =>
        have hprime : Prime q.1 := UniqueFactorizationMonoid.prime_of_normalized_factor q.1
          (Multiset.mem_toFinset.mp q.2)
        (⟨q.1, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩ : HeightOneSpectrum B))
  have hmem_S_iff : ∀ v : HeightOneSpectrum B, v ∈ S_over ↔ v.asIdeal.under A = p.asIdeal := by
    intro v
    constructor
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨⟨q, hq⟩, _, hEq⟩
      have hq_mem := Multiset.mem_toFinset.mp hq
      have hq_dvd : q ∣ p.asIdeal.map (algebraMap A B) :=
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq_mem
      have hv_eq : v.asIdeal = q := congr_arg HeightOneSpectrum.asIdeal hEq.symm
      rw [← hv_eq] at hq_dvd
      have hle : p.asIdeal ≤ v.asIdeal.under A := by
        rw [Ideal.under, ← Ideal.map_le_iff_le_comap]
        exact Ideal.dvd_iff_le.mp hq_dvd
      have hne_top : v.asIdeal.under A ≠ ⊤ := (Ideal.IsPrime.comap (algebraMap A B)).ne_top
      exact (p.isMaximal.eq_of_le hne_top hle).symm
    · intro hover
      have hdvd : v.asIdeal ∣ p.asIdeal.map (algebraMap A B) := by
        rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
        exact hover.ge
      have hmem_nf : v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (p.asIdeal.map (algebraMap A B)) := by
        have h := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          v.ne_bot hpB_ne0).mp hdvd
        have h1 : v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors v.asIdeal := by
          rw [UniqueFactorizationMonoid.normalizedFactors_irreducible v.prime.irreducible, normalize_eq]
          exact Multiset.mem_singleton_self _
        exact Multiset.mem_of_le h h1
      exact Finset.mem_image.mpr ⟨⟨v.asIdeal, Multiset.mem_toFinset.mpr hmem_nf⟩, Finset.mem_attach _ _,
        HeightOneSpectrum.ext rfl⟩
  have hv₀_mem : v₀ ∈ S_over := (hmem_S_iff v₀).mpr hover₀
  -- Step 1: Pick injective constants `c : S_over → C` with `c ⟨v₀, hv₀_mem⟩ = 0`!
  have hc_ex : ∃ c : HeightOneSpectrum B → C,
      Set.InjOn c (S_over : Set (HeightOneSpectrum B)) ∧ c v₀ = 0 := by
    have haux : ∀ (s : Finset (HeightOneSpectrum B)), v₀ ∈ s →
        ∃ c : HeightOneSpectrum B → C, Set.InjOn c (s : Set (HeightOneSpectrum B)) ∧ c v₀ = 0 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact absurd hs (Finset.notMem_empty _)
      | insert a s ha ih =>
        by_cases hav : a = v₀
        · subst a
          -- Pick an injective map on `s` avoiding `0`, and send `v₀ ↦ 0`:
          have hfin : ∃ f : HeightOneSpectrum B → C,
              Set.InjOn f (s : Set (HeightOneSpectrum B)) ∧ ∀ x ∈ s, f x ≠ 0 := by
            clear ih ha hs
            induction s using Finset.induction_on with
            | empty => exact ⟨fun _ => 1, by simp, by simp⟩
            | insert b t hb iht =>
              obtain ⟨f, hf_inj, hf_ne0⟩ := iht
              obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset (insert (0 : C) (t.image f))
              refine ⟨Function.update f b r, ?_, ?_⟩
              · intro x hx y hy hxy
                simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
                rcases hx with rfl | hx <;> rcases hy with rfl | hy
                · rfl
                · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hb hy)] at hxy
                  exact absurd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hy)) (hxy ▸ hr)
                · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hb hx)] at hxy
                  exact absurd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hx)) (hxy.symm ▸ hr)
                · rw [Function.update_of_ne (by rintro rfl; exact hb hx),
                    Function.update_of_ne (by rintro rfl; exact hb hy)] at hxy
                  exact hf_inj hx hy hxy
              · intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxt
                · rw [Function.update_self]; exact fun h0 => hr (by rw [h0]; exact Finset.mem_insert_self (0 : C) _)
                · rw [Function.update_of_ne (by rintro rfl; exact hb hxt)]; exact hf_ne0 x hxt
          obtain ⟨f, hf_inj, hf_ne0⟩ := hfin
          refine ⟨Function.update f v₀ 0, ?_, Function.update_self _ _ _⟩
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · rfl
          · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact ha hy)] at hxy
            exact absurd hxy.symm (hf_ne0 y hy)
          · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact ha hx)] at hxy
            exact absurd hxy (hf_ne0 x hx)
          · rw [Function.update_of_ne (by rintro rfl; exact ha hx),
              Function.update_of_ne (by rintro rfl; exact ha hy)] at hxy
            exact hf_inj hx hy hxy
        · have hv₀_s : v₀ ∈ s := (Finset.mem_insert.mp hs).resolve_left (Ne.symm hav)
          obtain ⟨f, hf_inj, hf0⟩ := ih hv₀_s
          obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset (s.image f)
          refine ⟨Function.update f a r, ?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · rfl
            · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact ha hy)] at hxy
              exact absurd (Finset.mem_image_of_mem f hy) (hxy ▸ hr)
            · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact ha hx)] at hxy
              exact absurd (Finset.mem_image_of_mem f hx) (hxy.symm ▸ hr)
            · rw [Function.update_of_ne (by rintro rfl; exact ha hx),
                Function.update_of_ne (by rintro rfl; exact ha hy)] at hxy
              exact hf_inj hx hy hxy
          · rw [Function.update_of_ne (Ne.symm hav)]; exact hf0
    exact haux S_over hv₀_mem
  obtain ⟨c, hc_inj, hc₀⟩ := hc_ex
  -- Step 2: For each `v ∈ S_over`, pick `π v ∈ v.asIdeal \ v.asIdeal ^ 2`, and use CRT to get `y : B`!
  have hpi_ex : ∀ v : HeightOneSpectrum B, ∃ π : B, π ∈ v.asIdeal ∧ π ∉ v.asIdeal ^ 2 := fun v => by
    have hlt : v.asIdeal ^ 2 < v.asIdeal := by
      refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) fun hEq => ?_
      have h1 := Ideal.dvd_iff_le.mpr hEq.ge
      have h2 : v.asIdeal * v.asIdeal ∣ v.asIdeal * ⊤ := by simpa [pow_two] using h1
      have h3 : v.asIdeal ∣ (⊤ : Ideal B) := (mul_dvd_mul_iff_left v.ne_bot).mp h2
      exact v.isMaximal.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp h3))
    obtain ⟨π, hπ1, hπ2⟩ := IsConcreteLE.exists_of_lt hlt
    exact ⟨π, hπ1, hπ2⟩
  let π : HeightOneSpectrum B → B := fun v => (hpi_ex v).choose
  have hπ_mem : ∀ v, π v ∈ v.asIdeal := fun v => (hpi_ex v).choose_spec.1
  have hπ_not2 : ∀ v, π v ∉ v.asIdeal ^ 2 := fun v => (hpi_ex v).choose_spec.2
  have hcop_B : Pairwise fun (v₁ v₂ : S_over) => IsCoprime (v₁.1.asIdeal ^ 2) (v₂.1.asIdeal ^ 2) := by
    intro v₁ v₂ hne
    have hne' : v₁.1.asIdeal ≠ v₂.1.asIdeal := fun h => hne (Subtype.ext (HeightOneSpectrum.ext h))
    have hcop1 : IsCoprime v₁.1.asIdeal v₂.1.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne v₁.1.isMaximal v₂.1.isMaximal hne')
    exact hcop1.pow
  let target : ∀ v : S_over, B ⧸ (v.1.asIdeal ^ 2) :=
    fun v => Ideal.Quotient.mk (v.1.asIdeal ^ 2) (algebraMap C B (c v.1) + π v.1)
  obtain ⟨y_quot, hy_quot⟩ := (Ideal.quotientInfRingEquivPiQuotient (fun v : S_over => v.1.asIdeal ^ 2) hcop_B).surjective target
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y_quot
  have hy_cong : ∀ v ∈ S_over, y - (algebraMap C B (c v) + π v) ∈ v.asIdeal ^ 2 := by
    intro v hv
    have h1 := congr_fun hy_quot ⟨v, hv⟩
    change Ideal.Quotient.mk (v.asIdeal ^ 2) y = Ideal.Quotient.mk (v.asIdeal ^ 2) (algebraMap C B (c v) + π v) at h1
    exact Ideal.Quotient.eq.mp h1
  have hy_sub_mem : ∀ v ∈ S_over, y - algebraMap C B (c v) ∈ v.asIdeal := fun v hv => by
    have h1 := Ideal.pow_le_self (by norm_num : 2 ≠ 0) (hy_cong v hv)
    have h2 : y - algebraMap C B (c v) = (y - (algebraMap C B (c v) + π v)) + π v := by ring
    rw [h2]; exact v.asIdeal.add_mem h1 (hπ_mem v)
  have hy_sub_not2 : ∀ v ∈ S_over, y - algebraMap C B (c v) ∉ v.asIdeal ^ 2 := fun v hv h2 => by
    have h1 := hy_cong v hv
    have hpi : π v = (y - algebraMap C B (c v)) - (y - (algebraMap C B (c v) + π v)) := by ring
    exact hπ_not2 v (hpi ▸ (v.asIdeal ^ 2).sub_mem h2 h1)
  -- Step 3: Show `∀ b : B, ∃ f : C[X], b - aeval y f ∈ p.asIdeal.map (algebraMap A B)` via CRT in `C[X]`!
  have hpB_eq_inf : p.asIdeal.map (algebraMap A B) =
      ⨅ v : S_over, v.1.asIdeal ^ (v.1.asIdeal.ramificationIdx A) := by
    -- In a Dedekind domain, `pB` factors into `∏ v ∈ S_over, v ^ e_v = ⨅ v : S_over, v ^ e_v`!
    have hcop_e : Pairwise fun (v₁ v₂ : S_over) =>
        IsCoprime (v₁.1.asIdeal ^ (v₁.1.asIdeal.ramificationIdx A))
                  (v₂.1.asIdeal ^ (v₂.1.asIdeal.ramificationIdx A)) := by
      intro v₁ v₂ hne
      have hne' : v₁.1.asIdeal ≠ v₂.1.asIdeal := fun h => hne (Subtype.ext (HeightOneSpectrum.ext h))
      exact (Ideal.isCoprime_iff_sup_eq.mpr
        (Ideal.IsMaximal.coprime_of_ne v₁.1.isMaximal v₂.1.isMaximal hne')).pow
    have hprod_inf : ∏ v : S_over, v.1.asIdeal ^ (v.1.asIdeal.ramificationIdx A) =
        ⨅ v : S_over, v.1.asIdeal ^ (v.1.asIdeal.ramificationIdx A) := by
      simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := (Finset.univ : Finset S_over))
        (J := fun v : S_over => v.1.asIdeal ^ (v.1.asIdeal.ramificationIdx A))
        (fun v₁ _ v₂ _ hne => hcop_e hne)
    rw [← hprod_inf]
    -- Compare normalized factors of `pB` and `∏ v : S_over, v ^ e_v`:
    have hprod_ne0 : ∏ v : S_over, v.1.asIdeal ^ (v.1.asIdeal.ramificationIdx A) ≠ ⊥ :=
      Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.1.ne_bot
    rw [← associated_iff_eq,
      UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hpB_ne0 hprod_ne0]
    have hnf_prod : ∀ (t : Finset S_over),
        UniqueFactorizationMonoid.normalizedFactors (∏ v ∈ t, v.1.asIdeal ^ (v.1.asIdeal.ramificationIdx A)) =
          ∑ v ∈ t, UniqueFactorizationMonoid.normalizedFactors (v.1.asIdeal ^ (v.1.asIdeal.ramificationIdx A)) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, UniqueFactorizationMonoid.normalizedFactors_one]
      | insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.sum_insert hat,
          UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ a.1.ne_bot)
            (Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.1.ne_bot), ih]
    ext I
    rw [hnf_prod Finset.univ]
    simp only [Multiset.count_sum']
    by_cases hI : ∃ v : S_over, v.1.asIdeal = I
    · rcases hI with ⟨v, rfl⟩
      rw [Finset.sum_eq_single v]
      · rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
          UniqueFactorizationMonoid.normalizedFactors_irreducible v.1.prime.irreducible,
          normalize_eq, Multiset.count_singleton_self, mul_one]
        have hover := (hmem_S_iff v.1).mp v.2
        have : v.1.asIdeal.LiesOver p.asIdeal := ⟨hover.symm⟩
        rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p.asIdeal v.1.asIdeal hpB_ne0]
      · intro w _ hne
        rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
          UniqueFactorizationMonoid.normalizedFactors_irreducible w.1.prime.irreducible,
          normalize_eq, Multiset.count_singleton]
        have hne' : v.1.asIdeal ≠ w.1.asIdeal := fun h => hne (Subtype.ext (HeightOneSpectrum.ext h.symm))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ v) h
    · push Not at hI
      rw [Finset.sum_eq_zero]
      · rw [Multiset.count_eq_zero]
        intro hmem
        have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor I hmem
        let vI : HeightOneSpectrum B := ⟨I, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
        have hvI_mem : vI ∈ S_over := Finset.mem_image.mpr
          ⟨⟨I, Multiset.mem_toFinset.mpr hmem⟩, Finset.mem_attach _ _, HeightOneSpectrum.ext rfl⟩
        exact hI ⟨vI, hvI_mem⟩ rfl
      · intro w _
        rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
          UniqueFactorizationMonoid.normalizedFactors_irreducible w.1.prime.irreducible,
          normalize_eq, Multiset.count_singleton]
        have hne' : I ≠ w.1.asIdeal := fun h => hI w h.symm
        simp [hne']
  have hsurj_pB : ∀ b : B, ∃ f : C[X], b - Polynomial.aeval y f ∈ p.asIdeal.map (algebraMap A B) := by
    intro b
    have hloc : ∀ v : S_over, ∃ fv : C[X], b - Polynomial.aeval y fv ∈
        v.1.asIdeal ^ (v.1.asIdeal.ramificationIdx A) := by
      intro v
      have hsurj_v := exists_const_sub_mem_prime ev_p hker ((hmem_S_iff v.1).mp v.2)
      obtain ⟨g, hg⟩ := exists_poly_mod_prime_pow (L := L) v.1 hsurj_v
        (hy_sub_mem v.1 v.2) (hy_sub_not2 v.1 v.2) (v.1.asIdeal.ramificationIdx A) b
      refine ⟨g.comp (Polynomial.X - Polynomial.C (c v.1)), ?_⟩
      rwa [Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    let Q : S_over → C[X] := fun v => (Polynomial.X - Polynomial.C (c v.1)) ^ (v.1.asIdeal.ramificationIdx A)
    have hcop_Q : Pairwise fun v₁ v₂ : S_over =>
        IsCoprime (Ideal.span ({Q v₁} : Set C[X])) (Ideal.span ({Q v₂} : Set C[X])) := by
      intro v₁ v₂ hne
      have hne_c : c v₁.1 ≠ c v₂.1 := fun h => hne (Subtype.ext (hc_inj v₁.2 v₂.2 h))
      have hcop1 : IsCoprime (Polynomial.X - Polynomial.C (c v₁.1)) (Polynomial.X - Polynomial.C (c v₂.1)) := by
        refine ⟨Polynomial.C (c v₂.1 - c v₁.1)⁻¹, - Polynomial.C (c v₂.1 - c v₁.1)⁻¹, ?_⟩
        have hsub : c v₂.1 - c v₁.1 ≠ 0 := sub_ne_zero.mpr hne_c.symm
        have h1 : (Polynomial.X - Polynomial.C (c v₁.1)) - (Polynomial.X - Polynomial.C (c v₂.1)) =
            Polynomial.C (c v₂.1 - c v₁.1) := by rw [map_sub]; ring
        calc Polynomial.C (c v₂.1 - c v₁.1)⁻¹ * (Polynomial.X - Polynomial.C (c v₁.1)) +
              -Polynomial.C (c v₂.1 - c v₁.1)⁻¹ * (Polynomial.X - Polynomial.C (c v₂.1))
            = Polynomial.C (c v₂.1 - c v₁.1)⁻¹ *
                ((Polynomial.X - Polynomial.C (c v₁.1)) - (Polynomial.X - Polynomial.C (c v₂.1))) := by ring
          _ = Polynomial.C (c v₂.1 - c v₁.1)⁻¹ * Polynomial.C (c v₂.1 - c v₁.1) := by rw [h1]
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hsub, map_one]
      have hcop_pow : IsCoprime (Q v₁) (Q v₂) := hcop1.pow
      obtain ⟨r₁, r₂, hr⟩ := hcop_pow
      rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup]
      exact ⟨r₁ * Q v₁, Ideal.mul_mem_left _ r₁ (Ideal.subset_span rfl),
        r₂ * Q v₂, Ideal.mul_mem_left _ r₂ (Ideal.subset_span rfl), hr⟩
    obtain ⟨f_quot, hf_quot⟩ :=
      (Ideal.quotientInfRingEquivPiQuotient (fun v : S_over => Ideal.span ({Q v} : Set C[X])) hcop_Q).surjective
        (fun v => Ideal.Quotient.mk _ (hloc v).choose)
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f_quot
    refine ⟨f, ?_⟩
    rw [hpB_eq_inf, Ideal.mem_iInf]
    intro v
    have hcong : f - (hloc v).choose ∈ Ideal.span ({Q v} : Set C[X]) := by
      have h1 := congr_fun hf_quot v
      change Ideal.Quotient.mk (Ideal.span ({Q v} : Set C[X])) f =
        Ideal.Quotient.mk (Ideal.span ({Q v} : Set C[X])) (hloc v).choose at h1
      exact Ideal.Quotient.eq.mp h1
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hcong
    have hQv : Polynomial.aeval y (Q v) ∈ v.1.asIdeal ^ (v.1.asIdeal.ramificationIdx A) := by
      dsimp only [Q]
      rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      exact Ideal.pow_mem_pow (hy_sub_mem v.1 v.2) _
    have hdiff : b - Polynomial.aeval y f =
        (b - Polynomial.aeval y (hloc v).choose) - Polynomial.aeval y (Q v) * Polynomial.aeval y q := by
      have h1 : Polynomial.aeval y f - Polynomial.aeval y (hloc v).choose =
          Polynomial.aeval y (Q v) * Polynomial.aeval y q := by
        rw [← map_sub, hq, map_mul]
      linear_combination -h1
    rw [hdiff]
    exact Ideal.sub_mem _ (hloc v).choose_spec (Ideal.mul_mem_right _ _ hQv)
  -- Step 4: Nakayama on `B ⧸ A[y]` -> `∃ s ∈ A \ p`, `algebraMap A B s ∈ conductor A y`!
  let Ay : Submodule A B := (Algebra.adjoin A ({y} : Set B)).toSubmodule
  have hle_smul : (⊤ : Submodule A (B ⧸ Ay)) ≤ p.asIdeal • (⊤ : Submodule A (B ⧸ Ay)) := by
    intro m _
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective Ay m
    obtain ⟨f, hf⟩ := hsurj_pB b
    have hf_in_Ay : Polynomial.aeval y f ∈ Ay := by
      have hall : ∀ g : C[X], Polynomial.aeval y g ∈ Algebra.adjoin A ({y} : Set B) := by
        intro g
        induction g using Polynomial.induction_on' with
        | add g₁ g₂ ih₁ ih₂ => rw [map_add]; exact (Algebra.adjoin A _).add_mem ih₁ ih₂
        | monomial n c =>
          rw [Polynomial.aeval_monomial]
          have hc : algebraMap C B c = algebraMap A B (algebraMap C A c) :=
            IsScalarTower.algebraMap_apply C A B c
          rw [hc]
          exact (Algebra.adjoin A _).mul_mem (Subalgebra.algebraMap_mem _ _)
            ((Algebra.adjoin A _).pow_mem (Algebra.subset_adjoin rfl) n)
      exact hall f
    have hmk_eq : Submodule.Quotient.mk (p := Ay) b = Submodule.Quotient.mk (p := Ay) (b - Polynomial.aeval y f) := by
      symm; rw [Submodule.Quotient.eq]
      have : b - Polynomial.aeval y f - b = - Polynomial.aeval y f := by ring
      rw [this]; exact Ay.neg_mem hf_in_Ay
    rw [hmk_eq]
    rw [hp_span, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hf
    obtain ⟨w, hw⟩ := hf
    rw [hw]
    have hsm : Submodule.Quotient.mk (p := Ay) (algebraMap A B u₀ * w) =
        u₀ • Submodule.Quotient.mk (p := Ay) w := by
      rw [← Algebra.smul_def]; rfl
    rw [hsm]
    exact Submodule.smul_mem_smul (hp_span.symm ▸ Ideal.subset_span rfl) trivial
  have : Module.Finite A (B ⧸ Ay) := Module.Finite.of_surjective Ay.mkQ (Submodule.Quotient.mk_surjective Ay)
  obtain ⟨s, hsp, hs0_quot⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    p.asIdeal (⊤ : Submodule A (B ⧸ Ay)) (Module.Finite.fg_top) hle_smul
  have hs_notp : s ∉ p.asIdeal := fun hs_in => by
    have h1 : (1 : A) = s - (s - 1) := by ring
    exact p.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr (h1 ▸ p.asIdeal.sub_mem hs_in hsp))
  have hs_cond : algebraMap A B s ∈ conductor A y := by
    rw [mem_conductor_iff]
    intro b
    have h0 : s • Submodule.Quotient.mk (p := Ay) b = 0 :=
      hs0_quot (Submodule.Quotient.mk (p := Ay) b) trivial
    have hmem : s • b ∈ Ay := (Submodule.Quotient.mk_eq_zero Ay).mp h0
    rwa [Algebra.smul_def] at hmem
  have hs_notv₀ : algebraMap A B s ∉ v₀.asIdeal := fun h =>
    hs_notp (hover₀ ▸ (show s ∈ v₀.asIdeal.under A from h))
  have hAL_inj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A E L]
    exact (algebraMap E L).injective.comp (IsFractionRing.injective A E)
  have hy_top : Algebra.adjoin E ({algebraMap B L y} : Set L) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨b, t, ht', rfl⟩ := IsFractionRing.div_surjective (A := B) x
    have ht : t ≠ 0 := nonZeroDivisors.ne_zero ht'
    have hB_in : ∀ w : B, algebraMap B L w ∈ Algebra.adjoin E ({algebraMap B L y} : Set L) := fun w => by
      have hsw : algebraMap A B s * w ∈ Algebra.adjoin A ({y} : Set B) :=
        (mem_conductor_iff.mp hs_cond) w
      have hs0 : s ≠ 0 := fun h0 => hs_notp (h0 ▸ p.asIdeal.zero_mem)
      have hswL : algebraMap A L s * algebraMap B L w ∈ Algebra.adjoin E ({algebraMap B L y} : Set L) := by
        rw [IsScalarTower.algebraMap_apply A B L, ← map_mul]
        have hmap : algebraMap B L (algebraMap A B s * w) ∈
            (Algebra.adjoin A ({y} : Set B)).map (IsScalarTower.toAlgHom A B L) :=
          Subalgebra.mem_map.mpr ⟨_, hsw, rfl⟩
        have hle : (Algebra.adjoin A ({y} : Set B)).map (IsScalarTower.toAlgHom A B L) ≤
            (Algebra.adjoin E ({algebraMap B L y} : Set L)).restrictScalars A := by
          rw [AlgHom.map_adjoin_singleton]
          exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.subset_adjoin rfl))
        exact hle hmap
      have hEq : algebraMap B L w = algebraMap E L (algebraMap A E s)⁻¹ *
          (algebraMap A L s * algebraMap B L w) := by
        rw [map_inv₀, ← IsScalarTower.algebraMap_apply A E L, ← mul_assoc,
          inv_mul_cancel₀ ((map_ne_zero_iff _ hAL_inj).mpr hs0), one_mul]
      rw [hEq]
      exact (Algebra.adjoin E _).mul_mem (Subalgebra.algebraMap_mem _ _) hswL
    have ht_in : algebraMap B L t ∈ Algebra.adjoin E ({algebraMap B L y} : Set L) := hB_in t
    have ht_inv : (algebraMap B L t)⁻¹ ∈ Algebra.adjoin E ({algebraMap B L y} : Set L) := by
      -- Since `L / E` is finite, `Algebra.adjoin E {y}` is a subalgebra of a finite extension, hence a field (closed under inv)!
      have : FiniteDimensional E (Algebra.adjoin E ({algebraMap B L y} : Set L)) := Module.Finite.of_injective
        (Algebra.adjoin E ({algebraMap B L y} : Set L)).val.toLinearMap Subtype.val_injective
      let sub : IntermediateField E L :=
        { Algebra.adjoin E ({algebraMap B L y} : Set L) with
          inv_mem' := fun {a} ha => by
            by_cases ha0 : a = 0
            · rw [ha0, inv_zero]; exact (Algebra.adjoin E _).zero_mem
            · have hint : IsIntegral E (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L)) :=
                Algebra.IsIntegral.isIntegral _
              -- `a⁻¹` is a polynomial in `a` over `E`!
              have hmin := minpoly.aeval E (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L))
              have hcoeff0 : (minpoly E (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L))).coeff 0 ≠ 0 :=
                minpoly.coeff_zero_ne_zero hint (fun h0 => ha0 (congr_arg Subtype.val h0))
              let q := (minpoly E (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L))).divX
              have hdivX : Polynomial.C ((minpoly E (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L))).coeff 0) +
                  Polynomial.X * q = minpoly E (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L)) := by
                rw [add_comm, mul_comm]; exact Polynomial.divX_mul_X_add _
              have hval := congr_arg (fun f => (Polynomial.aeval (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L)) f).1) hdivX
              rw [hmin] at hval
              have hval' : algebraMap E L ((minpoly E (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L))).coeff 0) +
                  a * (Polynomial.aeval (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L)) q).1 = 0 := by
                simpa using hval
              have hinv_eq : a⁻¹ = algebraMap E L (- ((minpoly E (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L))).coeff 0)⁻¹) *
                  (Polynomial.aeval (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L)) q).1 := by
                apply mul_left_cancel₀ ha0
                rw [mul_inv_cancel₀ ha0, mul_left_comm]
                have h2 : a * (Polynomial.aeval (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L)) q).1 =
                    - algebraMap E L ((minpoly E (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L))).coeff 0) :=
                  eq_neg_of_add_eq_zero_right hval'
                rw [h2, map_neg, map_inv₀, neg_mul_neg, inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap E L).injective).mpr hcoeff0)]
              rw [hinv_eq]
              exact (Algebra.adjoin E _).mul_mem (Subalgebra.algebraMap_mem _ _)
                (Polynomial.aeval (⟨a, ha⟩ : Algebra.adjoin E ({algebraMap B L y} : Set L)) q).2 }
      exact sub.inv_mem ht_in
    rw [div_eq_mul_inv]
    exact (Algebra.adjoin E _).mul_mem (hB_in b) ht_inv
  -- Apply Mathlib's `conductor_mul_differentIdeal`!
  let g : A[X] := minpoly A y
  have hcond_diff := conductor_mul_differentIdeal A E L y hy_top
  have hAy_int : IsIntegral A y := IsIntegralClosure.isIntegral A L y
  have hg'_ne0 : Polynomial.aeval y g.derivative ≠ 0 := by
    have hne : Polynomial.aeval (algebraMap B L y) (minpoly E (algebraMap B L y)).derivative ≠ 0 :=
      (Algebra.IsSeparable.isSeparable E _).aeval_derivative_ne_zero (minpoly.aeval E _)
    intro h0; apply hne
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions E L hAy_int
    rw [h1, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply,
      h0, map_zero]
  have hspan_g'_ne0 : Ideal.span ({Polynomial.aeval y g.derivative} : Set B) ≠ ⊥ := fun hbot =>
    hg'_ne0 (Ideal.span_singleton_eq_bot.mp hbot)
  have hcond_ne0 : conductor A y ≠ ⊥ := fun hbot =>
    hspan_g'_ne0 (by rw [← hcond_diff, hbot, Ideal.bot_mul])
  have hdiff_ne0 : differentIdeal A B ≠ ⊥ := fun hbot =>
    hspan_g'_ne0 (by rw [← hcond_diff, hbot, Ideal.mul_bot])
  have hcond_not_dvd : ¬ v₀.asIdeal ∣ conductor A y := fun hvd =>
    hs_notv₀ (Ideal.dvd_iff_le.mp hvd hs_cond)
  have hdiff_eq_g' : (UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count v₀.asIdeal =
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({Polynomial.aeval y g.derivative} : Set B))).count v₀.asIdeal := by
    have hnf := congr_arg (fun I => (UniqueFactorizationMonoid.normalizedFactors I).count v₀.asIdeal) hcond_diff
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hcond_ne0 hdiff_ne0, Multiset.count_add] at hnf
    have hcnt0 : (UniqueFactorizationMonoid.normalizedFactors (conductor A y)).count v₀.asIdeal = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      exact hcond_not_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
    rw [hcnt0, zero_add] at hnf
    exact hnf
  have hintVal_count : ∀ {r : B} (hr : r ≠ 0), v₀.intValuation r =
      WithZero.exp (- ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r} : Set B))).count v₀.asIdeal : ℤ)) := fun {r} hr => by
    have hsr : Ideal.span ({r} : Set B) ≠ ⊥ := fun h => hr (Ideal.span_singleton_eq_bot.mp h)
    rw [v₀.intValuation_if_neg hr, Ideal.count_associates_factors_eq hsr v₀.isPrime v₀.ne_bot]
  have hg'_val : v₀.valuation L (algebraMap B L (Polynomial.aeval y g.derivative)) =
      WithZero.exp (- ((UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count v₀.asIdeal : ℤ)) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hdiff_eq_g']
    exact hintVal_count hg'_ne0
  -- Step 5: Compute `g.map ev_p = ∏ v ∈ S_over, (X - c v) ^ e_v`, so `g = F_A + C u₀ * h`!
  let F : C[X] := ∏ v ∈ S_over, (Polynomial.X - Polynomial.C (c v)) ^ (v.asIdeal.ramificationIdx A)
  have hF_monic : F.Monic := Polynomial.monic_prod_of_monic _ _ fun v _ => (Polynomial.monic_X_sub_C _).pow _
  have hF_deg : F.natDegree = g.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun v _ => (Polynomial.monic_X_sub_C _).pow _)]
    have hsum_deg : ∑ v ∈ S_over, ((Polynomial.X - Polynomial.C (c v)) ^ (v.asIdeal.ramificationIdx A)).natDegree =
        ∑ v ∈ S_over, v.asIdeal.ramificationIdx A * v.asIdeal.inertiaDeg A := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        inertiaDeg_eq_one_of_surj ev_p hker ((hmem_S_iff v).mp hv), mul_one]
    rw [hsum_deg]
    -- Match with `Ideal.sum_ramification_inertia_eq_finrank p.asIdeal B = finrank E L = g.natDegree`:
    let e_over : S_over ≃ p.asIdeal.primesOver B :=
      { toFun := fun v => ⟨v.1.asIdeal, v.1.isPrime, ⟨((hmem_S_iff v.1).mp v.2).symm⟩⟩
        invFun := fun q =>
          have hq_ne0 : q.1 ≠ ⊥ := fun hbot => by
            have hunder : q.1.under A = p.asIdeal := q.2.2.over.symm
            rw [hbot, Ideal.under, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective A B)] at hunder
            exact p.ne_bot hunder.symm
          ⟨⟨q.1, q.2.1, hq_ne0⟩, (hmem_S_iff ⟨q.1, q.2.1, hq_ne0⟩).mpr q.2.2.over.symm⟩
        left_inv := fun v => Subtype.ext (HeightOneSpectrum.ext rfl)
        right_inv := fun q => Subtype.ext rfl }
    let : Fintype (p.asIdeal.primesOver B) := Fintype.ofEquiv S_over e_over
    have hsum_eq : ∑ v ∈ S_over, v.asIdeal.ramificationIdx A * v.asIdeal.inertiaDeg A =
        ∑ q : p.asIdeal.primesOver B, q.1.ramificationIdx A * q.1.inertiaDeg A := by
      rw [← Finset.sum_attach S_over]
      exact Fintype.sum_equiv e_over
        (fun v : S_over => v.1.asIdeal.ramificationIdx A * v.1.asIdeal.inertiaDeg A)
        (fun q : p.asIdeal.primesOver B => q.1.ramificationIdx A * q.1.inertiaDeg A)
        (fun _ => rfl)
    have : Module.IsTorsionFree A L := Module.IsTorsionFree.of_smul_eq_zero fun {a x} h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun h0 => hAL_inj (h0.trans (map_zero _).symm)) id
    rw [hsum_eq, Ideal.sum_ramification_inertia_eq_finrank p.asIdeal B,
      IsIntegralClosure.rank A E L B]
    have hg_map : g.map (algebraMap A E) = minpoly E (algebraMap B L y) :=
      (minpoly.isIntegrallyClosed_eq_field_fractions E L hAy_int).symm
    have hg_deg : g.natDegree = (minpoly E (algebraMap B L y)).natDegree := by
      rw [← hg_map, (minpoly.monic hAy_int).natDegree_map]
    rw [hg_deg]
    let pb := (Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := E) (algebraMap B L y))).map
      ((Subalgebra.equivOfEq _ _ hy_top).trans Subalgebra.topEquiv)
    have hpb_dim : pb.dim = (minpoly E (algebraMap B L y)).natDegree := by
      simp [pb]
    rw [← hpb_dim, pb.finrank]
  -- Show `(X - C (c v)) ^ e_v ∣ g.map ev_p` for every `v ∈ S_over`:
  have hdvd_v : ∀ v ∈ S_over, (Polynomial.X - Polynomial.C (c v)) ^ (v.asIdeal.ramificationIdx A) ∣
      g.map ev_p.toRingHom := by
    intro v hv
    set e := v.asIdeal.ramificationIdx A
    -- Shift `g_bar := g.map ev_p` to `g_shift(T) = g_bar(T + c v)`:
    let gbar : C[X] := g.map ev_p.toRingHom
    let gsh : C[X] := gbar.comp (Polynomial.X + Polynomial.C (c v))
    have hgbar_eq : gbar = gsh.comp (Polynomial.X - Polynomial.C (c v)) := by
      dsimp only [gsh]; rw [Polynomial.comp_assoc]; simp
    -- Evaluate `gsh` at `y_v := y - c v`: since `g(y) = 0` and `g - gbar ∈ u₀ A[X]` and `u₀ ∈ v^e`,
    -- `aeval y_v gsh ∈ v^e`!
    have hve_u₀ : algebraMap A B u₀ ∈ v.asIdeal ^ e := by
      have h1 : v.asIdeal ^ e ∣ p.asIdeal.map (algebraMap A B) := by
        rw [hpB_eq_inf]
        exact Ideal.dvd_iff_le.mpr
          (iInf_le (fun w : S_over => w.1.asIdeal ^ (w.1.asIdeal.ramificationIdx A)) ⟨v, hv⟩)
      exact Ideal.dvd_iff_le.mp h1 (Ideal.mem_map_of_mem _ (hp_span.symm ▸ Ideal.subset_span rfl))
    have haeval_ve : Polynomial.aeval (y - algebraMap C B (c v)) gsh ∈ v.asIdeal ^ e := by
      have h1 : Polynomial.aeval (y - algebraMap C B (c v)) gsh = Polynomial.aeval y gbar := by
        dsimp only [gsh]; rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C, sub_add_cancel]
      rw [h1]
      have hdiff : Polynomial.aeval y gbar - Polynomial.aeval y g = Polynomial.aeval y gbar := by
        rw [minpoly.aeval A y, sub_zero]
      rw [← hdiff]
      have hcoeff_sub : ∀ k : ℕ, algebraMap C B (gbar.coeff k) - algebraMap A B (g.coeff k) ∈ v.asIdeal ^ e := by
        intro k
        have hker_mem : algebraMap C A (ev_p (g.coeff k)) - g.coeff k ∈ p.asIdeal := by
          rw [← hker, RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            ev_p.commutes]
          exact sub_self _
        rw [hp_span, Ideal.mem_span_singleton] at hker_mem
        obtain ⟨q, hq⟩ := hker_mem
        have h2 : algebraMap C B (gbar.coeff k) - algebraMap A B (g.coeff k) =
            algebraMap A B u₀ * algebraMap A B q := by
          dsimp only [gbar]
          rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            IsScalarTower.algebraMap_apply C A B, ← map_sub, hq, map_mul]
        rw [h2]; exact Ideal.mul_mem_right _ _ hve_u₀
      rw [Polynomial.aeval_eq_sum_range' (n := max gbar.natDegree g.natDegree + 1) (by omega),
        Polynomial.aeval_eq_sum_range' (n := max gbar.natDegree g.natDegree + 1) (by omega),
        ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun k _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, ← sub_mul]
      exact Ideal.mul_mem_right _ _ (hcoeff_sub k)
    -- Now show `gsh.coeff k = 0` for all `k < e` by strong induction on `k`!
    have hcoeff0 : ∀ k < e, gsh.coeff k = 0 := by
      intro k hk
      induction k using Nat.strongRecOn with
      | ind k ih =>
        set yv : B := y - algebraMap C B (c v)
        have hsum_mem : ∑ j ∈ Finset.range (gsh.natDegree + 1), algebraMap C B (gsh.coeff j) * yv ^ j ∈ v.asIdeal ^ e := by
          rw [Polynomial.aeval_eq_sum_range] at haeval_ve
          simpa only [Algebra.smul_def] using haeval_ve
        have hsplit : algebraMap C B (gsh.coeff k) * yv ^ k ∈ v.asIdeal ^ (k + 1) := by
          have hmem_k1 : ∑ j ∈ Finset.range (gsh.natDegree + 1), algebraMap C B (gsh.coeff j) * yv ^ j ∈ v.asIdeal ^ (k + 1) :=
            Ideal.pow_le_pow_right (by omega) hsum_mem
          have hrest : ∑ j ∈ (Finset.range (gsh.natDegree + 1)).erase k, algebraMap C B (gsh.coeff j) * yv ^ j ∈
              v.asIdeal ^ (k + 1) := by
            refine Ideal.sum_mem _ fun j hj => ?_
            have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · rw [ih j hlt (by omega), map_zero, zero_mul]; exact Ideal.zero_mem _
            · exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow (hy_sub_mem v hv) j))
          by_cases hk_in : k ∈ Finset.range (gsh.natDegree + 1)
          · have hadd := Finset.add_sum_erase (Finset.range (gsh.natDegree + 1))
              (fun j => algebraMap C B (gsh.coeff j) * yv ^ j) hk_in
            have hsub : algebraMap C B (gsh.coeff k) * yv ^ k =
                (∑ j ∈ Finset.range (gsh.natDegree + 1), algebraMap C B (gsh.coeff j) * yv ^ j) -
                (∑ j ∈ (Finset.range (gsh.natDegree + 1)).erase k, algebraMap C B (gsh.coeff j) * yv ^ j) :=
              eq_sub_of_add_eq hadd
            rw [hsub]; exact Ideal.sub_mem _ hmem_k1 hrest
          · rw [Finset.mem_range, not_lt] at hk_in
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
            exact Ideal.zero_mem _
        by_contra hne
        have hmul_inv := Ideal.mul_mem_left (v.asIdeal ^ (k + 1)) (algebraMap C B (gsh.coeff k)⁻¹) hsplit
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hmul_inv
        -- Contradicts `yv ∉ v^2`!
        have hv_val : v.valuation L (algebraMap B L yv) = WithZero.exp (-1) := by
          rw [HeightOneSpectrum.valuation_of_algebraMap]
          have hle1 : v.intValuation yv ≤ WithZero.exp (-1) := by
            simpa using (HeightOneSpectrum.intValuation_le_pow_iff_mem v yv 1).mpr (by simpa using hy_sub_mem v hv)
          have hnot2 : ¬ v.intValuation yv ≤ WithZero.exp (-2) := fun h =>
            hy_sub_not2 v hv ((HeightOneSpectrum.intValuation_le_pow_iff_mem v yv 2).mp (by simpa using h))
          have hyv0 : yv ≠ 0 := fun h0 => hy_sub_not2 v hv (by dsimp only [yv] at h0; rw [h0]; exact Ideal.zero_mem _)
          have hyv_val0 : v.intValuation yv ≠ 0 := by
            rw [← HeightOneSpectrum.valuation_of_algebraMap (K := L), ne_eq, Valuation.zero_iff]
            exact (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hyv0
          obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hyv_val0
          rw [← hm] at hle1 hnot2 ⊢
          have h1 : Multiplicative.toAdd m ≤ -1 := (WithZero.coe_le_coe).mp hle1
          have h2 : ¬ Multiplicative.toAdd m ≤ -2 := fun h => hnot2 ((WithZero.coe_le_coe).mpr h)
          have heq : m = Multiplicative.ofAdd (-1 : ℤ) :=
            Multiplicative.toAdd.injective (by simpa using (show Multiplicative.toAdd m = -1 by omega))
          rw [heq]; rfl
        have hle_k1 : v.valuation L (algebraMap B L (yv ^ k)) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
          rw [HeightOneSpectrum.valuation_of_algebraMap]
          exact (HeightOneSpectrum.intValuation_le_pow_iff_mem v (yv ^ k) (k + 1)).mpr hmul_inv
        rw [map_pow, map_pow, hv_val, ← WithZero.exp_nsmul, WithZero.exp_le_exp] at hle_k1
        simp only [nsmul_eq_mul, mul_neg, mul_one, Nat.cast_add, Nat.cast_one] at hle_k1
        omega
    have hX_dvd : Polynomial.X ^ e ∣ gsh := by
      rw [Polynomial.X_pow_dvd_iff]; exact hcoeff0
    obtain ⟨q, hq⟩ := hX_dvd
    refine ⟨q.comp (Polynomial.X - Polynomial.C (c v)), ?_⟩
    change gbar = _
    rw [hgbar_eq, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hF_dvd : F ∣ g.map ev_p.toRingHom := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_v
    intro v₁ hv₁ v₂ hv₂ hne
    have hne_c : c v₁ ≠ c v₂ := fun h => hne (hc_inj hv₁ hv₂ h)
    have hcop1 : IsCoprime (Polynomial.X - Polynomial.C (c v₁)) (Polynomial.X - Polynomial.C (c v₂)) := by
      refine ⟨Polynomial.C (c v₂ - c v₁)⁻¹, - Polynomial.C (c v₂ - c v₁)⁻¹, ?_⟩
      have hsub : c v₂ - c v₁ ≠ 0 := sub_ne_zero.mpr hne_c.symm
      have h1 : (Polynomial.X - Polynomial.C (c v₁)) - (Polynomial.X - Polynomial.C (c v₂)) =
          Polynomial.C (c v₂ - c v₁) := by rw [map_sub]; ring
      calc Polynomial.C (c v₂ - c v₁)⁻¹ * (Polynomial.X - Polynomial.C (c v₁)) +
            -Polynomial.C (c v₂ - c v₁)⁻¹ * (Polynomial.X - Polynomial.C (c v₂))
          = Polynomial.C (c v₂ - c v₁)⁻¹ *
              ((Polynomial.X - Polynomial.C (c v₁)) - (Polynomial.X - Polynomial.C (c v₂))) := by ring
        _ = Polynomial.C (c v₂ - c v₁)⁻¹ * Polynomial.C (c v₂ - c v₁) := by rw [h1]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hsub, map_one]
    exact hcop1.pow
  have hg_mod_eq : g.map ev_p.toRingHom = F := by
    have hg_monic : (g.map ev_p.toRingHom).Monic := (minpoly.monic hAy_int).map ev_p.toRingHom
    obtain ⟨q, hq⟩ := hF_dvd
    have hq_monic : q.Monic := by
      have hlc := congr_arg Polynomial.leadingCoeff hq
      rw [hg_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hF_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq_deg : q.natDegree = 0 := by
      have hdeg := congr_arg Polynomial.natDegree hq
      have hmap_deg : (g.map ev_p.toRingHom).natDegree = g.natDegree :=
        (minpoly.monic hAy_int).natDegree_map ev_p.toRingHom
      rw [hmap_deg, Polynomial.natDegree_mul hF_monic.ne_zero hq_monic.ne_zero, hF_deg] at hdeg
      omega
    have hq1 : q = 1 := by
      have hq_c0 : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_monic.leadingCoeff
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hq_c0, map_one]
    rw [hq, hq1, mul_one]
  -- Write `g = F.map (algebraMap C A) + C u₀ * h` for some `h : A[X]`!
  have hsub_dvd : ∃ h : A[X], g = F.map (algebraMap C A) + Polynomial.C u₀ * h := by
    have hcoeff_dvd : ∀ i : ℕ, u₀ ∣ (g - F.map (algebraMap C A)).coeff i := fun i => by
      have hmem : (g - F.map (algebraMap C A)).coeff i ∈ p.asIdeal := by
        rw [← hker, RingHom.mem_ker, Polynomial.coeff_sub, map_sub, Polynomial.coeff_map,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev_p.commutes]
        have h1 := congr_arg (fun f => f.coeff i) hg_mod_eq
        rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
        rw [h1]
        exact sub_self _
      exact Ideal.mem_span_singleton.mp (hp_span ▸ hmem)
    let h : A[X] := ∑ i ∈ (g - F.map (algebraMap C A)).support,
      Polynomial.monomial i (hcoeff_dvd i).choose
    refine ⟨h, ?_⟩
    apply eq_add_of_sub_eq'
    ext i
    rw [Polynomial.coeff_C_mul]
    change (g - F.map (algebraMap C A)).coeff i =
      u₀ * (Polynomial.lcoeff A i (∑ j ∈ (g - F.map (algebraMap C A)).support,
        Polynomial.monomial j (hcoeff_dvd j).choose))
    rw [map_sum]
    by_cases hi : i ∈ (g - F.map (algebraMap C A)).support
    · rw [Finset.sum_eq_single i]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_same]
        exact (hcoeff_dvd i).choose_spec
      · intro j _ hji; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]
      · intro hnot; exact absurd hi hnot
    · rw [Polynomial.mem_support_iff, not_not] at hi
      rw [hi, Finset.sum_eq_zero, mul_zero]
      intro j hj
      have hji : j ≠ i := fun hEq => (Polynomial.mem_support_iff.mp hj) (hEq ▸ hi)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]
  obtain ⟨h, hh_eq⟩ := hsub_dvd
  -- Compute `v₀.valuation L` of `aeval y (F_A)` and `u₀`, hence `v₀.valuation L (aeval y h) = 1`!
  set e₀ := v₀.asIdeal.ramificationIdx A
  have he₀_pos : 1 ≤ e₀ := by
    have : v₀.asIdeal.LiesOver p.asIdeal := ⟨hover₀.symm⟩
    have h1 := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p.asIdeal v₀.asIdeal hpB_ne0
    dsimp only [e₀]; rw [h1]
    have hdvd : v₀.asIdeal ∣ p.asIdeal.map (algebraMap A B) := by
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]; exact hover₀.ge
    have hmem := Multiset.mem_of_le
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors v₀.ne_bot hpB_ne0).mp hdvd)
      (by rw [UniqueFactorizationMonoid.normalizedFactors_irreducible v₀.prime.irreducible, normalize_eq]
          exact Multiset.mem_singleton_self _)
    exact Nat.succ_le_of_lt (Multiset.count_pos.mpr hmem)
  have hu₀_val : v₀.valuation L (algebraMap A L u₀) = WithZero.exp (-(e₀ : ℤ)) := by
    rw [IsScalarTower.algebraMap_apply A B L, HeightOneSpectrum.valuation_of_algebraMap]
    have hspan_eq : Ideal.span ({algebraMap A B u₀} : Set B) = p.asIdeal.map (algebraMap A B) := by
      rw [hp_span, Ideal.map_span, Set.image_singleton]
    have hne : algebraMap A B u₀ ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hu₀_ne0
    rw [hintVal_count hne, hspan_eq]
    have : v₀.asIdeal.LiesOver p.asIdeal := ⟨hover₀.symm⟩
    rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p.asIdeal v₀.asIdeal hpB_ne0]
  have hy_val : v₀.valuation L (algebraMap B L y) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    have hy_in : y ∈ v₀.asIdeal := by simpa [hc₀] using hy_sub_mem v₀ hv₀_mem
    have hy_n2 : y ∉ v₀.asIdeal ^ 2 := by simpa [hc₀] using hy_sub_not2 v₀ hv₀_mem
    have hy0 : y ≠ 0 := fun h0 => hy_n2 (h0 ▸ Ideal.zero_mem _)
    have hle1 : v₀.intValuation y ≤ WithZero.exp (-1) := by
      simpa using (HeightOneSpectrum.intValuation_le_pow_iff_mem v₀ y 1).mpr (by simpa using hy_in)
    have hnot2 : ¬ v₀.intValuation y ≤ WithZero.exp (-2) := fun h =>
      hy_n2 ((HeightOneSpectrum.intValuation_le_pow_iff_mem v₀ y 2).mp (by simpa using h))
    have hy_val0 : v₀.intValuation y ≠ 0 := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := L), ne_eq, Valuation.zero_iff]
      exact (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hy0
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hy_val0
    rw [← hm] at hle1 hnot2 ⊢
    have h1 : Multiplicative.toAdd m ≤ -1 := (WithZero.coe_le_coe).mp hle1
    have h2 : ¬ Multiplicative.toAdd m ≤ -2 := fun h => hnot2 ((WithZero.coe_le_coe).mpr h)
    have heq : m = Multiplicative.ofAdd (-1 : ℤ) :=
      Multiplicative.toAdd.injective (by simpa using (show Multiplicative.toAdd m = -1 by omega))
    rw [heq]; rfl
  have hF_val : v₀.valuation L (algebraMap B L (Polynomial.aeval y (F.map (algebraMap C A)))) =
      WithZero.exp (-(e₀ : ℤ)) := by
    rw [Polynomial.aeval_map_algebraMap]
    dsimp only [F]
    rw [map_prod, map_prod, map_prod, ← Finset.mul_prod_erase _ _ hv₀_mem]
    have hterm₀ : v₀.valuation L (algebraMap B L (Polynomial.aeval y
        ((Polynomial.X - Polynomial.C (c v₀)) ^ e₀))) = WithZero.exp (-(e₀ : ℤ)) := by
      rw [hc₀, map_zero, sub_zero, map_pow, Polynomial.aeval_X, map_pow, map_pow, hy_val, ← WithZero.exp_nsmul]
      simp
    have hprod_other : ∏ v ∈ S_over.erase v₀,
        v₀.valuation L (algebraMap B L (Polynomial.aeval y ((Polynomial.X - Polynomial.C (c v)) ^ (v.asIdeal.ramificationIdx A)))) = 1 := by
      refine Finset.prod_eq_one fun v hv => ?_
      have hv_mem : v ∈ S_over := (Finset.mem_erase.mp hv).2
      have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      have hcne : c v ≠ 0 := fun h => hne (hc_inj hv_mem hv₀_mem (h.trans hc₀.symm))
      rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_pow, map_pow]
      have hnotv₀ : y - algebraMap C B (c v) ∉ v₀.asIdeal := by
        intro hmem
        have hy_in : y ∈ v₀.asIdeal := by simpa [hc₀] using hy_sub_mem v₀ hv₀_mem
        have hc_in : algebraMap C B (c v) ∈ v₀.asIdeal := by
          have : algebraMap C B (c v) = y - (y - algebraMap C B (c v)) := by ring
          rw [this]; exact v₀.asIdeal.sub_mem hy_in hmem
        have h1 : (1 : B) ∈ v₀.asIdeal := by
          have := v₀.asIdeal.mul_mem_left (algebraMap C B (c v)⁻¹) hc_in
          rwa [← map_mul, inv_mul_cancel₀ hcne, map_one] at this
        exact v₀.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_one_iff.mpr hnotv₀, one_pow]
    rw [hterm₀, hprod_other, mul_one]
  have hh_val : v₀.valuation L (algebraMap B L (Polynomial.aeval y h)) = 1 := by
    have h0 : Polynomial.aeval y (F.map (algebraMap C A)) +
        algebraMap A B u₀ * Polynomial.aeval y h = 0 := by
      have h1 := minpoly.aeval A y
      change Polynomial.aeval y g = 0 at h1
      rw [hh_eq, map_add, map_mul, Polynomial.aeval_C] at h1
      exact h1
    have heq : algebraMap A L u₀ * algebraMap B L (Polynomial.aeval y h) =
        - algebraMap B L (Polynomial.aeval y (F.map (algebraMap C A))) := by
      have h1 := congr_arg (algebraMap B L) h0
      rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply A B L, map_zero] at h1
      exact eq_neg_of_add_eq_zero_right h1
    have hval := congr_arg (v₀.valuation L) heq
    rw [map_mul, Valuation.map_neg, hu₀_val, hF_val] at hval
    have hexp_ne0 : (WithZero.exp (-(e₀ : ℤ)) : WithZero (Multiplicative ℤ)) ≠ 0 := WithZero.exp_ne_zero
    exact mul_left_cancel₀ hexp_ne0 (by rw [mul_one]; exact hval)
  -- Differentiate `g = F_A + C u₀ * h` wrt `D_A` and evaluate at `y`:
  have hDg_val : v₀.valuation L (algebraMap B L (Polynomial.aeval y (polyCoeffDer D_A g))) = 1 := by
    have hDg : polyCoeffDer D_A g = h + Polynomial.C u₀ * polyCoeffDer D_A h := by
      rw [hh_eq, map_add, polyCoeffDer_map_algebraMap, zero_add, (polyCoeffDer D_A).leibniz,
        smul_eq_mul, smul_eq_mul, polyCoeffDer_C, hDu₀, map_one, mul_one, add_comm]
    rw [hDg, map_add, map_mul, Polynomial.aeval_C, map_add, map_mul, ← IsScalarTower.algebraMap_apply A B L]
    have hlt : v₀.valuation L (algebraMap A L u₀ * algebraMap B L (Polynomial.aeval y (polyCoeffDer D_A h))) <
        v₀.valuation L (algebraMap B L (Polynomial.aeval y h)) := by
      rw [hh_val, map_mul, hu₀_val]
      have hle1 : v₀.valuation L (algebraMap B L (Polynomial.aeval y (polyCoeffDer D_A h))) ≤ 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]; exact v₀.intValuation_le_one _
      have hlt1 : (WithZero.exp (-(e₀ : ℤ)) : WithZero (Multiplicative ℤ)) < 1 := by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hle1) hlt1
    rw [(v₀.valuation L).map_add_eq_of_lt_left hlt, hh_val]
  -- Apply `derivation_aeval_eq` to `g(y) = 0`:
  have hDL_y_val : v₀.valuation L (D_L (algebraMap B L y)) =
      WithZero.exp ((UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count v₀.asIdeal : ℤ) := by
    have h0 : D_L (Polynomial.aeval (algebraMap B L y) g) = 0 := by
      rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval A y, map_zero, map_zero]
    have hchain := derivation_aeval_eq D_A D_L hDL_A g (algebraMap B L y)
    rw [h0, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply] at hchain
    have heq : algebraMap B L (Polynomial.aeval y g.derivative) * D_L (algebraMap B L y) =
        - algebraMap B L (Polynomial.aeval y (polyCoeffDer D_A g)) :=
      eq_neg_of_add_eq_zero_right hchain.symm
    have hval := congr_arg (v₀.valuation L) heq
    rw [map_mul, Valuation.map_neg, hg'_val, hDg_val] at hval
    have hmul : (WithZero.exp (- ((UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count v₀.asIdeal : ℤ)) :
          WithZero (Multiplicative ℤ)) *
        WithZero.exp ((UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count v₀.asIdeal : ℤ) = 1 := by
      rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    have hexp_ne0 : (WithZero.exp (- ((UniqueFactorizationMonoid.normalizedFactors (differentIdeal A B)).count v₀.asIdeal : ℤ)) :
        WithZero (Multiplicative ℤ)) ≠ 0 := WithZero.exp_ne_zero
    exact mul_left_cancel₀ hexp_ne0 (hval.trans hmul.symm)
  -- Step 6: Replace uniformizer `y` by arbitrary uniformizer `z` via 1D Krull Intersection!
  have hsurj₀ := exists_const_sub_mem_prime ev_p hker hover₀
  rw [valuation_der_uniformizer_indep (E := E) D_A D_L hDL_A v₀ hsurj₀ hy_val hz, hDL_y_val]

/-- The derivation `d / d(t⁻¹) = - X² d/dX` preserves `CurveRR7000.InftyRing C` and sends `tInv C ↦ 1`. -/
private lemma neg_X_sq_derRatFuncX_mem_inftyRing {C : Type*} [Field C]
    (u : CurveRR7000.InftyRing C) :
    - (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C u.1 ∈ CurveRR7000.InftyRing C := by
  let c : C := CurveRR7000.evalInfty C u
  let r : CurveRR7000.InftyRing C := u - algebraMap C (CurveRR7000.InftyRing C) c
  have hr_lt : CurveRR7000.inftyVal C r.1 < 1 := by
    rw [← CurveRR7000.evalInfty_eq_zero_iff]
    dsimp only [r, c]
    rw [map_sub, CurveRR7000.evalInfty_algebraMap, sub_self]
  have hder_eq : derRatFuncX C u.1 = derRatFuncX C r.1 := by
    have hu : u.1 = r.1 + algebraMap C (RatFunc C) c := by
      dsimp only [r]; change u.1 = (u.1 - algebraMap C (RatFunc C) c) + algebraMap C (RatFunc C) c; ring
    rw [hu, map_add, Derivation.map_algebraMap, add_zero]
  rw [hder_eq]
  -- Write `r.1 = p / q` with `p, q : C[X]`, `q ≠ 0`, and `p.degree < q.degree`:
  obtain ⟨p, q, hq', hr_eq⟩ := IsFractionRing.div_surjective (A := C[X]) r.1
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero hq'
  have hqR : algebraMap C[X] (RatFunc C) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hq
  by_cases hp : p = 0
  · have hr0 : r.1 = 0 := by rw [← hr_eq, hp, map_zero, zero_div]
    rw [hr0, map_zero, mul_zero]; exact (CurveRR7000.InftyRing C).zero_mem
  · have hdeg_lt : p.natDegree < q.natDegree := by
      have hval : CurveRR7000.inftyVal C (algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) q) < 1 := by
        rwa [hr_eq]
      rw [map_div₀, CurveRR7000.inftyVal_polynomial hp,
        CurveRR7000.inftyVal_polynomial hq, ← WithZero.exp_sub, ← WithZero.exp_zero,
        WithZero.exp_lt_exp] at hval
      omega
    -- Compute `- X^2 * d/dX (p / q) = - X^2 * (p' q - p q') / q^2`:
    have hder_p : derRatFuncX C (algebraMap C[X] (RatFunc C) p) =
        algebraMap C[X] (RatFunc C) p.derivative := fracDer_algebraMap _ p
    have hder_q : derRatFuncX C (algebraMap C[X] (RatFunc C) q) =
        algebraMap C[X] (RatFunc C) q.derivative := fracDer_algebraMap _ q
    have hnum_eq : - (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C r.1 =
        algebraMap C[X] (RatFunc C) (- Polynomial.X ^ 2 * (p.derivative * q - p * q.derivative)) /
          algebraMap C[X] (RatFunc C) (q ^ 2) := by
      rw [← hr_eq, Derivation.leibniz_div, hder_p, hder_q]
      simp only [smul_eq_mul, map_neg, map_mul, map_sub, map_pow]
      change - (algebraMap C[X] (RatFunc C) Polynomial.X) ^ 2 * _ = _
      field_simp [hqR]
    change CurveRR7000.inftyVal C (- (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C r.1) ≤ 1
    rw [hnum_eq, map_div₀]
    set num : C[X] := - Polynomial.X ^ 2 * (p.derivative * q - p * q.derivative)
    by_cases hnum0 : num = 0
    · rw [hnum0, map_zero, map_zero, zero_div]; exact zero_le
    · rw [CurveRR7000.inftyVal_polynomial hnum0,
        CurveRR7000.inftyVal_polynomial (pow_ne_zero 2 hq),
        ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp]
      have hdeg_q2 : (q ^ 2).natDegree = 2 * q.natDegree := by rw [Polynomial.natDegree_pow]
      have hdeg_p'q : (p.derivative * q).natDegree + 2 ≤ 2 * q.natDegree := by
        by_cases hp' : p.derivative = 0
        · rw [hp', zero_mul, Polynomial.natDegree_zero]; omega
        · rw [Polynomial.natDegree_mul hp' hq]
          have h1 := Polynomial.natDegree_derivative_lt (show p.natDegree ≠ 0 by
            intro h0; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hp'; exact hp' rfl)
          omega
      have hdeg_pq' : (p * q.derivative).natDegree + 2 ≤ 2 * q.natDegree := by
        by_cases hq' : q.derivative = 0
        · rw [hq', mul_zero, Polynomial.natDegree_zero]; omega
        · rw [Polynomial.natDegree_mul hp hq']
          have h1 := Polynomial.natDegree_derivative_lt (show q.natDegree ≠ 0 by omega)
          omega
      have hdeg_diff : (p.derivative * q - p * q.derivative).natDegree + 2 ≤ 2 * q.natDegree := by
        have h := Polynomial.natDegree_sub_le (p.derivative * q) (p * q.derivative)
        omega
      have hdeg_num : num.natDegree ≤ 2 * q.natDegree := by
        dsimp only [num]
        have h1 : (- Polynomial.X ^ 2 * (p.derivative * q - p * q.derivative)).natDegree ≤
            (- Polynomial.X ^ 2 : C[X]).natDegree + (p.derivative * q - p * q.derivative).natDegree :=
          Polynomial.natDegree_mul_le
        have h2 : (- Polynomial.X ^ 2 : C[X]).natDegree = 2 := by
          rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
        omega
      omega

/-- Finite-place branch of `neg_ord_derRatFuncX_eq_canonicalDiv` (isolated from `InftyRing` instances
for instant typeclass resolution). -/
private lemma neg_ord_derRatFuncX_fin {C L : Type*} [Field C] [IsAlgClosed C]
    [Field L] [Algebra C L] [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra C[X] L] [IsScalarTower C[X] (RatFunc C) L] [IsScalarTower C C[X] L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    (w : HeightOneSpectrum (CurveRR7000.O_fin C L)) {z : L}
    (hz : w.valuation L z = WithZero.exp (-1)) :
    w.valuation L (extDerivation (L := L) (derRatFuncX C) z) =
      WithZero.exp ((UniqueFactorizationMonoid.normalizedFactors
        (differentIdeal C[X] (CurveRR7000.O_fin C L))).count w.asIdeal : ℤ) := by
  let pI : Ideal C[X] := w.asIdeal.under C[X]
  have hpI_prime : pI.IsPrime := Ideal.IsPrime.comap _
  have hpI_ne0 : pI ≠ ⊥ := by
    intro hbot
    have : Algebra.IsIntegral C[X] (CurveRR7000.O_fin C L) :=
      IsIntegralClosure.isIntegral_algebra C[X] L
    exact w.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
  let p : HeightOneSpectrum C[X] := ⟨pI, hpI_prime, hpI_ne0⟩
  obtain ⟨f, hf_eq⟩ := IsPrincipalIdealRing.principal p.asIdeal
  have hf_span : p.asIdeal = Ideal.span ({f} : Set C[X]) := hf_eq
  have hf_irr : Irreducible f := by
    have hf_prime : Prime f :=
      (Ideal.span_singleton_prime (fun h0 => hpI_ne0 (by
        change p.asIdeal = ⊥; rw [hf_span, h0, Ideal.span_singleton_zero]))).mp
        (hf_span ▸ hpI_prime)
    exact hf_prime.irreducible
  have hf_deg : f.degree ≠ 0 := ne_of_gt (Polynomial.degree_pos_of_irreducible hf_irr)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root f hf_deg
  have hXsub_dvd : Polynomial.X - Polynomial.C c ∣ f := Polynomial.dvd_iff_isRoot.mpr hc
  obtain ⟨u, hu⟩ := hXsub_dvd
  have hu_unit : IsUnit u :=
    (hf_irr.isUnit_or_isUnit hu).resolve_left (Polynomial.irreducible_X_sub_C c).not_isUnit
  have hp_span : p.asIdeal = Ideal.span ({Polynomial.X - Polynomial.C c} : Set C[X]) := by
    rw [hf_span, hu, Ideal.span_singleton_mul_right_unit hu_unit]
  have hker : RingHom.ker (Polynomial.aeval c : C[X] →ₐ[C] C).toRingHom = p.asIdeal := by
    ext q
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hp_span, Ideal.mem_span_singleton,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change Polynomial.eval c (q.map (RingHom.id C)) = 0 ↔ Polynomial.eval c q = 0
    rw [Polynomial.map_id]
  have hDu₀ : polyDerivDer (C := C) (A := C) (Polynomial.X - Polynomial.C c) = 1 := by
    change (Polynomial.X - Polynomial.C c).derivative = 1
    rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
  exact valuation_der_uniformizer_eq_different (A := C[X]) (E := RatFunc C)
    (B := CurveRR7000.O_fin C L) (L := L) p (Polynomial.X - Polynomial.C c) hp_span
    (Polynomial.aeval c) hker (polyDerivDer (C := C) (A := C)) hDu₀ w rfl hz

/-- The ideal `(inftyMaxIdeal C).asIdeal` is generated by `CurveRR7000.tInv C`. -/
private lemma inftyMaxIdeal_eq_span_tInv (C : Type*) [Field C] :
    (CurveRR7000.inftyMaxIdeal C).asIdeal = Ideal.span ({CurveRR7000.tInv C} : Set _) := by
  ext u
  rw [Ideal.mem_span_singleton]
  have hmem_iff : u ∈ (CurveRR7000.inftyMaxIdeal C).asIdeal ↔
      CurveRR7000.inftyVal C u.1 ≤ WithZero.exp (-1) := by
    rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := RatFunc C)]
    change (CurveRR7000.inftyMaxIdeal C).valuation (RatFunc C) u.1 < 1 ↔ _
    rw [CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal]
    constructor
    · intro hlt
      by_cases hu0 : u.1 = 0
      · rw [hu0, map_zero]; exact zero_le
      · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (((CurveRR7000.inftyVal C).ne_zero_iff).mpr hu0)
        rw [← hm] at hlt ⊢
        have h1 : Multiplicative.toAdd m < 0 := (WithZero.coe_lt_coe).mp hlt
        have h2 : Multiplicative.toAdd m ≤ -1 := by omega
        exact (WithZero.coe_le_coe).mpr h2
    · intro hle
      exact lt_of_le_of_lt hle (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  rw [hmem_iff]
  constructor
  · intro hle
    have hq_mem : u.1 * RatFunc.X ∈ CurveRR7000.InftyRing C := by
      change CurveRR7000.inftyVal C (u.1 * RatFunc.X) ≤ 1
      rw [map_mul, CurveRR7000.inftyVal_X]
      have h1 : CurveRR7000.inftyVal C u.1 * WithZero.exp 1 ≤ WithZero.exp (-1) * WithZero.exp 1 :=
        mul_le_mul_left hle _
      rwa [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero] at h1
    refine ⟨⟨u.1 * RatFunc.X, hq_mem⟩, Subtype.ext ?_⟩
    change u.1 = (RatFunc.X : RatFunc C)⁻¹ * (u.1 * RatFunc.X)
    have hX0 : (RatFunc.X : RatFunc C) ≠ 0 := RatFunc.X_ne_zero
    field_simp [hX0]
  · rintro ⟨q, rfl⟩
    change CurveRR7000.inftyVal C ((RatFunc.X : RatFunc C)⁻¹ * q.1) ≤ WithZero.exp (-1)
    rw [map_mul, CurveRR7000.inftyVal_X_inv]
    exact mul_le_of_le_one_right' q.2

/-- Infinite-place branch of `neg_ord_derRatFuncX_eq_canonicalDiv` (isolated from `C[X]` instances). -/
private lemma neg_ord_derRatFuncX_inf {C L : Type*} [Field C] [IsAlgClosed C]
    [Field L] [Algebra C L] [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra (CurveRR7000.InftyRing C) L]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
    [IsScalarTower C (CurveRR7000.InftyRing C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    (w : HeightOneSpectrum (CurveRR7000.O_inf C L)) {z : L}
    (hz : w.valuation L z = WithZero.exp (-1)) :
    w.valuation L ((- (algebraMap (RatFunc C) L RatFunc.X) ^ 2) *
      extDerivation (L := L) (derRatFuncX C) z) =
      WithZero.exp ((UniqueFactorizationMonoid.normalizedFactors
        (differentIdeal (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L))).count w.asIdeal : ℤ) := by
  let dt : Derivation C L L := extDerivation (L := L) (derRatFuncX C)
  let D_inf : Derivation C (CurveRR7000.InftyRing C) (CurveRR7000.InftyRing C) :=
    { toFun := fun u => ⟨- (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C u.1, neg_X_sq_derRatFuncX_mem_inftyRing u⟩
      map_add' := fun u₁ u₂ => Subtype.ext (by
        change - (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C (u₁.1 + u₂.1) =
          (- (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C u₁.1) +
            (- (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C u₂.1)
        rw [map_add, mul_add])
      map_smul' := fun c u => Subtype.ext (by
        change - (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C (algebraMap C (RatFunc C) c * u.1) =
          algebraMap C (RatFunc C) c * (- (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C u.1)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_algebraMap, mul_zero, add_zero]; ring)
      map_one_eq_zero' := Subtype.ext (by change - (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C 1 = 0; simp)
      leibniz' := fun u₁ u₂ => Subtype.ext (by
        change - (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C (u₁.1 * u₂.1) =
          u₁.1 * (- (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C u₂.1) +
            u₂.1 * (- (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C u₁.1)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring) }
  have hD_inf_tInv : D_inf (CurveRR7000.tInv C) = 1 := Subtype.ext (by
    change - (RatFunc.X : RatFunc C) ^ 2 * derRatFuncX C (RatFunc.X : RatFunc C)⁻¹ = 1
    rw [Derivation.leibniz_inv, derRatFuncX_X, smul_eq_mul, mul_one]
    have hX0 : (RatFunc.X : RatFunc C) ≠ 0 := RatFunc.X_ne_zero
    field_simp [hX0])
  have hp_span : (CurveRR7000.inftyMaxIdeal C).asIdeal = Ideal.span ({CurveRR7000.tInv C} : Set _) :=
    inftyMaxIdeal_eq_span_tInv C
  have hmem_max_iff : ∀ u : CurveRR7000.InftyRing C,
      u ∈ (CurveRR7000.inftyMaxIdeal C).asIdeal ↔ CurveRR7000.inftyVal C u.1 < 1 := fun u => by
    rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := RatFunc C)]
    change (CurveRR7000.inftyMaxIdeal C).valuation (RatFunc C) u.1 < 1 ↔ _
    rw [CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal]
  let ev_inf : CurveRR7000.InftyRing C →ₐ[C] C :=
    { toFun := CurveRR7000.evalInfty C
      map_one' := CurveRR7000.evalInfty_one C
      map_mul' := fun u₁ u₂ => by
        have h1 : u₁ - algebraMap C _ (CurveRR7000.evalInfty C u₁) ∈ (CurveRR7000.inftyMaxIdeal C).asIdeal :=
          (hmem_max_iff _).mpr ((CurveRR7000.evalInfty_eq_zero_iff C _).mp
            (by rw [map_sub, CurveRR7000.evalInfty_algebraMap, sub_self]))
        have h2 : u₂ - algebraMap C _ (CurveRR7000.evalInfty C u₂) ∈ (CurveRR7000.inftyMaxIdeal C).asIdeal :=
          (hmem_max_iff _).mpr ((CurveRR7000.evalInfty_eq_zero_iff C _).mp
            (by rw [map_sub, CurveRR7000.evalInfty_algebraMap, sub_self]))
        have hprod : u₁ * u₂ - algebraMap C _ (CurveRR7000.evalInfty C u₁ * CurveRR7000.evalInfty C u₂) ∈
            (CurveRR7000.inftyMaxIdeal C).asIdeal := by
          have heq : u₁ * u₂ - algebraMap C _ (CurveRR7000.evalInfty C u₁ * CurveRR7000.evalInfty C u₂) =
              (u₁ - algebraMap C _ (CurveRR7000.evalInfty C u₁)) * u₂ +
              algebraMap C _ (CurveRR7000.evalInfty C u₁) * (u₂ - algebraMap C _ (CurveRR7000.evalInfty C u₂)) := by
            rw [map_mul]; ring
          rw [heq]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ h2)
        have h0 : CurveRR7000.evalInfty C (u₁ * u₂ - algebraMap C _ (CurveRR7000.evalInfty C u₁ * CurveRR7000.evalInfty C u₂)) = 0 :=
          (CurveRR7000.evalInfty_eq_zero_iff C _).mpr ((hmem_max_iff _).mp hprod)
        rw [map_sub, CurveRR7000.evalInfty_algebraMap, sub_eq_zero] at h0
        exact h0
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := CurveRR7000.evalInfty_algebraMap C }
  have hker_inf : RingHom.ker ev_inf.toRingHom = (CurveRR7000.inftyMaxIdeal C).asIdeal := by
    ext u
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change CurveRR7000.evalInfty C u = 0 ↔ _
    rw [CurveRR7000.evalInfty_eq_zero_iff, ← hmem_max_iff u]
  have hover_w : w.asIdeal.under (CurveRR7000.InftyRing C) = (CurveRR7000.inftyMaxIdeal C).asIdeal := by
    have hunder_ne : w.asIdeal.under (CurveRR7000.InftyRing C) ≠ ⊥ := by
      intro hbot
      have : Algebra.IsIntegral (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) :=
        IsIntegralClosure.isIntegral_algebra (CurveRR7000.InftyRing C) L
      exact w.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
    let p_w : HeightOneSpectrum (CurveRR7000.InftyRing C) :=
      ⟨w.asIdeal.under (CurveRR7000.InftyRing C), inferInstance, hunder_ne⟩
    exact congr_arg HeightOneSpectrum.asIdeal (CurveRR7000.inftyRing_heightOne_eq C p_w)
  have hval := valuation_der_uniformizer_eq_different (A := CurveRR7000.InftyRing C)
    (E := RatFunc C) (B := CurveRR7000.O_inf C L) (L := L)
    (CurveRR7000.inftyMaxIdeal C) (CurveRR7000.tInv C) hp_span ev_inf hker_inf D_inf hD_inf_tInv w hover_w hz
  have hD_eq : extDerivation (L := L) (fracDer (L := RatFunc C) D_inf) =
      (- (algebraMap (RatFunc C) L RatFunc.X) ^ 2) • dt := by
    rw [derivation_eq_smul_derRatFuncX (extDerivation (L := L) (fracDer (L := RatFunc C) D_inf))]
    congr 1
    rw [extDerivation_algebraMap]
    have hX_inv : (RatFunc.X : RatFunc C) = (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (CurveRR7000.tInv C))⁻¹ := by
      change (RatFunc.X : RatFunc C) = ((RatFunc.X : RatFunc C)⁻¹)⁻¹; rw [inv_inv]
    rw [hX_inv, Derivation.leibniz_inv, fracDer_algebraMap, hD_inf_tInv, map_one, smul_eq_mul, mul_one,
      map_neg, map_pow, map_inv₀]
  rwa [hD_eq, smul_apply, smul_eq_mul] at hval

/-- **Global Characteristic-Free 1D Different-Derivation Theorem**:
On any finite separable 1D function field `L / RatFunc C` over an algebraically closed field `C`,
for EVERY place `v : CurveRR7000.Place C L` (finite or infinite, tame or wild!) and EVERY
uniformizer `z` of `v` (`Place.val C L v z = WithZero.exp (-1)`),
`- Place.ord C L v (extDerivation (derRatFuncX C) z) = CurveRR7000.canonicalDiv C L v`! -/
theorem neg_ord_derRatFuncX_eq_canonicalDiv {C L : Type*} [Field C] [IsAlgClosed C]
    [Field L] [Algebra C L] [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra C[X] L] [IsScalarTower C[X] (RatFunc C) L] [IsScalarTower C C[X] L]
    [Algebra (CurveRR7000.InftyRing C) L]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
    [IsScalarTower C (CurveRR7000.InftyRing C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    (v : CurveRR7000.Place C L) {z : L} (hz : CurveRR7000.Place.val C L v z = WithZero.exp (-1)) :
    - CurveRR7000.Place.ord C L v (extDerivation (L := L) (derRatFuncX C) z) =
      CurveRR7000.canonicalDiv C L v := by
  let dt : Derivation C L L := extDerivation (L := L) (derRatFuncX C)
  cases v with
  | inl w =>
    have hval := neg_ord_derRatFuncX_fin w hz
    have hdt_ne0 : dt z ≠ 0 := fun h0 => by rw [h0, map_zero] at hval; exact WithZero.exp_ne_zero hval.symm
    have hord := CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inl w) hdt_ne0
    change w.valuation L (dt z) = _ at hord
    rw [hval, WithZero.exp_inj] at hord
    rw [CurveRR7000.canonicalDiv_inl, CurveRR7000.diffDiv_apply]
    exact hord.symm
  | inr w =>
    have hval := neg_ord_derRatFuncX_inf w hz
    have hX_ne0 : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc C) L).injective).mpr RatFunc.X_ne_zero
    have hdt_ne0 : dt z ≠ 0 := fun h0 => by
      rw [h0, mul_zero, map_zero] at hval; exact WithZero.exp_ne_zero hval.symm
    have hprod_ne0 : (- algebraMap (RatFunc C) L RatFunc.X ^ 2) * dt z ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hX_ne0)) hdt_ne0
    have hord_prod := CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inr w) hprod_ne0
    change w.valuation L _ = _ at hord_prod
    rw [hval, WithZero.exp_inj] at hord_prod
    have hord_tInv : CurveRR7000.Place.ord C L (Sum.inr w) (algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹) =
        (w.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) : ℤ) := by
      have h1 : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹ =
          algebraMap (CurveRR7000.O_inf C L) L (algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) (CurveRR7000.tInv C)) := by
        rw [← IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) L,
          IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (RatFunc C) L]
        rfl
      have ht0 : algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)⁻¹ ≠ 0 := by
        rw [map_inv₀]; exact inv_ne_zero hX_ne0
      have hval_t := CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inr w) ht0
      change w.valuation L _ = _ at hval_t
      conv_lhs at hval_t => rw [h1, HeightOneSpectrum.valuation_of_algebraMap]
      have ht_ne : algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) (CurveRR7000.tInv C) ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr
          (fun h0 => RatFunc.X_ne_zero (inv_eq_zero.mp (congr_arg Subtype.val h0)))
      have hsr : Ideal.span ({algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) (CurveRR7000.tInv C)} : Set _) ≠ ⊥ :=
        fun h => ht_ne (Ideal.span_singleton_eq_bot.mp h)
      rw [w.intValuation_if_neg ht_ne, Ideal.count_associates_factors_eq hsr w.isPrime w.ne_bot] at hval_t
      have hp_span := inftyMaxIdeal_eq_span_tInv C
      have hspan_eq : Ideal.span ({algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) (CurveRR7000.tInv C)} : Set _) =
          (CurveRR7000.inftyMaxIdeal C).asIdeal.map (algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L)) := by
        rw [hp_span, Ideal.map_span, Set.image_singleton]
      have hpB_ne0 : (CurveRR7000.inftyMaxIdeal C).asIdeal.map
          (algebraMap (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L)) ≠ ⊥ := by
        intro hbot
        exact (CurveRR7000.inftyMaxIdeal C).ne_bot
          ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).mp hbot)
      have : w.asIdeal.LiesOver (CurveRR7000.inftyMaxIdeal C).asIdeal := CurveRR7000.inftyPlace_liesOver C L w
      rw [hspan_eq, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
        (CurveRR7000.inftyMaxIdeal C).asIdeal w.asIdeal hpB_ne0, WithZero.exp_inj] at hval_t
      omega
    have hord_X : CurveRR7000.Place.ord C L (Sum.inr w) (algebraMap (RatFunc C) L (RatFunc.X : RatFunc C)) =
        - (w.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) : ℤ) := by
      rw [map_inv₀, CurveRR7000.Place.ord_inv C L (Sum.inr w) hX_ne0] at hord_tInv
      omega
    have hord_neg1 : CurveRR7000.Place.ord C L (Sum.inr w) (-1 : L) = 0 := by
      have hm1 : (-1 : L) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have h := CurveRR7000.Place.ord_mul C L (Sum.inr w) hm1 hm1
      rw [show (-1 : L) * (-1) = 1 by ring, CurveRR7000.Place.ord_one] at h
      omega
    have hord_factor : CurveRR7000.Place.ord C L (Sum.inr w) (- algebraMap (RatFunc C) L RatFunc.X ^ 2) =
        - 2 * (w.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) : ℤ) := by
      rw [show - algebraMap (RatFunc C) L RatFunc.X ^ 2 = (-1) * (algebraMap (RatFunc C) L RatFunc.X * algebraMap (RatFunc C) L RatFunc.X) by ring,
        CurveRR7000.Place.ord_mul C L (Sum.inr w) (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero hX_ne0 hX_ne0),
        hord_neg1, zero_add, CurveRR7000.Place.ord_mul C L (Sum.inr w) hX_ne0 hX_ne0, hord_X]
      ring
    rw [CurveRR7000.Place.ord_mul C L (Sum.inr w) (neg_ne_zero.mpr (pow_ne_zero 2 hX_ne0)) hdt_ne0,
      hord_factor] at hord_prod
    rw [CurveRR7000.canonicalDiv_inr, CurveRR7000.diffDiv_apply]
    change - CurveRR7000.Place.ord C L (Sum.inr w) (dt z) =
      ((UniqueFactorizationMonoid.normalizedFactors
        (differentIdeal (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L))).count w.asIdeal : ℤ) -
      2 * (w.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) : ℤ)
    omega

end CurveDifferentDerivation

/-! ### Section 2: Smooth Surface Adjunction Formula via Poincaré Residue -/

section SmoothAdjunction

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- A prime divisor `C₀` on a smooth projective surface `S` is smooth if its local equation has
multiplicity `1` at every closed point lying on `C₀`. -/
def IsSmoothCurve (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv) : Prop :=
  ∀ P : S.toProjModel.ClosedPt, P.onDiv C₀ → multAt P.1 (localEq S P C₀) = 1

/-- In a 2D regular local ring `R`, any element `u` of multiplicity `1` extends to a regular system
of parameters `(u, v)`. -/
lemma exists_regular_params_of_multAt_one {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u : R} (hu : multAt R u = 1) :
    ∃ v : R, maximalIdeal R = Ideal.span ({u, v} : Set R) := by
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, multAt_zero] at hu; omega
  have hu_mem : u ∈ maximalIdeal R := by
    have h := (le_multAt_iff hu0 1).mp (by omega)
    simpa using h
  have hu_not2 : u ∉ maximalIdeal R ^ 2 := fun h2 => by
    have := (le_multAt_iff hu0 2).mpr h2; omega
  obtain ⟨x, y, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := R)
  have hu_span : u ∈ Ideal.span ({x, y} : Set R) := hmax ▸ hu_mem
  rw [Ideal.mem_span_pair] at hu_span
  obtain ⟨a, b, hab⟩ := hu_span
  have hx_m : x ∈ maximalIdeal R := hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hy_m : y ∈ maximalIdeal R := hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  by_cases ha : IsUnit a
  · obtain ⟨ua, hua⟩ := ha
    refine ⟨y, le_antisymm ?_ ?_⟩
    · rw [hmax, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
      have hx_eq : x = (ua⁻¹ : Rˣ).1 * u + (- ((ua⁻¹ : Rˣ).1 * b)) * y := by
        have h1 := congr_arg ((ua⁻¹ : Rˣ).1 * ·) hab.symm
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← hua, Units.inv_mul, one_mul] at h1
        linear_combination -h1
      rw [SetLike.mem_coe, Ideal.mem_span_pair]
      exact ⟨(ua⁻¹ : Rˣ).1, - ((ua⁻¹ : Rˣ).1 * b), hx_eq.symm⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hu_mem, hy_m⟩
  · have hb : IsUnit b := by
      by_contra hnb
      have ham : a ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr ha
      have hbm : b ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hnb
      have hu2 : u ∈ maximalIdeal R ^ 2 := by
        rw [← hab, pow_two]
        exact Ideal.add_mem _ (Ideal.mul_mem_mul ham hx_m) (Ideal.mul_mem_mul hbm hy_m)
      exact hu_not2 hu2
    obtain ⟨ub, hub⟩ := hb
    refine ⟨x, le_antisymm ?_ ?_⟩
    · rw [hmax, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨Ideal.subset_span (Set.mem_insert_of_mem _ rfl), ?_⟩
      have hy_eq : y = (ub⁻¹ : Rˣ).1 * u + (- ((ub⁻¹ : Rˣ).1 * a)) * x := by
        have h1 := congr_arg ((ub⁻¹ : Rˣ).1 * ·) hab.symm
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← hub, Units.inv_mul, one_mul] at h1
        linear_combination -h1
      rw [SetLike.mem_coe, Ideal.mem_span_pair]
      exact ⟨(ub⁻¹ : Rˣ).1, - ((ub⁻¹ : Rˣ).1 * a), hy_eq.symm⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hu_mem, hx_m⟩

/-- Quotient length in a DVR `A` with residue field `C` equals the `v`-adic valuation order. -/
private lemma dvr_quot_length_eq_ord {A L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra C A] [Field L] [Algebra C L] [Algebra A L] [IsScalarTower C A L] [IsFractionRing A L]
    (hsurj : Function.Surjective (algebraMap C (IsLocalRing.ResidueField A)))
    {a : A} (ha : a ≠ 0) :
    ((Module.length A (A ⧸ Ideal.span ({a} : Set A))).toNat : ℤ) =
      - WithZero.log ((IsDiscreteValuationRing.maximalIdeal A).valuation L (algebraMap A L a)) := by
  let w : HeightOneSpectrum A := IsDiscreteValuationRing.maximalIdeal A
  have hcond : ∃ c : A, c ≠ 0 ∧ ∀ b : A, ∃ r : A, c • b = algebraMap A A r :=
    ⟨1, one_ne_zero, fun b => ⟨b, by simp⟩⟩
  have hlen := LocalSurface2D7000.length_dedekind_quotient_eq_sum_count (C := C) (A := A) (Ã := A)
    hsurj (show algebraMap A A a ≠ 0 from ha)
  have hIa_ne0 : Ideal.span ({a} : Set A) ≠ ⊥ := fun h => ha (Ideal.span_singleton_eq_bot.mp h)
  have hsum_eq : ∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({a} : Set A))).toFinset,
      Multiset.count q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({a} : Set A))) =
      Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({a} : Set A))) := by
    by_cases hw_mem : w.asIdeal ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({a} : Set A))).toFinset
    · rw [Finset.sum_eq_single w.asIdeal]
      · intro q hq hne
        have hq_mem := Multiset.mem_toFinset.mp hq
        have hq_prime := UniqueFactorizationMonoid.prime_of_normalized_factor q hq_mem
        have hq_isPrime : q.IsPrime := Ideal.isPrime_of_prime hq_prime
        have hq_ne0 : q ≠ ⊥ := hq_prime.ne_zero
        have hq_max : q = maximalIdeal A :=
          ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime A).mp inferInstance).2.unique
            ⟨hq_ne0, hq_isPrime⟩ ⟨w.ne_bot, w.isPrime⟩
        exact absurd hq_max hne
      · intro h; exact absurd hw_mem h
    · have h0 : Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({a} : Set A))) = 0 :=
        Multiset.count_eq_zero.mpr (fun h => hw_mem (Multiset.mem_toFinset.mpr h))
      rw [h0]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq_mem := Multiset.mem_toFinset.mp hq
      have hq_prime := UniqueFactorizationMonoid.prime_of_normalized_factor q hq_mem
      have hq_isPrime : q.IsPrime := Ideal.isPrime_of_prime hq_prime
      have hq_ne0 : q ≠ ⊥ := hq_prime.ne_zero
      have hq_max : q = w.asIdeal :=
        ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime A).mp inferInstance).2.unique
          ⟨hq_ne0, hq_isPrime⟩ ⟨w.ne_bot, w.isPrime⟩
      exact absurd (hq_max ▸ hq_mem) (fun h => hw_mem (Multiset.mem_toFinset.mpr h))
  have hlen_nat : (Module.length A (A ⧸ Ideal.span ({a} : Set A))).toNat =
      Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({a} : Set A))) := by
    have h1 : Module.length A (A ⧸ Ideal.span ({a} : Set A)) =
        ((Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({a} : Set A))) : ℕ) : ENat) := by
      simpa [← hsum_eq] using hlen
    rw [h1, ENat.toNat_natCast]
  rw [hlen_nat, HeightOneSpectrum.valuation_of_algebraMap, w.intValuation_if_neg ha,
    WithZero.log_exp, neg_neg, Ideal.count_associates_factors_eq hIa_ne0 w.isPrime w.ne_bot]

/-- Length preservation for `P.1 ⧸ (a, u)` as an `(P.1 ⧸ (u))`-module. -/
private lemma localInterLength_eq_quot_length {R : Type*} [CommRing R] (a u : R) :
    Module.length R (R ⧸ Ideal.span ({a, u} : Set R)) =
      Module.length (R ⧸ Ideal.span ({u} : Set R))
        ((R ⧸ Ideal.span ({u} : Set R)) ⧸ Ideal.span ({Ideal.Quotient.mk (Ideal.span ({u} : Set R)) a} : Set _)) := by
  let A := R ⧸ Ideal.span ({u} : Set R)
  let a_bar : A := Ideal.Quotient.mk (Ideal.span ({u} : Set R)) a
  have hle : Ideal.span ({u} : Set R) ≤ Ideal.span ({a, u} : Set R) := Ideal.span_mono (by simp)
  have hmap : (Ideal.span ({a, u} : Set R)).map (Ideal.Quotient.mk (Ideal.span ({u} : Set R))) =
      Ideal.span ({a_bar} : Set A) := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨x, rfl | rfl, rfl⟩
      · exact Ideal.subset_span rfl
      · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]; exact zero_mem _
    · rw [(Ideal.span_singleton_le_iff_mem _)]; exact Ideal.subset_span ⟨a, by simp, rfl⟩
  let eRing : (R ⧸ Ideal.span ({a, u} : Set R)) ≃+* (A ⧸ Ideal.span ({a_bar} : Set A)) :=
    (DoubleQuot.quotQuotEquivQuotOfLE hle).symm.trans (Ideal.quotEquivOfEq hmap)
  let eLin : (R ⧸ Ideal.span ({a, u} : Set R)) ≃ₗ[R] (A ⧸ Ideal.span ({a_bar} : Set A)) :=
    { toEquiv := eRing.toEquiv
      map_add' := eRing.map_add
      map_smul' := fun r q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hsc : r • Ideal.Quotient.mk (Ideal.span ({a, u} : Set R)) x =
            Ideal.Quotient.mk (Ideal.span ({a, u} : Set R)) (r * x) := by
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
        rw [hsc]
        change eRing (Ideal.Quotient.mk _ (r * x)) =
          Ideal.Quotient.mk (Ideal.span ({a_bar} : Set A)) (Ideal.Quotient.mk _ r) *
            eRing (Ideal.Quotient.mk _ x)
        rw [map_mul, map_mul]; rfl }
  rw [eLin.length_eq, Module.length_eq_of_surjective (S := R) (R := A) Ideal.Quotient.mk_surjective]

/-- Local DVR structure of `O_{S,P} ⧸ (localEq S P C₀)` at a smooth point `P` of `C₀`, isolated
from curve function-field `RatFunc` / `C[X]` / `InftyRing` instances for instant elaboration. -/
lemma smooth_local_dvr (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀)
    (hmult : multAt P.1 (localEq S P C₀) = 1) :
    let u := localEq S P C₀
    let A_P := P.1 ⧸ Ideal.span ({u} : Set P.1)
    let L := IsLocalRing.ResidueField C₀.1
    ∃ (hdom : IsDomain A_P) (_ : @IsDiscreteValuationRing A_P _ hdom)
      (φ : A_P →ₐ[C] L),
      Function.Injective φ ∧
      (∀ x : P.1, φ (Ideal.Quotient.mk _ x) = IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩) ∧
      (letI : Algebra A_P L := φ.toRingHom.toAlgebra; IsFractionRing A_P L) ∧
      Function.Surjective (algebraMap C (IsLocalRing.ResidueField A_P)) := by
  dsimp only
  obtain ⟨v_p, hmax⟩ := exists_regular_params_of_multAt_one hmult
  obtain ⟨_, _, _, hdom, hdvr⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax
  have : IsLocalRing (P.1 ⧸ Ideal.span ({localEq S P C₀} : Set P.1)) := hdvr.toIsLocalRing
  let A_P := P.1 ⧸ Ideal.span ({localEq S P C₀} : Set P.1)
  let L := IsLocalRing.ResidueField C₀.1
  let f_alg : P.1 →ₐ[C] L := (Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hP)
  have hker : RingHom.ker f_alg.toRingHom = Ideal.span ({localEq S P C₀} : Set P.1) := by
    rw [← localEq_span_of_onDiv S P C₀ hP]
    ext x; exact Ideal.Quotient.eq_zero_iff_mem
  let φ : A_P →ₐ[C] L :=
    Ideal.Quotient.liftₐ _ f_alg (fun x hx => RingHom.mem_ker.mp (hker.symm ▸ hx))
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker ▸ RingHom.mem_ker.mpr hq)
  have hφ_mk : ∀ x : P.1, φ (Ideal.Quotient.mk _ x) = IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩ := fun _ => rfl
  have hfrac : letI : Algebra A_P L := φ.toRingHom.toAlgebra; IsFractionRing A_P L := by
    let : Algebra A_P L := φ.toRingHom.toAlgebra
    refine ⟨⟨fun s => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ hφ_inj).mpr (nonZeroDivisors.ne_zero s.2)),
      fun z => ?_, fun h => ⟨1, by simp [hφ_inj h]⟩⟩⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨j, mj, hmj, hPj⟩ := P.2
    have hAj_le_P : S.affineChart j ≤ P.1 :=
      hPj.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime
    have hAj_le_C₀ : S.affineChart j ≤ C₀.1 := hAj_le_P.trans hP
    obtain ⟨hpj, _, _, hC₀_loc⟩ := C₀.eq_locSubalgebra_of_le j hAj_le_C₀
    set pj := (maximalIdeal C₀.1).comap (Subalgebra.inclusion hAj_le_C₀).toRingHom
    have : pj.IsPrime := hpj
    have hx_loc : x.1 ∈ locSubalgebra (S.affineChart j) pj := hC₀_loc ▸ x.2
    obtain ⟨a, s, hs, hxe⟩ := hx_loc
    have hs_ne0 : Ideal.Quotient.mk (Ideal.span ({localEq S P C₀} : Set P.1)) ⟨s.1, hAj_le_P s.2⟩ ≠ 0 := by
      intro h0
      have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [← localEq_span_of_onDiv S P C₀ hP] at hmem
      exact hs hmem
    refine ⟨(Ideal.Quotient.mk _ ⟨a.1, hAj_le_P a.2⟩,
      ⟨Ideal.Quotient.mk _ ⟨s.1, hAj_le_P s.2⟩, mem_nonZeroDivisors_of_ne_zero hs_ne0⟩), ?_⟩
    change IsLocalRing.residue C₀.1 x * IsLocalRing.residue C₀.1 ⟨s.1, hAj_le_C₀ s.2⟩ =
      IsLocalRing.residue C₀.1 ⟨a.1, hAj_le_C₀ a.2⟩
    rw [← map_mul]; congr 1; apply Subtype.ext
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact pj.zero_mem)
    change x.1 * s.1 = a.1; rw [hxe, div_mul_cancel₀ _ hs0]
  have hsurj : Function.Surjective (algebraMap C (IsLocalRing.ResidueField A_P)) := by
    intro y
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨P.ev x, ?_⟩
    change Ideal.Quotient.mk (maximalIdeal A_P) (Ideal.Quotient.mk _ (algebraMap C P.1 (P.ev x))) =
      Ideal.Quotient.mk (maximalIdeal A_P) (Ideal.Quotient.mk _ x)
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu; obtain ⟨u', hu'⟩ := hu
    obtain ⟨y', hy'⟩ := Ideal.Quotient.mk_surjective (u'⁻¹ : A_Pˣ).1
    have hmul : (algebraMap C P.1 (P.ev x) - x) * y' - 1 ∈ Ideal.span ({localEq S P C₀} : Set P.1) := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_mul, map_one, hy', ← hu', Units.mul_inv, sub_self]
    have hdiff : algebraMap C P.1 (P.ev x) - x ∈ maximalIdeal P.1 := by
      simpa [neg_sub] using (maximalIdeal P.1).neg_mem (P.sub_ev_mem_maximalIdeal x)
    have hle_m : Ideal.span ({localEq S P C₀} : Set P.1) ≤ maximalIdeal P.1 :=
      IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P C₀ hP ▸ (primeDiv_comap_height_one S P C₀ hP).1).ne_top
    have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
      have hEq : (1 : P.1) = (algebraMap C P.1 (P.ev x) - x) * y' - ((algebraMap C P.1 (P.ev x) - x) * y' - 1) := by ring
      rw [hEq]; exact (maximalIdeal P.1).sub_mem ((maximalIdeal P.1).mul_mem_right y' hdiff) (hle_m hmul)
    exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  exact ⟨hdom, hdvr, φ, hφ_inj, hφ_mk, hfrac, hsurj⟩

/-- In a discrete valuation ring `A`, `w.intValuation a ≤ w.intValuation b` implies `b ∣ a`. -/
private lemma dvr_dvd_of_intValuation_le {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {a b : A} (hb0 : b ≠ 0)
    (hle : (IsDiscreteValuationRing.maximalIdeal A).intValuation a ≤
      (IsDiscreteValuationRing.maximalIdeal A).intValuation b) :
    ∃ q : A, a = b * q := by
  by_cases ha0 : a = 0
  · exact ⟨0, by simp [ha0]⟩
  set w := IsDiscreteValuationRing.maximalIdeal A
  set ϖ := (IsDiscreteValuationRing.exists_irreducible A).choose
  have hϖ : Irreducible ϖ := (IsDiscreteValuationRing.exists_irreducible A).choose_spec
  let na := SurfaceAtlas7000.dvrOrdNat a
  let nb := SurfaceAtlas7000.dvrOrdNat b
  obtain ⟨ua, ha_eq⟩ := SurfaceAtlas7000.dvrOrdNat_spec ha0
  obtain ⟨ub, hb_eq⟩ := SurfaceAtlas7000.dvrOrdNat_spec hb0
  have ha_eq' : a = (ua : A) * ϖ ^ na := ha_eq
  have hb_eq' : b = (ub : A) * ϖ ^ nb := hb_eq
  have hua : w.intValuation (ua : A) = 1 :=
    HeightOneSpectrum.intValuation_eq_one_iff.mpr fun h =>
      (IsLocalRing.mem_maximalIdeal _).mp h ua.isUnit
  have hub : w.intValuation (ub : A) = 1 :=
    HeightOneSpectrum.intValuation_eq_one_iff.mpr fun h =>
      (IsLocalRing.mem_maximalIdeal _).mp h ub.isUnit
  have hval_a : w.intValuation a = w.intValuation ϖ ^ na := by
    rw [ha_eq', map_mul, hua, one_mul, map_pow]
  have hval_b : w.intValuation b = w.intValuation ϖ ^ nb := by
    rw [hb_eq', map_mul, hub, one_mul, map_pow]
  have hϖ_lt : w.intValuation ϖ < 1 :=
    (HeightOneSpectrum.intValuation_lt_one_iff_mem w ϖ).mpr
      ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
  have hϖ_pos : 0 < w.intValuation ϖ :=
    zero_lt_iff.mpr (w.intValuation_ne_zero' ⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero⟩)
  have hnb_le : nb ≤ na := by
    by_contra hlt
    push Not at hlt
    rw [hval_a, hval_b] at hle
    have hdiff_pos : 0 < nb - na := by omega
    have hpow_lt : w.intValuation ϖ ^ (nb - na) < 1 :=
      pow_lt_one₀ (le_of_lt hϖ_pos) hϖ_lt (Nat.ne_of_gt hdiff_pos)
    have hmul_lt : w.intValuation ϖ ^ nb < w.intValuation ϖ ^ na := by
      have hsplit : w.intValuation ϖ ^ nb = w.intValuation ϖ ^ na * w.intValuation ϖ ^ (nb - na) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      rw [hsplit]
      calc w.intValuation ϖ ^ na * w.intValuation ϖ ^ (nb - na)
          < w.intValuation ϖ ^ na * 1 := mul_lt_mul_of_pos_left hpow_lt (pow_pos hϖ_pos _)
        _ = w.intValuation ϖ ^ na := mul_one _
    exact not_lt_of_ge hle hmul_lt
  refine ⟨(ub⁻¹ : Aˣ) * (ua : A) * ϖ ^ (na - nb), ?_⟩
  calc a = (ua : A) * ϖ ^ na := ha_eq'
    _ = ((ub : A) * (ub⁻¹ : Aˣ)) * (ua : A) * (ϖ ^ nb * ϖ ^ (na - nb)) := by
      rw [Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_cancel' hnb_le]
    _ = ((ub : A) * ϖ ^ nb) * ((ub⁻¹ : Aˣ) * (ua : A) * ϖ ^ (na - nb)) := by ring
    _ = b * ((ub⁻¹ : Aˣ) * (ua : A) * ϖ ^ (na - nb)) := by rw [← hb_eq']

/-- Abstract bridge from `localInterLength` to DVR valuation order, isolated from `RatFunc` /
`SmoothProjSurface` instances so typeclass resolution stays instantaneous. -/
private lemma localInterLength_eq_neg_log_dvr {R L : Type*} [CommRing R] [Algebra C R]
    [Field L] [Algebra C L] (u a : R)
    [IsDomain (R ⧸ Ideal.span ({u} : Set R))]
    [IsDiscreteValuationRing (R ⧸ Ideal.span ({u} : Set R))]
    [Algebra (R ⧸ Ideal.span ({u} : Set R)) L]
    [IsScalarTower C (R ⧸ Ideal.span ({u} : Set R)) L]
    [IsFractionRing (R ⧸ Ideal.span ({u} : Set R)) L]
    (hsurj : Function.Surjective (algebraMap C (IsLocalRing.ResidueField (R ⧸ Ideal.span ({u} : Set R)))))
    (ha_ne0 : Ideal.Quotient.mk (Ideal.span ({u} : Set R)) a ≠ 0) :
    (LocalSurface2D7000.localInterLength R a u : ℤ) =
      - WithZero.log ((IsDiscreteValuationRing.maximalIdeal (R ⧸ Ideal.span ({u} : Set R))).valuation L
        (algebraMap (R ⧸ Ideal.span ({u} : Set R)) L (Ideal.Quotient.mk (Ideal.span ({u} : Set R)) a))) := by
  unfold LocalSurface2D7000.localInterLength
  rw [localInterLength_eq_quot_length a u]
  exact dvr_quot_length_eq_ord (L := L) hsurj ha_ne0

/-- Abstract uniqueness helper: if a valuation `v'` on `L = Frac(R ⧸ (u))` (where `A = R ⧸ (u)` is a
DVR) takes values `≤ 1` on `R` and `< 1` on `maximalIdeal R`, then `v'.valuationSubring` equals the
DVR valuation subring of `A`. -/
private lemma dvr_valuationSubring_eq_of_center {R L : Type*} [CommRing R] [IsLocalRing R]
    [Field L] (u : R)
    [IsDomain (R ⧸ Ideal.span ({u} : Set R))]
    [IsDiscreteValuationRing (R ⧸ Ideal.span ({u} : Set R))]
    [Algebra (R ⧸ Ideal.span ({u} : Set R)) L]
    [IsFractionRing (R ⧸ Ideal.span ({u} : Set R)) L]
    (v' : Valuation L (WithZero (Multiplicative ℤ)))
    (hR_le : ∀ x : R, algebraMap (R ⧸ Ideal.span ({u} : Set R)) L
      (Ideal.Quotient.mk (Ideal.span ({u} : Set R)) x) ∈ v'.valuationSubring)
    (hR_lt : ∀ x : R, x ∈ maximalIdeal R →
      v' (algebraMap (R ⧸ Ideal.span ({u} : Set R)) L
        (Ideal.Quotient.mk (Ideal.span ({u} : Set R)) x)) < 1) :
    v'.valuationSubring =
      ((IsDiscreteValuationRing.maximalIdeal (R ⧸ Ideal.span ({u} : Set R))).valuation L).valuationSubring := by
  let A := R ⧸ Ideal.span ({u} : Set R)
  let qmk : R →+* A := Ideal.Quotient.mk (Ideal.span ({u} : Set R))
  let w : HeightOneSpectrum A := IsDiscreteValuationRing.maximalIdeal A
  let VP : ValuationSubring L := (w.valuation L).valuationSubring
  have hsub_V : VP ≤ v'.valuationSubring := by
    intro z hz
    rw [Valuation.mem_valuationSubring_iff] at hz ⊢
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hle_val : w.intValuation a ≤ w.intValuation b := by
      rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap] at hz
      exact (div_le_one₀ (zero_lt_iff.mpr (w.intValuation_ne_zero' ⟨b, hb⟩))).mp hz
    obtain ⟨q, hq⟩ := dvr_dvd_of_intValuation_le hb0 hle_val
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hbL0 : algebraMap A L b ≠ 0 := (map_ne_zero_iff (algebraMap A L) (IsFractionRing.injective A L)).mpr hb0
    rw [hq, map_mul, mul_div_cancel_left₀ _ hbL0]
    exact hR_le x
  apply le_antisymm _ hsub_V
  intro z hz'
  by_contra hz_not
  have hz0 : z ≠ 0 := fun h0 => hz_not (h0 ▸ VP.toSubring.zero_mem)
  have hinv_VP : z⁻¹ ∈ VP := (VP.mem_or_inv_mem z).resolve_left hz_not
  have hinv_lt : w.valuation L z⁻¹ < 1 := by
    by_contra hge
    have h1 : w.valuation L z⁻¹ = 1 := le_antisymm hinv_VP (not_lt.mp hge)
    have hz_in : z ∈ VP := by
      change w.valuation L z ≤ 1
      rw [← inv_inv z, map_inv₀, h1, inv_one]
    exact hz_not hz_in
  obtain ⟨a, b, hb, hinv_eq⟩ := IsFractionRing.div_surjective (A := A) z⁻¹
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hlt_val : w.intValuation a < w.intValuation b := by
    rw [← hinv_eq, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap] at hinv_lt
    exact (div_lt_one₀ (zero_lt_iff.mpr (w.intValuation_ne_zero' ⟨b, hb⟩))).mp hinv_lt
  obtain ⟨q, hq⟩ := dvr_dvd_of_intValuation_le hb0 hlt_val.le
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hinv_x : z⁻¹ = algebraMap A L (qmk x) := by
    have hbL0 : algebraMap A L b ≠ 0 := (map_ne_zero_iff (algebraMap A L) (IsFractionRing.injective A L)).mpr hb0
    rw [← hinv_eq, hq, map_mul, mul_div_cancel_left₀ _ hbL0]
  have hxm : x ∈ maximalIdeal R := by
    by_contra hnot
    have hxu : IsUnit x := by by_contra hnu; exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hq_u : IsUnit (qmk x) := hxu.map qmk
    have h1 : w.valuation L z⁻¹ = 1 := by
      rw [hinv_x, HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_eq_one_iff.mpr fun h =>
        (IsLocalRing.mem_maximalIdeal _).mp h hq_u
    exact lt_irrefl 1 (h1 ▸ hinv_lt)
  have hinv_lt' : v' z⁻¹ < 1 := hinv_x ▸ hR_lt x hxm
  have hprod : v' (z * z⁻¹) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hz' zero_le).trans_lt (by simpa using hinv_lt')
  rw [mul_inv_cancel₀ hz0, map_one] at hprod
  exact lt_irrefl 1 hprod

/-- Per-point construction for `smooth_place_bijection`: associates a unique place `v` of
`L = ResidueField C₀.1` centered at a smooth closed point `P` on `C₀`, matching uniformizers and
local intersection lengths. -/
private lemma smooth_closedPt_place (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (P : S.toProjModel.ClosedPt) (hP : P.onDiv C₀)
    (hm1 : multAt P.1 (localEq S P C₀) = 1)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [Algebra C[X] (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField C₀.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField C₀.1)] :
    let L := IsLocalRing.ResidueField C₀.1
    ∃ v : CurveRR7000.Place C L,
      ((∀ x : P.1, IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩ ∈
          (CurveRR7000.Place.val C L v).valuationSubring) ∧
       (∀ x : P.1, x ∈ maximalIdeal P.1 →
          CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩) < 1)) ∧
      (∀ v' : CurveRR7000.Place C L,
        (∀ x : P.1, IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩ ∈
          (CurveRR7000.Place.val C L v').valuationSubring) →
        (∀ x : P.1, x ∈ maximalIdeal P.1 →
          CurveRR7000.Place.val C L v' (IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩) < 1) →
        v' = v) ∧
      (∀ (v_p : P.1), maximalIdeal P.1 = Ideal.span ({localEq S P C₀, v_p} : Set P.1) →
        CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨v_p.1, hP v_p.2⟩) =
          WithZero.exp (-1)) ∧
      (∀ (a : P.1), a ≠ 0 → S.ordVal C₀ a.1 = 0 →
        (LocalSurface2D7000.localInterLength P.1 a (localEq S P C₀) : ℤ) =
          CurveRR7000.Place.ord C L v (IsLocalRing.residue C₀.1 ⟨a.1, hP a.2⟩)) := by
  classical
  dsimp only
  let L := IsLocalRing.ResidueField C₀.1
  obtain ⟨hdom, hdvr, φ, hφ_inj, hφ_mk, hfrac, hsurj⟩ := smooth_local_dvr S C₀ P hP hm1
  let I_P : Ideal P.1 := Ideal.span ({localEq S P C₀} : Set P.1)
  let A_P := P.1 ⧸ I_P
  let qmk : P.1 →+* A_P := Ideal.Quotient.mk I_P
  let : Algebra A_P L := φ.toRingHom.toAlgebra
  have : IsScalarTower C A_P L := ⟨fun c r x => by
    change φ (c • r) * x = c • (φ r * x)
    rw [map_smul, Algebra.smul_def, Algebra.smul_def, mul_assoc]⟩
  have : IsFractionRing A_P L := hfrac
  let wP : HeightOneSpectrum A_P := IsDiscreteValuationRing.maximalIdeal A_P
  let VP : ValuationSubring L := (wP.valuation L).valuationSubring
  have hC_VP : ∀ c : C, algebraMap C L c ∈ VP := fun c => by
    rw [Valuation.mem_valuationSubring_iff]
    have h1 : algebraMap C L c = algebraMap A_P L (algebraMap C A_P c) :=
      IsScalarTower.algebraMap_apply C A_P L c
    rw [h1]; exact wP.valuation_le_one _
  have hne_top_VP : VP ≠ ⊤ := by
    obtain ⟨π, hπ⟩ := wP.valuation_exists_uniformizer L
    intro htop
    have hinv : π⁻¹ ∈ VP := htop ▸ ValuationSubring.mem_top _
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at hinv
    omega
  obtain ⟨v, hv_eq, hv_uniq⟩ := exists_unique_place_of_valuationSubring VP hC_VP hne_top_VP
  have hv_val : ∀ z : L, CurveRR7000.Place.val C L v z = wP.valuation L z := fun z => by
    cases hvc : v with
    | inl w₁ => rw [hvc] at hv_eq; exact valuation_eq_of_valuationSubring_eq w₁ wP hv_eq z
    | inr w₂ => rw [hvc] at hv_eq; exact valuation_eq_of_valuationSubring_eq w₂ wP hv_eq z
  have hA_max_mem : ∀ x : P.1, x ∈ maximalIdeal P.1 → qmk x ∈ maximalIdeal A_P := fun x hx => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu; obtain ⟨u', hu'⟩ := hu
    obtain ⟨y', hy'⟩ := Ideal.Quotient.mk_surjective (u'⁻¹ : A_Pˣ).1
    have hmul : x * y' - 1 ∈ I_P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change qmk (x * y' - 1) = 0
      rw [map_sub, map_mul, map_one, show qmk y' = (u'⁻¹ : A_Pˣ).1 from hy', ← hu', Units.mul_inv, sub_self]
    have hle_m : I_P ≤ maximalIdeal P.1 :=
      IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P C₀ hP ▸ (primeDiv_comap_height_one S P C₀ hP).1).ne_top
    have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
      have hEq : (1 : P.1) = x * y' - (x * y' - 1) := by ring
      rw [hEq]; exact (maximalIdeal P.1).sub_mem ((maximalIdeal P.1).mul_mem_right y' hx) (hle_m hmul)
    exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  refine ⟨v, ⟨fun x => ?_, fun x hx => ?_⟩, ?_, ?_, ?_⟩
  · rw [hv_eq, Valuation.mem_valuationSubring_iff, ← hφ_mk x]; exact wP.valuation_le_one _
  · rw [hv_val, ← hφ_mk x]
    change wP.valuation L (algebraMap A_P L (qmk x)) < 1
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact hA_max_mem x hx
  · -- Uniqueness: any place `v'` centered at `P` has `V_{v'} = VP`, hence `v' = v`!
    intro v' hP_V' hP_m'
    refine hv_uniq v' (dvr_valuationSubring_eq_of_center (localEq S P C₀)
      (CurveRR7000.Place.val C L v')
      (fun x => by rw [show algebraMap A_P L (qmk x) = IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩ from hφ_mk x]; exact hP_V' x)
      (fun x hx => by rw [show algebraMap A_P L (qmk x) = IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩ from hφ_mk x]; exact hP_m' x hx))
  · -- Uniformizer check:
    intro v_p hmax
    rw [hv_val, ← hφ_mk v_p]
    change wP.valuation L (algebraMap A_P L (qmk v_p)) = WithZero.exp (-1)
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    have hv_bar_span : maximalIdeal A_P = Ideal.span ({qmk v_p} : Set A_P) := by
      apply le_antisymm
      · intro q hq
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hxm : x ∈ maximalIdeal P.1 := by
          by_contra hnot
          have hxu : IsUnit x := by by_contra hnu; exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
          exact (IsLocalRing.mem_maximalIdeal _).mp hq (hxu.map qmk)
        rw [hmax, Ideal.mem_span_pair] at hxm
        obtain ⟨c₁, c₂, hcx⟩ := hxm
        rw [Ideal.mem_span_singleton]
        refine ⟨qmk c₂, ?_⟩
        have hu0_mk : qmk (localEq S P C₀) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        change qmk x = qmk v_p * qmk c₂
        calc qmk x = qmk (c₁ * localEq S P C₀ + c₂ * v_p) := congr_arg qmk hcx.symm
          _ = qmk c₁ * qmk (localEq S P C₀) + qmk c₂ * qmk v_p := by rw [map_add, map_mul, map_mul]
          _ = qmk v_p * qmk c₂ := by rw [hu0_mk, mul_zero, zero_add, mul_comm]
      · rw [Ideal.span_singleton_le_iff_mem]
        exact hA_max_mem v_p (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have hv_bar_ne0 : qmk v_p ≠ 0 := by
      intro h0
      have hbot : maximalIdeal A_P = ⊥ := by rw [hv_bar_span, h0, Ideal.span_singleton_zero]
      exact wP.ne_bot hbot
    have hsr : Ideal.span ({qmk v_p} : Set A_P) ≠ ⊥ :=
      fun h => hv_bar_ne0 (Ideal.span_singleton_eq_bot.mp h)
    rw [wP.intValuation_if_neg hv_bar_ne0, Ideal.count_associates_factors_eq hsr wP.isPrime wP.ne_bot,
      ← hv_bar_span]
    change WithZero.exp (- ((UniqueFactorizationMonoid.normalizedFactors wP.asIdeal).count wP.asIdeal : ℤ)) = _
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible wP.prime.irreducible, normalize_eq,
      Multiset.count_singleton_self, Nat.cast_one]
  · -- Local intersection length = place order:
    intro a ha0 haC₀
    let a_bar : A_P := qmk a
    have ha_bar_ne0 : a_bar ≠ 0 := by
      intro h0
      have hmem : a ∈ Ideal.span ({localEq S P C₀} : Set P.1) := Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [← localEq_span_of_onDiv S P C₀ hP] at hmem
      have ha1 : a.1 ≠ 0 := fun h => ha0 (Subtype.ext h)
      have hpos : 0 < S.ordVal C₀ a.1 := (dvrOrd_pos_iff C₀.1 ha1).mpr ⟨hP a.2, hmem⟩
      omega
    have hlen_val := localInterLength_eq_neg_log_dvr (C := C) (R := P.1) (L := L)
      (localEq S P C₀) a hsurj ha_bar_ne0
    have hres_eq : IsLocalRing.residue C₀.1 ⟨a.1, hP a.2⟩ = algebraMap A_P L a_bar := (hφ_mk a).symm
    have hres_ne0 : IsLocalRing.residue C₀.1 ⟨a.1, hP a.2⟩ ≠ 0 := by
      intro h0
      have ha1 : a.1 ≠ 0 := fun h => ha0 (Subtype.ext h)
      have hpos : 0 < S.ordVal C₀ a.1 :=
        (dvrOrd_pos_iff C₀.1 ha1).mpr ⟨hP a.2, Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
      omega
    have hord_eq : CurveRR7000.Place.ord C L v (IsLocalRing.residue C₀.1 ⟨a.1, hP a.2⟩) =
        - WithZero.log (wP.valuation L (algebraMap A_P L a_bar)) := by
      unfold CurveRR7000.Place.ord
      rw [ite_eq_right hres_ne0, hv_val, hres_eq]
    exact hlen_val.trans hord_eq.symm

/-- On a smooth curve `C₀` on a smooth projective surface `S` (with any separating `RatFunc C →ₐ[C] L`,
where `L = ResidueField C₀.1`), there is an exact bijection `e : { P // P.onDiv C₀ } ≃ Place C L`
sending every point `P` on `C₀` to its unique place `v_P` such that:
1. If `maximalIdeal P.1 = Ideal.span {localEq S P C₀, v_p}`, then `residue C₀.1 v_p` is a uniformizer of `v_P`;
2. For every `a : P.1` with `a ≠ 0` and `S.ordVal C₀ a.1 = 0`,
   `(localInterLength P.1 a (localEq S P C₀) : ℤ) = Place.ord C L v_P (residue C₀.1 a)`. -/
lemma smooth_place_bijection (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (hsmooth : IsSmoothCurve S C₀)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [Algebra C[X] (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField C₀.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField C₀.1)] :
    ∃ e : { P : S.toProjModel.ClosedPt // P.onDiv C₀ } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField C₀.1),
      (∀ (P : { P : S.toProjModel.ClosedPt // P.onDiv C₀ }) (v_p : P.1.1),
        maximalIdeal P.1.1 = Ideal.span ({localEq S P.1 C₀, v_p} : Set P.1.1) →
          CurveRR7000.Place.val C (IsLocalRing.ResidueField C₀.1) (e P)
            (IsLocalRing.residue C₀.1 ⟨v_p.1, P.2 v_p.2⟩) = WithZero.exp (-1)) ∧
      (∀ (P : { P : S.toProjModel.ClosedPt // P.onDiv C₀ }) (a : P.1.1),
        a ≠ 0 → S.ordVal C₀ a.1 = 0 →
          (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 C₀) : ℤ) =
            CurveRR7000.Place.ord C (IsLocalRing.ResidueField C₀.1) (e P)
              (IsLocalRing.residue C₀.1 ⟨a.1, P.2 a.2⟩)) := by
  classical
  let L := IsLocalRing.ResidueField C₀.1
  -- Center relation `P` is the center of `v`:
  let IsCenter : CurveRR7000.Place C L → S.toProjModel.ClosedPt → Prop := fun v P =>
    ∃ hP : P.onDiv C₀,
      (∀ x : P.1, IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩ ∈
        (CurveRR7000.Place.val C L v).valuationSubring) ∧
      (∀ x : P.1, x ∈ maximalIdeal P.1 →
        CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨x.1, hP x.2⟩) < 1)
  have htoPlace_ex : ∀ P : { P : S.toProjModel.ClosedPt // P.onDiv C₀ },
      ∃ v : CurveRR7000.Place C L, IsCenter v P.1 ∧
        (∀ v', IsCenter v' P.1 → v' = v) ∧
        (∀ (v_p : P.1.1), maximalIdeal P.1.1 = Ideal.span ({localEq S P.1 C₀, v_p} : Set P.1.1) →
          CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨v_p.1, P.2 v_p.2⟩) = WithZero.exp (-1)) ∧
        (∀ (a : P.1.1), a ≠ 0 → S.ordVal C₀ a.1 = 0 →
          (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 C₀) : ℤ) =
            CurveRR7000.Place.ord C L v (IsLocalRing.residue C₀.1 ⟨a.1, P.2 a.2⟩)) := by
    intro P
    obtain ⟨v, ⟨hV, hm⟩, huniq, hunif, hlen⟩ := smooth_closedPt_place S C₀ P.1 P.2 (hsmooth P.1 P.2)
    exact ⟨v, ⟨P.2, hV, hm⟩, fun v' ⟨_, hV', hm'⟩ => huniq v' hV' hm', hunif, hlen⟩
  let toPlace : { P : S.toProjModel.ClosedPt // P.onDiv C₀ } → CurveRR7000.Place C L :=
    fun P => (htoPlace_ex P).choose
  have htoPlace_center : ∀ P, IsCenter (toPlace P) P.1 := fun P => (htoPlace_ex P).choose_spec.1
  have htoPlace_uniq : ∀ P v', IsCenter v' P.1 → v' = toPlace P := fun P => (htoPlace_ex P).choose_spec.2.1
  have htoPlace_unif : ∀ (P : { P : S.toProjModel.ClosedPt // P.onDiv C₀ }) (v_p : P.1.1),
      maximalIdeal P.1.1 = Ideal.span ({localEq S P.1 C₀, v_p} : Set P.1.1) →
        CurveRR7000.Place.val C L (toPlace P) (IsLocalRing.residue C₀.1 ⟨v_p.1, P.2 v_p.2⟩) =
          WithZero.exp (-1) := fun P => (htoPlace_ex P).choose_spec.2.2.1
  have htoPlace_len : ∀ (P : { P : S.toProjModel.ClosedPt // P.onDiv C₀ }) (a : P.1.1),
      a ≠ 0 → S.ordVal C₀ a.1 = 0 →
        (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 C₀) : ℤ) =
          CurveRR7000.Place.ord C L (toPlace P) (IsLocalRing.residue C₀.1 ⟨a.1, P.2 a.2⟩) :=
    fun P => (htoPlace_ex P).choose_spec.2.2.2
  -- Existence and uniqueness of closed-point center of any place `v` (proving `toPlace` is bijective!):
  have hcenter_uniq : ∀ (v : CurveRR7000.Place C L) (P₁ P₂ : S.toProjModel.ClosedPt),
      IsCenter v P₁ → IsCenter v P₂ → P₁ = P₂ := by
    intro v P₁ P₂ ⟨hP₁, hV₁, hm₁⟩ ⟨hP₂, hV₂, hm₂⟩
    obtain ⟨j₁, m₁, hm₁_max, hP₁_loc⟩ := P₁.2
    obtain ⟨j₂, m₂, hm₂_max, hP₂_loc⟩ := P₂.2
    have hA₁_le : S.affineChart j₁ ≤ P₁.1 :=
      hP₁_loc.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j₁) m₁ hm₁_max.isPrime
    have hA₂_le : S.affineChart j₂ ≤ P₂.1 :=
      hP₂_loc.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j₂) m₂ hm₂_max.isPrime
    have hr₁ : S.coords j₂ / S.coords j₁ ∈ P₁.1 := hA₁_le (S.ratio_mem_affineChart j₂ j₁)
    have hr₂ : S.coords j₁ / S.coords j₂ ∈ P₂.1 := hA₂_le (S.ratio_mem_affineChart j₁ j₂)
    -- Show `S.coords j₂ / S.coords j₁` is a unit in `P₁.1` (otherwise its residue has val < 1, contradicting `hr₂ ∈ V_v`!):
    have hnot_m₁ : (⟨S.coords j₂ / S.coords j₁, hr₁⟩ : P₁.1) ∉ maximalIdeal P₁.1 := by
      intro hm
      have hlt : CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨S.coords j₂ / S.coords j₁, hP₁ hr₁⟩) < 1 :=
        hm₁ ⟨S.coords j₂ / S.coords j₁, hr₁⟩ hm
      have hle : CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨S.coords j₁ / S.coords j₂, hP₂ hr₂⟩) ≤ 1 :=
        hV₂ ⟨S.coords j₁ / S.coords j₂, hr₂⟩
      have hprod1 : IsLocalRing.residue C₀.1 ⟨S.coords j₂ / S.coords j₁, hP₁ hr₁⟩ *
          IsLocalRing.residue C₀.1 ⟨S.coords j₁ / S.coords j₂, hP₂ hr₂⟩ = 1 := by
        rw [← map_mul]
        have hEq : (⟨S.coords j₂ / S.coords j₁, hP₁ hr₁⟩ : C₀.1) * ⟨S.coords j₁ / S.coords j₂, hP₂ hr₂⟩ = 1 := by
          apply Subtype.ext; change (S.coords j₂ / S.coords j₁) * (S.coords j₁ / S.coords j₂) = 1
          field_simp [S.coords_ne_zero j₁, S.coords_ne_zero j₂]
        rw [hEq, map_one]
      have hval1 := congr_arg (CurveRR7000.Place.val C L v) hprod1
      rw [map_mul, map_one] at hval1
      have hlt1 : CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨S.coords j₂ / S.coords j₁, hP₁ hr₁⟩) *
          CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨S.coords j₁ / S.coords j₂, hP₂ hr₂⟩) < 1 :=
        (mul_le_of_le_one_right' hle).trans_lt hlt
      rw [hval1] at hlt1; exact lt_irrefl 1 hlt1
    have hA₂_le_P₁ : S.affineChart j₂ ≤ P₁.1 := by
      have hu : IsUnit (⟨S.coords j₂ / S.coords j₁, hr₁⟩ : P₁.1) := by
        by_contra hnu; exact hnot_m₁ ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      obtain ⟨u, hu'⟩ := hu
      have hinv : S.coords j₁ / S.coords j₂ ∈ P₁.1 := by
        have h1 : (S.coords j₂ / S.coords j₁) * (u⁻¹ : P₁.1ˣ).1.1 = 1 :=
          congr_arg (fun z : P₁.1 => z.1) (show (⟨S.coords j₂ / S.coords j₁, hr₁⟩ : P₁.1) * (u⁻¹ : P₁.1ˣ).1 = 1 by
            rw [← hu']; exact Units.mul_inv u)
        have h2 : S.coords j₁ / S.coords j₂ = (u⁻¹ : P₁.1ˣ).1.1 := by
          apply mul_left_cancel₀ (div_ne_zero (S.coords_ne_zero j₂) (S.coords_ne_zero j₁))
          rw [h1]; field_simp [S.coords_ne_zero j₁, S.coords_ne_zero j₂]
        exact h2 ▸ (u⁻¹ : P₁.1ˣ).1.2
      change Algebra.adjoin C (Set.range fun k => S.coords k / S.coords j₂) ≤ P₁.1
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      have heq : S.coords k / S.coords j₂ = (S.coords k / S.coords j₁) * (S.coords j₁ / S.coords j₂) := by
        field_simp [S.coords_ne_zero j₁, S.coords_ne_zero j₂]
      change S.coords k / S.coords j₂ ∈ P₁.1
      rw [heq]; exact P₁.1.mul_mem (hA₁_le (S.ratio_mem_affineChart k j₁)) hinv
    obtain ⟨hm₁', hP₁_loc₂⟩ := P₁.eq_locSubalgebra_of_le j₂ hA₂_le_P₁
    obtain ⟨hm₂', hP₂_loc₂⟩ := P₂.eq_locSubalgebra_of_le j₂ hA₂_le
    set n₁ := (maximalIdeal P₁.1).comap (Subalgebra.inclusion hA₂_le_P₁).toRingHom
    set n₂ := (maximalIdeal P₂.1).comap (Subalgebra.inclusion hA₂_le).toRingHom
    have hn_eq : n₁ = n₂ := by
      have hle : n₁ ≤ n₂ := fun a ha => by
        by_contra hnot
        have hu : IsUnit (⟨a.1, hA₂_le a.2⟩ : P₂.1) := by
          by_contra hnu; exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨u, hu'⟩ := hu
        have hlt : CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨a.1, hP₁ (hA₂_le_P₁ a.2)⟩) < 1 :=
          hm₁ ⟨a.1, hA₂_le_P₁ a.2⟩ ha
        have hle1 : CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨(u⁻¹ : P₂.1ˣ).1.1, hP₂ (u⁻¹ : P₂.1ˣ).1.2⟩) ≤ 1 :=
          hV₂ (u⁻¹ : P₂.1ˣ).1
        have hprod1 : IsLocalRing.residue C₀.1 ⟨a.1, hP₁ (hA₂_le_P₁ a.2)⟩ *
            IsLocalRing.residue C₀.1 ⟨(u⁻¹ : P₂.1ˣ).1.1, hP₂ (u⁻¹ : P₂.1ˣ).1.2⟩ = 1 := by
          rw [← map_mul]
          have h1 : a.1 * (u⁻¹ : P₂.1ˣ).1.1 = 1 :=
            congr_arg (fun z : P₂.1 => z.1) (show (⟨a.1, hA₂_le a.2⟩ : P₂.1) * (u⁻¹ : P₂.1ˣ).1 = 1 by
              rw [← hu']; exact Units.mul_inv u)
          have hEq : (⟨a.1, hP₁ (hA₂_le_P₁ a.2)⟩ : C₀.1) * ⟨(u⁻¹ : P₂.1ˣ).1.1, hP₂ (u⁻¹ : P₂.1ˣ).1.2⟩ = 1 :=
            Subtype.ext h1
          rw [hEq, map_one]
        have hval1 := congr_arg (CurveRR7000.Place.val C L v) hprod1
        rw [map_mul, map_one] at hval1
        have hlt1 : CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨a.1, hP₁ (hA₂_le_P₁ a.2)⟩) *
            CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨(u⁻¹ : P₂.1ˣ).1.1, hP₂ (u⁻¹ : P₂.1ˣ).1.2⟩) < 1 :=
          (mul_le_of_le_one_right' hle1).trans_lt hlt
        rw [hval1] at hlt1; exact lt_irrefl 1 hlt1
      exact hm₁'.eq_of_le hm₂'.ne_top hle
    apply Subtype.ext; rw [hP₁_loc₂, hP₂_loc₂]
    exact @locSubalgebra_congr C K _ _ _ (S.affineChart j₂) n₁ n₂ hm₁'.isPrime hm₂'.isPrime hn_eq
  have hcenter_ex : ∀ v : CurveRR7000.Place C L, ∃ P : S.toProjModel.ClosedPt, IsCenter v P := by
    intro v
    let V := (CurveRR7000.Place.val C L v).valuationSubring
    obtain ⟨j₀, p₀_raw, hp₀_raw, _, _, hC₀_O⟩ := C₀.2
    have hle_j₀ : S.affineChart j₀ ≤ C₀.1 :=
      hC₀_O.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j₀) p₀_raw hp₀_raw
    let IC : Finset (Fin (S.numCoords + 1)) := Finset.univ.filter fun i => S.affineChart i ≤ C₀.1
    have hj₀_IC : j₀ ∈ IC := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hle_j₀⟩
    let r : Fin (S.numCoords + 1) → L := fun i =>
      IsLocalRing.residue C₀.1 ⟨S.coords i / S.coords j₀, hle_j₀ (S.ratio_mem_affineChart i j₀)⟩
    have hr_ne0 : ∀ i ∈ IC, r i ≠ 0 := by
      intro i hi h0
      have hmem : (⟨S.coords i / S.coords j₀, hle_j₀ (S.ratio_mem_affineChart i j₀)⟩ : C₀.1) ∈
          maximalIdeal C₀.1 := Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hinv : S.coords j₀ / S.coords i ∈ C₀.1 :=
        (Finset.mem_filter.mp hi).2 (S.ratio_mem_affineChart j₀ i)
      have hu : IsUnit (⟨S.coords i / S.coords j₀, hle_j₀ (S.ratio_mem_affineChart i j₀)⟩ : C₀.1) :=
        isUnit_iff_exists_inv.mpr ⟨⟨S.coords j₀ / S.coords i, hinv⟩, Subtype.ext (by
          change (S.coords i / S.coords j₀) * (S.coords j₀ / S.coords i) = 1
          field_simp [S.coords_ne_zero i, S.coords_ne_zero j₀])⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu
    have hr_eq0 : ∀ i, i ∉ IC → r i = 0 := by
      intro i hi
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      by_contra hnot
      have hu : IsUnit (⟨S.coords i / S.coords j₀, hle_j₀ (S.ratio_mem_affineChart i j₀)⟩ : C₀.1) := by
        by_contra hnu; exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      obtain ⟨u, hu'⟩ := hu
      have hinv : S.coords j₀ / S.coords i ∈ C₀.1 := by
        have h1 : (S.coords i / S.coords j₀) * (u⁻¹ : C₀.1ˣ).1.1 = 1 :=
          congr_arg (fun z : C₀.1 => z.1) (show (⟨S.coords i / S.coords j₀, _⟩ : C₀.1) * (u⁻¹ : C₀.1ˣ).1 = 1 by
            rw [← hu']; exact Units.mul_inv u)
        have h2 : S.coords j₀ / S.coords i = (u⁻¹ : C₀.1ˣ).1.1 := by
          apply mul_left_cancel₀ (div_ne_zero (S.coords_ne_zero i) (S.coords_ne_zero j₀))
          rw [h1]; field_simp [S.coords_ne_zero i, S.coords_ne_zero j₀]
        exact h2 ▸ (u⁻¹ : C₀.1ˣ).1.2
      apply hi; refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      change Algebra.adjoin C (Set.range fun k => S.coords k / S.coords i) ≤ C₀.1
      rw [Algebra.adjoin_le_iff]; rintro _ ⟨k, rfl⟩
      have heq : S.coords k / S.coords i = (S.coords k / S.coords j₀) * (S.coords j₀ / S.coords i) := by
        field_simp [S.coords_ne_zero i, S.coords_ne_zero j₀]
      change S.coords k / S.coords i ∈ C₀.1
      rw [heq]; exact C₀.1.mul_mem (hle_j₀ (S.ratio_mem_affineChart k j₀)) hinv
    obtain ⟨i₀, hi₀_IC, hi₀_max⟩ := Finset.exists_max_image IC (fun i => CurveRR7000.Place.val C L v (r i)) ⟨j₀, hj₀_IC⟩
    have hle_i₀ : S.affineChart i₀ ≤ C₀.1 := (Finset.mem_filter.mp hi₀_IC).2
    have hAi₀_V : ∀ x : S.affineChart i₀, IsLocalRing.residue C₀.1 ⟨x.1, hle_i₀ x.2⟩ ∈ V := by
      rintro ⟨x, hx⟩
      refine Algebra.adjoin_induction
        (p := fun y hy => IsLocalRing.residue C₀.1 ⟨y, hle_i₀ hy⟩ ∈ V) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, rfl⟩
        rw [Valuation.mem_valuationSubring_iff]
        have hratio_eq : IsLocalRing.residue C₀.1 ⟨S.coords k / S.coords i₀, hle_i₀ (S.ratio_mem_affineChart k i₀)⟩ =
            r k / r i₀ := by
          rw [eq_div_iff (hr_ne0 i₀ hi₀_IC), ← map_mul]; congr 1; apply Subtype.ext
          change (S.coords k / S.coords i₀) * (S.coords i₀ / S.coords j₀) = S.coords k / S.coords j₀
          field_simp [S.coords_ne_zero i₀, S.coords_ne_zero j₀]
        change CurveRR7000.Place.val C L v _ ≤ 1
        rw [hratio_eq, map_div₀]
        by_cases hk : k ∈ IC
        · exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hr_ne0 i₀ hi₀_IC)))).mpr (hi₀_max k hk)
        · rw [hr_eq0 k hk, map_zero, zero_div]; exact zero_le
      · intro c; rw [Valuation.mem_valuationSubring_iff]
        change CurveRR7000.Place.val C L v (algebraMap C L c) ≤ 1
        by_cases hc : c = 0
        · subst hc; simp
        · rw [CurveRR7000.Place.val_algebraMap_F C L v hc]
      · intro a b ha hb hVa hVb
        have hsum : IsLocalRing.residue C₀.1 ⟨a + b, hle_i₀ ((S.affineChart i₀).add_mem ha hb)⟩ =
            IsLocalRing.residue C₀.1 ⟨a, hle_i₀ ha⟩ + IsLocalRing.residue C₀.1 ⟨b, hle_i₀ hb⟩ :=
          map_add (IsLocalRing.residue C₀.1) ⟨a, hle_i₀ ha⟩ ⟨b, hle_i₀ hb⟩
        rw [hsum]; exact V.toSubring.add_mem hVa hVb
      · intro a b ha hb hVa hVb
        have hmul : IsLocalRing.residue C₀.1 ⟨a * b, hle_i₀ ((S.affineChart i₀).mul_mem ha hb)⟩ =
            IsLocalRing.residue C₀.1 ⟨a, hle_i₀ ha⟩ * IsLocalRing.residue C₀.1 ⟨b, hle_i₀ hb⟩ :=
          map_mul (IsLocalRing.residue C₀.1) ⟨a, hle_i₀ ha⟩ ⟨b, hle_i₀ hb⟩
        rw [hmul]; exact V.toSubring.mul_mem hVa hVb
    let f_V : S.affineChart i₀ →+* V :=
      ((IsLocalRing.residue C₀.1).comp (Subalgebra.inclusion hle_i₀).toRingHom).codRestrict V.toSubring hAi₀_V
    let m_v : Ideal (S.affineChart i₀) := (maximalIdeal V).comap f_V
    have hm_v_prime : m_v.IsPrime := Ideal.IsPrime.comap _
    set p_i₀ := (maximalIdeal C₀.1).comap (Subalgebra.inclusion hle_i₀).toRingHom
    obtain ⟨hp_i₀, _, _, hC₀_loci₀⟩ := C₀.eq_locSubalgebra_of_le i₀ hle_i₀
    have : p_i₀.IsPrime := hp_i₀
    have hp_le_m : p_i₀ ≤ m_v := fun a ha => by
      change f_V a ∈ maximalIdeal V
      have h0 : f_V a = 0 := Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
      rw [h0]; exact Ideal.zero_mem _
    have hm_v_ne_p : m_v ≠ p_i₀ := by
      intro heq
      obtain ⟨π, hπ0, hπ_val⟩ := CurveRR7000.Place.exists_uniformizer C L v
      obtain ⟨x, hx_res⟩ := Ideal.Quotient.mk_surjective π
      change IsLocalRing.residue C₀.1 x = π at hx_res
      rw [← hx_res] at hπ0 hπ_val
      have hx_loc : x.1 ∈ locSubalgebra (S.affineChart i₀) p_i₀ := hC₀_loci₀ ▸ x.2
      obtain ⟨a, b, hb, hxe⟩ := hx_loc
      have ha_not : a ∉ p_i₀ := fun hap => hπ0 (by
        have h1 : x.1 * b.1 = a.1 := by
          have hb0 : b.1 ≠ 0 := fun h0 => hb (by have : b = 0 := Subtype.ext h0; rw [this]; exact p_i₀.zero_mem)
          rw [hxe, div_mul_cancel₀ _ hb0]
        have hmul : IsLocalRing.residue C₀.1 x * IsLocalRing.residue C₀.1 ⟨b.1, hle_i₀ b.2⟩ = 0 := by
          rw [← map_mul]
          have hEq : x * ⟨b.1, hle_i₀ b.2⟩ = ⟨a.1, hle_i₀ a.2⟩ := Subtype.ext h1
          rw [hEq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hap
        exact (mul_eq_zero.mp hmul).resolve_right (fun h0 =>
          hb (show (⟨b.1, hle_i₀ b.2⟩ : C₀.1) ∈ maximalIdeal C₀.1 from Ideal.Quotient.eq_zero_iff_mem.mp h0)))
      have ha_u : IsUnit (f_V a) := by by_contra hnu; exact ha_not (heq ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnu)
      have hb_u : IsUnit (f_V b) := by by_contra hnu; exact hb (heq ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnu)
      have hval1 : ∀ y : S.affineChart i₀, IsUnit (f_V y) →
          CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨y.1, hle_i₀ y.2⟩) = 1 := by
        intro y hu
        have hle1 : CurveRR7000.Place.val C L v (f_V y).1 ≤ 1 := (f_V y).2
        obtain ⟨u, hu'⟩ := hu
        have hprod : (f_V y).1 * (u⁻¹ : Vˣ).1.1 = 1 :=
          congr_arg (fun z : V => z.1) (show f_V y * (u⁻¹ : Vˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)
        have hge1 : 1 ≤ CurveRR7000.Place.val C L v (f_V y).1 := by
          have h1 := congr_arg (CurveRR7000.Place.val C L v) hprod
          rw [map_mul, map_one] at h1
          by_contra hlt; push Not at hlt
          have hlt' : CurveRR7000.Place.val C L v (f_V y).1 * CurveRR7000.Place.val C L v (u⁻¹ : Vˣ).1.1 < 1 :=
            (mul_le_of_le_one_right' (u⁻¹ : Vˣ).1.2).trans_lt hlt
          rw [h1] at hlt'; exact lt_irrefl 1 hlt'
        exact le_antisymm hle1 hge1
      have hxb : IsLocalRing.residue C₀.1 x * IsLocalRing.residue C₀.1 ⟨b.1, hle_i₀ b.2⟩ =
          IsLocalRing.residue C₀.1 ⟨a.1, hle_i₀ a.2⟩ := by
        rw [← map_mul]; congr 1; apply Subtype.ext
        have hb0 : b.1 ≠ 0 := fun h0 => hb (by have : b = 0 := Subtype.ext h0; rw [this]; exact p_i₀.zero_mem)
        change x.1 * b.1 = a.1; rw [hxe, div_mul_cancel₀ _ hb0]
      have h1 := congr_arg (CurveRR7000.Place.val C L v) hxb
      rw [map_mul, hval1 a ha_u, hval1 b hb_u, mul_one, hπ_val, ← WithZero.exp_zero, WithZero.exp_inj] at h1
      omega
    have hm_v_max : m_v.IsMaximal := by
      have hker : RingHom.ker (Ideal.Quotient.mk p_i₀) ≤ m_v := by simpa [Ideal.mk_ker] using hp_le_m
      have hq_prime : (m_v.map (Ideal.Quotient.mk p_i₀)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
      have hq_ne0 : m_v.map (Ideal.Quotient.mk p_i₀) ≠ ⊥ := by
        intro hbot; apply hm_v_ne_p
        have h1 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk p_i₀) Ideal.Quotient.mk_surjective m_v
        rw [sup_eq_left.mpr (by simpa [← RingHom.ker_eq_comap_bot] using hker), hbot,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h1
        exact h1.symm
      have hq_max := SmoothProjSurface.PrimeDiv.quotient_dim1 S C₀ i₀ hle_i₀ _ hq_prime hq_ne0
      have hcomap_eq : (m_v.map (Ideal.Quotient.mk p_i₀)).comap (Ideal.Quotient.mk p_i₀) = m_v :=
        (Ideal.comap_map_of_surjective (Ideal.Quotient.mk p_i₀) Ideal.Quotient.mk_surjective m_v).trans
          (sup_eq_left.mpr (by simpa [← RingHom.ker_eq_comap_bot] using hker))
      rw [← hcomap_eq]
      exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    let P_v : S.toProjModel.ClosedPt := ⟨locSubalgebra (S.affineChart i₀) m_v, i₀, m_v, hm_v_max, rfl⟩
    have hP_v_on : P_v.onDiv C₀ := by
      change locSubalgebra (S.affineChart i₀) m_v ≤ C₀.1
      rintro x ⟨a, s, hs, rfl⟩
      have hsu : IsUnit (⟨s.1, hle_i₀ s.2⟩ : C₀.1) := by
        by_contra hnu; exact hs (hp_le_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
      obtain ⟨u, hu⟩ := hsu
      have hsinv : s.1⁻¹ ∈ C₀.1 := by
        have h1 : s.1 * (u⁻¹ : C₀.1ˣ).1.1 = 1 :=
          congr_arg (fun z : C₀.1 => z.1) (show (⟨s.1, hle_i₀ s.2⟩ : C₀.1) * (u⁻¹ : C₀.1ˣ).1 = 1 by
            rw [← hu]; exact Units.mul_inv u)
        have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
        have h2 : s.1⁻¹ = (u⁻¹ : C₀.1ˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
        exact h2 ▸ (u⁻¹ : C₀.1ˣ).1.2
      rw [div_eq_mul_inv]; exact C₀.1.mul_mem (hle_i₀ a.2) hsinv
    refine ⟨P_v, hP_v_on, ?_, ?_⟩
    · intro x
      obtain ⟨a, s, hs, hx_eq⟩ := x.2
      have hsu : IsUnit (f_V s) := by by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      obtain ⟨u, hu⟩ := hsu
      have hres_eq : IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩ = (f_V a).1 * (u⁻¹ : Vˣ).1.1 := by
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact m_v.zero_mem)
        have h1 : (f_V s).1 * (u⁻¹ : Vˣ).1.1 = 1 :=
          congr_arg (fun z : V => z.1) (show f_V s * (u⁻¹ : Vˣ).1 = 1 by rw [← hu]; exact Units.mul_inv u)
        have h2 : IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩ * (f_V s).1 = (f_V a).1 := by
          change IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩ * IsLocalRing.residue C₀.1 ⟨s.1, hle_i₀ s.2⟩ =
            IsLocalRing.residue C₀.1 ⟨a.1, hle_i₀ a.2⟩
          rw [← map_mul]; congr 1; apply Subtype.ext; change x.1 * s.1 = a.1; rw [hx_eq, div_mul_cancel₀ _ hs0]
        calc IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩
            = IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩ * ((f_V s).1 * (u⁻¹ : Vˣ).1.1) := by rw [h1, mul_one]
          _ = (IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩ * (f_V s).1) * (u⁻¹ : Vˣ).1.1 := by ring
          _ = (f_V a).1 * (u⁻¹ : Vˣ).1.1 := by rw [h2]
      rw [hres_eq]; exact V.toSubring.mul_mem (f_V a).2 (u⁻¹ : Vˣ).1.2
    · intro x hx
      obtain ⟨a, s, hs, hx_eq⟩ := x.2
      have ha_m : a ∈ m_v := by
        by_contra hna
        have hxu : IsUnit x := isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, ⟨s, a, hna, rfl⟩⟩, Subtype.ext (by
          have ha0 : a.1 ≠ 0 := fun h0 => hna (by have : a = 0 := Subtype.ext h0; rw [this]; exact m_v.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact m_v.zero_mem)
          change x.1 * (s.1 / a.1) = 1; rw [hx_eq]; field_simp [ha0, hs0])⟩
        have : IsLocalRing P_v.1 := @locSubalgebra_isLocalRing C K _ _ _ (S.affineChart i₀) m_v hm_v_max.isPrime
        exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
      have hsu : IsUnit (f_V s) := by by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      obtain ⟨u, hu⟩ := hsu
      have hres_eq : IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩ = (f_V a).1 * (u⁻¹ : Vˣ).1.1 := by
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact m_v.zero_mem)
        have h1 : (f_V s).1 * (u⁻¹ : Vˣ).1.1 = 1 :=
          congr_arg (fun z : V => z.1) (show f_V s * (u⁻¹ : Vˣ).1 = 1 by rw [← hu]; exact Units.mul_inv u)
        have h2 : IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩ * (f_V s).1 = (f_V a).1 := by
          change IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩ * IsLocalRing.residue C₀.1 ⟨s.1, hle_i₀ s.2⟩ =
            IsLocalRing.residue C₀.1 ⟨a.1, hle_i₀ a.2⟩
          rw [← map_mul]; congr 1; apply Subtype.ext; change x.1 * s.1 = a.1; rw [hx_eq, div_mul_cancel₀ _ hs0]
        calc IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩
            = IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩ * ((f_V s).1 * (u⁻¹ : Vˣ).1.1) := by rw [h1, mul_one]
          _ = (IsLocalRing.residue C₀.1 ⟨x.1, hP_v_on x.2⟩ * (f_V s).1) * (u⁻¹ : Vˣ).1.1 := by ring
          _ = (f_V a).1 * (u⁻¹ : Vˣ).1.1 := by rw [h2]
      have ha_lt : CurveRR7000.Place.val C L v (f_V a).1 < 1 := by
        by_contra hge
        have h1 : CurveRR7000.Place.val C L v (f_V a).1 = 1 := le_antisymm (f_V a).2 (not_lt.mp hge)
        have ha0 : (f_V a).1 ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
        have hinv : (f_V a).1⁻¹ ∈ V := by
          change CurveRR7000.Place.val C L v (f_V a).1⁻¹ ≤ 1; rw [map_inv₀, h1, inv_one]
        exact (IsLocalRing.mem_maximalIdeal _).mp ha_m
          (isUnit_iff_exists_inv.mpr ⟨⟨(f_V a).1⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩)
      rw [hres_eq, map_mul]
      exact (mul_le_of_le_one_right' (u⁻¹ : Vˣ).1.2).trans_lt ha_lt
  have hbij : Function.Bijective toPlace := by
    refine ⟨fun P₁ P₂ hEq => ?_, fun v => ?_⟩
    · apply Subtype.ext
      exact hcenter_uniq (toPlace P₁) P₁.1 P₂.1 (htoPlace_center P₁) (hEq ▸ htoPlace_center P₂)
    · obtain ⟨P, hcenter⟩ := hcenter_ex v
      refine ⟨⟨P, hcenter.1⟩, (htoPlace_uniq ⟨P, hcenter.1⟩ v hcenter).symm⟩
  refine ⟨Equiv.ofBijective toPlace hbij, htoPlace_unif, htoPlace_len⟩

end SmoothAdjunction

section SmoothAdjunctionMain

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
  [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

/-- **Poincaré Residue Derivation** at a smooth closed point `P` on `C₀` with regular parameters
`(u, v_p)` (`u = localEq S P C₀`): sends `residue C₀.1 x ↦ residue C₀.1 (jac u x / jac u v_p)`
and satisfies `D(residue C₀.1 v_p) = 1`. -/
private noncomputable def residueDerivation (S : SmoothProjSurface C K)
    {C₀ : S.toProjModel.PrimeDiv} {P : S.toProjModel.ClosedPt} (hP : P.onDiv C₀)
    {v_p : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({localEq S P C₀, v_p} : Set P.1)) :
    Derivation C (IsLocalRing.ResidueField C₀.1) (IsLocalRing.ResidueField C₀.1) :=
  let u : P.1 := localEq S P C₀
  let L := IsLocalRing.ResidueField C₀.1
  let hjac_ne0 : jac (C := C) u.1 v_p.1 ≠ 0 := (jac_params_ne_zero_and_div_mem S P hmax).1
  let hmem : ∀ x : C₀.1, jac (C := C) u.1 x.1 / jac (C := C) u.1 v_p.1 ∈ C₀.1 := fun x =>
    jac_div_jac_params_mem_primeDiv S hP hmax ⟨u.1, hP u.2⟩ x
  let f : C₀.1 → L := fun x => IsLocalRing.residue C₀.1 ⟨jac (C := C) u.1 x.1 / jac (C := C) u.1 v_p.1, hmem x⟩
  have hf_zero : ∀ x ∈ maximalIdeal C₀.1, f x = 0 := by
    intro x hx
    have hx_div : x.1 / u.1 ∈ C₀.1 := by
      by_cases hx0 : x.1 = 0
      · rw [hx0, zero_div]; exact C₀.1.zero_mem
      · have hpos : 0 < S.ordVal C₀ x.1 := (dvrOrd_pos_iff C₀.1 hx0).mpr ⟨x.2, hx⟩
        have hu1 : S.ordVal C₀ u.1 = 1 := ordVal_localEq_self S P C₀ hP
        have hu0 : u.1 ≠ 0 := localEq_val_ne_zero S P C₀
        exact (dvrOrd_nonneg_iff C₀.1 (div_ne_zero hx0 hu0)).mp
          (by change 0 ≤ S.ordVal C₀ (x.1 / u.1); rw [ordVal_div S C₀ hx0 hu0]; omega)
    let y : C₀.1 := ⟨x.1 / u.1, hx_div⟩
    have hxy : x.1 = u.1 * y.1 := by
      change x.1 = u.1 * (x.1 / u.1); rw [mul_div_cancel₀ _ (localEq_val_ne_zero S P C₀)]
    have hEq : jac (C := C) u.1 x.1 / jac (C := C) u.1 v_p.1 =
        u.1 * (jac (C := C) u.1 y.1 / jac (C := C) u.1 v_p.1) := by
      rw [hxy, jac_mul_right, jac_self, mul_zero, add_zero, mul_div_assoc]
    change IsLocalRing.residue C₀.1 ⟨jac (C := C) u.1 x.1 / jac (C := C) u.1 v_p.1, hmem x⟩ = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hsub : (⟨jac (C := C) u.1 x.1 / jac (C := C) u.1 v_p.1, hmem x⟩ : C₀.1) =
        ⟨u.1, hP u.2⟩ * ⟨jac (C := C) u.1 y.1 / jac (C := C) u.1 v_p.1, hmem y⟩ := Subtype.ext hEq
    rw [hsub]
    have hu_m : (⟨u.1, hP u.2⟩ : C₀.1) ∈ maximalIdeal C₀.1 :=
      ((dvrOrd_pos_iff C₀.1 (localEq_val_ne_zero S P C₀)).mp (by
        change 0 < S.ordVal C₀ u.1; rw [ordVal_localEq_self S P C₀ hP]; omega)).2
    exact (maximalIdeal C₀.1).mul_mem_right _ hu_m
  let g : L → L := fun q => f (Quotient.out q)
  have hg_mk : ∀ x : C₀.1, g (IsLocalRing.residue C₀.1 x) = f x := fun x => by
    dsimp only [g]
    have hdiff : Quotient.out (IsLocalRing.residue C₀.1 x) - x ∈ maximalIdeal C₀.1 :=
      Ideal.Quotient.eq.mp (Quotient.out_eq (IsLocalRing.residue C₀.1 x))
    have h0 := hf_zero _ hdiff
    have hsub : f (Quotient.out (IsLocalRing.residue C₀.1 x) - x) =
        f (Quotient.out (IsLocalRing.residue C₀.1 x)) - f x := by
      dsimp only [f]
      rw [← map_sub]; congr 1; apply Subtype.ext
      change jac (C := C) u.1 (_ - x.1) / jac (C := C) u.1 v_p.1 =
        jac (C := C) u.1 _ / jac (C := C) u.1 v_p.1 - jac (C := C) u.1 x.1 / jac (C := C) u.1 v_p.1
      rw [jac_sub_right, sub_div]
    rw [hsub, sub_eq_zero] at h0
    exact h0
  { toFun := g
    map_add' := fun q₁ q₂ => by
      obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      change g (IsLocalRing.residue C₀.1 x₁ + IsLocalRing.residue C₀.1 x₂) =
        g (IsLocalRing.residue C₀.1 x₁) + g (IsLocalRing.residue C₀.1 x₂)
      rw [← map_add, hg_mk, hg_mk, hg_mk]
      dsimp only [f]; rw [← map_add]; congr 1; apply Subtype.ext
      change jac (C := C) u.1 (x₁.1 + x₂.1) / jac (C := C) u.1 v_p.1 =
        jac (C := C) u.1 x₁.1 / jac (C := C) u.1 v_p.1 + jac (C := C) u.1 x₂.1 / jac (C := C) u.1 v_p.1
      rw [jac_add_right, add_div]
    map_smul' := fun c q => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hres_smul : ∀ y : C₀.1, c • IsLocalRing.residue C₀.1 y = IsLocalRing.residue C₀.1 (c • y) := fun y => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
      change g (c • IsLocalRing.residue C₀.1 x) = c • g (IsLocalRing.residue C₀.1 x)
      rw [hres_smul x, hg_mk, hg_mk]
      dsimp only [f]; rw [hres_smul]; congr 1; apply Subtype.ext
      change jac (C := C) u.1 (c • x.1) / jac (C := C) u.1 v_p.1 =
        c • (jac (C := C) u.1 x.1 / jac (C := C) u.1 v_p.1)
      rw [jac_smul_right, smul_div_assoc]
    map_one_eq_zero' := by
      change g (IsLocalRing.residue C₀.1 1) = 0
      rw [hg_mk]; dsimp only [f]
      have h0 : jac (C := C) u.1 (1 : C₀.1).1 / jac (C := C) u.1 v_p.1 = 0 := by
        change jac (C := C) u.1 (1 : K) / jac (C := C) u.1 v_p.1 = 0
        rw [show (1 : K) = algebraMap C K 1 from (map_one _).symm, jac_const_right, zero_div]
      have h1 : (⟨jac (C := C) u.1 (1 : C₀.1).1 / jac (C := C) u.1 v_p.1, hmem 1⟩ : C₀.1) = 0 := Subtype.ext h0
      rw [h1, map_zero]
    leibniz' := fun q₁ q₂ => by
      obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      change g (IsLocalRing.residue C₀.1 x₁ * IsLocalRing.residue C₀.1 x₂) =
        IsLocalRing.residue C₀.1 x₁ • g (IsLocalRing.residue C₀.1 x₂) +
          IsLocalRing.residue C₀.1 x₂ • g (IsLocalRing.residue C₀.1 x₁)
      rw [← map_mul, hg_mk, hg_mk, hg_mk, smul_eq_mul, smul_eq_mul]
      dsimp only [f]; rw [← map_mul, ← map_mul, ← map_add]; congr 1; apply Subtype.ext
      change jac (C := C) u.1 (x₁.1 * x₂.1) / jac (C := C) u.1 v_p.1 =
        x₁.1 * (jac (C := C) u.1 x₂.1 / jac (C := C) u.1 v_p.1) +
          x₂.1 * (jac (C := C) u.1 x₁.1 / jac (C := C) u.1 v_p.1)
      rw [jac_mul_right, add_div, mul_div_assoc, mul_div_assoc] }

private lemma residueDerivation_apply (S : SmoothProjSurface C K)
    {C₀ : S.toProjModel.PrimeDiv} {P : S.toProjModel.ClosedPt} (hP : P.onDiv C₀)
    {v_p : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({localEq S P C₀, v_p} : Set P.1))
    (x : C₀.1) :
    residueDerivation S hP hmax (IsLocalRing.residue C₀.1 x) =
      IsLocalRing.residue C₀.1
        ⟨jac (C := C) (localEq S P C₀).1 x.1 / jac (C := C) (localEq S P C₀).1 v_p.1,
          jac_div_jac_params_mem_primeDiv S hP hmax ⟨(localEq S P C₀).1, hP (localEq S P C₀).2⟩ x⟩ := by
  let u := localEq S P C₀
  have hdiff : Quotient.out (IsLocalRing.residue C₀.1 x) - x ∈ maximalIdeal C₀.1 :=
    Ideal.Quotient.eq.mp (Quotient.out_eq (IsLocalRing.residue C₀.1 x))
  have hmem : ∀ z : C₀.1, jac (C := C) u.1 z.1 / jac (C := C) u.1 v_p.1 ∈ C₀.1 := fun z =>
    jac_div_jac_params_mem_primeDiv S hP hmax ⟨u.1, hP u.2⟩ z
  change IsLocalRing.residue C₀.1 ⟨jac (C := C) u.1 (Quotient.out (IsLocalRing.residue C₀.1 x)).1 / jac (C := C) u.1 v_p.1, _⟩ =
    IsLocalRing.residue C₀.1 ⟨jac (C := C) u.1 x.1 / jac (C := C) u.1 v_p.1, _⟩
  rw [← sub_eq_zero, ← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  let d : C₀.1 := Quotient.out (IsLocalRing.residue C₀.1 x) - x
  have hd_div : d.1 / u.1 ∈ C₀.1 := by
    by_cases hd0 : d.1 = 0
    · rw [hd0, zero_div]; exact C₀.1.zero_mem
    · have hpos : 0 < S.ordVal C₀ d.1 := (dvrOrd_pos_iff C₀.1 hd0).mpr ⟨d.2, hdiff⟩
      have hu1 : S.ordVal C₀ u.1 = 1 := ordVal_localEq_self S P C₀ hP
      have hu0 : u.1 ≠ 0 := localEq_val_ne_zero S P C₀
      exact (dvrOrd_nonneg_iff C₀.1 (div_ne_zero hd0 hu0)).mp
        (by change 0 ≤ S.ordVal C₀ (d.1 / u.1); rw [ordVal_div S C₀ hd0 hu0]; omega)
  let y : C₀.1 := ⟨d.1 / u.1, hd_div⟩
  have hdy : d.1 = u.1 * y.1 := by
    change d.1 = u.1 * (d.1 / u.1); rw [mul_div_cancel₀ _ (localEq_val_ne_zero S P C₀)]
  have hEq : jac (C := C) u.1 (Quotient.out (IsLocalRing.residue C₀.1 x)).1 / jac (C := C) u.1 v_p.1 -
      jac (C := C) u.1 x.1 / jac (C := C) u.1 v_p.1 =
      u.1 * (jac (C := C) u.1 y.1 / jac (C := C) u.1 v_p.1) := by
    rw [← sub_div, ← jac_sub_right]
    change jac (C := C) u.1 d.1 / jac (C := C) u.1 v_p.1 = _
    rw [hdy, jac_mul_right, jac_self, mul_zero, add_zero, mul_div_assoc]
  have hsub : (⟨jac (C := C) u.1 (Quotient.out (IsLocalRing.residue C₀.1 x)).1 / jac (C := C) u.1 v_p.1, hmem _⟩ : C₀.1) -
      ⟨jac (C := C) u.1 x.1 / jac (C := C) u.1 v_p.1, hmem x⟩ =
      ⟨u.1, hP u.2⟩ * ⟨jac (C := C) u.1 y.1 / jac (C := C) u.1 v_p.1, hmem y⟩ := Subtype.ext hEq
  rw [hsub]
  have hu_m : (⟨u.1, hP u.2⟩ : C₀.1) ∈ maximalIdeal C₀.1 :=
    ((dvrOrd_pos_iff C₀.1 (localEq_val_ne_zero S P C₀)).mp (by
      change 0 < S.ordVal C₀ u.1; rw [ordVal_localEq_self S P C₀ hP]; omega)).2
  exact (maximalIdeal C₀.1).mul_mem_right _ hu_m

private lemma residueDerivation_param (S : SmoothProjSurface C K)
    {C₀ : S.toProjModel.PrimeDiv} {P : S.toProjModel.ClosedPt} (hP : P.onDiv C₀)
    {v_p : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({localEq S P C₀, v_p} : Set P.1)) :
    residueDerivation S hP hmax (IsLocalRing.residue C₀.1 ⟨v_p.1, hP v_p.2⟩) = 1 := by
  rw [residueDerivation_apply S hP hmax ⟨v_p.1, hP v_p.2⟩]
  have h1 : (⟨jac (C := C) (localEq S P C₀).1 v_p.1 / jac (C := C) (localEq S P C₀).1 v_p.1,
      jac_div_jac_params_mem_primeDiv S hP hmax ⟨(localEq S P C₀).1, hP (localEq S P C₀).2⟩
        ⟨v_p.1, hP v_p.2⟩⟩ : C₀.1) = 1 :=
    Subtype.ext (div_self (jac_params_ne_zero_and_div_mem S P hmax).1)
  rw [h1, map_one]

/-- **Smooth Surface Adjunction Formula (Exact Genus Form)**:
For any smooth prime divisor `C₀` on a smooth projective surface `S` over `K / K0Field C`,
equipped with any separating transcendence basis `RatFunc C →ₐ[C] ResidueField C₀.1`,
`(K_S + C₀) · C₀ = 2 g(C₀) - 2`! -/
theorem smooth_adjunction_eq_two_genus_sub_two (S : SmoothProjSurface C K)
    (C₀ : S.toProjModel.PrimeDiv) (hsmooth : IsSmoothCurve S C₀)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [Algebra C[X] (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField C₀.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField C₀.1)] :
    inter S (canonicalDiv S + Finsupp.single C₀ 1) (Finsupp.single C₀ 1) =
      2 * (CurveRR7000.genus C (IsLocalRing.ResidueField C₀.1) : ℤ) - 2 := by
  classical
  let L := IsLocalRing.ResidueField C₀.1
  let dt : Derivation C L L := extDerivation (L := L) (derRatFuncX C)
  let t : L := algebraMap (RatFunc C) L RatFunc.X
  obtain ⟨T, hT⟩ := Ideal.Quotient.mk_surjective t
  change IsLocalRing.residue C₀.1 T = t at hT
  -- Obtain the bijection `{ P // P.onDiv C₀ } ≃ Place C L`!
  obtain ⟨e, he_unif, he_len⟩ := smooth_place_bijection S C₀ hsmooth
  -- Pick any base closed point `P₀` on `C₀` (via any place of `L` or any chart meeting `C₀`):
  obtain ⟨j₀, p₀_raw, hp₀_raw, _, _, hC₀_O⟩ := C₀.2
  have hle_j₀ : S.affineChart j₀ ≤ C₀.1 :=
    hC₀_O.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j₀) p₀_raw hp₀_raw
  obtain ⟨hp₀, _, _, _⟩ := C₀.eq_locSubalgebra_of_le j₀ hle_j₀
  set p₀ := (maximalIdeal C₀.1).comap (Subalgebra.inclusion hle_j₀).toRingHom
  obtain ⟨m₀, hm₀, hp₀_le_m₀⟩ := Ideal.exists_le_maximal p₀ hp₀.ne_top
  let P₀ : S.toProjModel.ClosedPt := ⟨locSubalgebra (S.affineChart j₀) m₀, j₀, m₀, hm₀, rfl⟩
  have hP₀_on : P₀.onDiv C₀ := by
    change locSubalgebra (S.affineChart j₀) m₀ ≤ C₀.1
    rintro x ⟨a, s, hs, rfl⟩
    have hsu : IsUnit (⟨s.1, hle_j₀ s.2⟩ : C₀.1) := by
      by_contra hnu; exact hs (hp₀_le_m₀ ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    obtain ⟨u, hu⟩ := hsu
    have hsinv : s.1⁻¹ ∈ C₀.1 := by
      have h1 : s.1 * (u⁻¹ : C₀.1ˣ).1.1 = 1 :=
        congr_arg (fun z : C₀.1 => z.1) (show (⟨s.1, hle_j₀ s.2⟩ : C₀.1) * (u⁻¹ : C₀.1ˣ).1 = 1 by
          rw [← hu]; exact Units.mul_inv u)
      have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
      have h2 : s.1⁻¹ = (u⁻¹ : C₀.1ˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
      exact h2 ▸ (u⁻¹ : C₀.1ˣ).1.2
    rw [div_eq_mul_inv]; exact C₀.1.mul_mem (hle_j₀ a.2) hsinv
  let π : P₀.1 := localEq S P₀ C₀
  have hπ_ne0 : π.1 ≠ 0 := localEq_val_ne_zero S P₀ C₀
  have hπ_ord : S.ordVal C₀ π.1 = 1 := ordVal_localEq_self S P₀ C₀ hP₀_on
  -- Check `jac π.1 T.1 ≠ 0` and `ord_{C₀}(jac π.1 T.1) = - canonicalDiv S C₀`!
  have : IsSmoothLocal2D P₀.1 := S.smooth_at P₀
  obtain ⟨v₀, hmax₀⟩ := exists_regular_params_of_multAt_one (hsmooth P₀ hP₀_on)
  have hD₀_t_ne0 : residueDerivation S hP₀_on hmax₀ t ≠ 0 := by
    intro h0
    have hD_eq := derivation_eq_smul_derRatFuncX (residueDerivation S hP₀_on hmax₀)
    have h1 := residueDerivation_param S hP₀_on hmax₀
    rw [hD_eq, smul_apply, smul_eq_mul] at h1
    change residueDerivation S hP₀_on hmax₀ t * _ = 1 at h1
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hratio₀_mem := jac_div_jac_params_mem_primeDiv S hP₀_on hmax₀ ⟨π.1, hP₀_on π.2⟩ T
  have hratio₀_unit : IsUnit (⟨jac (C := C) π.1 T.1 / jac (C := C) π.1 v₀.1, hratio₀_mem⟩ : C₀.1) := by
    by_contra hnu
    have h0 := residueDerivation_apply S hP₀_on hmax₀ T
    rw [hT] at h0
    exact hD₀_t_ne0 (h0.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)))
  have hjac₀_ne0 : jac (C := C) π.1 v₀.1 ≠ 0 := (jac_params_ne_zero_and_div_mem S P₀ hmax₀).1
  have hjacT_ne0 : jac (C := C) π.1 T.1 ≠ 0 := fun h0 => by
    have h1 : (⟨jac (C := C) π.1 T.1 / jac (C := C) π.1 v₀.1, hratio₀_mem⟩ : C₀.1) = 0 := Subtype.ext (by simp [h0])
    rw [h1] at hratio₀_unit; exact not_isUnit_zero hratio₀_unit
  have hjacT_ord : S.ordVal C₀ (jac (C := C) π.1 T.1) = - canonicalDiv S C₀ := by
    have hord0 : S.ordVal C₀ (jac (C := C) π.1 T.1 / jac (C := C) π.1 v₀.1) = 0 :=
      (dvrOrd_eq_zero_iff_unit C₀.1 (div_ne_zero hjacT_ne0 hjac₀_ne0)).mpr ⟨hratio₀_mem, hratio₀_unit⟩
    rw [ordVal_div S C₀ hjacT_ne0 hjac₀_ne0] at hord0
    have hK₀ : canonicalDiv S C₀ = - S.ordVal C₀ (jac (C := C) π.1 v₀.1) :=
      canonicalDiv_eq_neg_ordVal_jac S hP₀_on hmax₀
    omega
  -- Global meromorphic 1-form scaling `h := π.1 / jac π.1 T.1` and `Δ := (K_S + C₀) - div(h)`!
  let h : K := π.1 / jac (C := C) π.1 T.1
  have hh_ne0 : h ≠ 0 := div_ne_zero hπ_ne0 hjacT_ne0
  let Δ : S.Div := (canonicalDiv S + Finsupp.single C₀ 1) - S.principalDiv h
  have hΔ_C₀ : Δ C₀ = 0 := by
    dsimp only [Δ, h]
    rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same, S.principalDiv_apply hh_ne0,
      ordVal_div S C₀ hπ_ne0 hjacT_ne0, hπ_ord, hjacT_ord]
    ring
  have hinter_eq_Δ : inter S (canonicalDiv S + Finsupp.single C₀ 1) (Finsupp.single C₀ 1) =
      ∑ D ∈ Δ.support, Δ D * (primeInterDistinct S D C₀ : ℤ) := by
    have hlin : inter S (canonicalDiv S + Finsupp.single C₀ 1) (Finsupp.single C₀ 1) =
        inter S Δ (Finsupp.single C₀ 1) := by
      dsimp only [Δ]
      rw [map_sub, LinearMap.sub_apply, inter_principalDiv_left S h, sub_zero]
    rw [hlin]
    have hsum_Δ : Δ = ∑ D ∈ Δ.support, (Δ D) • Finsupp.single D 1 := by
      conv_lhs => rw [← Finsupp.sum_single Δ]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [hsum_Δ]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hDC₀ : D ≠ C₀ := fun hEq => (Finsupp.mem_support_iff.mp hD) (hEq ▸ hΔ_C₀)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inter_single_single S D C₀, primeInter_of_ne S hDC₀]
    ring
  -- Local computation at EVERY closed point `P` on `C₀`:
  have hpoint_canon : ∀ P : { P : S.toProjModel.ClosedPt // P.onDiv C₀ },
      ∑ D ∈ Δ.support, Δ D * (localInter S P.1 D C₀ : ℤ) =
        CurveRR7000.canonicalDiv C L (e P) := by
    intro P
    obtain ⟨v_p, hmax⟩ := exists_regular_params_of_multAt_one (hsmooth P.1 P.2)
    let u : P.1.1 := localEq S P.1 C₀
    have hu_ne0 : u.1 ≠ 0 := localEq_val_ne_zero S P.1 C₀
    have hu_ord : S.ordVal C₀ u.1 = 1 := ordVal_localEq_self S P.1 C₀ P.2
    have hjac_ne0 : jac (C := C) u.1 v_p.1 ≠ 0 := (jac_params_ne_zero_and_div_mem S P.1 hmax).1
    let q_P : K := (u.1 / jac (C := C) u.1 v_p.1) / h
    have hqP_ne0 : q_P ≠ 0 := div_ne_zero (div_ne_zero hu_ne0 hjac_ne0) hh_ne0
    -- Compute `q_P` in `C₀.1` and its residue `D_res(P)(t) = (dt z_P)⁻¹`!
    let w : K := π.1 / u.1
    have hw_ne0 : w ≠ 0 := div_ne_zero hπ_ne0 hu_ne0
    have hw_ord : S.ordVal C₀ w = 0 := by
      dsimp only [w]; rw [ordVal_div S C₀ hπ_ne0 hu_ne0, hπ_ord, hu_ord, sub_self]
    have hw_in : w ∈ C₀.1 := ((dvrOrd_eq_zero_iff_unit C₀.1 hw_ne0).mp hw_ord).1
    have hw_unit : IsUnit (⟨w, hw_in⟩ : C₀.1) := ((dvrOrd_eq_zero_iff_unit C₀.1 hw_ne0).mp hw_ord).2
    have hwinv_in : w⁻¹ ∈ C₀.1 := by
      have hord : S.ordVal C₀ w⁻¹ = 0 := by rw [ordVal_inv S C₀ hw_ne0, hw_ord, neg_zero]
      exact ((dvrOrd_eq_zero_iff_unit C₀.1 (inv_ne_zero hw_ne0)).mp hord).1
    have hqP_eq : q_P = jac (C := C) u.1 T.1 / jac (C := C) u.1 v_p.1 +
        u.1 * (w⁻¹ * (jac (C := C) w T.1 / jac (C := C) u.1 v_p.1)) := by
      have hπ_wu : π.1 = w * u.1 := by dsimp only [w]; rw [div_mul_cancel₀ _ hu_ne0]
      have hjac_π : jac (C := C) π.1 T.1 = w * jac (C := C) u.1 T.1 + u.1 * jac (C := C) w T.1 := by
        rw [hπ_wu, jac_mul_left]
      dsimp only [q_P, h]
      rw [hjac_π, hπ_wu]
      field_simp [hu_ne0, hw_ne0, hjac_ne0, hjacT_ne0]
    have hterm1_mem : jac (C := C) u.1 T.1 / jac (C := C) u.1 v_p.1 ∈ C₀.1 :=
      jac_div_jac_params_mem_primeDiv S P.2 hmax ⟨u.1, P.2 u.2⟩ T
    have hterm2_mem : jac (C := C) w T.1 / jac (C := C) u.1 v_p.1 ∈ C₀.1 :=
      jac_div_jac_params_mem_primeDiv S P.2 hmax ⟨w, hw_in⟩ T
    have hqP_in : q_P ∈ C₀.1 := by
      rw [hqP_eq]
      exact C₀.1.add_mem hterm1_mem (C₀.1.mul_mem (P.2 u.2) (C₀.1.mul_mem hwinv_in hterm2_mem))
    have hqP_res : IsLocalRing.residue C₀.1 ⟨q_P, hqP_in⟩ = residueDerivation S P.2 hmax t := by
      rw [← hT, residueDerivation_apply S P.2 hmax T, ← sub_eq_zero, ← map_sub]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hsub : (⟨q_P, hqP_in⟩ : C₀.1) - ⟨jac (C := C) u.1 T.1 / jac (C := C) u.1 v_p.1, hterm1_mem⟩ =
          ⟨u.1, P.2 u.2⟩ * (⟨w⁻¹, hwinv_in⟩ * ⟨jac (C := C) w T.1 / jac (C := C) u.1 v_p.1, hterm2_mem⟩) := by
        apply Subtype.ext
        change q_P - jac (C := C) u.1 T.1 / jac (C := C) u.1 v_p.1 =
          u.1 * (w⁻¹ * (jac (C := C) w T.1 / jac (C := C) u.1 v_p.1))
        linear_combination hqP_eq
      rw [hsub]
      have hu_m : (⟨u.1, P.2 u.2⟩ : C₀.1) ∈ maximalIdeal C₀.1 :=
        ((dvrOrd_pos_iff C₀.1 hu_ne0).mp (by change 0 < S.ordVal C₀ u.1; rw [hu_ord]; omega)).2
      exact (maximalIdeal C₀.1).mul_mem_right _ hu_m
    -- Relate `D_res(P)(t)` to `(dt z_P)⁻¹`!
    let z_P : L := IsLocalRing.residue C₀.1 ⟨v_p.1, P.2 v_p.2⟩
    have hzP_unif : CurveRR7000.Place.val C L (e P) z_P = WithZero.exp (-1) := he_unif P v_p hmax
    have hD_mul : residueDerivation S P.2 hmax t * dt z_P = 1 := by
      have h1 := residueDerivation_param S P.2 hmax
      rw [derivation_eq_smul_derRatFuncX (residueDerivation S P.2 hmax), smul_apply, smul_eq_mul] at h1
      exact h1
    have hdt_ne0 : dt z_P ≠ 0 := fun h0 => by rw [h0, mul_zero] at hD_mul; exact zero_ne_one hD_mul
    have hqP_res_inv : IsLocalRing.residue C₀.1 ⟨q_P, hqP_in⟩ = (dt z_P)⁻¹ := by
      rw [hqP_res]; apply mul_right_cancel₀ hdt_ne0; rw [hD_mul, inv_mul_cancel₀ hdt_ne0]
    have hqP_ord_C₀ : S.ordVal C₀ q_P = 0 := by
      refine (dvrOrd_eq_zero_iff_unit C₀.1 hqP_ne0).mpr ⟨hqP_in, ?_⟩
      by_contra hnu
      have h0 : IsLocalRing.residue C₀.1 ⟨q_P, hqP_in⟩ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      rw [hqP_res_inv] at h0; exact inv_ne_zero hdt_ne0 h0
    -- For every `D ≠ C₀` with `P.1.onDiv D`, `S.ordVal D q_P = Δ D`!
    have hqP_ord_D : ∀ D : S.toProjModel.PrimeDiv, P.1.onDiv D → D ≠ C₀ →
        S.ordVal D q_P = Δ D := fun D hPD hDC₀ => by
      dsimp only [q_P, Δ]
      rw [ordVal_div S D (div_ne_zero hu_ne0 hjac_ne0) hh_ne0, ordVal_div S D hu_ne0 hjac_ne0,
        ordVal_localEq_ne S P.1 hPD hDC₀.symm, zero_sub,
        Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hDC₀, add_zero,
        S.principalDiv_apply hh_ne0, canonicalDiv_eq_neg_ordVal_jac S hPD hmax]
    -- Write `q_P = a₀ / b₀` in `P.1` with `ord_{C₀}(a₀) = ord_{C₀}(b₀) = 0`, just like `SurfaceInter7000`!
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors P.1.1) q_P
    have hb0 : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hb1 : b.1.1 ≠ 0 := fun h => hb0 (Subtype.ext h)
    have hq_ab : q_P = a.1 / b.1.1 := eq_div_of_mul_eq hb1 hab
    have ha0 : a ≠ 0 := fun h => hqP_ne0 (by rw [hq_ab, show a.1 = 0 from congr_arg Subtype.val h, zero_div])
    have ha1 : a.1 ≠ 0 := fun h => ha0 (Subtype.ext h)
    have hord_ab : S.ordVal C₀ a.1 = S.ordVal C₀ b.1.1 := by
      have h1 := hqP_ord_C₀; rw [hq_ab, ordVal_div S C₀ ha1 hb1] at h1; omega
    have hnn_k : 0 ≤ S.ordVal C₀ a.1 := (dvrOrd_nonneg_iff C₀.1 ha1).mpr (P.2 a.2)
    set k : ℕ := (S.ordVal C₀ a.1).toNat
    have hk_eq : (k : ℤ) = S.ordVal C₀ a.1 := Int.toNat_of_nonneg hnn_k
    have huk_ne0 : u ^ k ≠ 0 := pow_ne_zero k (localEq_ne_zero S P.1 C₀)
    have huk1 : (u ^ k).1 ≠ 0 := fun h => huk_ne0 (Subtype.ext h)
    have hord_uk : ∀ D : S.toProjModel.PrimeDiv, P.1.onDiv D →
        S.ordVal D (u ^ k).1 = if D = C₀ then (k : ℤ) else 0 := fun D hPD => by
      have hval : (u ^ k).1 = u.1 ^ k := P.1.1.coe_pow u k
      rw [hval, ordVal_pow S D hu_ne0 k]
      by_cases hDC : D = C₀
      · subst hDC; rw [ite_eq_left rfl, hu_ord, mul_one]
      · rw [ite_eq_right hDC, ordVal_localEq_ne S P.1 hPD (Ne.symm hDC), mul_zero]
    have ha₀_mem : a.1 / (u ^ k).1 ∈ P.1.1 := div_mem_closedPt_of_ordVal_le S P.1 huk_ne0 fun D hPD => by
      rw [hord_uk D hPD]; split_ifs with hDC
      · subst hDC; exact hk_eq.le
      · exact (dvrOrd_nonneg_iff D.1 ha1).mpr (hPD a.2)
    have hb₀_mem : b.1.1 / (u ^ k).1 ∈ P.1.1 := div_mem_closedPt_of_ordVal_le S P.1 huk_ne0 fun D hPD => by
      rw [hord_uk D hPD]; split_ifs with hDC
      · subst hDC; rw [← hord_ab]; exact hk_eq.le
      · exact (dvrOrd_nonneg_iff D.1 hb1).mpr (hPD b.1.2)
    let a₀ : P.1.1 := ⟨a.1 / (u ^ k).1, ha₀_mem⟩
    let b₀ : P.1.1 := ⟨b.1.1 / (u ^ k).1, hb₀_mem⟩
    have ha₀_ne0 : a₀ ≠ 0 := fun h => ha1 ((div_eq_zero_iff.mp (congr_arg Subtype.val h)).resolve_right huk1)
    have hb₀_ne0 : b₀ ≠ 0 := fun h => hb1 ((div_eq_zero_iff.mp (congr_arg Subtype.val h)).resolve_right huk1)
    have ha₀1 : a₀.1 ≠ 0 := fun h => ha₀_ne0 (Subtype.ext h)
    have hb₀1 : b₀.1 ≠ 0 := fun h => hb₀_ne0 (Subtype.ext h)
    have hq_a₀b₀ : q_P = a₀.1 / b₀.1 := by
      change q_P = (a.1 / (u ^ k).1) / (b.1.1 / (u ^ k).1)
      rw [div_div_div_cancel_right₀ huk1, hq_ab]
    have ha₀C₀ : S.ordVal C₀ a₀.1 = 0 := by
      change S.ordVal C₀ (a.1 / (u ^ k).1) = 0
      rw [ordVal_div S C₀ ha1 huk1, hord_uk C₀ P.2, ite_eq_left rfl]; omega
    have hb₀C₀ : S.ordVal C₀ b₀.1 = 0 := by
      change S.ordVal C₀ (b.1.1 / (u ^ k).1) = 0
      rw [ordVal_div S C₀ hb1 huk1, hord_uk C₀ P.2, ite_eq_left rfl]; omega
    let T_ab : Finset S.toProjModel.PrimeDiv :=
      Δ.support ∪ (S.principalDiv a₀.1).support ∪ (S.principalDiv b₀.1).support
    have hLHS_a := localInterLength_eq_sum_ordVal S P.1 C₀ P.2 ha₀_ne0 ha₀C₀ T_ab fun D _ hD =>
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by rwa [S.principalDiv_apply ha₀1])))
    have hLHS_b := localInterLength_eq_sum_ordVal S P.1 C₀ P.2 hb₀_ne0 hb₀C₀ T_ab fun D _ hD =>
      Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by rwa [S.principalDiv_apply hb₀1]))
    have hRHS_a := he_len P a₀ ha₀_ne0 ha₀C₀
    have hRHS_b := he_len P b₀ hb₀_ne0 hb₀C₀
    have ha_res0 : IsLocalRing.residue C₀.1 ⟨a₀.1, P.2 a₀.2⟩ ≠ 0 := fun h0 => by
      have hpos : 0 < S.ordVal C₀ a₀.1 := (dvrOrd_pos_iff C₀.1 ha₀1).mpr ⟨P.2 a₀.2, Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
      omega
    have hb_res0 : IsLocalRing.residue C₀.1 ⟨b₀.1, P.2 b₀.2⟩ ≠ 0 := fun h0 => by
      have hpos : 0 < S.ordVal C₀ b₀.1 := (dvrOrd_pos_iff C₀.1 hb₀1).mpr ⟨P.2 b₀.2, Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
      omega
    have hq_res_div : IsLocalRing.residue C₀.1 ⟨q_P, hqP_in⟩ =
        IsLocalRing.residue C₀.1 ⟨a₀.1, P.2 a₀.2⟩ / IsLocalRing.residue C₀.1 ⟨b₀.1, P.2 b₀.2⟩ := by
      rw [eq_div_iff hb_res0, ← map_mul]; congr 1; apply Subtype.ext
      change q_P * b₀.1 = a₀.1; rw [hq_a₀b₀, div_mul_cancel₀ _ hb₀1]
    have hsum_Δ : ∑ D ∈ Δ.support, Δ D * (localInter S P.1 D C₀ : ℤ) =
        ∑ D ∈ T_ab, S.ordVal D a₀.1 * (localInter S P.1 D C₀ : ℤ) -
        ∑ D ∈ T_ab, S.ordVal D b₀.1 * (localInter S P.1 D C₀ : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      have hsub : Δ.support ⊆ T_ab := Finset.subset_union_left.trans Finset.subset_union_left
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun D hD => ?_
        have hDC₀ : D ≠ C₀ := fun hEq => (Finsupp.mem_support_iff.mp hD) (hEq ▸ hΔ_C₀)
        by_cases hPD : P.1.onDiv D
        · have hord_eq : Δ D = S.ordVal D a₀.1 - S.ordVal D b₀.1 := by
            rw [← hqP_ord_D D hPD hDC₀, hq_a₀b₀, ordVal_div S D ha₀1 hb₀1]
          rw [hord_eq]; ring
        · rw [localInter_eq_zero_of_not_onDiv_left S P.1 hPD C₀]; simp
      · intro D _ hnot
        by_cases hPD : P.1.onDiv D
        · by_cases hDC₀ : D = C₀
          · subst hDC₀; rw [ha₀C₀, hb₀C₀]; simp
          · have hΔ0 : Δ D = 0 := Finsupp.notMem_support_iff.mp hnot
            have hord0 : S.ordVal D a₀.1 - S.ordVal D b₀.1 = 0 := by
              rw [← ordVal_div S D ha₀1 hb₀1, ← hq_a₀b₀, hqP_ord_D D hPD hDC₀, hΔ0]
            have : S.ordVal D a₀.1 * (localInter S P.1 D C₀ : ℤ) -
                S.ordVal D b₀.1 * (localInter S P.1 D C₀ : ℤ) =
                (S.ordVal D a₀.1 - S.ordVal D b₀.1) * (localInter S P.1 D C₀ : ℤ) := by ring
            rw [this, hord0, zero_mul]
        · rw [localInter_eq_zero_of_not_onDiv_left S P.1 hPD C₀]; simp
    rw [hsum_Δ, ← hLHS_a, ← hLHS_b, hRHS_a, hRHS_b, ← CurveRR7000.Place.ord_div C L (e P) ha_res0 hb_res0,
      ← hq_res_div, hqP_res_inv, CurveRR7000.Place.ord_inv C L (e P) hdt_ne0]
    exact neg_ord_derRatFuncX_eq_canonicalDiv (e P) hzP_unif
  -- Global summation: combine all `P` in `P_inter ∪ e⁻¹(supp(canonicalDiv C L))`!
  let P_inter : Finset S.toProjModel.ClosedPt :=
    Δ.support.biUnion fun D => if hD : D = C₀ then ∅ else (finite_common_closedPt S hD).toFinset
  let P_canon : Finset S.toProjModel.ClosedPt :=
    (CurveRR7000.canonicalDiv C L).support.image (fun v => (e.symm v).1)
  let P_all : Finset S.toProjModel.ClosedPt := (P_inter ∪ P_canon).filter fun P => P.onDiv C₀
  have hglobal_sum : ∑ D ∈ Δ.support, Δ D * (primeInterDistinct S D C₀ : ℤ) =
      ∑ P ∈ P_all, ∑ D ∈ Δ.support, Δ D * (localInter S P D C₀ : ℤ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hDC₀ : D ≠ C₀ := fun hEq => (Finsupp.mem_support_iff.mp hD) (hEq ▸ hΔ_C₀)
    have hsub : ∀ P : S.toProjModel.ClosedPt, P.onDiv D → P.onDiv C₀ → P ∈ P_all := fun P hPD hPC₀ =>
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨D, hD, by
        rw [dite_eq_right_of_eq_false (eq_false hDC₀)]
        exact (finite_common_closedPt S hDC₀).mem_toFinset.mpr ⟨hPD, hPC₀⟩⟩), hPC₀⟩
    rw [primeInterDistinct_eq_sum_of_subset S hDC₀ P_all hsub, Nat.cast_sum, Finset.mul_sum]
  rw [hinter_eq_Δ, hglobal_sum]
  -- Match `∑ P ∈ P_all, ...` with `Divisor.deg C L (canonicalDiv C L) = 2 * genus - 2`!
  have hP_all_on : ∀ P : S.toProjModel.ClosedPt, P ∈ P_all → P.onDiv C₀ :=
    fun _ hP => (Finset.mem_filter.mp hP).2
  let V_all : Finset (CurveRR7000.Place C L) :=
    P_all.attach.image fun P => e ⟨P.1, hP_all_on P.1 P.2⟩
  have hV_sum : ∑ P ∈ P_all, ∑ D ∈ Δ.support, Δ D * (localInter S P D C₀ : ℤ) =
      ∑ v ∈ V_all, CurveRR7000.canonicalDiv C L v := by
    rw [← Finset.sum_attach P_all]
    refine Finset.sum_bij (fun P _ => e ⟨P.1, hP_all_on P.1 P.2⟩)
      (fun P hP => Finset.mem_image_of_mem _ hP)
      (fun P₁ _ P₂ _ hEq => Subtype.ext (congr_arg (fun Q : {P : S.toProjModel.ClosedPt // P.onDiv C₀} => Q.1) (e.injective hEq)))
      (fun v hv => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨P, hP, rfl⟩)
      (fun P _ => hpoint_canon ⟨P.1, hP_all_on P.1 P.2⟩)
  have hsupp_sub : (CurveRR7000.canonicalDiv C L).support ⊆ V_all := by
    intro v hv
    dsimp only [V_all]
    have hP_mem : (e.symm v).1 ∈ P_all :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩), (e.symm v).2⟩
    refine Finset.mem_image.mpr ⟨⟨(e.symm v).1, hP_mem⟩, Finset.mem_attach _ _, ?_⟩
    exact e.apply_symm_apply v
  have hdeg_eq : ∑ v ∈ V_all, CurveRR7000.canonicalDiv C L v =
      CurveRR7000.Divisor.deg C L (CurveRR7000.canonicalDiv C L) := by
    rw [← Finset.sum_subset hsupp_sub (fun v _ hnot => Finsupp.notMem_support_iff.mp hnot)]
    unfold CurveRR7000.Divisor.deg Finsupp.sum
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only
    rw [CurveRR7000.Place.deg_eq_one_of_isAlgClosed C L v, Nat.cast_one, mul_one]
  rw [hV_sum, hdeg_eq, CurveRR7000.deg_canonicalDiv C L]

private lemma smooth_adjunction_ge_neg_two_of_alg (S : SmoothProjSurface C K)
    (C₀ : S.toProjModel.PrimeDiv) (hsmooth : IsSmoothCurve S C₀)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [Algebra C[X] (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField C₀.1)]
    [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField C₀.1)] :
    -2 ≤ inter S (canonicalDiv S + Finsupp.single C₀ 1) (Finsupp.single C₀ 1) := by
  rw [smooth_adjunction_eq_two_genus_sub_two S C₀ hsmooth]
  have hnn : (0 : ℤ) ≤ (CurveRR7000.genus C (IsLocalRing.ResidueField C₀.1) : ℤ) := Int.natCast_nonneg _
  omega

omit [IsAlgClosed C] in
/-- Transfer `FiniteDimensional` and `Algebra.IsSeparable` over `RatFunc C` along a `C`-algebra
isomorphism `e : E₁ ≃ₐ[C] E₂` (isolated to keep `FractionRing` / `Localization` instances out of scope). -/
private lemma transfer_finDim_isSeparable_of_algEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [Algebra C E₁] [Algebra C E₂]
    (e : E₁ ≃ₐ[C] E₂) (ψ₀ : RatFunc C →ₐ[C] E₁)
    (hfin₀ : @FiniteDimensional (RatFunc C) E₁ _ _ (ψ₀.toRingHom.toAlgebra.toModule))
    (hsep₀ : @Algebra.IsSeparable (RatFunc C) E₁ _ _ ψ₀.toRingHom.toAlgebra) :
    let ψ : RatFunc C →ₐ[C] E₂ := e.toAlgHom.comp ψ₀
    letI : Algebra (RatFunc C) E₂ := ψ.toRingHom.toAlgebra
    FiniteDimensional (RatFunc C) E₂ ∧ Algebra.IsSeparable (RatFunc C) E₂ := by
  let ψ : RatFunc C →ₐ[C] E₂ := e.toAlgHom.comp ψ₀
  let : Algebra (RatFunc C) E₁ := ψ₀.toRingHom.toAlgebra
  let : Algebra (RatFunc C) E₂ := ψ.toRingHom.toAlgebra
  have : FiniteDimensional (RatFunc C) E₁ := hfin₀
  have : Algebra.IsSeparable (RatFunc C) E₁ := hsep₀
  let eLin : E₁ ≃ₗ[RatFunc C] E₂ :=
    { toEquiv := e.toEquiv
      map_add' := e.map_add
      map_smul' := fun r x => by change e (ψ₀ r * x) = e (ψ₀ r) * e x; exact map_mul e _ _ }
  refine ⟨Module.Finite.equiv eLin, ?_⟩
  have hcomp : RingHom.comp (algebraMap (RatFunc C) E₂) (RingEquiv.refl (RatFunc C)).toRingHom =
      RingHom.comp e.toRingEquiv.toRingHom (algebraMap (RatFunc C) E₁) := by
    ext r; rfl
  exact Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl (RatFunc C)) e.toRingEquiv hcomp

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    [Algebra.IsSeparable (K0Field C) K] in
/-- Every prime divisor `C₀` on a smooth projective surface `S` over `C` has a separating
transcendence basis `ψ : RatFunc C →ₐ[C] ResidueField C₀.1` making `ResidueField C₀.1` a finite
separable extension of `RatFunc C`. -/
lemma exists_separating_curve_basis (S : SmoothProjSurface C K)
    (C₀ : S.toProjModel.PrimeDiv) :
    ∃ ψ : RatFunc C →ₐ[C] IsLocalRing.ResidueField C₀.1,
      letI : Algebra (RatFunc C) (IsLocalRing.ResidueField C₀.1) := ψ.toRingHom.toAlgebra
      FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField C₀.1) ∧
        Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField C₀.1) := by
  let L := IsLocalRing.ResidueField C₀.1
  obtain ⟨j₀, p₀_raw, hp₀_raw, _, _, hC₀_O⟩ := C₀.2
  have hle_j₀ : S.affineChart j₀ ≤ C₀.1 :=
    hC₀_O.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j₀) p₀_raw hp₀_raw
  obtain ⟨hp₀, _, hp₀_nmax, hC₀_loc₀⟩ := C₀.eq_locSubalgebra_of_le j₀ hle_j₀
  set p₀ := (maximalIdeal C₀.1).comap (Subalgebra.inclusion hle_j₀).toRingHom
  have : p₀.IsPrime := hp₀
  let R₀ := S.affineChart j₀ ⧸ p₀
  have : Algebra.FiniteType C (S.affineChart j₀) := S.affineChart_finiteType j₀
  have : Algebra.FiniteType C R₀ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C p₀) Ideal.Quotient.mk_surjective
  have hR₀_not_field : ∃ m : Ideal R₀, m.IsPrime ∧ m ≠ ⊥ := by
    obtain ⟨m, hm, hp₀m⟩ := Ideal.exists_le_maximal p₀ hp₀.ne_top
    have hlt : p₀ < m := lt_of_le_of_ne hp₀m (fun h => hp₀_nmax (h ▸ hm))
    have hker : RingHom.ker (Ideal.Quotient.mk p₀) ≤ m := by simpa [Ideal.mk_ker] using hp₀m
    refine ⟨m.map (Ideal.Quotient.mk p₀), Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker, ?_⟩
    intro hbot; apply hlt.ne
    have h1 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk p₀) Ideal.Quotient.mk_surjective m
    rw [sup_eq_left.mpr (by simpa [← RingHom.ker_eq_comap_bot] using hker), hbot,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h1
    exact h1
  have hR₀_dim1 : ∀ q : Ideal R₀, q.IsPrime → q ≠ ⊥ → q.IsMaximal :=
    SmoothProjSurface.PrimeDiv.quotient_dim1 S C₀ j₀ hle_j₀
  let f_alg : S.affineChart j₀ →ₐ[C] L :=
    (Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hle_j₀)
  have hker_f : RingHom.ker f_alg.toRingHom = p₀ := by ext a; exact Ideal.Quotient.eq_zero_iff_mem
  let ι₀ : R₀ →ₐ[C] L :=
    Ideal.Quotient.liftₐ p₀ f_alg (fun a ha => RingHom.mem_ker.mp (hker_f.symm ▸ ha))
  have hι₀_inj : Function.Injective ι₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker_f ▸ RingHom.mem_ker.mpr hx)
  let : Algebra R₀ L := ι₀.toRingHom.toAlgebra
  have : IsScalarTower C R₀ L := ⟨fun c r x => by
    change ι₀ (c • r) * x = c • (ι₀ r * x)
    rw [map_smul, Algebra.smul_mul_assoc]⟩
  have : IsFractionRing R₀ L := by
    refine ⟨⟨fun s => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ι₀ hι₀_inj).mpr (nonZeroDivisors.ne_zero s.2)),
      fun z => ?_, fun h => ⟨1, by simp [hι₀_inj h]⟩⟩⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hx_loc : x.1 ∈ locSubalgebra (S.affineChart j₀) p₀ := hC₀_loc₀ ▸ x.2
    obtain ⟨a, s, hs, hxe⟩ := hx_loc
    have hs_ne : Ideal.Quotient.mk p₀ s ≠ 0 := fun h0 => hs (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    refine ⟨(Ideal.Quotient.mk p₀ a, ⟨Ideal.Quotient.mk p₀ s, mem_nonZeroDivisors_of_ne_zero hs_ne⟩), ?_⟩
    change IsLocalRing.residue C₀.1 x * IsLocalRing.residue C₀.1 ⟨s.1, hle_j₀ s.2⟩ =
      IsLocalRing.residue C₀.1 ⟨a.1, hle_j₀ a.2⟩
    rw [← map_mul]; congr 1; apply Subtype.ext
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact p₀.zero_mem)
    change x.1 * s.1 = a.1; rw [hxe, div_mul_cancel₀ _ hs0]
  obtain ⟨ψ₀, hfin₀, hsep₀⟩ := SurfaceAtlas7000.exists_separating_transcendence_basis_1D (C := C)
    (R := R₀) hR₀_not_field hR₀_dim1
  let eR : FractionRing R₀ ≃ₐ[R₀] L :=
    IsLocalization.algEquiv (nonZeroDivisors R₀) (FractionRing R₀) L
  let eL : FractionRing R₀ ≃ₐ[C] L :=
    { toRingEquiv := eR.toRingEquiv
      commutes' := fun c => by
        change eR (algebraMap C (FractionRing R₀) c) = algebraMap C L c
        rw [IsScalarTower.algebraMap_apply C R₀ (FractionRing R₀), eR.commutes,
          ← IsScalarTower.algebraMap_apply C R₀ L] }
  exact ⟨eL.toAlgHom.comp ψ₀, transfer_finDim_isSeparable_of_algEquiv eL ψ₀ hfin₀ hsep₀⟩

/-- **Smooth Surface Adjunction Lower Bound**:
For EVERY smooth prime divisor `C₀` on EVERY smooth projective surface `S` over `K / K0Field C`,
`-2 ≤ (K_S + C₀) · C₀`! -/
theorem smooth_adjunction_ge_neg_two (S : SmoothProjSurface C K)
    (C₀ : S.toProjModel.PrimeDiv) (hsmooth : IsSmoothCurve S C₀) :
    -2 ≤ inter S (canonicalDiv S + Finsupp.single C₀ 1) (Finsupp.single C₀ 1) := by
  let L := IsLocalRing.ResidueField C₀.1
  obtain ⟨ψ, hfin_L, hsep_L⟩ := exists_separating_curve_basis S C₀
  let : Algebra (RatFunc C) L := ψ.toRingHom.toAlgebra
  have : IsScalarTower C (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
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
      algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C (CurveRR7000.InftyRing C) c))
    rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
      ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  have : FiniteDimensional (RatFunc C) L := hfin_L
  have : Algebra.IsSeparable (RatFunc C) L := hsep_L
  exact smooth_adjunction_ge_neg_two_of_alg S C₀ hsmooth

end SmoothAdjunctionMain

end SmoothAdjunction7000
