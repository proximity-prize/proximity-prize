import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 2D Smooth Local Rings, Serre S2, Zariski-Nagata Purity, Local Intersection Lengths, and Hirzebruch-Jung

This module builds the local commutative algebra engine for Milestone M5-2:

1. **Serre's `S_2` for Normal Noetherian Domains**: Any element `x` of a normal Noetherian domain `B`
   that lies in `y B_P` at every height-1 prime `P` already lies in `y B`.
2. **2D Smooth Local Rings (`IsSmoothLocal2D`)**: Regular local domains of dimension 2,
   reflexive/`S_2` freeness via `Module.free_quotSMulTop_iff_free`, principality of height-1 primes
   (Weil = Cartier locally), UFD property, and concrete instances (`C⟦u⟧⟦v⟧`, `C[x][y]_{(x,y)}`).
3. **2D Zariski-Nagata Purity**: A finite normal local extension `B / R` of a 2D smooth local ring
   with algebraically closed residue field `C` that is unramified in codimension 1 equals `R`.
4. **Local Intersection Multiplicity (`localInterLength`)**: Symmetry, multiplicativity, finiteness
   for coprime parameters, and the 1D normalization length formula.
5. **Constructive Hirzebruch-Jung Fan & Ideal Blowup** and **Formal Tame Abhyankar Lemma**
   (added in Sections 4 and 5).
-/

namespace LocalSurface2D7000

open IsLocalRing Module Ideal
open scoped nonZeroDivisors Pointwise

/-! ## Section 1: Serre's `S_2` Property for Normal Noetherian Domains -/

section NormalS2

/-- **Serre's `S_2` Property (`B = ⋂_{ht(P) = 1} B_P`)**:
In any normal Noetherian domain `B`, if `y ≠ 0` and for every height-1 prime `P` of `B` there exists
`s ∉ P` with `s * x ∈ y B`, then `x ∈ y B`. -/
theorem mem_span_of_mem_localization_height_one
    {B : Type*} [CommRing B] [IsNoetherianRing B] [IsDomain B] [IsIntegrallyClosed B]
    {x y : B} (hy : y ≠ 0)
    (hloc : ∀ (P : Ideal B) [P.IsPrime], P.height = 1 → ∃ s ∉ P, s * x ∈ Ideal.span ({y} : Set B)) :
    x ∈ Ideal.span ({y} : Set B) := by
  by_contra hx_not
  let I : Ideal B := (Ideal.span ({y} : Set B)).colon ({x} : Set B)
  have h1_not : (1 : B) ∉ I := by
    intro h1
    have := Submodule.mem_colon_singleton.mp h1
    rw [one_smul] at this
    exact hx_not this
  have hI_ne_top : I ≠ ⊤ := fun htop => h1_not (htop ▸ Submodule.mem_top)
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  obtain ⟨P, hP_ass⟩ := associatedPrimes.nonempty B (B ⧸ I)
  obtain ⟨hP_prime, q, hP_eq⟩ := (Submodule.isAssociatedPrime_iff (N := (⊥ : Submodule B (B ⧸ I)))).mp hP_ass
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  let w : B := z * x
  have hP_iff : ∀ b : B, b ∈ P ↔ b * w ∈ Ideal.span ({y} : Set B) := by
    intro b
    rw [hP_eq, Submodule.mem_colon_singleton, Submodule.mem_bot]
    change b • Ideal.Quotient.mk I z = 0 ↔ b * (z * x) ∈ Ideal.span ({y} : Set B)
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      Submodule.mem_colon_singleton, smul_eq_mul, mul_assoc]
  have hyP : y ∈ P := (hP_iff y).mpr (by rw [mul_comm]; exact Ideal.mul_mem_left _ w (Ideal.subset_span (Set.mem_singleton y)))
  have hP_ne_bot : P ≠ ⊥ := fun hbot => hy (by simpa [hbot] using hyP)
  have hw_not : w ∉ Ideal.span ({y} : Set B) := by
    intro hw
    have h1P : (1 : B) ∈ P := (hP_iff 1).mpr (by simpa using hw)
    exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
  have hw_ne : w ≠ 0 := fun h0 => hw_not (by simp [h0])
  let BP := Localization.AtPrime P
  have : IsIntegrallyClosed BP :=
    isIntegrallyClosed_of_isLocalization (R := B) (S := BP) P.primeCompl P.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing BP := IsLocalization.isNoetherianRing P.primeCompl BP inferInstance
  have hmap_inj : Function.Injective (algebraMap B BP) :=
    IsLocalization.injective BP P.primeCompl_le_nonZeroDivisors
  have hyBP : algebraMap B BP y ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hy
  have hwBP : algebraMap B BP w ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hw_ne
  have hm_mul : ∀ b ∈ maximalIdeal BP, ∃ c : BP, b * algebraMap B BP w = c * algebraMap B BP y := by
    intro b hb
    rw [← Localization.AtPrime.map_eq_maximalIdeal] at hb
    obtain ⟨⟨⟨a, haP⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl BP).mp hb
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ((hP_iff a).mp haP)
    refine ⟨IsLocalization.mk' BP r s, ?_⟩
    have h1 : b * algebraMap B BP s.1 = algebraMap B BP a := hs
    apply mul_right_cancel₀ ((map_ne_zero_iff _ hmap_inj).mpr (nonZeroDivisors.ne_zero (P.primeCompl_le_nonZeroDivisors s.2)))
    calc b * algebraMap B BP w * algebraMap B BP s.1
        = (b * algebraMap B BP s.1) * algebraMap B BP w := by ring
      _ = algebraMap B BP (a * w) := by rw [h1, ← map_mul]
      _ = algebraMap B BP (y * r) := by rw [hr]
      _ = algebraMap B BP r * algebraMap B BP y := by rw [map_mul, mul_comm]
      _ = IsLocalization.mk' BP r s * algebraMap B BP s.1 * algebraMap B BP y := by
            rw [IsLocalization.mk'_spec]
      _ = IsLocalization.mk' BP r s * algebraMap B BP y * algebraMap B BP s.1 := by ring
  let J : Ideal BP :=
    { carrier := { c : BP | ∃ b ∈ maximalIdeal BP, b * algebraMap B BP w = c * algebraMap B BP y }
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro c₁ c₂ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩
        exact ⟨b₁ + b₂, add_mem hb₁ hb₂, by rw [add_mul, h₁, h₂, add_mul]⟩
      smul_mem' := by
        rintro r c ⟨b, hb, h⟩
        refine ⟨r * b, Ideal.mul_mem_left _ r hb, ?_⟩
        rw [smul_eq_mul, mul_assoc, h, mul_assoc] }
  by_cases h1J : (1 : BP) ∈ J
  · obtain ⟨b, hb_max, hbw⟩ := h1J
    rw [one_mul] at hbw
    have hm_princ : maximalIdeal BP = Ideal.span ({b} : Set BP) := by
      apply le_antisymm
      · intro p' hp'
        obtain ⟨c, hc⟩ := hm_mul p' hp'
        rw [Ideal.mem_span_singleton]
        refine ⟨c, ?_⟩
        apply mul_right_cancel₀ hwBP
        rw [hc, ← hbw]
        ring
      · rw [Ideal.span_singleton_le_iff_mem]; exact hb_max
    have hnot_field : ¬ IsField BP := by
      intro hf
      have hbot : maximalIdeal BP = ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
      have hy_max : algebraMap B BP y ∈ maximalIdeal BP := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hyP
      rw [hbot, Ideal.mem_bot] at hy_max
      exact hyBP hy_max
    have hpr_bp : (maximalIdeal BP).IsPrincipal := ⟨⟨b, hm_princ⟩⟩
    have : IsDiscreteValuationRing BP :=
      ((IsDiscreteValuationRing.TFAE BP hnot_field).out 5 1).mp hpr_bp
    have hdimBP : ringKrullDim BP = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one BP
    have hhtP : P.height = 1 := by
      have h1 : P.height = (maximalIdeal BP).height := by
        have h := IsLocalization.height_under P.primeCompl (maximalIdeal BP)
        rwa [IsLocalization.AtPrime.under_maximalIdeal BP P] at h
      rw [h1]
      have h2 : ((maximalIdeal BP).height : WithBot ℕ∞) = ringKrullDim BP :=
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim
      rw [hdimBP] at h2
      exact WithBot.coe_injective h2
    obtain ⟨s, hsP, hsx⟩ := hloc P hhtP
    have hsw : s * w ∈ Ideal.span ({y} : Set B) := by
      have : s * w = z * (s * x) := by ring
      rw [this]; exact Ideal.mul_mem_left _ z hsx
    exact hsP ((hP_iff s).mpr hsw)
  · have hJ_le : J ≤ maximalIdeal BP :=
      IsLocalRing.le_maximalIdeal (fun htop => h1J (htop ▸ Submodule.mem_top))
    let K := FractionRing BP
    let u_frac : K := algebraMap BP K (algebraMap B BP w) / algebraMap BP K (algebraMap B BP y)
    have hyK : algebraMap BP K (algebraMap B BP y) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective BP K)).mpr hyBP
    let M : Submodule BP K := Submodule.map (Algebra.linearMap BP K) (maximalIdeal BP)
    have hM_fg : M.FG := Submodule.FG.map (Algebra.linearMap BP K) ((maximalIdeal BP).fg_of_isNoetherianRing)
    have hM_ne : M ≠ ⊥ := by
      intro hbot
      have hy_max : algebraMap B BP y ∈ maximalIdeal BP := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hyP
      have hmem : algebraMap BP K (algebraMap B BP y) ∈ M :=
        Submodule.mem_map_of_mem hy_max
      rw [hbot, Submodule.mem_bot] at hmem
      exact hyK hmem
    have hM_stable : ∀ m ∈ M, u_frac * m ∈ M := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc⟩ := hm_mul b hb
      have hc_max : c ∈ maximalIdeal BP := hJ_le ⟨b, hb, hc⟩
      have heq : u_frac * algebraMap BP K b = algebraMap BP K c := by
        simp only [u_frac]
        rw [div_mul_eq_mul_div, div_eq_iff hyK, mul_comm (algebraMap BP K (algebraMap B BP w)),
          ← map_mul, ← map_mul, hc]
      rw [Algebra.linearMap_apply, heq]
      exact ⟨c, hc_max, rfl⟩
    have hint : IsIntegral BP u_frac :=
      isIntegral_of_smul_mem_submodule M hM_ne hM_fg u_frac hM_stable
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hcw : algebraMap B BP w = c * algebraMap B BP y := by
      apply IsFractionRing.injective BP K
      rw [map_mul (algebraMap BP K) c, hc]
      simp only [u_frac, div_mul_cancel₀ _ hyK]
    obtain ⟨⟨r, s⟩, hcs⟩ := IsLocalization.surj P.primeCompl c
    have hsw : s.1 * w = r * y := by
      apply hmap_inj
      calc algebraMap B BP (s.1 * w)
          = algebraMap B BP s.1 * algebraMap B BP w := map_mul _ _ _
        _ = (c * algebraMap B BP s.1) * algebraMap B BP y := by rw [hcw]; ring
        _ = algebraMap B BP r * algebraMap B BP y := by rw [hcs]
        _ = algebraMap B BP (r * y) := (map_mul _ _ _).symm
    have hsP : s.1 ∈ P := (hP_iff s.1).mpr (by rw [hsw]; exact Ideal.mul_mem_left _ r (Ideal.subset_span (Set.mem_singleton y)))
    exact s.2 hsP

end NormalS2

/-! ## Section 2: 2D Smooth Local Rings (`IsSmoothLocal2D`) -/

/-- A 2D smooth local ring is a Noetherian local domain whose maximal ideal is generated by two
regular parameters `(u, v)` with `u ≠ 0`, `(u)` prime, and `R / (u)` a DVR. -/
class IsSmoothLocal2D (R : Type*) [CommRing R] : Prop extends
    IsLocalRing R, IsNoetherianRing R, IsDomain R where
  exists_regular_params : ∃ u v : R, u ≠ 0 ∧
    IsLocalRing.maximalIdeal R = Ideal.span ({u, v} : Set R) ∧
    ∃ (_ : IsDomain (R ⧸ Ideal.span ({u} : Set R))),
      IsDiscreteValuationRing (R ⧸ Ideal.span ({u} : Set R))

namespace IsSmoothLocal2D

variable {R : Type*} [CommRing R]

lemma dvr_of_ringEquiv {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] (e : A ≃+* B) : IsDiscreteValuationRing B := by
  have : IsLocalRing B := e.isLocalRing
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  have hnot_field : ¬ IsField B := fun hf =>
    IsDiscreteValuationRing.not_isField A (e.toMulEquiv.isField hf)
  obtain ⟨π, hπ⟩ := IsPrincipalIdealRing.principal (maximalIdeal A)
  have hmaxB : maximalIdeal B = Ideal.span ({e π} : Set B) := by
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e]
    have hπ' : maximalIdeal A = Ideal.span ({π} : Set A) := by
      simpa [Ideal.submodule_span_eq] using hπ
    rw [hπ', Ideal.map_span, Set.image_singleton]
  have hprB : (maximalIdeal B).IsPrincipal := ⟨⟨e π, hmaxB⟩⟩
  exact ((IsDiscreteValuationRing.TFAE B hnot_field).out 5 1).mp hprB

lemma of_ringEquiv [IsSmoothLocal2D R] {R' : Type*} [CommRing R'] (e : R ≃+* R') :
    IsSmoothLocal2D R' := by
  have : IsLocalRing R' := e.isLocalRing
  have : IsNoetherianRing R' := isNoetherianRing_of_ringEquiv R e
  have : IsDomain R' := e.symm.toMulEquiv.isDomain R
  obtain ⟨u, v, hu0, hmax, hdom, hdvr⟩ := IsSmoothLocal2D.exists_regular_params (R := R)
  have hmap : (Ideal.span ({u} : Set R)).map e.toRingHom = Ideal.span ({e u} : Set R') := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  let eQ : (R ⧸ Ideal.span ({u} : Set R)) ≃+* (R' ⧸ Ideal.span ({e u} : Set R')) :=
    Ideal.quotientEquiv (Ideal.span ({u} : Set R)) (Ideal.span ({e u} : Set R')) e hmap.symm
  have hdom' : IsDomain (R' ⧸ Ideal.span ({e u} : Set R')) := eQ.symm.toMulEquiv.isDomain _
  refine ⟨⟨e u, e v, (map_ne_zero_iff e e.injective).mpr hu0, ?_, hdom', dvr_of_ringEquiv eQ⟩⟩
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, hmax, Ideal.map_span]
  simp

lemma prime_span_u {u : R} [IsDomain (R ⧸ Ideal.span ({u} : Set R))] :
    (Ideal.span ({u} : Set R)).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

lemma span_u_lt_maximalIdeal [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R))
    [IsDomain (R ⧸ Ideal.span ({u} : Set R))]
    [IsDiscreteValuationRing (R ⧸ Ideal.span ({u} : Set R))] :
    Ideal.span ({u} : Set R) < maximalIdeal R := by
  have hle : Ideal.span ({u} : Set R) ≤ maximalIdeal R := by
    rw [hmax]; exact Ideal.span_mono (by simp)
  refine lt_of_le_of_ne hle fun heq => ?_
  have : (Ideal.span ({u} : Set R)).IsMaximal := heq ▸ maximalIdeal.isMaximal R
  have hf : IsField (R ⧸ Ideal.span ({u} : Set R)) :=
    (Ideal.Quotient.field (Ideal.span ({u} : Set R))).toIsField
  exact IsDiscreteValuationRing.not_isField (R ⧸ Ideal.span ({u} : Set R)) hf

lemma v_notMem_span_u [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R))
    [IsDomain (R ⧸ Ideal.span ({u} : Set R))]
    [IsDiscreteValuationRing (R ⧸ Ideal.span ({u} : Set R))] :
    v ∉ Ideal.span ({u} : Set R) := by
  intro hv
  have hle : maximalIdeal R ≤ Ideal.span ({u} : Set R) := by
    rw [hmax, Ideal.span_le]
    rintro x (hx | hx)
    · rw [hx]; exact Ideal.subset_span (Set.mem_singleton u)
    · rw [hx]; exact hv
  exact not_lt_of_ge hle (span_u_lt_maximalIdeal hmax)

/-- Every 2D smooth local ring has Krull dimension 2 and is a regular local ring. -/
theorem ringKrullDim_eq_two [IsSmoothLocal2D R] : ringKrullDim R = 2 := by
  obtain ⟨u, v, hu0, hmax, hdom, hdvr⟩ := IsSmoothLocal2D.exists_regular_params (R := R)
  have hprime_u : (Ideal.span ({u} : Set R)).IsPrime := prime_span_u
  have hlt1 : (⊥ : Ideal R) < Ideal.span ({u} : Set R) := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    exact hu0 (by simpa [Ideal.span_singleton_eq_bot] using hbot)
  have hlt2 : Ideal.span ({u} : Set R) < maximalIdeal R := span_u_lt_maximalIdeal hmax
  have hge2 : (2 : WithBot ℕ∞) ≤ ringKrullDim R := by
    let p0 : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
    let p1 : PrimeSpectrum R := ⟨Ideal.span ({u} : Set R), hprime_u⟩
    let p2 : PrimeSpectrum R := ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩
    let s : LTSeries (PrimeSpectrum R) :=
      { length := 2
        toFun := ![p0, p1, p2]
        step := fun i => by fin_cases i <;> assumption }
    have hle := Order.LTSeries.length_le_krullDim s
    simpa [s, ringKrullDim] using hle
  have hle2 : ringKrullDim R ≤ 2 := by
    have h1 := ringKrullDim_le_spanFinrank_maximalIdeal R
    have h2 : (maximalIdeal R).spanFinrank ≤ 2 := by
      rw [hmax]
      calc (Ideal.span ({u, v} : Set R)).spanFinrank
          ≤ ({u, v} : Set R).ncard := Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
        _ ≤ 2 := by
            have := Set.ncard_insert_le u ({v} : Set R)
            rw [Set.ncard_singleton] at this
            exact this
    exact h1.trans (by exact_mod_cast h2)
  exact le_antisymm hle2 hge2

instance toIsRegularLocalRing [IsSmoothLocal2D R] : IsRegularLocalRing R := by
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := R)
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [ringKrullDim_eq_two (R := R), hmax]
  have h2 : (Ideal.span ({u, v} : Set R)).spanFinrank ≤ 2 := by
    calc (Ideal.span ({u, v} : Set R)).spanFinrank
        ≤ ({u, v} : Set R).ncard := Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
      _ ≤ 2 := by
          have := Set.ncard_insert_le u ({v} : Set R)
          rw [Set.ncard_singleton] at this
          exact this
  exact_mod_cast h2

/-- Any prime `p` with `⊥ < p < maximalIdeal R` in a 2D smooth local ring has height 1, and
no prime lies strictly between `p` and `maximalIdeal R` or between `⊥` and `p`. -/
lemma eq_of_prime_lt_prime [IsSmoothLocal2D R] {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    (hp0 : p ≠ ⊥) (hq_lt : q < maximalIdeal R) (hpq : p ≤ q) : p = q := by
  by_contra hne
  have hlt1 : (⊥ : Ideal R) < p := bot_lt_iff_ne_bot.mpr hp0
  have hlt2 : p < q := lt_of_le_of_ne hpq hne
  let s : LTSeries (PrimeSpectrum R) :=
    { length := 3
      toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨p, inferInstance⟩, ⟨q, inferInstance⟩,
        ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩]
      step := fun i => by fin_cases i <;> assumption }
  have h3 : (3 : WithBot ℕ∞) ≤ ringKrullDim R := by
    simpa [s, ringKrullDim] using Order.LTSeries.length_le_krullDim s
  rw [ringKrullDim_eq_two (R := R)] at h3
  exact absurd h3 (by decide)

lemma height_eq_one_iff [IsSmoothLocal2D R] (p : Ideal R) [p.IsPrime] :
    p.height = 1 ↔ p ≠ ⊥ ∧ p ≠ maximalIdeal R := by
  constructor
  · intro hht
    refine ⟨?_, ?_⟩
    · intro hbot
      subst hbot
      have h0 : (⊥ : Ideal R).height = 0 :=
        Ideal.height_eq_zero_iff.mpr ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ => bot_le⟩
      rw [h0] at hht
      exact zero_ne_one hht
    · intro hmax
      subst hmax
      have h2 : ((maximalIdeal R).height : WithBot ℕ∞) = ringKrullDim R :=
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim
      rw [hht, ringKrullDim_eq_two (R := R)] at h2
      exact absurd h2 (by decide)
  · rintro ⟨hp0, hpmax⟩
    have hlt_max : p < maximalIdeal R :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hpmax
    have hge1 : 1 ≤ p.height := by
      have hne0 : p.height ≠ 0 := by
        intro h0
        have hmin : p ∈ minimalPrimes R := Ideal.height_eq_zero_iff.mp h0
        have heq : p = ⊥ := le_bot_iff.mp (hmin.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le)
        exact hp0 heq
      exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
    have hle1 : p.height ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h2 : (2 : ℕ∞) ≤ p.height := by
        rcases eq_or_ne p.height ⊤ with htop | hne
        · rw [htop]; exact le_top
        · lift p.height to ℕ using hne with n
          norm_cast at hgt ⊢
      have h3 : (3 : ℕ∞) ≤ (maximalIdeal R).height := by
        have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt_max
        have : (2 : ℕ∞) + 1 ≤ p.height + 1 := add_le_add h2 le_rfl
        exact this.trans hstep
      have hdim : ((maximalIdeal R).height : WithBot ℕ∞) = ringKrullDim R :=
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim
      rw [ringKrullDim_eq_two (R := R)] at hdim
      have hmax2 : (maximalIdeal R).height = 2 := WithBot.coe_injective hdim
      rw [hmax2] at h3
      exact absurd h3 (by decide)
    exact le_antisymm hle1 hge1

/-- **2D Regular-Sequence Freeness**:
If `(u, v)` are regular parameters of a 2D smooth local ring `R` (`R / (u)` a DVR) and `M` is a
finitely generated `R`-module on which `u` is regular and `M / u M` is torsion-free over `R / (u)`,
then `M` is FREE over `R`! -/
theorem free_of_regular_seq [IsSmoothLocal2D R]
    {u v : R} (_hu0 : u ≠ 0) (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R))
    [IsDomain (R ⧸ Ideal.span ({u} : Set R))]
    [IsDiscreteValuationRing (R ⧸ Ideal.span ({u} : Set R))]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hreg : IsSMulRegular M u)
    (htf : Module.IsTorsionFree (R ⧸ Ideal.span ({u} : Set R)) (QuotSMulTop u M)) :
    Module.Free R M := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  have : Module.Finite (R ⧸ Ideal.span ({u} : Set R)) (QuotSMulTop u M) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have : Module.Free (R ⧸ Ideal.span ({u} : Set R)) (QuotSMulTop u M) :=
    Module.free_of_finite_type_torsion_free'
  have hu_jac : u ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, hmax]
    exact Ideal.subset_span (by simp)
  exact (Module.free_quotSMulTop_iff_free R M hu_jac hreg).mp inferInstance

/-- **Weil = Cartier Locally**: Every height-1 prime ideal of a 2D smooth local ring is principal. -/
theorem height_one_prime_principal [IsSmoothLocal2D R]
    (p : Ideal R) [p.IsPrime] (hp0 : p ≠ ⊥) (hpmax : p ≠ maximalIdeal R) :
    p.IsPrincipal := by
  obtain ⟨u, v, hu0, hmax, hdom, hdvr⟩ := IsSmoothLocal2D.exists_regular_params (R := R)
  have : (Ideal.span ({u} : Set R)).IsPrime := prime_span_u
  have hlt_max : p < maximalIdeal R :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hpmax
  by_cases hup : u ∈ p
  · have hle : Ideal.span ({u} : Set R) ≤ p := (Ideal.span_singleton_le_iff_mem _).mpr hup
    have hu_ne_bot : Ideal.span ({u} : Set R) ≠ ⊥ := by
      intro h; exact hu0 (by simpa [Ideal.span_singleton_eq_bot] using h)
    have heq := eq_of_prime_lt_prime hu_ne_bot hlt_max hle
    exact ⟨u, heq.symm⟩
  · have : Module.Finite R p := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian p)
    have hreg : IsSMulRegular p u := by
      intro a b hab
      apply Subtype.ext
      have : u * a.1 = u * b.1 := congr_arg Subtype.val hab
      exact mul_left_cancel₀ hu0 this
    have htf : Module.IsTorsionFree (R ⧸ Ideal.span ({u} : Set R)) (QuotSMulTop u p) := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro r q hrq
      induction r using Quotient.inductionOn' with
      | h a =>
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          by_cases ha : a ∈ Ideal.span ({u} : Set R)
          · left; exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
          · right
            have hmem : a • x ∈ (u • (⊤ : Submodule R p)) := by
              have hmk : Submodule.Quotient.mk (p := u • (⊤ : Submodule R p)) (a • x) = 0 := hrq
              exact (Submodule.Quotient.mk_eq_zero _).mp hmk
            obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
            have hax : a * x.1 = u * y.1 := (congr_arg Subtype.val hy).symm
            have hux : x.1 ∈ Ideal.span ({u} : Set R) := by
              have hprod : a * x.1 ∈ Ideal.span ({u} : Set R) := by
                rw [hax]; exact Ideal.mul_mem_right y.1 _ (Ideal.subset_span (Set.mem_singleton u))
              exact ((prime_span_u (u := u)).mem_or_mem hprod).resolve_left ha
            obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hux
            have hzp : z ∈ p := by
              have hmem_uz : u * z ∈ p := hz ▸ x.2
              exact (‹p.IsPrime›.mem_or_mem hmem_uz).resolve_left hup
            have hx_eq : x = u • (⟨z, hzp⟩ : p) := Subtype.ext hz
            change Submodule.Quotient.mk (p := u • (⊤ : Submodule R p)) x = 0
            rw [Submodule.Quotient.mk_eq_zero, hx_eq]
            exact Submodule.smul_mem_pointwise_smul (⟨z, hzp⟩ : p) u _ Submodule.mem_top
    have hfree : Module.Free R p := free_of_regular_seq hu0 hmax p hreg htf
    let b := Module.Free.chooseBasis R p
    let : Fintype (Module.Free.ChooseBasisIndex R p) := Fintype.ofFinite _
    have hcard_pos : 0 < Fintype.card (Module.Free.ChooseBasisIndex R p) := by
      by_contra h0
      have hcard0 : Fintype.card (Module.Free.ChooseBasisIndex R p) = 0 := by omega
      have : IsEmpty (Module.Free.ChooseBasisIndex R p) := Fintype.card_eq_zero_iff.mp hcard0
      have hp_bot : p = ⊥ := by
        rw [eq_bot_iff]
        intro a ha
        have hrepr := b.sum_repr ⟨a, ha⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hrepr
        exact congr_arg Subtype.val hrepr.symm
      exact hp0 hp_bot
    have hcard_le : Fintype.card (Module.Free.ChooseBasisIndex R p) ≤ 1 := by
      by_contra hgt
      have h2 : 1 < Fintype.card (Module.Free.ChooseBasisIndex R p) := by omega
      obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card h2
      have hrel : (b j).1 • (b i) - (b i).1 • (b j) = 0 := by
        apply Subtype.ext
        change (b j).1 * (b i).1 - (b i).1 * (b j).1 = 0
        ring
      have hcoeff := congr_arg (fun z => b.repr z i) hrel
      simp only [map_sub, map_smul, map_zero, Finsupp.sub_apply, Finsupp.smul_apply,
        Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij,
        Finsupp.zero_apply, smul_eq_mul, mul_one, mul_zero, sub_zero] at hcoeff
      have hbj0 : b j = 0 := Subtype.ext hcoeff
      exact b.ne_zero j hbj0
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcard_pos
    have hall : ∀ i, i = i₀ := fun i => Fintype.card_le_one_iff.mp hcard_le i i₀
    refine ⟨(b i₀).1, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (b i₀).2)⟩
    intro a ha
    have hrepr := b.sum_repr ⟨a, ha⟩
    have huniq : Finset.univ = ({i₀} : Finset (Module.Free.ChooseBasisIndex R p)) := by
      ext i; simp [hall i]
    rw [huniq, Finset.sum_singleton] at hrepr
    rw [Ideal.mem_span_singleton]
    exact ⟨b.repr ⟨a, ha⟩ i₀, by rw [mul_comm]; exact (congr_arg Subtype.val hrepr).symm⟩

/-- Every 2D smooth local ring is a Unique Factorization Domain. -/
theorem ufd_of_smoothLocal2D [IsSmoothLocal2D R] : UniqueFactorizationMonoid R := by
  have : WfDvdMonoid R := IsNoetherianRing.wfDvdMonoid
  rw [UniqueFactorizationMonoid.iff_exists_prime_factors]
  intro a ha0
  by_cases ha_unit : IsUnit a
  · exact ⟨0, fun _ h => absurd h (Multiset.notMem_zero _),
      by simpa using (associated_one_iff_isUnit.mpr ha_unit).symm⟩
  have hirr_prime : ∀ x : R, Irreducible x → Prime x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.ne_zero
    have hx_ne_top : Ideal.span ({x} : Set R) ≠ ⊤ := fun htop =>
      hx.not_isUnit (Ideal.span_singleton_eq_top.mp htop)
    have hx_le_max : Ideal.span ({x} : Set R) ≤ maximalIdeal R :=
      IsLocalRing.le_maximalIdeal hx_ne_top
    obtain ⟨p, hp_min, _⟩ := Ideal.exists_minimalPrimes_le hx_le_max
    have hp_prime : p.IsPrime := hp_min.1.1
    have hxp : x ∈ p := hp_min.1.2 (Ideal.subset_span (Set.mem_singleton x))
    have hp0 : p ≠ ⊥ := fun hbot => hx_ne (by simpa [hbot] using hxp)
    have hht_le : p.height ≤ 1 := by
      have h := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes (I := Ideal.span ({x} : Set R)) p hp_min
      have hsr : (Ideal.span ({x} : Set R)).spanRank ≤ 1 := by
        calc (Ideal.span ({x} : Set R)).spanRank
            ≤ Cardinal.mk ({x} : Set R) := Submodule.spanRank_span_le_card _
          _ = 1 := Cardinal.mk_singleton x
      exact h.trans (by simpa using OrderHomClass.mono Cardinal.toENat hsr)
    have hp_ne_max : p ≠ maximalIdeal R := by
      intro heq
      subst heq
      have hdim : ((maximalIdeal R).height : WithBot ℕ∞) = ringKrullDim R :=
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim
      rw [ringKrullDim_eq_two (R := R)] at hdim
      have h2 : (maximalIdeal R).height = 2 := WithBot.coe_injective hdim
      rw [h2] at hht_le
      exact absurd hht_le (by decide)
    obtain ⟨π, hπ⟩ := height_one_prime_principal p hp0 hp_ne_max
    change p = Ideal.span ({π} : Set R) at hπ
    have hπx : π ∣ x := Ideal.mem_span_singleton.mp (hπ ▸ hxp)
    have hπ_not_unit : ¬ IsUnit π := fun hu =>
      hp_prime.ne_top (by rw [hπ]; exact Ideal.span_singleton_eq_top.mpr hu)
    obtain ⟨c, rfl⟩ := hπx
    have hc_unit : IsUnit c := (hx.isUnit_or_isUnit rfl).resolve_left hπ_not_unit
    have hπ_prime : Prime π := by
      rw [← Ideal.span_singleton_prime (fun h0 => hp0 (by rw [hπ, h0, Ideal.span_singleton_zero])), ← hπ]
      exact hp_prime
    exact Associated.prime (⟨hc_unit.unit, rfl⟩ : Associated π (π * c)) hπ_prime
  obtain ⟨f, hf_irr, hf_ass⟩ := WfDvdMonoid.exists_factors a ha0
  exact ⟨f, fun x hx => hirr_prime x (hf_irr x hx), hf_ass⟩

/-- Every finite normal domain `B` over a 2D smooth local ring `R` is FREE over `R`. -/
theorem free_of_finite_normal_over_smoothLocal2D [IsSmoothLocal2D R]
    {B : Type*} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra R B] [Module.Finite R B] [Module.IsTorsionFree R B] :
    Module.Free R B := by
  have : IsNoetherianRing B := isNoetherian_of_tower R (inferInstance : IsNoetherian R B)
  obtain ⟨u, v, hu0, hmax, hdom, hdvr⟩ := IsSmoothLocal2D.exists_regular_params (R := R)
  have hreg : IsSMulRegular B u := by
    intro a b hab
    change u • a = u • b at hab
    have h0 : u • (a - b) = 0 := by rw [smul_sub, hab, sub_self]
    have := (Module.isTorsionFree_iff_smul_eq_zero.mp inferInstance) u (a - b) h0
    exact sub_eq_zero.mp (this.resolve_left hu0)
  have htf : Module.IsTorsionFree (R ⧸ Ideal.span ({u} : Set R)) (QuotSMulTop u B) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r q hrq
    induction r using Quotient.inductionOn' with
    | h a =>
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        by_cases ha : a ∈ Ideal.span ({u} : Set R)
        · left; exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
        · right
          have hmem : a • x ∈ (u • (⊤ : Submodule R B)) := by
            have hmk : Submodule.Quotient.mk (p := u • (⊤ : Submodule R B)) (a • x) = 0 := hrq
            exact (Submodule.Quotient.mk_eq_zero _).mp hmk
          obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
          have hax : algebraMap R B a * x = algebraMap R B u * y := by
            simpa [Algebra.smul_def] using hy.symm
          have huB0 : algebraMap R B u ≠ 0 :=
            (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr hu0
          have hx_in : x ∈ Ideal.span ({algebraMap R B u} : Set B) := by
            apply mem_span_of_mem_localization_height_one huB0
            intro P hP hhtP
            by_cases huP : algebraMap R B u ∈ P
            · have haP_not : algebraMap R B a ∉ P := by
                intro haP
                let pR : Ideal R := P.under R
                have : pR.IsPrime := Ideal.IsPrime.under R P
                have hu_pR : u ∈ pR := huP
                have ha_pR : a ∈ pR := haP
                have hpR_max : pR = maximalIdeal R := by
                  have hlt : Ideal.span ({u} : Set R) < pR :=
                    lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr hu_pR)
                      (fun heq => ha (heq ▸ ha_pR))
                  have : (Ideal.span ({u} : Set R)).IsPrime := prime_span_u
                  have hu_ne_bot : Ideal.span ({u} : Set R) ≠ ⊥ := by
                    intro h; exact hu0 (by simpa [Ideal.span_singleton_eq_bot] using h)
                  by_contra hne_max
                  have hpR_lt : pR < maximalIdeal R :=
                    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hne_max
                  exact hlt.ne (eq_of_prime_lt_prime hu_ne_bot hpR_lt hlt.le)
                have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
                have : UniqueFactorizationMonoid R := ufd_of_smoothLocal2D
                have : IsIntegrallyClosed R := inferInstance
                have : (Ideal.span ({u} : Set R)).IsPrime := prime_span_u
                have : P.LiesOver (maximalIdeal R) := ⟨hpR_max.symm⟩
                have hlt_u : Ideal.span ({u} : Set R) < maximalIdeal R := span_u_lt_maximalIdeal hmax
                obtain ⟨Q, hQ_lt, hQ_prime, hQ_over⟩ :=
                  Ideal.exists_ideal_lt_liesOver_of_lt (S := B) P hlt_u
                have hQ_ne_bot : Q ≠ ⊥ := by
                  intro hbot
                  have huQ : algebraMap R B u ∈ Q := by
                    have hunder : Q.under R = Ideal.span ({u} : Set R) := hQ_over.over.symm
                    have : u ∈ Q.under R := hunder ▸ Ideal.subset_span (Set.mem_singleton u)
                    exact this
                  rw [hbot, Ideal.mem_bot] at huQ
                  exact huB0 huQ
                have hQ_ht1 : 1 ≤ Q.height := by
                  have hne0 : Q.height ≠ 0 := fun h0 =>
                    hQ_ne_bot (le_bot_iff.mp ((Ideal.height_eq_zero_iff.mp h0).2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le))
                  exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
                have hP_ge2 : (2 : ℕ∞) ≤ P.height := by
                  have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hQ_lt
                  have : (1 : ℕ∞) + 1 ≤ Q.height + 1 := add_le_add hQ_ht1 le_rfl
                  exact this.trans hstep
                rw [hhtP] at hP_ge2
                exact absurd hP_ge2 (by decide)
              refine ⟨algebraMap R B a, haP_not, ?_⟩
              rw [hax, mul_comm]; exact Ideal.mul_mem_left _ y (Ideal.subset_span (Set.mem_singleton _))
            · refine ⟨algebraMap R B u, huP, ?_⟩
              rw [mul_comm]; exact Ideal.mul_mem_left _ x (Ideal.subset_span (Set.mem_singleton _))
          obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx_in
          change Submodule.Quotient.mk (p := u • (⊤ : Submodule R B)) x = 0
          rw [Submodule.Quotient.mk_eq_zero, hz, ← Algebra.smul_def]
          exact Submodule.smul_mem_pointwise_smul z u _ Submodule.mem_top
  exact free_of_regular_seq hu0 hmax B hreg htf

/-- `PowerSeries (PowerSeries C)` (`C⟦u⟧⟦v⟧`) is a 2D smooth local ring over any field `C`. -/
instance isSmoothLocal2D_powerSeries (C : Type*) [Field C] :
    IsSmoothLocal2D (PowerSeries (PowerSeries C)) where
  exists_regular_params := by
    let u : PowerSeries (PowerSeries C) := PowerSeries.C (PowerSeries.X : PowerSeries C)
    let v : PowerSeries (PowerSeries C) := PowerSeries.X
    have hu0 : u ≠ 0 := by
      intro h0
      have := congr_arg (PowerSeries.constantCoeff (R := PowerSeries C)) h0
      simp [u] at this
    have hmax : maximalIdeal (PowerSeries (PowerSeries C)) = Ideal.span ({u, v} : Set _) := by
      apply le_antisymm
      · intro f hf
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
          PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hf
        have h1 : f - PowerSeries.C (PowerSeries.constantCoeff (R := PowerSeries C) f) ∈
            Ideal.span ({v} : Set _) := by
          rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
          simp
        have h2 : PowerSeries.constantCoeff (R := PowerSeries C) f ∈
            Ideal.span ({(PowerSeries.X : PowerSeries C)} : Set _) := by
          rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
          exact hf
        obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp h2
        have hC : PowerSeries.C (PowerSeries.constantCoeff (R := PowerSeries C) f) ∈
            Ideal.span ({u} : Set _) := by
          rw [hh, map_mul, Ideal.mem_span_singleton]
          exact ⟨PowerSeries.C h, rfl⟩
        have hf_eq : f = PowerSeries.C (PowerSeries.constantCoeff (R := PowerSeries C) f) +
            (f - PowerSeries.C (PowerSeries.constantCoeff (R := PowerSeries C) f)) := by ring
        rw [hf_eq]
        exact add_mem
          (Ideal.span_mono (by simp : ({u} : Set _) ⊆ {u, v}) hC)
          (Ideal.span_mono (by simp : ({v} : Set _) ⊆ {u, v}) h1)
      · rw [Ideal.span_le]
        rintro _ (rfl | rfl)
        · simp only [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
            PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C, u]
          simp
        · simp only [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
            PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X, v]
          simp
    let φ : PowerSeries (PowerSeries C) →+* PowerSeries C :=
      PowerSeries.map (PowerSeries.constantCoeff (R := C))
    have hφ_surj : Function.Surjective φ := by
      intro g
      refine ⟨PowerSeries.map PowerSeries.C g, ?_⟩
      ext n
      simp [φ]
    have hφ_ker : RingHom.ker φ = Ideal.span ({u} : Set _) := by
      ext f
      simp only [RingHom.mem_ker, Ideal.mem_span_singleton, u]
      constructor
      · intro h0
        have hcoeff : ∀ n : ℕ, PowerSeries.constantCoeff (R := C) (PowerSeries.coeff n f) = 0 := fun n => by
          have := congr_arg (PowerSeries.coeff n) h0
          simpa [φ] using this
        have hdvd : ∀ n : ℕ, (PowerSeries.X : PowerSeries C) ∣ PowerSeries.coeff n f := fun n =>
          PowerSeries.X_dvd_iff.mpr (hcoeff n)
        choose q hq using hdvd
        refine ⟨PowerSeries.mk q, ?_⟩
        ext n
        simp [hq n]
      · rintro ⟨g, rfl⟩
        ext n
        simp [φ]
    let eQ : (PowerSeries (PowerSeries C) ⧸ Ideal.span ({u} : Set _)) ≃+* PowerSeries C :=
      (Ideal.quotEquivOfEq hφ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
    have hdom : IsDomain (PowerSeries (PowerSeries C) ⧸ Ideal.span ({u} : Set _)) :=
      eQ.toMulEquiv.isDomain (PowerSeries C)
    exact ⟨u, v, hu0, hmax, hdom, dvr_of_ringEquiv eQ.symm⟩

end IsSmoothLocal2D

/-! ## Section 3: 2D Zariski-Nagata Purity -/

section ZariskiNagataPurity

/-- **2D Zariski-Nagata Purity of the Branch Locus**:
Let `R` be a 2D smooth local `C`-algebra whose residue field is an algebraically closed field `C`
(via `C ≃+* ResidueField R`), and let `B` be a finite normal local domain over `R` such that for
every height-1 prime `p` of `R` and every finite `R`-basis `b : Basis (Fin n) R B`,
`Algebra.discr R b ∉ p` (i.e. `B / R` is unramified in codimension 1).
Then `algebraMap R B` is bijective! -/
theorem finite_normal_unramified_codim1_eq_self
    {C R B : Type*} [Field C] [IsAlgClosed C]
    [CommRing R] [IsSmoothLocal2D R] [Algebra C R]
    (hres : Function.Surjective (algebraMap C (ResidueField R)))
    [CommRing B] [IsDomain B] [IsLocalRing B] [IsIntegrallyClosed B]
    [Algebra R B] [Algebra C B] [IsScalarTower C R B]
    [Module.Finite R B] [Module.IsTorsionFree R B]
    (hunram : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
      ∀ {n : ℕ} (b : Basis (Fin n) R B), Algebra.discr R b ∉ p) :
    Function.Bijective (algebraMap R B) := by
  have : Module.Free R B := IsSmoothLocal2D.free_of_finite_normal_over_smoothLocal2D
  let ι := Module.Free.ChooseBasisIndex R B
  let : Fintype ι := Fintype.ofFinite ι
  let n : ℕ := Fintype.card ι
  let b : Basis (Fin n) R B := (Module.Free.chooseBasis R B).reindex (Fintype.equivFin ι)
  let d : R := Algebra.discr R b
  have hd_unit : IsUnit d := by
    by_contra hnu
    have hdm : d ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal d).mpr (mem_nonunits_iff.mpr hnu)
    have hd0 : d ≠ 0 := by
      intro h0
      obtain ⟨u, v, hu0, hmax, hdom, hdvr⟩ := IsSmoothLocal2D.exists_regular_params (R := R)
      have : (Ideal.span ({u} : Set R)).IsPrime := IsSmoothLocal2D.prime_span_u
      have hht : (Ideal.span ({u} : Set R)).height = 1 :=
        (IsSmoothLocal2D.height_eq_one_iff _).mpr ⟨fun h => hu0 (by simpa [Ideal.span_singleton_eq_bot] using h),
          (IsSmoothLocal2D.span_u_lt_maximalIdeal hmax).ne⟩
      have h0' : Algebra.discr R b = 0 := h0
      exact hunram (Ideal.span ({u} : Set R)) hht b (h0' ▸ zero_mem _)
    have : UniqueFactorizationMonoid R := IsSmoothLocal2D.ufd_of_smoothLocal2D
    obtain ⟨f, hf_prime, hf_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors d hd0
    have hf_ne : f ≠ 0 := by
      intro h0
      subst h0
      simp only [Multiset.prod_zero] at hf_ass
      exact hnu (hf_ass.isUnit_iff.mp isUnit_one)
    obtain ⟨π, hπ_mem⟩ := Multiset.exists_mem_of_ne_zero hf_ne
    have hπ_pr : Prime π := hf_prime π hπ_mem
    have hπ_dvd : π ∣ d := (Multiset.dvd_prod hπ_mem).trans hf_ass.dvd
    have hspan_pr : (Ideal.span ({π} : Set R)).IsPrime :=
      (Ideal.span_singleton_prime hπ_pr.ne_zero).mpr hπ_pr
    have hspan_ne_bot : Ideal.span ({π} : Set R) ≠ ⊥ := by
      intro h; exact hπ_pr.ne_zero (by simpa [Ideal.span_singleton_eq_bot] using h)
    have hspan_ne_max : Ideal.span ({π} : Set R) ≠ maximalIdeal R := by
      intro hmax
      have hnot_field : ¬ IsField R := by
        intro hf
        have hdim : ringKrullDim R = 0 := ringKrullDim_eq_zero_of_isField hf
        rw [IsSmoothLocal2D.ringKrullDim_eq_two (R := R)] at hdim
        exact absurd hdim (by decide)
      have hprR : (maximalIdeal R).IsPrincipal := ⟨⟨π, hmax.symm⟩⟩
      have : IsDiscreteValuationRing R :=
        ((IsDiscreteValuationRing.TFAE R hnot_field).out 5 1).mp hprR
      have h1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
      rw [IsSmoothLocal2D.ringKrullDim_eq_two (R := R)] at h1
      exact absurd h1 (by decide)
    have hht : (Ideal.span ({π} : Set R)).height = 1 :=
      (IsSmoothLocal2D.height_eq_one_iff _).mpr ⟨hspan_ne_bot, hspan_ne_max⟩
    exact hunram (Ideal.span ({π} : Set R)) hht b (Ideal.mem_span_singleton.mpr hπ_dvd)
  let mB : Ideal B := (maximalIdeal R).map (algebraMap R B)
  have hmB_le : mB ≤ maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap]
    by_contra hnot
    have hunitB : IsUnit (algebraMap R B r) := IsLocalRing.notMem_maximalIdeal.mp hnot
    have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
    obtain ⟨uB, huB⟩ := hunitB
    have hinv_int : IsIntegral R ((uB⁻¹ : Bˣ) : B) := Algebra.IsIntegral.isIntegral _
    obtain ⟨p, hp_monic, hp_eval⟩ := hinv_int
    have hunitR : IsUnit r := by
      -- Multiply `p(r⁻¹) = 0` by `r^k` to express `1 = r * (...)` in `R`!
      have hdeg_pos : 1 ≤ p.natDegree := by
        by_contra h0
        have hd0 : p.natDegree = 0 := by omega
        have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hd0
        rw [hp1, Polynomial.eval₂_one] at hp_eval
        exact one_ne_zero hp_eval
      let c : R := -(∑ k ∈ Finset.range p.natDegree, p.coeff k * r ^ (p.natDegree - 1 - k))
      have hrc : r * c = 1 := by
        apply FaithfulSMul.algebraMap_injective R B
        have hmul := congr_arg (· * algebraMap R B r ^ p.natDegree) hp_eval
        rw [zero_mul, Polynomial.eval₂_eq_sum_range, Finset.sum_mul, Finset.sum_range_succ,
          hp_monic.coeff_natDegree, map_one, one_mul, ← mul_pow, ← huB, Units.inv_mul, one_pow] at hmul
        have hsum_eq : ∑ k ∈ Finset.range p.natDegree,
              algebraMap R B (p.coeff k) * ((uB⁻¹ : Bˣ) : B) ^ k * (uB : B) ^ p.natDegree =
            algebraMap R B (r * (-c)) := by
          simp only [c, neg_neg, map_mul, map_sum, map_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkle : k < p.natDegree := Finset.mem_range.mp hk
          have hpow : ((uB⁻¹ : Bˣ) : B) ^ k * (uB : B) ^ p.natDegree =
              algebraMap R B r * algebraMap R B r ^ (p.natDegree - 1 - k) := by
            have hexp : p.natDegree = k + (1 + (p.natDegree - 1 - k)) := by omega
            conv_lhs => rw [hexp]
            rw [pow_add, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul,
              pow_add, pow_one, huB]
          rw [mul_assoc, hpow]
          ring
        rw [hsum_eq, map_mul, map_neg, mul_neg] at hmul
        have h1 : algebraMap R B (r * c) = 1 := by
          rw [map_mul]; linear_combination -hmul
        simpa using h1
      exact isUnit_iff_exists_inv.mpr ⟨c, hrc⟩
    exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal r).mp hr)) hunitR
  have hmB_ne_top : mB ≠ ⊤ := fun htop =>
    (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (htop ▸ hmB_le))
  let Bbar := B ⧸ mB
  have : Nontrivial Bbar := Ideal.Quotient.nontrivial_iff.mpr hmB_ne_top
  have : IsLocalRing Bbar := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun q => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with hx | h1x
    · exact Or.inl (hx.map (Ideal.Quotient.mk mB))
    · exact Or.inr (by simpa using h1x.map (Ideal.Quotient.mk mB))
  let : Algebra (ResidueField R) Bbar :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp (le_refl mB))
  have : IsScalarTower R (ResidueField R) Bbar := .of_algebraMap_eq' rfl
  let eC : C ≃+* ResidueField R := RingEquiv.ofBijective (algebraMap C (ResidueField R))
    ⟨(algebraMap C (ResidueField R)).injective, hres⟩
  have hφ_ker_aux : ∀ x : B, (∀ i : Fin n, b.repr x i ∈ maximalIdeal R) ↔ x ∈ mB := by
    intro x
    constructor
    · intro hx
      rw [← b.sum_repr x]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right (b i) _ (Ideal.mem_map_of_mem _ (hx i))
    · intro hx
      have hx' : x ∈ (maximalIdeal R) • (⊤ : Submodule R B) := by
        rwa [Ideal.smul_top_eq_map]
      refine Submodule.smul_induction_on (p := fun y => ∀ i, b.repr y i ∈ maximalIdeal R) hx' ?_ ?_
      · intro r hr y _ i
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ hr
      · intro y₁ y₂ h₁ h₂ i
        rw [map_add, Finsupp.add_apply]
        exact add_mem (h₁ i) (h₂ i)
  let bbar : Basis (Fin n) (ResidueField R) Bbar := by
    let φ : Bbar →ₗ[ResidueField R] (Fin n → ResidueField R) :=
      { toFun := fun q => Quotient.liftOn' q (fun x i => residue R (b.repr x i)) (fun x₁ x₂ h => by
          have hsub : x₁ - x₂ ∈ mB := (Submodule.quotientRel_def mB).mp h
          funext i
          rw [← sub_eq_zero, ← map_sub, ← Finsupp.sub_apply, ← map_sub,
            IsLocalRing.residue_eq_zero_iff]
          exact (hφ_ker_aux (x₁ - x₂)).mpr hsub i)
        map_add' := fun q₁ q₂ => Quotient.inductionOn' q₁ fun x₁ => Quotient.inductionOn' q₂ fun x₂ => by
          funext i; change residue R (b.repr (x₁ + x₂) i) = residue R (b.repr x₁ i) + residue R (b.repr x₂ i)
          rw [map_add, Finsupp.add_apply, map_add]
        map_smul' := fun c q => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          have hsc : (Ideal.Quotient.mk (maximalIdeal R) r : ResidueField R) • Ideal.Quotient.mk mB x =
              Ideal.Quotient.mk mB (r • x) := by
            rw [Algebra.smul_def, Algebra.smul_def]
            change algebraMap (ResidueField R) Bbar (algebraMap R (ResidueField R) r) *
                algebraMap B Bbar x = algebraMap B Bbar (algebraMap R B r * x)
            rw [← IsScalarTower.algebraMap_apply R (ResidueField R) Bbar,
              IsScalarTower.algebraMap_apply R B Bbar, map_mul]
          change Quotient.liftOn' ((Ideal.Quotient.mk (maximalIdeal R) r : ResidueField R) • Ideal.Quotient.mk mB x) _ _ = _
          rw [hsc]
          funext i
          change residue R (b.repr (r • x) i) = residue R r * residue R (b.repr x i)
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      induction q using Quotient.inductionOn' with
      | h x =>
        change Ideal.Quotient.mk mB x = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hφ_ker_aux]
        intro i
        exact (IsLocalRing.residue_eq_zero_iff _).mp (congr_fun hq i)
    have hφ_surj : Function.Surjective φ := by
      intro f
      choose r hr using fun i => residue_surjective (f i)
      refine ⟨Ideal.Quotient.mk mB (∑ i, r i • b i), ?_⟩
      funext i
      change residue R ((Finsupp.lapply i : (Fin n →₀ R) →ₗ[R] R) (b.repr (∑ j, r j • b j))) = f i
      rw [map_sum, map_sum, Finset.sum_eq_single i]
      · simp [hr i]
      · intro j _ hji; simp [Finsupp.single_eq_of_ne hji.symm]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    exact Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  have hbbar_apply : ∀ i : Fin n, bbar i = Ideal.Quotient.mk mB (b i) := by
    intro i
    apply (bbar.repr).injective
    ext j
    simp only [Basis.repr_self, bbar, Basis.ofEquivFun_repr_apply]
    change Finsupp.single i (1 : ResidueField R) j = residue R (b.repr (b i) j)
    rw [Basis.repr_self]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Finsupp.single_eq_of_ne hji]
  have htr_red : ∀ x : B,
      Algebra.trace (ResidueField R) Bbar (Ideal.Quotient.mk mB x) =
        residue R (Algebra.trace R B x) := by
    intro x
    rw [Algebra.trace_eq_matrix_trace bbar, Algebra.trace_eq_matrix_trace b]
    simp only [Matrix.trace, Matrix.diag, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change bbar.repr (Ideal.Quotient.mk mB x * bbar i) i = residue R (b.repr (x * b i) i)
    rw [hbbar_apply i, ← map_mul]
    rfl
  have hdiscr_ne : Algebra.discr (ResidueField R) bbar ≠ 0 := by
    have heq : Algebra.discr (ResidueField R) bbar = residue R d := by
      simp only [Algebra.discr_def, d, Algebra.traceMatrix, Matrix.det_apply, Matrix.of_apply, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      change Algebra.trace (ResidueField R) Bbar (bbar (σ i) * bbar i) =
        residue R (Algebra.trace R B (b (σ i) * b i))
      rw [hbbar_apply, hbbar_apply, ← map_mul, htr_red]
    rw [heq]
    intro h0
    exact (mem_nonunits_iff.mp ((IsLocalRing.residue_eq_zero_iff d).mp h0)) hd_unit
  have : FiniteDimensional (ResidueField R) Bbar := Module.Finite.of_basis bbar
  have hmax_bot : maximalIdeal Bbar = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz_nilp : IsNilpotent z := by
      let f : ℕ → Submodule (ResidueField R) Bbar := fun k =>
        (Ideal.span ({z ^ k} : Set Bbar)).restrictScalars (ResidueField R)
      have hanti : ∀ k : ℕ, f (k + 1) ≤ f k := fun k x hx => by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
        exact Ideal.mem_span_singleton.mpr ⟨z * a, by rw [pow_succ]; ring⟩
      have hex : ∃ k : ℕ, Module.finrank (ResidueField R) (f (k + 1)) =
          Module.finrank (ResidueField R) (f k) := by
        by_contra hall
        push Not at hall
        have hdrop : ∀ k : ℕ, Module.finrank (ResidueField R) (f k) + k ≤
            Module.finrank (ResidueField R) (f 0) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hle : Module.finrank (ResidueField R) (f (k + 1)) ≤
                Module.finrank (ResidueField R) (f k) :=
              Submodule.finrank_mono (hanti k)
            have hne := hall k
            omega
        have := hdrop (Module.finrank (ResidueField R) (f 0) + 1)
        omega
      obtain ⟨k, hk⟩ := hex
      have heq : f (k + 1) = f k := Submodule.eq_of_le_of_finrank_eq (hanti k) hk
      have hmem : z ^ k ∈ f (k + 1) := by
        rw [heq]; exact Ideal.subset_span (Set.mem_singleton _)
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
      have hmul : z ^ k * (1 - z * w) = 0 := by
        calc z ^ k * (1 - z * w) = z ^ k - z ^ (k + 1) * w := by rw [pow_succ]; ring
          _ = 0 := sub_eq_zero.mpr hw
      have hunit : IsUnit (1 - z * w) := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        intro h1zw
        have hzw : z * w ∈ maximalIdeal Bbar := Ideal.mul_mem_right w _ hz
        have h1 : (1 : Bbar) ∈ maximalIdeal Bbar := by
          have : (1 : Bbar) = (1 - z * w) + z * w := by ring
          rw [this]; exact add_mem h1zw hzw
        exact (maximalIdeal.isMaximal Bbar).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      exact ⟨k, hunit.mul_left_eq_zero.mp hmul⟩
    have htr0 : ∀ i : Fin n, Algebra.trace (ResidueField R) Bbar (z * bbar i) = 0 := by
      intro i
      have hnilp_i : IsNilpotent (z * bbar i) := Commute.isNilpotent_mul_right (Commute.all z _) hz_nilp
      exact isNilpotent_iff_eq_zero.mp (Algebra.isNilpotent_trace_of_isNilpotent hnilp_i)
    have hmulVec0 : (Algebra.traceMatrix (ResidueField R) bbar).mulVec (fun j => bbar.repr z j) = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hsum : ∑ j : Fin n, Algebra.traceMatrix (ResidueField R) bbar i j * bbar.repr z j =
          Algebra.trace (ResidueField R) Bbar (z * bbar i) := by
        conv_rhs => rw [← bbar.sum_repr z, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, mul_comm (bbar.repr z j)]
        change Algebra.trace (ResidueField R) Bbar (bbar i * bbar j) * bbar.repr z j =
          Algebra.trace (ResidueField R) Bbar (bbar j * bbar i) * bbar.repr z j
        rw [mul_comm (bbar i)]
      rw [hsum, htr0 i]
    have hdet_u : IsUnit (Algebra.traceMatrix (ResidueField R) bbar).det :=
      IsUnit.mk0 _ hdiscr_ne
    have hrepr0 : (fun j => bbar.repr z j) = 0 := by
      have hmul := congr_arg ((Algebra.traceMatrix (ResidueField R) bbar)⁻¹.mulVec) hmulVec0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact hmul
    rw [← bbar.sum_repr z]
    exact Finset.sum_eq_zero fun j _ => by rw [congr_fun hrepr0 j, Pi.zero_apply, zero_smul]
  let : Field Bbar := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax_bot).toField
  have hfin1 : Module.finrank (ResidueField R) Bbar = 1 := by
    have hsurj_C : Function.Surjective (algebraMap (ResidueField R) Bbar) := by
      intro x
      have hint_res : IsIntegral (ResidueField R) x := Algebra.IsIntegral.isIntegral x
      have halgC : (algebraMap (ResidueField R) Bbar).comp eC.toRingHom = algebraMap C Bbar := by
        ext c
        change algebraMap (ResidueField R) Bbar (algebraMap R (ResidueField R) (algebraMap C R c)) =
          algebraMap B Bbar (algebraMap C B c)
        rw [← IsScalarTower.algebraMap_apply R (ResidueField R) Bbar,
          IsScalarTower.algebraMap_apply R B Bbar, ← IsScalarTower.algebraMap_apply C R B]
      have hint_C : IsIntegral C x := by
        obtain ⟨p, hp_monic, hp_eval⟩ := hint_res
        refine ⟨p.map eC.symm.toRingHom, hp_monic.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap C Bbar).comp eC.symm.toRingHom = algebraMap (ResidueField R) Bbar := by
          rw [← halgC, RingHom.comp_assoc, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
            RingEquiv.comp_symm, RingHom.comp_id]
        rw [hcomp]
        exact hp_eval
      have hdeg1 : (minpoly C x).degree = 1 :=
        IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint_C)
      have haeval : Polynomial.aeval x (minpoly C x) = 0 := minpoly.aeval C x
      rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg1, (minpoly.monic hint_C).leadingCoeff,
        map_one, one_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
        add_eq_zero_iff_eq_neg] at haeval
      exact ⟨eC (-(minpoly C x).coeff 0), by
        have h := RingHom.congr_fun halgC (-(minpoly C x).coeff 0)
        simpa [map_neg, ← haeval] using h⟩
    have hle : Module.finrank (ResidueField R) Bbar ≤ Module.finrank (ResidueField R) (ResidueField R) := by
      have h := LinearMap.finrank_range_add_finrank_ker (Algebra.linearMap (ResidueField R) Bbar)
      rw [LinearMap.range_eq_top.mpr hsurj_C, finrank_top] at h
      omega
    have hpos : 1 ≤ Module.finrank (ResidueField R) Bbar := Module.finrank_pos
    rw [Module.finrank_self] at hle
    omega
  have hn1 : n = 1 := by
    have hcard := Module.finrank_eq_card_basis bbar
    rw [Fintype.card_fin, hfin1] at hcard
    exact hcard.symm
  let i₀ : Fin n := ⟨0, by omega⟩
  have hall : ∀ i : Fin n, i = i₀ := fun i => Fin.ext (by omega)
  have huniq : (Finset.univ : Finset (Fin n)) = {i₀} := by ext i; simp [hall i]
  have h1_repr : (1 : B) = b.repr 1 i₀ • b i₀ := by
    have h := b.sum_repr 1
    rw [huniq, Finset.sum_singleton] at h
    exact h.symm
  have hc_unit : IsUnit (b.repr 1 i₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hcm
    have h1_mB : (1 : B) ∈ mB := by
      rw [h1_repr, Algebra.smul_def]
      exact Ideal.mul_mem_right (b i₀) _ (Ideal.mem_map_of_mem _ hcm)
    exact hmB_ne_top (Ideal.eq_top_of_isUnit_mem mB h1_mB isUnit_one)
  refine ⟨FaithfulSMul.algebraMap_injective R B, fun x => ?_⟩
  have hx_repr : x = b.repr x i₀ • b i₀ := by
    have h := b.sum_repr x
    rw [huniq, Finset.sum_singleton] at h
    exact h.symm
  obtain ⟨u_c, hu_c⟩ := hc_unit
  refine ⟨b.repr x i₀ * (u_c⁻¹ : Rˣ), ?_⟩
  have hbi0 : b i₀ = ((u_c⁻¹ : Rˣ) : R) • (1 : B) := by
    calc b i₀ = ((u_c⁻¹ : Rˣ) : R) • ((u_c : R) • b i₀) := by rw [smul_smul]; simp
      _ = ((u_c⁻¹ : Rˣ) : R) • (1 : B) := by rw [hu_c, ← h1_repr]
  have hx_eq : x = (b.repr x i₀ * (u_c⁻¹ : Rˣ)) • (1 : B) := by
    calc x = b.repr x i₀ • b i₀ := hx_repr
      _ = b.repr x i₀ • (((u_c⁻¹ : Rˣ) : R) • (1 : B)) := by rw [hbi0]
      _ = (b.repr x i₀ * (u_c⁻¹ : Rˣ)) • (1 : B) := by rw [smul_smul]
  rw [Algebra.smul_def, mul_one] at hx_eq
  exact hx_eq.symm

end ZariskiNagataPurity

/-! ## Section 4: Polynomial 2D Smoothness, Local Intersection Lengths, Normalization Length Formula, and Completion Descent -/

section LocalIntersectionLength

/-- Any generating pair `(u, v)` of the maximal ideal of a 2D smooth local ring is automatically
a regular system of parameters: `u ≠ 0`, `u` is prime, `v ∉ (u)`, and `R / (u)` is a DVR. -/
theorem IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
    {R : Type*} [CommRing R] [IsSmoothLocal2D R] {u v : R}
    (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R)) :
    u ≠ 0 ∧ Prime u ∧ v ∉ Ideal.span ({u} : Set R) ∧
      ∃ (_ : IsDomain (R ⧸ Ideal.span ({u} : Set R))),
        IsDiscreteValuationRing (R ⧸ Ideal.span ({u} : Set R)) := by
  have hsf2 : (maximalIdeal R).spanFinrank = 2 := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [IsSmoothLocal2D.ringKrullDim_eq_two (R := R)] at h
    exact_mod_cast h
  have hu_not_sq : u ∉ maximalIdeal R ^ 2 := by
    intro hu_sq
    have hle : maximalIdeal R ≤ Ideal.span ({v} : Set R) ⊔ maximalIdeal R • maximalIdeal R := by
      conv_lhs => rw [hmax]
      rw [Ideal.span_le]
      rintro x (hx | hx)
      · rw [hx]; exact Submodule.mem_sup_right (by simpa [pow_two, smul_eq_mul] using hu_sq)
      · rw [hx]; exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton v))
    have hnak : maximalIdeal R ≤ Ideal.span ({v} : Set R) :=
      Submodule.le_of_le_smul_of_le_jacobson ((maximalIdeal R).fg_of_isNoetherianRing)
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge hle
    have hspan_v : maximalIdeal R = Ideal.span ({v} : Set R) :=
      le_antisymm hnak (by rw [hmax]; exact Ideal.span_mono (by simp))
    have hsf1 : (maximalIdeal R).spanFinrank ≤ 1 := by
      rw [hspan_v]
      calc (Ideal.span ({v} : Set R)).spanFinrank
          ≤ ({v} : Set R).ncard := Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton v)
        _ = 1 := Set.ncard_singleton v
    omega
  have hu0 : u ≠ 0 := fun h0 => hu_not_sq (h0 ▸ zero_mem _)
  have hu_max : u ∈ maximalIdeal R := by rw [hmax]; exact Ideal.subset_span (by simp)
  have hu_irr : Irreducible u := by
    refine ⟨mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal u).mp hu_max), ?_⟩
    intro a b hab
    by_contra hneither
    push Not at hneither
    have ha : a ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr hneither.1)
    have hb : b ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal b).mpr (mem_nonunits_iff.mpr hneither.2)
    have : u ∈ maximalIdeal R ^ 2 := by
      rw [hab, pow_two]; exact Ideal.mul_mem_mul ha hb
    exact hu_not_sq this
  have : UniqueFactorizationMonoid R := IsSmoothLocal2D.ufd_of_smoothLocal2D
  have hu_prime : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.mp hu_irr
  have hspan_prime : (Ideal.span ({u} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime hu0).mpr hu_prime
  have hdom : IsDomain (R ⧸ Ideal.span ({u} : Set R)) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hspan_prime
  have hv_not : v ∉ Ideal.span ({u} : Set R) := by
    intro hv
    have hspan_u : maximalIdeal R = Ideal.span ({u} : Set R) := by
      apply le_antisymm
      · rw [hmax, Ideal.span_le]
        rintro x (hx | hx)
        · rw [hx]; exact Ideal.subset_span (Set.mem_singleton u)
        · rw [hx]; exact hv
      · rw [hmax]; exact Ideal.span_mono (by simp)
    have hsf1 : (maximalIdeal R).spanFinrank ≤ 1 := by
      rw [hspan_u]
      calc (Ideal.span ({u} : Set R)).spanFinrank
          ≤ ({u} : Set R).ncard := Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton u)
        _ = 1 := Set.ncard_singleton u
    omega
  have : IsLocalRing (R ⧸ Ideal.span ({u} : Set R)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span ({u} : Set R))) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (R ⧸ Ideal.span ({u} : Set R)) := isNoetherianRing_of_surjective R _ _ Ideal.Quotient.mk_surjective
  have hmaxQ : maximalIdeal (R ⧸ Ideal.span ({u} : Set R)) =
      Ideal.span ({Ideal.Quotient.mk (Ideal.span ({u} : Set R)) v} : Set _) := by
    apply le_antisymm
    · intro q hq
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hx_max : x ∈ maximalIdeal R := by
        by_contra hnot
        have hx_unit : IsUnit x := IsLocalRing.notMem_maximalIdeal.mp hnot
        exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hq))
          (hx_unit.map (Ideal.Quotient.mk (Ideal.span ({u} : Set R))))
      rw [hmax, Ideal.mem_span_pair] at hx_max
      obtain ⟨a, b, hab⟩ := hx_max
      rw [Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk _ b, ?_⟩
      have hu_mk : Ideal.Quotient.mk (Ideal.span ({u} : Set R)) u = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton u))
      rw [← hab, map_add, map_mul, map_mul, hu_mk, mul_zero, zero_add, mul_comm]
    · rw [Ideal.span_singleton_le_iff_mem]
      have hv_max : v ∈ maximalIdeal R := by rw [hmax]; exact Ideal.subset_span (by simp)
      by_contra hnot
      have hunitQ : IsUnit (Ideal.Quotient.mk (Ideal.span ({u} : Set R)) v) :=
        IsLocalRing.notMem_maximalIdeal.mp hnot
      obtain ⟨wQ, hwQ⟩ := isUnit_iff_exists_inv.mp hunitQ
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective wQ
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({u} : Set R))),
        Ideal.Quotient.eq] at hwQ
      have hsub : v * w - 1 ∈ maximalIdeal R :=
        (by rw [hmax]; exact Ideal.span_mono (by simp) : Ideal.span ({u} : Set R) ≤ maximalIdeal R) hwQ
      have h1 : (1 : R) ∈ maximalIdeal R := by
        have : (1 : R) = v * w - (v * w - 1) := by ring
        rw [this]; exact sub_mem (Ideal.mul_mem_right w _ hv_max) hsub
      exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hnot_field : ¬ IsField (R ⧸ Ideal.span ({u} : Set R)) := by
    intro hf
    have hbot : maximalIdeal (R ⧸ Ideal.span ({u} : Set R)) = ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
    have hv_zero : Ideal.Quotient.mk (Ideal.span ({u} : Set R)) v = 0 := by
      have : Ideal.Quotient.mk (Ideal.span ({u} : Set R)) v ∈ maximalIdeal (R ⧸ Ideal.span ({u} : Set R)) := by
        rw [hmaxQ]; exact Ideal.subset_span (Set.mem_singleton _)
      rwa [hbot, Ideal.mem_bot] at this
    exact hv_not (Ideal.Quotient.eq_zero_iff_mem.mp hv_zero)
  have hprQ : (maximalIdeal (R ⧸ Ideal.span ({u} : Set R))).IsPrincipal := ⟨⟨Ideal.Quotient.mk _ v, hmaxQ⟩⟩
  have hdvr : IsDiscreteValuationRing (R ⧸ Ideal.span ({u} : Set R)) :=
    ((IsDiscreteValuationRing.TFAE _ hnot_field).out 5 1).mp hprQ
  exact ⟨hu0, hu_prime, hv_not, hdom, hdvr⟩

/-- **Regularity Descent from Adic Completion**:
If `R` is a Noetherian local domain whose `m`-adic completion `R^` is a 2D smooth local ring,
then `R` itself is a 2D smooth local ring! -/
theorem isSmoothLocal2D_of_adicCompletion
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    (hhat : IsSmoothLocal2D (AdicCompletion (maximalIdeal R) R)) :
    IsSmoothLocal2D R := by
  classical
  let Rhat := AdicCompletion (maximalIdeal R) R
  have hsfR : (maximalIdeal R).spanFinrank = 2 := by
    rw [← AdicCompletion.spanFinrank_maximalIdeal_eq (R := R)]
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := Rhat)
    rw [IsSmoothLocal2D.ringKrullDim_eq_two (R := Rhat)] at h
    exact_mod_cast h
  obtain ⟨s, hs_card, hs_span⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank ((maximalIdeal R).fg_of_isNoetherianRing)
  rw [hsfR] at hs_card
  obtain ⟨u, v, _, hs_eq⟩ := Finset.card_eq_two.mp hs_card
  have hmaxR : maximalIdeal R = Ideal.span ({u, v} : Set R) := by
    rw [hs_eq] at hs_span
    simpa [Finset.coe_pair] using hs_span.symm
  have hmaxHat : maximalIdeal Rhat = Ideal.span ({algebraMap R Rhat u, algebraMap R Rhat v} : Set Rhat) := by
    have h1 := congr_arg (Ideal.map (algebraMap R Rhat)) hmaxR
    rw [← AdicCompletion.maximalIdeal_eq_map (R := R)] at h1
    rw [h1, Ideal.map_span]
    simp
  obtain ⟨huhat0, huhat_prime, hvhat_not, _, _⟩ :=
    IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxHat
  have hu0 : u ≠ 0 := fun h0 => huhat0 (by rw [h0, map_zero])
  have : Module.Flat R Rhat := AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
  have : Module.FaithfullyFlat R Rhat := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hmap_u : (Ideal.span ({u} : Set R)).map (algebraMap R Rhat) =
      Ideal.span ({algebraMap R Rhat u} : Set Rhat) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hcomap_u : (Ideal.span ({algebraMap R Rhat u} : Set Rhat)).comap (algebraMap R Rhat) =
      Ideal.span ({u} : Set R) := by
    rw [← hmap_u, Ideal.comap_map_eq_self_of_faithfullyFlat]
  have hspan_hat_prime : (Ideal.span ({algebraMap R Rhat u} : Set Rhat)).IsPrime :=
    (Ideal.span_singleton_prime huhat0).mpr huhat_prime
  have hspan_u_prime : (Ideal.span ({u} : Set R)).IsPrime := by
    rw [← hcomap_u]
    exact Ideal.IsPrime.comap (algebraMap R Rhat)
  have hdom : IsDomain (R ⧸ Ideal.span ({u} : Set R)) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hspan_u_prime
  have hv_not : v ∉ Ideal.span ({u} : Set R) := fun hv =>
    hvhat_not (by rw [← hcomap_u, Ideal.mem_comap] at hv; exact hv)
  have : IsLocalRing (R ⧸ Ideal.span ({u} : Set R)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span ({u} : Set R))) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (R ⧸ Ideal.span ({u} : Set R)) :=
    isNoetherianRing_of_surjective R _ _ Ideal.Quotient.mk_surjective
  have hmaxQ : maximalIdeal (R ⧸ Ideal.span ({u} : Set R)) =
      Ideal.span ({Ideal.Quotient.mk (Ideal.span ({u} : Set R)) v} : Set _) := by
    apply le_antisymm
    · intro q hq
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hx_max : x ∈ maximalIdeal R := by
        by_contra hnot
        exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hq))
          ((IsLocalRing.notMem_maximalIdeal.mp hnot).map (Ideal.Quotient.mk _))
      rw [hmaxR, Ideal.mem_span_pair] at hx_max
      obtain ⟨a, b, hab⟩ := hx_max
      rw [Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk _ b, ?_⟩
      have hu_mk : Ideal.Quotient.mk (Ideal.span ({u} : Set R)) u = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton u))
      rw [← hab, map_add, map_mul, map_mul, hu_mk, mul_zero, zero_add, mul_comm]
    · rw [Ideal.span_singleton_le_iff_mem]
      have hv_max : v ∈ maximalIdeal R := by rw [hmaxR]; exact Ideal.subset_span (by simp)
      by_contra hnot
      obtain ⟨wQ, hwQ⟩ := isUnit_iff_exists_inv.mp (IsLocalRing.notMem_maximalIdeal.mp hnot)
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective wQ
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({u} : Set R))),
        Ideal.Quotient.eq] at hwQ
      have hsub : v * w - 1 ∈ maximalIdeal R :=
        (by rw [hmaxR]; exact Ideal.span_mono (by simp) : Ideal.span ({u} : Set R) ≤ maximalIdeal R) hwQ
      have h1 : (1 : R) ∈ maximalIdeal R := by
        have : (1 : R) = v * w - (v * w - 1) := by ring
        rw [this]; exact sub_mem (Ideal.mul_mem_right w _ hv_max) hsub
      exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hnot_field : ¬ IsField (R ⧸ Ideal.span ({u} : Set R)) := by
    intro hf
    have hbot : maximalIdeal (R ⧸ Ideal.span ({u} : Set R)) = ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
    have hv_zero : Ideal.Quotient.mk (Ideal.span ({u} : Set R)) v = 0 := by
      have : Ideal.Quotient.mk (Ideal.span ({u} : Set R)) v ∈ maximalIdeal (R ⧸ Ideal.span ({u} : Set R)) := by
        rw [hmaxQ]; exact Ideal.subset_span (Set.mem_singleton _)
      rwa [hbot, Ideal.mem_bot] at this
    exact hv_not (Ideal.Quotient.eq_zero_iff_mem.mp hv_zero)
  have hprQ : (maximalIdeal (R ⧸ Ideal.span ({u} : Set R))).IsPrincipal := ⟨⟨Ideal.Quotient.mk _ v, hmaxQ⟩⟩
  have hdvr : IsDiscreteValuationRing (R ⧸ Ideal.span ({u} : Set R)) :=
    ((IsDiscreteValuationRing.TFAE _ hnot_field).out 5 1).mp hprQ
  exact ⟨⟨u, v, hu0, hmaxR, hdom, hdvr⟩⟩

/-- **Completion Invariance of Quotient Length**:
For any Noetherian local ring `R` and any ideal `I : Ideal R`,
`ℓ_{R^}(R^ / I R^) = ℓ_R(R / I)`. -/
theorem length_adicCompletion_quotient
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R) :
    Module.length (AdicCompletion (maximalIdeal R) R)
        (AdicCompletion (maximalIdeal R) R ⧸ I.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) =
      Module.length R (R ⧸ I) := by
  let Rhat := AdicCompletion (maximalIdeal R) R
  have : Module.Flat R Rhat := AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
  have heq := IsLocalRing.length_baseChange R Rhat (R ⧸ I)
  have h1 : Module.length Rhat (Rhat ⧸ (maximalIdeal R).map (algebraMap R Rhat)) = 1 := by
    rw [← AdicCompletion.maximalIdeal_eq_map (R := R)]
    change Module.length Rhat (ResidueField Rhat) = 1
    rw [Module.length_eq_one_iff]
    rw [isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
      (S := ResidueField Rhat) Ideal.Quotient.mk_surjective]
    exact instIsSimpleModule _
  rw [h1, mul_one] at heq
  rw [← heq]
  exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Rhat I).toLinearEquiv.length_eq

/-- The maximal ideal `(X - a, Y - b)` of `C[X][Y]`. -/
noncomputable def polyPointIdeal (C : Type*) [Field C] (a b : C) :
    Ideal (Polynomial (Polynomial C)) :=
  Ideal.span ({Polynomial.C (Polynomial.X - Polynomial.C a),
    Polynomial.X - Polynomial.C (Polynomial.C b)} : Set _)

lemma polyPointIdeal_isMaximal (C : Type*) [Field C] (a b : C) :
    (polyPointIdeal C a b).IsMaximal := by
  let R₀ := Polynomial (Polynomial C)
  let u₀ : R₀ := Polynomial.C (Polynomial.X - Polynomial.C a)
  let v₀ : R₀ := Polynomial.X - Polynomial.C (Polynomial.C b)
  let ψ : R₀ →+* Polynomial C := Polynomial.mapRingHom (Polynomial.evalRingHom a)
  let ev : R₀ →+* C := (Polynomial.evalRingHom b).comp ψ
  have hψ_surj : Function.Surjective ψ := fun g =>
    ⟨g.map Polynomial.C, by
      ext n
      change (Polynomial.map (Polynomial.evalRingHom a) (Polynomial.map Polynomial.C g)).coeff n = g.coeff n
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      simp⟩
  have hev_surj : Function.Surjective ev := fun c =>
    ⟨Polynomial.C (Polynomial.C c), by
      change Polynomial.eval b (Polynomial.map (Polynomial.evalRingHom a) (Polynomial.C (Polynomial.C c))) = c
      rw [Polynomial.map_C]
      simp⟩
  have hker_ψ : RingHom.ker ψ = Ideal.span ({u₀} : Set R₀) := by
    ext f
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton, u₀]
    constructor
    · intro hf0
      have hcoeff : ∀ n : ℕ, (Polynomial.X - Polynomial.C a) ∣ f.coeff n := fun n => by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have h1 : (Polynomial.map (Polynomial.evalRingHom a) f).coeff n = 0 :=
          congr_arg (fun p : Polynomial C => p.coeff n) hf0
        rwa [Polynomial.coeff_map] at h1
      choose q hq using hcoeff
      let g : R₀ := ∑ n ∈ f.support, Polynomial.monomial n (q n)
      refine ⟨g, ?_⟩
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro n
      change f.coeff n = (Polynomial.C (Polynomial.X - Polynomial.C a) * g).coeff n
      rw [Polynomial.coeff_C_mul]
      change f.coeff n = (Polynomial.X - Polynomial.C a) *
        (Polynomial.lcoeff (Polynomial C) n) (∑ k ∈ f.support, Polynomial.monomial k (q k))
      rw [map_sum]
      by_cases hn : n ∈ f.support
      · rw [Finset.sum_eq_single n]
        · simp [hq n]
        · intro k _ hkn; simp [Polynomial.coeff_monomial, hkn]
        · intro hnot; exact absurd hn hnot
      · have hfn0 : f.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        rw [Finset.sum_eq_zero]
        · simp [hfn0]
        · intro k hk
          have hkn : k ≠ n := fun h => hn (h ▸ hk)
          simp [Polynomial.coeff_monomial, hkn]
    · rintro ⟨g, rfl⟩
      rw [map_mul]
      have huψ : ψ (Polynomial.C (Polynomial.X - Polynomial.C a)) = 0 := by
        change Polynomial.map (Polynomial.evalRingHom a) (Polynomial.C (Polynomial.X - Polynomial.C a)) = 0
        rw [Polynomial.map_C]
        simp
      rw [huψ, zero_mul]
  have hker_ev : RingHom.ker ev = polyPointIdeal C a b := by
    ext f
    simp only [RingHom.mem_ker, polyPointIdeal]
    constructor
    · intro hf0
      have hv_dvd : (Polynomial.X - Polynomial.C b) ∣ ψ f := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        exact hf0
      obtain ⟨q₁, hq₁⟩ := hv_dvd
      obtain ⟨q, hq⟩ := hψ_surj q₁
      have hsub_ker : f - v₀ * q ∈ RingHom.ker ψ := by
        rw [RingHom.mem_ker, map_sub, map_mul, hq, hq₁]
        have hvψ : ψ v₀ = Polynomial.X - Polynomial.C b := by
          change Polynomial.map (Polynomial.evalRingHom a) (Polynomial.X - Polynomial.C (Polynomial.C b)) = _
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          simp
        rw [hvψ, sub_self]
      rw [hker_ψ] at hsub_ker
      have hf_eq : f = (f - v₀ * q) + v₀ * q := by ring
      rw [hf_eq]
      exact add_mem
        (Ideal.span_mono (by simp : ({u₀} : Set R₀) ⊆ {u₀, v₀}) hsub_ker)
        (Ideal.mul_mem_right q _ (Ideal.subset_span (by simp [v₀])))
    · intro hm
      have hle : Ideal.span ({u₀, v₀} : Set R₀) ≤ RingHom.ker ev := by
        rw [Ideal.span_le]
        rintro x (hx | hx)
        · rw [hx]
          change Polynomial.eval b (Polynomial.map (Polynomial.evalRingHom a)
            (Polynomial.C (Polynomial.X - Polynomial.C a))) = 0
          rw [Polynomial.map_C]; simp
        · rw [hx]
          change Polynomial.eval b (Polynomial.map (Polynomial.evalRingHom a)
            (Polynomial.X - Polynomial.C (Polynomial.C b))) = 0
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; simp
      exact hle hm
  rw [← hker_ev]
  exact RingHom.ker_isMaximal_of_surjective ev hev_surj

instance polyPointIdeal_isPrime (C : Type*) [Field C] (a b : C) :
    (polyPointIdeal C a b).IsPrime :=
  (polyPointIdeal_isMaximal C a b).isPrime

/-- The localization of `C[X][Y]` at any closed point `(a, b)` is a 2D smooth local ring. -/
instance isSmoothLocal2D_poly_at_point (C : Type*) [Field C] (a b : C) :
    IsSmoothLocal2D (Localization.AtPrime (polyPointIdeal C a b)) := by
  let R₀ := Polynomial (Polynomial C)
  let u₀ : R₀ := Polynomial.C (Polynomial.X - Polynomial.C a)
  let v₀ : R₀ := Polynomial.X - Polynomial.C (Polynomial.C b)
  let ψ : R₀ →+* Polynomial C := Polynomial.mapRingHom (Polynomial.evalRingHom a)
  let ev : R₀ →+* C := (Polynomial.evalRingHom b).comp ψ
  have hψ_surj : Function.Surjective ψ := fun g =>
    ⟨g.map Polynomial.C, by
      ext n
      change (Polynomial.map (Polynomial.evalRingHom a) (Polynomial.map Polynomial.C g)).coeff n = g.coeff n
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      simp⟩
  have hker_ψ : RingHom.ker ψ = Ideal.span ({u₀} : Set R₀) := by
    ext f
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton, u₀]
    constructor
    · intro hf0
      have hcoeff : ∀ n : ℕ, (Polynomial.X - Polynomial.C a) ∣ f.coeff n := fun n => by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have h1 : (Polynomial.map (Polynomial.evalRingHom a) f).coeff n = 0 :=
          congr_arg (fun p : Polynomial C => p.coeff n) hf0
        rwa [Polynomial.coeff_map] at h1
      choose q hq using hcoeff
      let g : R₀ := ∑ n ∈ f.support, Polynomial.monomial n (q n)
      refine ⟨g, ?_⟩
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro n
      change f.coeff n = (Polynomial.C (Polynomial.X - Polynomial.C a) * g).coeff n
      rw [Polynomial.coeff_C_mul]
      change f.coeff n = (Polynomial.X - Polynomial.C a) *
        (Polynomial.lcoeff (Polynomial C) n) (∑ k ∈ f.support, Polynomial.monomial k (q k))
      rw [map_sum]
      by_cases hn : n ∈ f.support
      · rw [Finset.sum_eq_single n]
        · simp [hq n]
        · intro k _ hkn; simp [Polynomial.coeff_monomial, hkn]
        · intro hnot; exact absurd hn hnot
      · have hfn0 : f.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        rw [Finset.sum_eq_zero]
        · simp [hfn0]
        · intro k hk
          have hkn : k ≠ n := fun h => hn (h ▸ hk)
          simp [Polynomial.coeff_monomial, hkn]
    · rintro ⟨g, rfl⟩
      rw [map_mul]
      have huψ : ψ (Polynomial.C (Polynomial.X - Polynomial.C a)) = 0 := by
        change Polynomial.map (Polynomial.evalRingHom a) (Polynomial.C (Polynomial.X - Polynomial.C a)) = 0
        rw [Polynomial.map_C]
        simp
      rw [huψ, zero_mul]
  have hker_ev : RingHom.ker ev = polyPointIdeal C a b := by
    ext f
    simp only [RingHom.mem_ker, polyPointIdeal]
    constructor
    · intro hf0
      have hv_dvd : (Polynomial.X - Polynomial.C b) ∣ ψ f := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        exact hf0
      obtain ⟨q₁, hq₁⟩ := hv_dvd
      obtain ⟨q, hq⟩ := hψ_surj q₁
      have hsub_ker : f - v₀ * q ∈ RingHom.ker ψ := by
        rw [RingHom.mem_ker, map_sub, map_mul, hq, hq₁]
        have hvψ : ψ v₀ = Polynomial.X - Polynomial.C b := by
          change Polynomial.map (Polynomial.evalRingHom a) (Polynomial.X - Polynomial.C (Polynomial.C b)) = _
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          simp
        rw [hvψ, sub_self]
      rw [hker_ψ] at hsub_ker
      have hf_eq : f = (f - v₀ * q) + v₀ * q := by ring
      rw [hf_eq]
      exact add_mem
        (Ideal.span_mono (by simp : ({u₀} : Set R₀) ⊆ {u₀, v₀}) hsub_ker)
        (Ideal.mul_mem_right q _ (Ideal.subset_span (by simp [v₀])))
    · intro hm
      have hle : Ideal.span ({u₀, v₀} : Set R₀) ≤ RingHom.ker ev := by
        rw [Ideal.span_le]
        rintro x (hx | hx)
        · rw [hx]
          change Polynomial.eval b (Polynomial.map (Polynomial.evalRingHom a)
            (Polynomial.C (Polynomial.X - Polynomial.C a))) = 0
          rw [Polynomial.map_C]; simp
        · rw [hx]
          change Polynomial.eval b (Polynomial.map (Polynomial.evalRingHom a)
            (Polynomial.X - Polynomial.C (Polynomial.C b))) = 0
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; simp
      exact hle hm
  let pb : Ideal (Polynomial C) := Ideal.span ({Polynomial.X - Polynomial.C b} : Set (Polynomial C))
  have hpb_ker : RingHom.ker (Polynomial.evalRingHom b) = pb := by
    ext g
    simp [pb, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  have hpb_max : pb.IsMaximal := by
    rw [← hpb_ker]
    exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Polynomial.C c, by simp⟩)
  have : pb.IsPrime := hpb_max.isPrime
  have hpb_ne_bot : pb ≠ ⊥ := fun hbot => by
    have : Polynomial.X - Polynomial.C b = 0 := by
      have hmem : Polynomial.X - Polynomial.C b ∈ pb := Ideal.subset_span (Set.mem_singleton _)
      rwa [hbot, Ideal.mem_bot] at hmem
    have hdeg := congr_arg Polynomial.natDegree this
    simp at hdeg
  let Rb := Localization.AtPrime pb
  have : IsDiscreteValuationRing Rb := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (Polynomial C) hpb_ne_bot Rb
  have hcomap_pb : pb.comap ψ = polyPointIdeal C a b := by
    rw [← hker_ev, ← hpb_ker]
    rfl
  let φ : Localization.AtPrime (polyPointIdeal C a b) →+* Rb :=
    IsLocalization.map Rb ψ (show (polyPointIdeal C a b).primeCompl ≤ pb.primeCompl.comap ψ from
      fun s hs => by
        rw [Submonoid.mem_comap]
        change ψ s ∉ pb
        rwa [← Ideal.mem_comap, hcomap_pb])
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨⟨g, ⟨t, ht⟩⟩, hy⟩ := IsLocalization.surj pb.primeCompl y
    obtain ⟨f, rfl⟩ := hψ_surj g
    obtain ⟨s, rfl⟩ := hψ_surj t
    have hs : s ∈ (polyPointIdeal C a b).primeCompl := by
      change s ∉ polyPointIdeal C a b
      rw [← hcomap_pb, Ideal.mem_comap]
      exact ht
    refine ⟨IsLocalization.mk' (Localization.AtPrime (polyPointIdeal C a b)) f ⟨s, hs⟩, ?_⟩
    apply mul_right_cancel₀
      ((map_ne_zero_iff _ (IsLocalization.injective Rb pb.primeCompl_le_nonZeroDivisors)).mpr
        (nonZeroDivisors.ne_zero (pb.primeCompl_le_nonZeroDivisors ht)))
    rw [hy]
    have hspec := congr_arg φ (IsLocalization.mk'_spec (Localization.AtPrime (polyPointIdeal C a b)) f ⟨s, hs⟩)
    rw [map_mul, IsLocalization.map_eq, IsLocalization.map_eq] at hspec
    exact hspec
  have hker_φ : RingHom.ker φ =
      Ideal.span ({algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) u₀} : Set _) := by
    ext x
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
    obtain ⟨⟨f, s⟩, hx⟩ := IsLocalization.surj (polyPointIdeal C a b).primeCompl x
    have hmul_eq : x * algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) s.1 =
        algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) f := hx
    have hs_unit : IsUnit (algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) s.1) :=
      IsLocalization.map_units (Localization.AtPrime (polyPointIdeal C a b)) s
    have hs_ne0 : algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) s.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime (polyPointIdeal C a b))
        (polyPointIdeal C a b).primeCompl_le_nonZeroDivisors)).mpr
        (nonZeroDivisors.ne_zero ((polyPointIdeal C a b).primeCompl_le_nonZeroDivisors s.2))
    constructor
    · intro hφ0
      have hψf0 : algebraMap (Polynomial C) Rb (ψ f) = 0 := by
        have h := congr_arg φ hmul_eq
        rw [map_mul, hφ0, zero_mul] at h
        simpa [φ, IsLocalization.map_eq] using h.symm
      have hψf : ψ f = 0 :=
        (map_eq_zero_iff _ (IsLocalization.injective Rb pb.primeCompl_le_nonZeroDivisors)).mp hψf0
      have hf_in : f ∈ Ideal.span ({u₀} : Set R₀) := by rwa [← hker_ψ]
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf_in
      obtain ⟨us, hus⟩ := hs_unit
      refine ⟨algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) q *
        ((us⁻¹ : (Localization.AtPrime (polyPointIdeal C a b))ˣ) : _), ?_⟩
      apply mul_right_cancel₀ hs_ne0
      calc x * algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) s.1
          = algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) (u₀ * q) := hmul_eq
        _ = algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) u₀ *
            (algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) q *
              ((us⁻¹ : (Localization.AtPrime (polyPointIdeal C a b))ˣ) : _)) *
            algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) s.1 := by
            rw [map_mul, ← hus]; ring_nf; rw [mul_assoc, Units.inv_mul, mul_one]
    · rintro ⟨q, rfl⟩
      rw [map_mul]
      have hu0_map : φ (algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) u₀) = 0 := by
        rw [IsLocalization.map_eq]
        have : ψ u₀ = 0 := by
          change Polynomial.map (Polynomial.evalRingHom a) (Polynomial.C (Polynomial.X - Polynomial.C a)) = 0
          rw [Polynomial.map_C]; simp
        rw [this, map_zero]
      rw [hu0_map, zero_mul]
  let _ : CommRing (Localization.AtPrime (polyPointIdeal C a b)) := inferInstance
  let eQ : ((Localization.AtPrime (polyPointIdeal C a b)) ⧸
      Ideal.span ({algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) u₀} : Set _)) ≃+* Rb :=
    (Ideal.quotEquivOfEq hker_φ.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
  have hdom : IsDomain ((Localization.AtPrime (polyPointIdeal C a b)) ⧸
      Ideal.span ({algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) u₀} : Set _)) :=
    eQ.toMulEquiv.isDomain Rb
  have hdvr : IsDiscreteValuationRing ((Localization.AtPrime (polyPointIdeal C a b)) ⧸
      Ideal.span ({algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) u₀} : Set _)) :=
    IsSmoothLocal2D.dvr_of_ringEquiv eQ.symm
  have hu_ne : algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) u₀ ≠ 0 := by
    refine (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime (polyPointIdeal C a b))
      (polyPointIdeal C a b).primeCompl_le_nonZeroDivisors)).mpr ?_
    intro h0
    have := congr_arg (fun p : R₀ => p.coeff 0) h0
    simp only [u₀, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
    have hdeg := congr_arg Polynomial.natDegree this
    simp at hdeg
  have hmaxR : maximalIdeal (Localization.AtPrime (polyPointIdeal C a b)) =
      Ideal.span ({algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) u₀,
        algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)) v₀} : Set _) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    have hm_eq : polyPointIdeal C a b = Ideal.span ({u₀, v₀} : Set R₀) := rfl
    have hmap := congr_arg (Ideal.map (algebraMap R₀ (Localization.AtPrime (polyPointIdeal C a b)))) hm_eq
    rw [hmap, Ideal.map_span]
    simp
  exact ⟨⟨algebraMap R₀ _ u₀, algebraMap R₀ _ v₀, hu_ne, hmaxR, hdom, hdvr⟩⟩

/-- Local intersection multiplicity `I_P(f, g) = ℓ_R(R / (f, g))` in a local ring `R`. -/
noncomputable def localInterLength (R : Type*) [CommRing R] (f g : R) : ℕ :=
  (Module.length R (R ⧸ Ideal.span ({f, g} : Set R))).toNat

lemma localInterLength_comm (R : Type*) [CommRing R] (f g : R) :
    localInterLength R f g = localInterLength R g f := by
  unfold localInterLength
  rw [Set.pair_comm f g]

lemma localInterLength_unit_left (R : Type*) [CommRing R] {f : R} (hf : IsUnit f) (g : R) :
    localInterLength R f g = 0 := by
  have htop : Ideal.span ({f, g} : Set R) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hf
  have : Subsingleton (R ⧸ Ideal.span ({f, g} : Set R)) := by
    rw [htop]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
  simp [localInterLength, Module.length_eq_zero]

lemma localInterLength_unit_right (R : Type*) [CommRing R] (f : R) {g : R} (hg : IsUnit g) :
    localInterLength R f g = 0 := by
  rw [localInterLength_comm]; exact localInterLength_unit_left R hg f

lemma localInterLength_params {R : Type*} [CommRing R] [IsLocalRing R] {u v : R}
    (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R)) :
    localInterLength R u v = 1 := by
  have h1 : Module.length R (R ⧸ Ideal.span ({u, v} : Set R)) = 1 := by
    rw [← hmax]
    change Module.length R (ResidueField R) = 1
    rw [Module.length_eq_one_iff]
    rw [isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
      (S := ResidueField R) Ideal.Quotient.mk_surjective]
    exact instIsSimpleModule _
  simp [localInterLength, h1]

/-- In a 2D smooth local ring, if `f` and `g` are nonzero and share no height-1 prime ideal,
then `R / (f, g)` has finite length. -/
theorem length_quotient_span_pair_ne_top
    {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f g : R} (hf : f ≠ 0)
    (hcop : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → ¬ (f ∈ p ∧ g ∈ p)) :
    Module.length R (R ⧸ Ideal.span ({f, g} : Set R)) ≠ ⊤ := by
  let I : Ideal R := Ideal.span ({f, g} : Set R)
  by_cases hI : I = ⊤
  · have : Subsingleton (R ⧸ I) := Submodule.Quotient.subsingleton_iff.mpr hI
    simp [Module.length_eq_zero]
  have : IsNoetherianRing (R ⧸ I) := isNoetherianRing_of_surjective R _ _ Ideal.Quotient.mk_surjective
  have hdim0 : Ring.KrullDimLE 0 (R ⧸ I) := by
    rw [Ring.KrullDimLE, Order.krullDimLE_iff, Order.krullDim, iSup_le_iff]
    intro s
    by_contra hgt
    have hpos : 0 < s.length := by
      have : ¬ (s.length ≤ 0) := fun h => hgt (by exact_mod_cast h)
      omega
    let p0 : Ideal (R ⧸ I) := (s ⟨0, by omega⟩).asIdeal
    let p1 : Ideal (R ⧸ I) := (s ⟨1, by omega⟩).asIdeal
    have hp0_lt : p0 < p1 := s.step ⟨0, hpos⟩
    have hP0_eq : p0.comap (Ideal.Quotient.mk I) = maximalIdeal R := by
      let P0 := p0.comap (Ideal.Quotient.mk I)
      have hP0_prime : P0.IsPrime := Ideal.IsPrime.comap _
      have hI_le : I ≤ P0 := by
        intro x hx
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact zero_mem _
      have hfP0 : f ∈ P0 := hI_le (Ideal.subset_span (by simp))
      have hgP0 : g ∈ P0 := hI_le (Ideal.subset_span (by simp))
      have hP0_ne_bot : P0 ≠ ⊥ := fun hbot => hf (by simpa [hbot] using hfP0)
      by_contra hne_max
      have hht1 : P0.height = 1 :=
        (IsSmoothLocal2D.height_eq_one_iff P0).mpr ⟨hP0_ne_bot, hne_max⟩
      exact hcop P0 hht1 ⟨hfP0, hgP0⟩
    have hP1_eq : p1.comap (Ideal.Quotient.mk I) = maximalIdeal R := by
      let P1 := p1.comap (Ideal.Quotient.mk I)
      have hP1_prime : P1.IsPrime := Ideal.IsPrime.comap _
      have hI_le : I ≤ P1 := by
        intro x hx
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact zero_mem _
      have hfP1 : f ∈ P1 := hI_le (Ideal.subset_span (by simp))
      have hgP1 : g ∈ P1 := hI_le (Ideal.subset_span (by simp))
      have hP1_ne_bot : P1 ≠ ⊥ := fun hbot => hf (by simpa [hbot] using hfP1)
      by_contra hne_max
      have hht1 : P1.height = 1 :=
        (IsSmoothLocal2D.height_eq_one_iff P1).mpr ⟨hP1_ne_bot, hne_max⟩
      exact hcop P1 hht1 ⟨hfP1, hgP1⟩
    have hpeq : p0 = p1 := by
      ext q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      change x ∈ p0.comap (Ideal.Quotient.mk I) ↔ x ∈ p1.comap (Ideal.Quotient.mk I)
      rw [hP0_eq, hP1_eq]
    exact hp0_lt.ne hpeq
  have : IsArtinianRing (R ⧸ I) := isArtinianRing_iff_krullDimLE_zero.mpr hdim0
  have : IsArtinian R (R ⧸ I) :=
    isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := I))
  have : IsNoetherian R (R ⧸ I) := isNoetherian_quotient I
  exact Module.length_ne_top

/-- In a 2D smooth local ring, if `f` and `g` share no height-1 prime (`g ≠ 0`), then `f` is a
non-zero-divisor in `R / (g)`. -/
lemma quotient_mk_mem_nonZeroDivisors_of_coprime
    {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f g : R} (hg : g ≠ 0)
    (hcop : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → ¬ (f ∈ p ∧ g ∈ p)) :
    Ideal.Quotient.mk (Ideal.span ({g} : Set R)) f ∈
      nonZeroDivisors (R ⧸ Ideal.span ({g} : Set R)) := by
  have : UniqueFactorizationMonoid R := IsSmoothLocal2D.ufd_of_smoothLocal2D
  rw [mem_nonZeroDivisors_iff_right]
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hrel : ∀ (m : Multiset R) (x : R), (∀ π ∈ m, Prime π) → (∀ π ∈ m, ¬ (π ∣ f)) →
      m.prod ∣ x * f → m.prod ∣ x := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro x _ _ _; simp
    | cons π m ih =>
      intro x hpr hnot hdvd
      rw [Multiset.prod_cons] at hdvd ⊢
      have hπ_pr : Prime π := hpr π (Multiset.mem_cons_self _ _)
      have hπ_not : ¬ (π ∣ f) := hnot π (Multiset.mem_cons_self _ _)
      have hπ_dvd_xf : π ∣ x * f := dvd_trans (dvd_mul_right π m.prod) hdvd
      have hπ_dvd_x : π ∣ x := (hπ_pr.dvd_or_dvd hπ_dvd_xf).resolve_right hπ_not
      obtain ⟨y, rfl⟩ := hπ_dvd_x
      have hm_dvd_yf : m.prod ∣ y * f := by
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨k, mul_left_cancel₀ hπ_pr.ne_zero ?_⟩
        calc π * (y * f) = π * y * f := by ring
          _ = π * m.prod * k := hk
          _ = π * (m.prod * k) := by ring
      have hm_dvd_y : m.prod ∣ y :=
        ih y (fun q hq => hpr q (Multiset.mem_cons_of_mem hq))
          (fun q hq => hnot q (Multiset.mem_cons_of_mem hq)) hm_dvd_yf
      exact mul_dvd_mul_left π hm_dvd_y
  obtain ⟨m, hm_pr, hm_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors g hg
  have hm_not : ∀ π ∈ m, ¬ (π ∣ f) := by
    intro π hπm hπf
    have hπ_pr : Prime π := hm_pr π hπm
    have hπg : π ∣ g := (Multiset.dvd_prod hπm).trans hm_ass.dvd
    have hspan_pr : (Ideal.span ({π} : Set R)).IsPrime :=
      (Ideal.span_singleton_prime hπ_pr.ne_zero).mpr hπ_pr
    have hspan_ne_bot : Ideal.span ({π} : Set R) ≠ ⊥ := fun h =>
      hπ_pr.ne_zero (by simpa [Ideal.span_singleton_eq_bot] using h)
    have hspan_ne_max : Ideal.span ({π} : Set R) ≠ maximalIdeal R := by
      intro hmax
      have hnot_field : ¬ IsField R := fun hf => by
        have h0 := ringKrullDim_eq_zero_of_isField hf
        rw [IsSmoothLocal2D.ringKrullDim_eq_two (R := R)] at h0
        exact absurd h0 (by decide)
      have hprR : (maximalIdeal R).IsPrincipal := ⟨⟨π, hmax.symm⟩⟩
      have : IsDiscreteValuationRing R :=
        ((IsDiscreteValuationRing.TFAE R hnot_field).out 5 1).mp hprR
      have h1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
      rw [IsSmoothLocal2D.ringKrullDim_eq_two (R := R)] at h1
      exact absurd h1 (by decide)
    have hht1 : (Ideal.span ({π} : Set R)).height = 1 :=
      (IsSmoothLocal2D.height_eq_one_iff _).mpr ⟨hspan_ne_bot, hspan_ne_max⟩
    exact hcop (Ideal.span ({π} : Set R)) hht1
      ⟨Ideal.mem_span_singleton.mpr hπf, Ideal.mem_span_singleton.mpr hπg⟩
  have hm_dvd_x : m.prod ∣ x := hrel m x hm_pr hm_not (hm_ass.dvd.trans hq)
  exact hm_ass.symm.dvd.trans hm_dvd_x

/-- **Multiplicativity of Local Intersection Multiplicity**:
In a 2D smooth local ring, if `f₁` and `f₂` are nonzero and share no height-1 prime with `g ≠ 0`,
then `I_P(f₁ * f₂, g) = I_P(f₁, g) + I_P(f₂, g)`. -/
theorem localInterLength_mul_left
    {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f₁ f₂ g : R}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hg : g ≠ 0)
    (hcop₁ : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → ¬ (f₁ ∈ p ∧ g ∈ p))
    (hcop₂ : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → ¬ (f₂ ∈ p ∧ g ∈ p)) :
    localInterLength R (f₁ * f₂) g = localInterLength R f₁ g + localInterLength R f₂ g := by
  let Q := R ⧸ Ideal.span ({g} : Set R)
  have hlen_eq : ∀ f : R,
      Module.length R (R ⧸ Ideal.span ({f, g} : Set R)) =
        Ring.ord Q (Ideal.Quotient.mk (Ideal.span ({g} : Set R)) f) := by
    intro f
    have hle : Ideal.span ({g} : Set R) ≤ Ideal.span ({f, g} : Set R) :=
      Ideal.span_mono (by simp)
    have hmap : (Ideal.span ({f, g} : Set R)).map (Ideal.Quotient.mk (Ideal.span ({g} : Set R))) =
        Ideal.span ({Ideal.Quotient.mk (Ideal.span ({g} : Set R)) f} : Set Q) := by
      rw [Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨x, hx | hx, rfl⟩
        · rw [hx]; exact Ideal.subset_span (Set.mem_singleton _)
        · rw [hx]
          have : Ideal.Quotient.mk (Ideal.span ({g} : Set R)) g = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
          rw [this]; exact zero_mem _
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨f, by simp, rfl⟩
    let eRing : (R ⧸ Ideal.span ({f, g} : Set R)) ≃+*
        (Q ⧸ Ideal.span ({Ideal.Quotient.mk (Ideal.span ({g} : Set R)) f} : Set Q)) :=
      (DoubleQuot.quotQuotEquivQuotOfLE hle).symm.trans (Ideal.quotEquivOfEq hmap)
    let e : (R ⧸ Ideal.span ({f, g} : Set R)) ≃ₗ[R]
        (Q ⧸ Ideal.span ({Ideal.Quotient.mk (Ideal.span ({g} : Set R)) f} : Set Q)) :=
      { toEquiv := eRing.toEquiv
        map_add' := eRing.map_add
        map_smul' := fun r q => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          have hsc : r • Ideal.Quotient.mk (Ideal.span ({f, g} : Set R)) x =
              Ideal.Quotient.mk (Ideal.span ({f, g} : Set R)) (r * x) := by
            rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
          rw [hsc]
          have h1 : eRing (Ideal.Quotient.mk (Ideal.span ({f, g} : Set R)) (r * x)) =
              eRing (Ideal.Quotient.mk (Ideal.span ({f, g} : Set R)) r) *
                eRing (Ideal.Quotient.mk (Ideal.span ({f, g} : Set R)) x) := by
            rw [map_mul, map_mul]
          change eRing (Ideal.Quotient.mk (Ideal.span ({f, g} : Set R)) (r * x)) =
            r • eRing (Ideal.Quotient.mk (Ideal.span ({f, g} : Set R)) x)
          rw [h1]
          change eRing (Ideal.Quotient.mk (Ideal.span ({f, g} : Set R)) r) *
              eRing (Ideal.Quotient.mk (Ideal.span ({f, g} : Set R)) x) =
            Ideal.Quotient.mk (Ideal.span ({Ideal.Quotient.mk (Ideal.span ({g} : Set R)) f} : Set Q))
              (Ideal.Quotient.mk (Ideal.span ({g} : Set R)) r) *
              eRing (Ideal.Quotient.mk (Ideal.span ({f, g} : Set R)) x)
          congr 1 }
    rw [e.length_eq, Module.length_eq_of_surjective (S := R) (R := Q) Ideal.Quotient.mk_surjective]
    rfl
  have hfin₁ := length_quotient_span_pair_ne_top hf₁ hcop₁
  have hfin₂ := length_quotient_span_pair_ne_top hf₂ hcop₂
  have hnz₁ := quotient_mk_mem_nonZeroDivisors_of_coprime hg hcop₁
  have hmul : Module.length R (R ⧸ Ideal.span ({f₁ * f₂, g} : Set R)) =
      Module.length R (R ⧸ Ideal.span ({f₁, g} : Set R)) +
        Module.length R (R ⧸ Ideal.span ({f₂, g} : Set R)) := by
    rw [hlen_eq (f₁ * f₂), hlen_eq f₁, hlen_eq f₂, map_mul, Ring.ord_mul' Q hnz₁]
  simp only [localInterLength, hmul, ENat.toNat_add hfin₁ hfin₂]

theorem localInterLength_mul_right
    {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f g₁ g₂ : R}
    (hf : f ≠ 0) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hcop₁ : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → ¬ (f ∈ p ∧ g₁ ∈ p))
    (hcop₂ : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → ¬ (f ∈ p ∧ g₂ ∈ p)) :
    localInterLength R f (g₁ * g₂) = localInterLength R f g₁ + localInterLength R f g₂ := by
  rw [localInterLength_comm, localInterLength_comm R f g₁, localInterLength_comm R f g₂]
  exact localInterLength_mul_left hg₁ hg₂ hf
    (fun p _ hp h => hcop₁ p hp ⟨h.2, h.1⟩) (fun p _ hp h => hcop₂ p hp ⟨h.2, h.1⟩)

/-- **Birational Length Cancellation for 1D Noetherian Domains**:
If `A ⊆ Ã` is a finite birational extension of 1D Noetherian domains (there exists a nonzero common
conductor `c ∈ A` with `c • Ã ⊆ A`), then for EVERY nonzero `a ∈ A`:
`ℓ_A(A / a A) = ℓ_A(Ã / a Ã)`. -/
theorem length_quotient_eq_length_overring
    {A Ã : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [CommRing Ã] [IsDomain Ã] [Algebra A Ã] [Module.Finite A Ã] [Module.IsTorsionFree A Ã]
    (hcond : ∃ c : A, c ≠ 0 ∧ ∀ b : Ã, ∃ r : A, c • b = algebraMap A Ã r)
    {a : A} (ha : a ≠ 0) :
    Module.length A (A ⧸ Ideal.span ({a} : Set A)) =
      Module.length A (Ã ⧸ Ideal.span ({algebraMap A Ã a} : Set Ã)) := by
  let M_A : Submodule A Ã := LinearMap.range (Algebra.linearMap A Ã)
  have hQ_fin : Module.length A (Ã ⧸ M_A) ≠ ⊤ := by
    obtain ⟨c, hc0, hc⟩ := hcond
    have : IsFiniteLength A (A ⧸ Ideal.span ({c} : Set A)) :=
      isFiniteLength_quotient_span_singleton A (mem_nonZeroDivisors_of_ne_zero hc0)
    have : IsArtinian A (A ⧸ Ideal.span ({c} : Set A)) :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp this).2
    have hkill : ∀ q : Ã ⧸ M_A, c • q = 0 := fun q => by
      induction q using Submodule.Quotient.induction_on with
      | _ b =>
        obtain ⟨r, hr⟩ := hc b
        change Submodule.Quotient.mk (p := M_A) (c • b) = 0
        rw [Submodule.Quotient.mk_eq_zero, hr]
        exact ⟨r, rfl⟩
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := Ã)
    let f : (s → A ⧸ Ideal.span ({c} : Set A)) →ₗ[A] (Ã ⧸ M_A) :=
      { toFun := fun v => ∑ x : s, Quotient.liftOn' (v x)
            (fun r => r • Submodule.Quotient.mk (p := M_A) x.1) (fun r₁ r₂ hr => by
              have hsub : r₁ - r₂ ∈ Ideal.span ({c} : Set A) := (Submodule.quotientRel_def _).mp hr
              obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hsub
              rw [← sub_eq_zero, ← sub_smul, hk, mul_smul]
              exact hkill _)
        map_add' := fun v w => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          obtain ⟨r₁, hr₁⟩ := Ideal.Quotient.mk_surjective (v x)
          obtain ⟨r₂, hr₂⟩ := Ideal.Quotient.mk_surjective (w x)
          rw [Pi.add_apply, ← hr₁, ← hr₂, ← map_add]
          change (r₁ + r₂) • Submodule.Quotient.mk (p := M_A) x.1 =
            r₁ • Submodule.Quotient.mk (p := M_A) x.1 + r₂ • Submodule.Quotient.mk (p := M_A) x.1
          rw [add_smul]
        map_smul' := fun t v => by
          simp only [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (v x)
          have hsc : t • Ideal.Quotient.mk (Ideal.span ({c} : Set A)) r =
              Ideal.Quotient.mk (Ideal.span ({c} : Set A)) (t * r) := by
            rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
          rw [Pi.smul_apply, ← hr, hsc]
          change (t * r) • Submodule.Quotient.mk (p := M_A) x.1 =
            t • (r • Submodule.Quotient.mk (p := M_A) x.1)
          rw [mul_smul] }
    have hf_surj : Function.Surjective f := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ b =>
        have hb : b ∈ Submodule.span A (s : Set Ã) := by rw [hs]; exact Submodule.mem_top
        rw [Submodule.mem_span_finset] at hb
        obtain ⟨coeff, _, hcoeff⟩ := hb
        refine ⟨fun x => Ideal.Quotient.mk (Ideal.span ({c} : Set A)) (coeff x.1), ?_⟩
        change ∑ x : s, coeff x.1 • M_A.mkQ x.1 = M_A.mkQ b
        rw [← hcoeff, map_sum, ← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun x _ => by rw [map_smul]
    have hle := Module.length_le_of_surjective f hf_surj
    have hdom_fin : Module.length A (s → A ⧸ Ideal.span ({c} : Set A)) ≠ ⊤ := by
      rw [Module.length_pi_of_fintype]
      have h1 : Module.length A (A ⧸ Ideal.span ({c} : Set A)) ≠ ⊤ :=
        Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hc0)
      have hsum : ∀ t : Finset s, ∑ _ ∈ t, Module.length A (A ⧸ Ideal.span ({c} : Set A)) ≠ ⊤ := by
        classical
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert x t hx ih =>
          rw [Finset.sum_insert hx]
          exact WithTop.add_ne_top.mpr ⟨h1, ih⟩
      exact hsum Finset.univ
    exact ne_top_of_le_ne_top hdom_fin hle
  -- Now compare the two filtrations of `Ã / (a • M_A)`:
  -- 1. `M_A / (a • M_A) ↪ Ã / (a • M_A) ↠ Ã / M_A`
  -- 2. `(a • Ã) / (a • M_A) ↪ Ã / (a • M_A) ↠ Ã / (a • Ã)`
  let aMA : Submodule A Ã := a • M_A
  let aAt : Submodule A Ã := a • (⊤ : Submodule A Ã)
  have haMA_le_MA : aMA ≤ M_A := fun _ hx => by
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact M_A.smul_mem a hy
  have haMA_le_aAt : aMA ≤ aAt := fun _ hx => by
    obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact Submodule.smul_mem_pointwise_smul y a ⊤ Submodule.mem_top
  -- Exact sequence 1:
  let f1 : (M_A ⧸ aMA.comap M_A.subtype) →ₗ[A] (Ã ⧸ aMA) :=
    Submodule.mapQ _ _ M_A.subtype (le_refl _)
  let g1 : (Ã ⧸ aMA) →ₗ[A] (Ã ⧸ M_A) := Submodule.factor haMA_le_MA
  have hf1_inj : Function.Injective f1 := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
    simp
  have hg1_surj : Function.Surjective g1 := Submodule.factor_surjective haMA_le_MA
  have hex1 : Function.Exact f1 g1 := by
    rw [LinearMap.exact_iff]
    ext q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      simp only [LinearMap.mem_ker, LinearMap.mem_range, f1, g1, Submodule.factor,
        Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      change x ∈ M_A ↔ ∃ y : M_A ⧸ aMA.comap M_A.subtype, f1 y = Submodule.Quotient.mk (p := aMA) x
      constructor
      · intro hx; exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
      · rintro ⟨y, hy⟩
        induction y using Submodule.Quotient.induction_on with
        | _ z =>
          have hsub : z.1 - x ∈ aMA := (Submodule.Quotient.eq aMA).mp hy
          have : x = z.1 - (z.1 - x) := by ring
          rw [this]; exact sub_mem z.2 (haMA_le_MA hsub)
  have heq1 := Module.length_eq_add_of_exact f1 g1 hf1_inj hg1_surj hex1
  -- Exact sequence 2:
  let f2 : (aAt ⧸ aMA.comap aAt.subtype) →ₗ[A] (Ã ⧸ aMA) :=
    Submodule.mapQ _ _ aAt.subtype (le_refl _)
  let g2 : (Ã ⧸ aMA) →ₗ[A] (Ã ⧸ aAt) := Submodule.factor haMA_le_aAt
  have hf2_inj : Function.Injective f2 := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
    simp
  have hg2_surj : Function.Surjective g2 := Submodule.factor_surjective haMA_le_aAt
  have hex2 : Function.Exact f2 g2 := by
    rw [LinearMap.exact_iff]
    ext q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      simp only [LinearMap.mem_ker, LinearMap.mem_range, f2, g2, Submodule.factor,
        Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      change x ∈ aAt ↔ ∃ y : aAt ⧸ aMA.comap aAt.subtype, f2 y = Submodule.Quotient.mk (p := aMA) x
      constructor
      · intro hx; exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
      · rintro ⟨y, hy⟩
        induction y using Submodule.Quotient.induction_on with
        | _ z =>
          have hsub : z.1 - x ∈ aMA := (Submodule.Quotient.eq aMA).mp hy
          have : x = z.1 - (z.1 - x) := by ring
          rw [this]; exact sub_mem z.2 (haMA_le_aAt hsub)
  have heq2 := Module.length_eq_add_of_exact f2 g2 hf2_inj hg2_surj hex2
  -- Isomorphism `A / (a) ≃ₗ[A] M_A / (a • M_A)`:
  have halg_inj : Function.Injective (Algebra.linearMap A Ã) :=
    FaithfulSMul.algebraMap_injective A Ã
  let e1 : (A ⧸ Ideal.span ({a} : Set A)) ≃ₗ[A] (M_A ⧸ aMA.comap M_A.subtype) := by
    let φ : A →ₗ[A] M_A := (Algebra.linearMap A Ã).rangeRestrict
    have hφ_bij : Function.Bijective φ :=
      ⟨fun x y h => halg_inj (congr_arg Subtype.val h), LinearMap.surjective_rangeRestrict _⟩
    have hle_map : Ideal.span ({a} : Set A) ≤ (aMA.comap M_A.subtype).comap φ := by
      intro x hx
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
      refine ⟨algebraMap A Ã k, ⟨k, rfl⟩, ?_⟩
      change a • algebraMap A Ã k = algebraMap A Ã (a * k)
      rw [Algebra.smul_def, map_mul]
    let qmap : (A ⧸ Ideal.span ({a} : Set A)) →ₗ[A] (M_A ⧸ aMA.comap M_A.subtype) :=
      Submodule.mapQ _ _ φ hle_map
    refine LinearEquiv.ofBijective qmap ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        change Submodule.Quotient.mk (p := aMA.comap M_A.subtype) (φ x) = 0 at hq
        rw [Submodule.Quotient.mk_eq_zero] at hq
        obtain ⟨_, ⟨k, rfl⟩, h⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hq
        have hval : algebraMap A Ã (a * k) = algebraMap A Ã x := by
          rw [map_mul, ← Algebra.smul_def]; exact h
        have hxk : x = a * k := (halg_inj hval).symm
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr ⟨k, hxk⟩)
    · intro q
      induction q using Submodule.Quotient.induction_on with
      | _ z =>
        obtain ⟨x, rfl⟩ := hφ_bij.2 z
        exact ⟨Submodule.Quotient.mk x, rfl⟩
  -- Isomorphism `Ã / M_A ≃ₗ[A] aAt / (a • M_A)`:
  let e2 : (Ã ⧸ M_A) ≃ₗ[A] (aAt ⧸ aMA.comap aAt.subtype) := by
    have hmul_a_inj : Function.Injective (fun x : Ã => a • x) := fun x y h => by
      dsimp only at h
      have h0 : a • (x - y) = 0 := by rw [smul_sub, h, sub_self]
      exact sub_eq_zero.mp ((Module.isTorsionFree_iff_smul_eq_zero.mp inferInstance a (x - y) h0).resolve_left ha)
    let ψ : Ã →ₗ[A] aAt :=
      { toFun := fun x => ⟨a • x, Submodule.smul_mem_pointwise_smul x a ⊤ Submodule.mem_top⟩
        map_add' := fun x y => Subtype.ext (smul_add a x y)
        map_smul' := fun r x => Subtype.ext (smul_comm a r x) }
    have hψ_bij : Function.Bijective ψ :=
      ⟨fun x y h => hmul_a_inj (congr_arg Subtype.val h), by
        rintro ⟨y, hy⟩
        obtain ⟨x, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
        exact ⟨x, rfl⟩⟩
    have hle_map : M_A ≤ (aMA.comap aAt.subtype).comap ψ := fun x hx =>
      Submodule.smul_mem_pointwise_smul x a M_A hx
    let qmap : (Ã ⧸ M_A) →ₗ[A] (aAt ⧸ aMA.comap aAt.subtype) :=
      Submodule.mapQ _ _ ψ hle_map
    refine LinearEquiv.ofBijective qmap ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        change Submodule.Quotient.mk (p := aMA.comap aAt.subtype) (ψ x) = 0 at hq
        rw [Submodule.Quotient.mk_eq_zero] at hq
        obtain ⟨y, hy, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hq
        have : y = x := hmul_a_inj hxy
        exact (Submodule.Quotient.mk_eq_zero _).mpr (this ▸ hy)
    · intro q
      induction q using Submodule.Quotient.induction_on with
      | _ z =>
        obtain ⟨x, rfl⟩ := hψ_bij.2 z
        exact ⟨Submodule.Quotient.mk x, rfl⟩
  -- Identify `Ã ⧸ aAt` with `Ã ⧸ Ideal.span {algebraMap A Ã a}`:
  have haAt_eq : aAt = (Ideal.span ({algebraMap A Ã a} : Set Ã)).restrictScalars A := by
    ext x
    simp only [aAt, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, Algebra.smul_def a y⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, Algebra.smul_def a y⟩
  let e3 : (Ã ⧸ aAt) ≃ₗ[A] (Ã ⧸ Ideal.span ({algebraMap A Ã a} : Set Ã)) :=
    Submodule.quotEquivOfEq aAt ((Ideal.span ({algebraMap A Ã a} : Set Ã)).restrictScalars A) haAt_eq
  rw [e1.length_eq, ← e3.length_eq]
  rw [← e2.length_eq] at heq2
  have hsum : Module.length A (M_A ⧸ aMA.comap M_A.subtype) + Module.length A (Ã ⧸ M_A) =
      Module.length A (Ã ⧸ M_A) + Module.length A (Ã ⧸ aAt) := heq1.symm.trans heq2
  rw [add_comm (Module.length A (Ã ⧸ M_A))] at hsum
  exact WithTop.add_right_cancel hQ_fin hsum

/-- **Dedekind Overring Quotient Length Formula**:
Let `A` be a local `C`-algebra with algebraically closed residue field `C` (`C ≃+* ResidueField A`),
and let `Ã` be a finite `A`-algebra that is a Dedekind domain. Then for any nonzero `b : Ã`,
`ℓ_A(Ã / b Ã)` equals the total multiplicity `∑_p v_p(b)` of height-1 primes dividing `b Ã`. -/
theorem length_dedekind_quotient_eq_sum_count
    {C A Ã : Type*} [Field C] [IsAlgClosed C]
    [CommRing A] [IsLocalRing A] [Algebra C A]
    (hres : Function.Surjective (algebraMap C (ResidueField A)))
    [CommRing Ã] [IsDedekindDomain Ã]
    [Algebra A Ã] [Algebra C Ã] [IsScalarTower C A Ã] [Module.Finite A Ã]
    {b : Ã} (hb : b ≠ 0) :
    Module.length A (Ã ⧸ Ideal.span ({b} : Set Ã)) =
      ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({b} : Set Ã))).toFinset,
        (Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({b} : Set Ã))) : ℕ∞) := by
  let I : Ideal Ã := Ideal.span ({b} : Set Ã)
  have hI0 : I ≠ ⊥ := fun h => hb (by simpa [I, Ideal.span_singleton_eq_bot] using h)
  let F : Multiset (Ideal Ã) := UniqueFactorizationMonoid.normalizedFactors I
  let S : Finset (Ideal Ã) := F.toFinset
  have hF_pr : ∀ p ∈ F, Prime p := fun p hp => UniqueFactorizationMonoid.prime_of_normalized_factor p hp
  have hF_prod : F.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hS_max : ∀ p ∈ S, p.IsMaximal := fun p hp => by
    have hpr : Prime p := hF_pr p (Multiset.mem_toFinset.mp hp)
    exact (Ideal.isPrime_of_prime hpr).isMaximal hpr.ne_zero
  have hI_eq_inf : I = ⨅ p : S, p.1 ^ Multiset.count p.1 F := by
    have hprod_fin : F.prod = ∏ p : S, p.1 ^ Multiset.count p.1 F := by
      have h1 : F.prod = ∏ p ∈ S, p ^ Multiset.count p F := by
        simpa [S] using Finset.prod_multiset_count F
      rw [h1, ← Finset.prod_coe_sort S (fun p => p ^ Multiset.count p F)]
    rw [← hF_prod, hprod_fin]
    have hcop : Pairwise fun i j : S =>
        IsCoprime (i.1 ^ Multiset.count i.1 F) (j.1 ^ Multiset.count j.1 F) :=
      fun i j hij =>
        (Ideal.isCoprime_iff_sup_eq.mpr ((hS_max i.1 i.2).coprime_of_ne (hS_max j.1 j.2)
          (fun h => hij (Subtype.ext h)))).pow
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (fun i _ j _ hij => hcop hij)
  -- Chinese Remainder Theorem as an `A`-linear equivalence `Ã ⧸ I ≃ₗ[A] Π p : S, Ã ⧸ p ^ e(p)`:
  let eCRT_ring : (Ã ⧸ I) ≃+* Π p : S, Ã ⧸ (p.1 ^ Multiset.count p.1 F) :=
    (Ideal.quotEquivOfEq hI_eq_inf).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun p : S => p.1 ^ Multiset.count p.1 F)
        fun i j hij =>
          (Ideal.isCoprime_iff_sup_eq.mpr ((hS_max i.1 i.2).coprime_of_ne (hS_max j.1 j.2)
            (fun h => hij (Subtype.ext h)))).pow)
  let eCRT : (Ã ⧸ I) ≃ₗ[A] Π p : S, Ã ⧸ (p.1 ^ Multiset.count p.1 F) :=
    { toEquiv := eCRT_ring.toEquiv
      map_add' := eCRT_ring.map_add
      map_smul' := fun r q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hsc : r • Ideal.Quotient.mk I x = Ideal.Quotient.mk I (algebraMap A Ã r * x) := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A Ã (Ã ⧸ I),
            Ideal.Quotient.algebraMap_eq, ← map_mul]
        rw [hsc]
        funext p
        have h1 : eCRT_ring (Ideal.Quotient.mk I (algebraMap A Ã r * x)) p =
            eCRT_ring (Ideal.Quotient.mk I (algebraMap A Ã r)) p *
              eCRT_ring (Ideal.Quotient.mk I x) p := by
          rw [map_mul, map_mul]; rfl
        change eCRT_ring (Ideal.Quotient.mk I (algebraMap A Ã r * x)) p =
          r • eCRT_ring (Ideal.Quotient.mk I x) p
        rw [h1, Algebra.smul_def]
        congr 1 }
  rw [eCRT.length_eq, Module.length_pi_of_fintype, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_max : p.1.IsMaximal := hS_max p.1 p.2
  have hp_ne0 : p.1 ≠ ⊥ := (hF_pr p.1 (Multiset.mem_toFinset.mp p.2)).ne_zero
  -- First show `ℓ_A(Ã / p) = 1`:
  have hlen_p : Module.length A (Ã ⧸ p.1) = 1 := by
    let : Field (Ã ⧸ p.1) := Ideal.Quotient.field p.1
    have hsurj_C : Function.Surjective (algebraMap C (Ã ⧸ p.1)) := by
      intro x
      have : Algebra.IsIntegral A Ã := Algebra.IsIntegral.of_finite A Ã
      have hpA_max : (p.1.under A).IsMaximal :=
        Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) (S := Ã) p.1
      have hpA_eq : p.1.under A = maximalIdeal A := IsLocalRing.eq_maximalIdeal hpA_max
      let : Algebra (ResidueField A) (Ã ⧸ p.1) :=
        Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hpA_eq.symm)
      have : IsScalarTower A (ResidueField A) (Ã ⧸ p.1) :=
        IsScalarTower.of_algebraMap_eq fun r => by
          change Ideal.Quotient.mk p.1 (algebraMap A Ã r) =
            Ideal.quotientMap p.1 (algebraMap A Ã) _ (Ideal.Quotient.mk (maximalIdeal A) r)
          rw [Ideal.quotientMap_mk]
      have : Module.Finite (ResidueField A) (Ã ⧸ p.1) :=
        Module.Finite.of_restrictScalars_finite A _ _
      have hint_res : IsIntegral (ResidueField A) x := Algebra.IsIntegral.isIntegral x
      let eC : C ≃+* ResidueField A :=
        RingEquiv.ofBijective (algebraMap C (ResidueField A))
          ⟨(algebraMap C (ResidueField A)).injective, hres⟩
      have halgC : (algebraMap (ResidueField A) (Ã ⧸ p.1)).comp eC.toRingHom =
          algebraMap C (Ã ⧸ p.1) := by
        ext c
        change algebraMap (ResidueField A) (Ã ⧸ p.1) (algebraMap A (ResidueField A) (algebraMap C A c)) =
          algebraMap Ã (Ã ⧸ p.1) (algebraMap C Ã c)
        rw [← IsScalarTower.algebraMap_apply A (ResidueField A) (Ã ⧸ p.1),
          IsScalarTower.algebraMap_apply A Ã (Ã ⧸ p.1), ← IsScalarTower.algebraMap_apply C A Ã]
      have hint_C : IsIntegral C x := by
        obtain ⟨q, hq_monic, hq_eval⟩ := hint_res
        refine ⟨q.map eC.symm.toRingHom, hq_monic.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap C (Ã ⧸ p.1)).comp eC.symm.toRingHom =
            algebraMap (ResidueField A) (Ã ⧸ p.1) := by
          rw [← halgC, RingHom.comp_assoc, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
            RingEquiv.comp_symm, RingHom.comp_id]
        rw [hcomp]; exact hq_eval
      have hdeg1 : (minpoly C x).degree = 1 :=
        IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint_C)
      have haeval : Polynomial.aeval x (minpoly C x) = 0 := minpoly.aeval C x
      rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg1, (minpoly.monic hint_C).leadingCoeff,
        map_one, one_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
        add_eq_zero_iff_eq_neg] at haeval
      exact ⟨-(minpoly C x).coeff 0, by simpa [map_neg] using haeval.symm⟩
    have hsurj_A : Function.Surjective (algebraMap A (Ã ⧸ p.1)) := fun x => by
      obtain ⟨c, rfl⟩ := hsurj_C x
      exact ⟨algebraMap C A c, by rw [← IsScalarTower.algebraMap_apply C A (Ã ⧸ p.1)]⟩
    rw [Module.length_eq_of_surjective hsurj_A, Module.length_eq_one_iff]
    exact instIsSimpleModule _
  -- Induction on `e : ℕ`: `ℓ_A(Ã / p^e) = e`:
  have hpow_len : ∀ e : ℕ, Module.length A (Ã ⧸ p.1 ^ e) = e := by
    intro e
    induction e with
    | zero =>
      have : Subsingleton (Ã ⧸ p.1 ^ 0) := by
        rw [pow_zero, Ideal.one_eq_top]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
      simp [Module.length_eq_zero]
    | succ e ih =>
      have hle : p.1 ^ (e + 1) ≤ p.1 ^ e := Ideal.pow_le_pow_right (Nat.le_succ e)
      have hcov : p.1 ^ (e + 1) ⋖ p.1 ^ e := by
        refine ⟨lt_of_le_of_ne hle fun heq => ?_, fun J hlt1 hlt2 => ?_⟩
        · have hne0 : p.1 ^ e ≠ ⊥ := pow_ne_zero e hp_ne0
          have h1 : p.1 ^ e * p.1 = p.1 ^ e * 1 := by rw [← pow_succ, heq, mul_one]
          have hp1 : p.1 = 1 := mul_left_cancel₀ hne0 h1
          exact hp_max.ne_top (hp1.trans Ideal.one_eq_top)
        · have hJ_ne0 : J ≠ ⊥ := fun h0 => by
            rw [h0] at hlt1; exact not_lt_bot hlt1
          have hJ_dvd : J ∣ p.1 ^ (e + 1) := Ideal.dvd_iff_le.mpr hlt1.le
          have hp_dvd : p.1 ^ e ∣ J := Ideal.dvd_iff_le.mpr hlt2.le
          obtain ⟨K, hK⟩ := hp_dvd
          have hK_dvd : K ∣ p.1 := by
            obtain ⟨L, hL⟩ := hJ_dvd
            refine ⟨L, mul_left_cancel₀ (pow_ne_zero e hp_ne0) ?_⟩
            rw [← pow_succ, hL, hK, mul_assoc]
          have hK_pr : Prime p.1 := hF_pr p.1 (Multiset.mem_toFinset.mp p.2)
          obtain ⟨L, hL_p⟩ := hK_dvd
          rcases hK_pr.irreducible.isUnit_or_isUnit hL_p with hKu | hLu
          · have hK1 : K = 1 := (Ideal.isUnit_iff.mp hKu).trans Ideal.one_eq_top.symm
            rw [hK1, mul_one] at hK
            exact hlt2.ne hK
          · have hL1 : L = 1 := (Ideal.isUnit_iff.mp hLu).trans Ideal.one_eq_top.symm
            rw [hL1, mul_one] at hL_p
            rw [← hL_p, ← pow_succ] at hK
            exact hlt1.ne hK.symm
      -- Exact sequence `0 → p^e / p^{e+1} → Ã / p^{e+1} → Ã / p^e → 0`
      let pe : Submodule Ã Ã := p.1 ^ e
      let pe1 : Submodule Ã Ã := p.1 ^ (e + 1)
      let f : (pe ⧸ pe1.comap pe.subtype) →ₗ[Ã] (Ã ⧸ p.1 ^ (e + 1)) :=
        Submodule.mapQ _ _ pe.subtype (le_refl _)
      let g : (Ã ⧸ p.1 ^ (e + 1)) →ₗ[Ã] (Ã ⧸ p.1 ^ e) := Submodule.factor hle
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro q hq
        induction q using Submodule.Quotient.induction_on with
        | _ z =>
          change Submodule.Quotient.mk (p := p.1 ^ (e + 1)) z.1 = 0 at hq
          rw [Submodule.Quotient.mk_eq_zero] at hq
          exact (Submodule.Quotient.mk_eq_zero _).mpr hq
      have hg_surj : Function.Surjective g := Submodule.factor_surjective hle
      have hex : Function.Exact f g := by
        rw [LinearMap.exact_iff]
        ext q
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          simp only [LinearMap.mem_ker, LinearMap.mem_range, f, g, Submodule.factor,
            Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
          change x ∈ p.1 ^ e ↔ ∃ y : pe ⧸ pe1.comap pe.subtype, f y = Submodule.Quotient.mk (p := p.1 ^ (e + 1)) x
          constructor
          · intro hx; exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
          · rintro ⟨y, hy⟩
            induction y using Submodule.Quotient.induction_on with
            | _ z =>
              have hsub : z.1 - x ∈ p.1 ^ (e + 1) := (Submodule.Quotient.eq (p.1 ^ (e + 1))).mp hy
              have : x = z.1 - (z.1 - x) := by ring
              rw [this]; exact sub_mem z.2 (hle hsub)
      have hsimple : IsSimpleModule Ã (pe ⧸ pe1.comap pe.subtype) := by
        have hlt_sub : pe1.comap pe.subtype ⋖ (⊤ : Submodule Ã pe) := by
          refine ⟨lt_of_le_of_ne le_top fun htop => ?_, fun N hN1 hN2 => ?_⟩
          · have : p.1 ^ e ≤ p.1 ^ (e + 1) := fun x hx => by
              have : (⟨x, hx⟩ : pe) ∈ pe1.comap pe.subtype :=
                htop ▸ Submodule.mem_top
              exact this
            exact hcov.1.not_ge this
          · let J : Ideal Ã := N.map pe.subtype
            have hJ1 : p.1 ^ (e + 1) < J := by
              refine lt_of_le_of_ne (fun x hx => ?_) fun heq => ?_
              · exact ⟨⟨x, hle hx⟩, hN1.le hx, rfl⟩
              · apply hN1.ne
                ext ⟨x, hx⟩
                exact ⟨fun h => hN1.le h, fun h => by
                  have : x ∈ J := ⟨⟨x, hx⟩, h, rfl⟩
                  rwa [← heq] at this⟩
            have hJ2 : J < p.1 ^ e := by
              refine lt_of_le_of_ne (by rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx) fun heq => ?_
              apply hN2.ne
              rw [eq_top_iff]
              rintro ⟨x, hx⟩ _
              change x ∈ p.1 ^ e at hx
              rw [← heq] at hx
              obtain ⟨⟨y, hy⟩, hyN, hxy⟩ := hx
              have : (⟨x, hx⟩ : pe) = ⟨y, hy⟩ := Subtype.ext hxy.symm
              rwa [this]
            exact hcov.2 hJ1 hJ2
        have : Nontrivial (pe ⧸ pe1.comap pe.subtype) :=
          Submodule.Quotient.nontrivial_iff.mpr hlt_sub.1.ne
        have : Nontrivial (Submodule Ã (pe ⧸ pe1.comap pe.subtype)) :=
          ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
        rw [isSimpleModule_iff]
        exact IsSimpleOrder.mk fun (N : Submodule Ã (pe ⧸ pe1.comap pe.subtype)) => by
          let M : Submodule Ã pe := N.comap (pe1.comap pe.subtype).mkQ
          have hM_ge : pe1.comap pe.subtype ≤ M := by
            intro x hx
            change Submodule.Quotient.mk (p := pe1.comap pe.subtype) x ∈ N
            rw [(Submodule.Quotient.mk_eq_zero _).mpr hx]; exact zero_mem _
          by_cases hM_eq : M = pe1.comap pe.subtype
          · left
            rw [eq_bot_iff]
            intro q hq
            induction q using Submodule.Quotient.induction_on with
            | _ z =>
              have hz : z ∈ pe1.comap pe.subtype := hM_eq ▸ hq
              exact (Submodule.Quotient.mk_eq_zero _).mpr hz
          · right
            have hM_gt : pe1.comap pe.subtype < M := lt_of_le_of_ne hM_ge (Ne.symm hM_eq)
            have hM_top : M = ⊤ := by
              by_contra hne_top
              exact hlt_sub.2 hM_gt (lt_of_le_of_ne le_top hne_top)
            rw [eq_top_iff]
            intro q _
            induction q using Submodule.Quotient.induction_on with
            | _ z =>
              change z ∈ M
              rw [hM_top]
              exact Submodule.mem_top
      obtain ⟨m, hm_max, ⟨em⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimple
      have hm_eq : m = p.1 := by
        symm
        apply hp_max.eq_of_le hm_max.ne_top
        intro x hx
        have hann : ∀ y : pe ⧸ pe1.comap pe.subtype, x • y = 0 := fun y => by
          induction y using Submodule.Quotient.induction_on with
          | _ z =>
            change Submodule.Quotient.mk (p := pe1.comap pe.subtype) (x • z) = 0
            rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
            change x * z.1 ∈ p.1 ^ (e + 1)
            rw [pow_succ, mul_comm x z.1]
            exact Ideal.mul_mem_mul (z.2 : z.1 ∈ p.1 ^ e) hx
        have h1 : x • (1 : Ã ⧸ m) = 0 := by
          have := congr_arg em (hann (em.symm 1))
          simpa [map_smul] using this
        rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq] at h1
        exact Ideal.Quotient.eq_zero_iff_mem.mp h1
      subst hm_eq
      have hstep := Module.length_eq_add_of_exact (f.restrictScalars A) (g.restrictScalars A)
        hf_inj hg_surj hex
      rw [hstep, ih, (em.restrictScalars A).length_eq, hlen_p, add_comm, Nat.cast_succ]
  exact hpow_len (Multiset.count p.1 F)

end LocalIntersectionLength

end LocalSurface2D7000
