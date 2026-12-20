import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Valuation.ValuationSubring
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.SurfaceInter7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Constant-Field Reduction and Generator Invariance for 1D Function Fields (`CurveRRConst7000`)

Extends `CurveRR7000` with three clean building blocks needed by `M5-4`:
1. **Place valuation-ring residue identification & generator-change invariance**:
   for any two finite separable `RatFunc F`-algebra structures on the same field `K / F`,
   `placeEquivOfGenerator` gives a canonical bijection of places preserving `Place.val`,
   `Place.ord`, and `Place.deg`; in particular `deg_poleDiv_eq_finrank` proves
   `Divisor.deg F K (poleDiv F K u) = [K : F(u)]`.
2. **Relative constant field `constField F K`**: for any tame finite separable extension
   `K / RatFunc F` (dropping `[IsConstantField F K]`), `F' = {x : K | IsAlgebraic F x}` satisfies
   `IsConstantField F' K`, `[F' : F] * [K : F'(X)] = [K : F(X)]`, `deg_F = [F' : F] * deg_{F'}`,
   and `diffDiv F K = diffDiv F' K`.
3. **Constant-field-free tame pushforward bounds & `G = 0` consequence**:
   - `pushforward_cokernel_bound_tame`
   - `different_deg_le_two_mul_deg_of_span_tame`
   - `missing_rational_lifts_bound_tame`
   - `finrank_constFiber_eq_one_of_deg_diffDiv_eq_zero` (`G = 0 → [K : F'(X)] = 1`).
-/

namespace CurveRRConst7000

noncomputable section

open scoped BigOperators Classical Polynomial
open CurveRR7000 SurfaceInter7000 IsDedekindDomain

/-! ## Section 1: Valuation Subring Residue Identification & Generator Invariance -/

section PlaceResidue

/-- If a Dedekind domain `R` with fraction field `K` maps into an `F`-algebra `K` and `p` is a
height-1 prime of `R`, then the residue field `R ⧸ p` is `F`-algebra isomorphic to the residue
field of the valuation subring `(p.valuation K).valuationSubring` for ANY `Algebra F V` making
`IsScalarTower F V K`. -/
def residueEquivValSubring {F R K : Type*} [Field F] [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra F R] [Algebra F K] [Algebra R K] [IsScalarTower F R K]
    [IsFractionRing R K] (p : HeightOneSpectrum R)
    [Algebra F (p.valuation K).valuationSubring]
    [IsScalarTower F (p.valuation K).valuationSubring K] :
    letI : p.asIdeal.IsMaximal := p.isMaximal
    letI : Field (R ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    (R ⧸ p.asIdeal) ≃ₐ[F] IsLocalRing.ResidueField (p.valuation K).valuationSubring := by
  let : p.asIdeal.IsMaximal := p.isMaximal
  let : Field (R ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  let V := (p.valuation K).valuationSubring
  let ιR : R →ₐ[F] V :=
    { toFun := fun r => ⟨algebraMap R K r, p.valuation_le_one r⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      commutes' := fun c => Subtype.ext (by
        change algebraMap R K (algebraMap F R c) = algebraMap V K (algebraMap F V c)
        rw [← IsScalarTower.algebraMap_apply F R K, ← IsScalarTower.algebraMap_apply F V K]) }
  let resV : V →ₐ[F] IsLocalRing.ResidueField V := Ideal.Quotient.mkₐ F (IsLocalRing.maximalIdeal V)
  let φ : R →ₐ[F] IsLocalRing.ResidueField V := resV.comp ιR
  have hker : RingHom.ker φ.toRingHom = p.asIdeal := by
    ext r
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal V) (ιR r) = 0 ↔ r ∈ p.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hnu
      rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem,
        ← HeightOneSpectrum.valuation_of_algebraMap (K := K)]
      by_contra hnot
      have hge : 1 ≤ p.valuation K (algebraMap R K r) := not_lt.mp hnot
      have heq : p.valuation K (algebraMap R K r) = 1 := le_antisymm (p.valuation_le_one r) hge
      apply hnu
      have hrK : algebraMap R K r ≠ 0 := fun h0 => by
        rw [h0, map_zero] at heq; exact WithZero.zero_ne_coe heq
      have hinv : (algebraMap R K r)⁻¹ ∈ V := by
        change p.valuation K (algebraMap R K r)⁻¹ ≤ 1
        rw [map_inv₀, heq, inv_one]
      exact isUnit_iff_exists_inv.mpr ⟨⟨(algebraMap R K r)⁻¹, hinv⟩,
        Subtype.ext (mul_inv_cancel₀ hrK)⟩
    · intro hr hu
      obtain ⟨u, hu'⟩ := hu
      have h1 : algebraMap R K r * ((u⁻¹ : Vˣ) : V).1 = 1 :=
        congr_arg Subtype.val (show ιR r * ((u⁻¹ : Vˣ) : V) = 1 by rw [← hu']; exact Units.mul_inv u)
      have hlt : p.valuation K (algebraMap R K r) < 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
        exact hr
      have hle : p.valuation K ((u⁻¹ : Vˣ) : V).1 ≤ 1 := ((u⁻¹ : Vˣ) : V).2
      have hprod : p.valuation K (1 : K) < 1 := by
        rw [← h1, map_mul]
        exact (mul_le_mul' le_rfl hle).trans_lt (by rw [mul_one]; exact hlt)
      rw [map_one] at hprod
      exact lt_irrefl 1 hprod
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx_le : p.valuation K x ≤ 1 := hx
    obtain ⟨r, s, hs0, hx_eq⟩ := IsFractionRing.div_surjective (A := R) x
    by_cases hr0 : r = 0
    · refine ⟨0, ?_⟩
      have hx0 : x = 0 := by rw [← hx_eq, hr0, map_zero, zero_div]
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal V) (ιR 0) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal V) ⟨x, hx⟩
      congr 1; exact Subtype.ext (by simp [hx0])
    · -- Express `x = a / b` with `b ∉ p.asIdeal` using Dedekind prime-power factorization!
      have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero hs0
      have hss : Ideal.span ({s} : Set R) ≠ ⊥ := by simp [hs_ne]
      have hsr : Ideal.span ({r} : Set R) ≠ ⊥ := by simp [hr0]
      have hle_val : p.intValuation r ≤ p.intValuation s := by
        rw [← hx_eq, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.valuation_of_algebraMap] at hx_le
        have hs_pos : (0 : WithZero (Multiplicative ℤ)) < p.intValuation s :=
          WithZero.pos_iff_ne_zero.mpr (p.intValuation_ne_zero' ⟨s, hs0⟩)
        exact (div_le_one₀ hs_pos).mp hx_le
      have hcnt_le : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({s} : Set R))).count p.asIdeal ≤
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r} : Set R))).count p.asIdeal := by
        rw [p.intValuation_if_neg hr0, p.intValuation_if_neg hs_ne, WithZero.exp_le_exp] at hle_val
        rw [Ideal.count_associates_factors_eq hsr p.isPrime p.ne_bot,
          Ideal.count_associates_factors_eq hss p.isPrime p.ne_bot] at hle_val
        omega
      obtain ⟨Q, hQp, hIs_eq⟩ := Ideal.eq_prime_pow_mul_coprime hss p.asIdeal
      set k := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({s} : Set R))).count p.asIdeal
      have hcop : Q ⊔ p.asIdeal = ⊤ := by rw [sup_comm]; exact hQp
      obtain ⟨q, hqQ, u, hup, hqu⟩ := Submodule.mem_sup.mp (show (1 : R) ∈ Q ⊔ p.asIdeal by rw [hcop]; trivial)
      have hq_not_p : q ∉ p.asIdeal := fun hqp => by
        have h1 : (1 : R) ∈ p.asIdeal := hqu ▸ add_mem hqp hup
        exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      have hq_ne : q ≠ 0 := fun h0 => hq_not_p (h0 ▸ p.asIdeal.zero_mem)
      -- Since `r ∈ p^k`, `q * r ∈ p^k * Q = span {s}`!
      obtain ⟨Qr, _, hIr_eq⟩ := Ideal.eq_prime_pow_mul_coprime hsr p.asIdeal
      have hr_pk : r ∈ p.asIdeal ^ k := by
        have hle : Ideal.span ({r} : Set R) ≤ p.asIdeal ^ k := by
          rw [hIr_eq]
          exact Ideal.mul_le_left.trans (Ideal.pow_le_pow_right hcnt_le)
        exact hle (Ideal.subset_span (Set.mem_singleton r))
      have hqr_s : q * r ∈ Ideal.span ({s} : Set R) := by
        rw [hIs_eq, mul_comm q r]
        exact Ideal.mul_mem_mul hr_pk hqQ
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hqr_s
      -- Now `s * a = q * r`, so `x = r / s = a / q` with `q ∉ p.asIdeal`!
      have hq_unit : IsUnit (Ideal.Quotient.mk p.asIdeal q) :=
        isUnit_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp hq_not_p)
      obtain ⟨c_q, hc_q⟩ := hq_unit.exists_right_inv
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c_q
      have hqc : q * c - 1 ∈ p.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hc_q, sub_self]
      refine ⟨a * c, ?_⟩
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal V) (ιR (a * c)) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal V) ⟨x, hx⟩
      rw [Ideal.Quotient.eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu
      have hsub_eq : algebraMap R K (a * c) - x =
          algebraMap R K a * algebraMap R K (q * c - 1) / algebraMap R K q := by
        have hqK : algebraMap R K q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hq_ne
        have hsK : algebraMap R K s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hs_ne
        have hxa : x = algebraMap R K a / algebraMap R K q := by
          rw [← hx_eq]
          have haK : algebraMap R K q * algebraMap R K r = algebraMap R K s * algebraMap R K a := by
            rw [← map_mul, ← map_mul, ha, mul_comm]
          field_simp [hqK, hsK]
          linear_combination haK
        rw [hxa, map_mul, map_sub, map_mul, map_one]
        field_simp [hqK]
      have hlt1 : p.valuation K (algebraMap R K (a * c) - x) < 1 := by
        rw [hsub_eq, map_div₀, map_mul]
        have hq1 : p.valuation K (algebraMap R K q) = 1 := by
          rw [HeightOneSpectrum.valuation_of_algebraMap, p.intValuation_eq_one_iff]; exact hq_not_p
        have hqc_lt : p.valuation K (algebraMap R K (q * c - 1)) < 1 := by
          rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
          exact hqc
        rw [hq1, div_one]
        exact (mul_le_mul' (p.valuation_le_one a) le_rfl).trans_lt (by rw [one_mul]; exact hqc_lt)
      have h1 : (algebraMap R K (a * c) - x) * ((w⁻¹ : Vˣ) : V).1 = 1 :=
        congr_arg Subtype.val (show (ιR (a * c) - ⟨x, hx⟩) * ((w⁻¹ : Vˣ) : V) = 1 by
          rw [← hw]; exact Units.mul_inv w)
      have hprod : p.valuation K (1 : K) < 1 := by
        rw [← h1, map_mul]
        exact (mul_le_mul' le_rfl ((w⁻¹ : Vˣ) : V).2).trans_lt (by rw [mul_one]; exact hlt1)
      rw [map_one] at hprod
      exact lt_irrefl 1 hprod
  exact AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ p.asIdeal φ fun r hr => by
      rw [← hker] at hr; exact hr)
    ⟨by
      rw [RingHom.injective_iff_ker_eq_bot]
      ext z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      change r ∈ RingHom.ker φ.toRingHom ↔ r ∈ p.asIdeal
      rw [hker],
     fun y => by
      obtain ⟨r, rfl⟩ := hsurj y
      exact ⟨Ideal.Quotient.mk p.asIdeal r, rfl⟩⟩

private lemma finrank_eq_of_algEquiv_residueField {F V A : Type*} [Field F] [CommRing V]
    [IsLocalRing V] [Algebra F V] [CommRing A] [Algebra F A]
    (e : A ≃ₐ[F] IsLocalRing.ResidueField V) :
    Module.finrank F A = Module.finrank F (IsLocalRing.ResidueField V) := by
  let f : A ≃ₗ[F] IsLocalRing.ResidueField V :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun c x => by
        have h1 : e (c • x) = algebraMap F (IsLocalRing.ResidueField V) c * e x := by
          rw [Algebra.smul_def, map_mul, e.commutes]
        rw [h1]
        obtain ⟨v, hv⟩ := IsLocalRing.residue_surjective (e x)
        rw [← hv]
        change IsLocalRing.residue V (algebraMap F V c) * IsLocalRing.residue V v =
          IsLocalRing.residue V (c • v)
        rw [← map_mul, Algebra.smul_def] }
  exact f.finrank_eq

private lemma finrank_residueField_eq_of_algEquiv {F V₁ V₂ : Type*} [Field F]
    [CommRing V₁] [IsLocalRing V₁] [Algebra F V₁]
    [CommRing V₂] [IsLocalRing V₂] [Algebra F V₂]
    (eV : V₁ ≃ₐ[F] V₂) :
    Module.finrank F (IsLocalRing.ResidueField V₁) =
      Module.finrank F (IsLocalRing.ResidueField V₂) := by
  have hmem_iff : ∀ x : V₁, eV x ∈ IsLocalRing.maximalIdeal V₂ ↔ x ∈ IsLocalRing.maximalIdeal V₁ := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    constructor
    · intro h2 h1; exact h2 (h1.map eV.toRingHom)
    · intro h1 h2; exact h1 (by simpa using h2.map eV.symm.toRingHom)
  let q₁ : V₁ →+* IsLocalRing.ResidueField V₂ := (IsLocalRing.residue V₂).comp eV.toRingHom
  let q₂ : V₂ →+* IsLocalRing.ResidueField V₁ := (IsLocalRing.residue V₁).comp eV.symm.toRingHom
  let f : IsLocalRing.ResidueField V₁ →+* IsLocalRing.ResidueField V₂ :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal V₁) q₁ fun x hx => by
      change IsLocalRing.residue V₂ (eV x) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      exact (hmem_iff x).mpr hx
  let g : IsLocalRing.ResidueField V₂ →+* IsLocalRing.ResidueField V₁ :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal V₂) q₂ fun y hy => by
      change IsLocalRing.residue V₁ (eV.symm y) = 0
      rw [IsLocalRing.residue_eq_zero_iff, ← hmem_iff, eV.apply_symm_apply]
      exact hy
  let fLin : IsLocalRing.ResidueField V₁ ≃ₗ[F] IsLocalRing.ResidueField V₂ :=
    { toFun := f
      invFun := g
      left_inv := fun z => by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
        change g (IsLocalRing.residue V₂ (eV x)) = IsLocalRing.residue V₁ x
        change IsLocalRing.residue V₁ (eV.symm (eV x)) = IsLocalRing.residue V₁ x
        rw [eV.symm_apply_apply]
      right_inv := fun z => by
        obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
        change f (IsLocalRing.residue V₁ (eV.symm y)) = IsLocalRing.residue V₂ y
        change IsLocalRing.residue V₂ (eV (eV.symm y)) = IsLocalRing.residue V₂ y
        rw [eV.apply_symm_apply]
      map_add' := f.map_add
      map_smul' := fun c z => by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
        change f (IsLocalRing.residue V₁ (c • x)) = IsLocalRing.residue V₂ (c • eV x)
        change IsLocalRing.residue V₂ (eV (c • x)) = IsLocalRing.residue V₂ (c • eV x)
        rw [map_smul] }
  exact fLin.finrank_eq

/-- `Place.deg F K P` equals the `F`-dimension of the residue field of `(Place.val F K P).valuationSubring`
under any `Algebra F V` satisfying `IsScalarTower F V K`. -/
lemma place_deg_eq_finrank_residueField {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [Algebra F[X] K] [IsScalarTower F[X] (RatFunc F) K] [IsScalarTower F F[X] K]
    [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
    [IsScalarTower F (InftyRing F) K]
    [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K]
    (P : Place F K)
    [instAlg : Algebra F (Place.val F K P).valuationSubring]
    [instTower : IsScalarTower F (Place.val F K P).valuationSubring K] :
    Place.deg F K P =
      Module.finrank F (IsLocalRing.ResidueField (Place.val F K P).valuationSubring) := by
  cases P with
  | inl v =>
    have e := @residueEquivValSubring F (O_fin F K) K _ _ _ _ _ _ _ _ _ v instAlg instTower
    exact finrank_eq_of_algEquiv_residueField e
  | inr w =>
    have e := @residueEquivValSubring F (O_inf F K) K _ _ _ _ _ _ _ _ _ w instAlg instTower
    exact finrank_eq_of_algEquiv_residueField e

private lemma placeValSubring_ne_top_aux {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (InftyRing F) L] [IsScalarTower (InftyRing F) (RatFunc F) L]
    [IsScalarTower F (InftyRing F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    (P : Place F L) : (Place.val F L P).valuationSubring ≠ ⊤ := by
  intro htop
  obtain ⟨π, _, hπ⟩ := Place.exists_uniformizer F L P
  have hmem : π⁻¹ ∈ (Place.val F L P).valuationSubring := by rw [htop]; trivial
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg] at hmem
  have h1 : (1 : ℤ) ≤ 0 := WithZero.exp_le_exp.mp (by rw [WithZero.exp_zero]; exact hmem)
  omega

private lemma placeValSubring_mem_F_aux {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (InftyRing F) L] [IsScalarTower (InftyRing F) (RatFunc F) L]
    [IsScalarTower F (InftyRing F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    (P : Place F L) (c : F) : algebraMap F L c ∈ (Place.val F L P).valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff]
  cases P with
  | inl v =>
    change v.valuation L (algebraMap F L c) ≤ 1
    rw [IsScalarTower.algebraMap_apply F (O_fin F L) L]; exact v.valuation_le_one _
  | inr w =>
    change w.valuation L (algebraMap F L c) ≤ 1
    rw [IsScalarTower.algebraMap_apply F (O_inf F L) L]; exact w.valuation_le_one _

end PlaceResidue

/-! ## Section 2: Generator Change Place Bijection (`deg(poleDiv(u)) = [K : F(u)]`) -/

section ChangeGenerator

/-- Canonical bijection between places of `K / F` with respect to two different separating
generators `X` and `u`, preserving `Place.val`, `Place.ord`, and `Place.deg`! -/
theorem exists_place_equiv_of_ringEquiv
    {F K₁ K₂ : Type*} [Field F] [Field K₁] [Field K₂] [Algebra F K₁] [Algebra F K₂]
    [Algebra (RatFunc F) K₁] [IsScalarTower F (RatFunc F) K₁]
    [Algebra F[X] K₁] [IsScalarTower F[X] (RatFunc F) K₁] [IsScalarTower F F[X] K₁]
    [Algebra (InftyRing F) K₁] [IsScalarTower (InftyRing F) (RatFunc F) K₁]
    [IsScalarTower F (InftyRing F) K₁]
    [FiniteDimensional (RatFunc F) K₁] [Algebra.IsSeparable (RatFunc F) K₁]
    [Algebra (RatFunc F) K₂] [IsScalarTower F (RatFunc F) K₂]
    [Algebra F[X] K₂] [IsScalarTower F[X] (RatFunc F) K₂] [IsScalarTower F F[X] K₂]
    [Algebra (InftyRing F) K₂] [IsScalarTower (InftyRing F) (RatFunc F) K₂]
    [IsScalarTower F (InftyRing F) K₂]
    [FiniteDimensional (RatFunc F) K₂] [Algebra.IsSeparable (RatFunc F) K₂]
    (σ : K₁ ≃ₐ[F] K₂) :
    ∃ e : Place F K₁ ≃ Place F K₂,
      (∀ P x, Place.val F K₂ (e P) (σ x) = Place.val F K₁ P x) ∧
      (∀ P x, Place.ord F K₂ (e P) (σ x) = Place.ord F K₁ P x) ∧
      (∀ P, Place.deg F K₂ (e P) = Place.deg F K₁ P) := by
  -- Pushforward of a valuation subring along `σ : K₁ ≃ₐ[F] K₂`:
  let mapV : ValuationSubring K₁ → ValuationSubring K₂ := fun V =>
    { toSubring := V.toSubring.map σ.toRingHom
      mem_or_inv_mem' := fun y => by
        obtain ⟨x, rfl⟩ := σ.surjective y
        rcases V.mem_or_inv_mem x with hx | hx
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨x⁻¹, hx, map_inv₀ σ x⟩ }
  let invV : ValuationSubring K₂ → ValuationSubring K₁ := fun V =>
    { toSubring := V.toSubring.map σ.symm.toRingHom
      mem_or_inv_mem' := fun x => by
        obtain ⟨y, rfl⟩ := σ.symm.surjective x
        rcases V.mem_or_inv_mem y with hy | hy
        · exact Or.inl ⟨y, hy, rfl⟩
        · exact Or.inr ⟨y⁻¹, hy, map_inv₀ σ.symm y⟩ }
  have hmap_ne_top : ∀ V : ValuationSubring K₁, V ≠ ⊤ → mapV V ≠ ⊤ := fun V hne htop => by
    apply hne; ext x; simp only [ValuationSubring.mem_top, iff_true]
    have hmem : σ x ∈ mapV V := by rw [htop]; trivial
    obtain ⟨x', hx', hxx'⟩ := hmem
    exact σ.injective hxx' ▸ hx'
  have hinv_ne_top : ∀ V : ValuationSubring K₂, V ≠ ⊤ → invV V ≠ ⊤ := fun V hne htop => by
    apply hne; ext y; simp only [ValuationSubring.mem_top, iff_true]
    have hmem : σ.symm y ∈ invV V := by rw [htop]; trivial
    obtain ⟨y', hy', hyy'⟩ := hmem
    exact σ.symm.injective hyy' ▸ hy'
  have hmap_inv : ∀ V : ValuationSubring K₂, mapV (invV V) = V := fun V => by
    ext y; constructor
    · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩; simpa using hy'
    · intro hy; exact ⟨σ.symm y, ⟨y, hy, rfl⟩, σ.apply_symm_apply y⟩
  have hinv_map : ∀ V : ValuationSubring K₁, invV (mapV V) = V := fun V => by
    ext x; constructor
    · rintro ⟨y, ⟨x', hx', rfl⟩, rfl⟩; simpa using hx'
    · intro hx; exact ⟨σ x, ⟨x, hx, rfl⟩, σ.symm_apply_apply x⟩
  have hfwd : ∀ P : Place F K₁,
      ∃! Q : Place F K₂, (Place.val F K₂ Q).valuationSubring = mapV (Place.val F K₁ P).valuationSubring :=
    fun P => exists_unique_place_of_valuationSubring (C := F) (L := K₂)
      (mapV (Place.val F K₁ P).valuationSubring)
      (fun c => ⟨algebraMap F K₁ c, placeValSubring_mem_F_aux P c, σ.commutes c⟩)
      (hmap_ne_top _ (placeValSubring_ne_top_aux P))
  have hbwd : ∀ Q : Place F K₂,
      ∃! P : Place F K₁, (Place.val F K₁ P).valuationSubring = invV (Place.val F K₂ Q).valuationSubring :=
    fun Q => exists_unique_place_of_valuationSubring (C := F) (L := K₁)
      (invV (Place.val F K₂ Q).valuationSubring)
      (fun c => ⟨algebraMap F K₂ c, placeValSubring_mem_F_aux Q c, σ.symm.commutes c⟩)
      (hinv_ne_top _ (placeValSubring_ne_top_aux Q))
  let toFun : Place F K₁ → Place F K₂ := fun P => (hfwd P).choose
  let invFun : Place F K₂ → Place F K₁ := fun Q => (hbwd Q).choose
  have hto_spec : ∀ P, (Place.val F K₂ (toFun P)).valuationSubring =
      mapV (Place.val F K₁ P).valuationSubring := fun P => (hfwd P).choose_spec.1
  have hinv_spec : ∀ Q, (Place.val F K₁ (invFun Q)).valuationSubring =
      invV (Place.val F K₂ Q).valuationSubring := fun Q => (hbwd Q).choose_spec.1
  let e : Place F K₁ ≃ Place F K₂ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun P => by
        have h1 : (Place.val F K₁ (invFun (toFun P))).valuationSubring =
            (Place.val F K₁ P).valuationSubring := by
          rw [hinv_spec, hto_spec, hinv_map]
        exact (exists_unique_place_of_valuationSubring (C := F) (L := K₁)
          (Place.val F K₁ P).valuationSubring (placeValSubring_mem_F_aux P)
          (placeValSubring_ne_top_aux P)).unique h1 rfl
      right_inv := fun Q => by
        have h1 : (Place.val F K₂ (toFun (invFun Q))).valuationSubring =
            (Place.val F K₂ Q).valuationSubring := by
          rw [hto_spec, hinv_spec, hmap_inv]
        exact (exists_unique_place_of_valuationSubring (C := F) (L := K₂)
          (Place.val F K₂ Q).valuationSubring (placeValSubring_mem_F_aux Q)
          (placeValSubring_ne_top_aux Q)).unique h1 rfl }
  -- Prove `Place.val` preservation by transporting `v₁` along `σ` via `valuation_eq_of_valuationSubring_eq`:
  have hval_eq : ∀ P x, Place.val F K₂ (e P) (σ x) = Place.val F K₁ P x := by
    intro P x
    -- Construct the transported Dedekind ring `R₁'` inside `K₂` via `σ`? Even simpler:
    -- `w₁ := Place.val F K₁ P` and `w₂ := (Place.val F K₂ (e P)).comap σ.toRingHom` are both
    -- discrete `ℤᵐ⁰`-valuations on `K₁` with the EXACT SAME valuation subring!
    -- Wait: prove directly using uniformizers `π₁` of `P` and `π₂` of `e P` (15 lines)!
    by_cases hx0 : x = 0
    · subst hx0; simp
    obtain ⟨π₁, hπ₁0, hπ₁⟩ := Place.exists_uniformizer F K₁ P
    obtain ⟨π₂, hπ₂0, hπ₂⟩ := Place.exists_uniformizer F K₂ (e P)
    have hle_iff : ∀ y : K₁, Place.val F K₂ (e P) (σ y) ≤ 1 ↔ Place.val F K₁ P y ≤ 1 := by
      intro y
      change σ y ∈ (Place.val F K₂ (toFun P)).valuationSubring ↔ y ∈ (Place.val F K₁ P).valuationSubring
      rw [hto_spec]
      exact ⟨fun ⟨z, hz, hzy⟩ => σ.injective hzy ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
    have hlt_iff : ∀ y : K₁, y ≠ 0 → (Place.val F K₂ (e P) (σ y) < 1 ↔ Place.val F K₁ P y < 1) := by
      intro y hy
      have h1 : Place.val F K₁ P y < 1 ↔ ¬ Place.val F K₁ P y⁻¹ ≤ 1 := by
        rw [map_inv₀, not_le]
        exact (one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy))).symm
      have h2 : Place.val F K₂ (e P) (σ y) < 1 ↔ ¬ Place.val F K₂ (e P) (σ y⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀, not_le]
        exact (one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr
          ((Valuation.ne_zero_iff _).mpr (by simpa using hy)))).symm
      rw [h1, h2, hle_iff]
    have heq1_iff : ∀ y : K₁, y ≠ 0 → (Place.val F K₂ (e P) (σ y) = 1 ↔ Place.val F K₁ P y = 1) := by
      intro y hy; constructor <;> intro h
      · exact le_antisymm ((hle_iff y).mp h.le) (not_lt.mp fun hlt => (lt_irrefl (1 : WithZero (Multiplicative ℤ)))
          (h ▸ (hlt_iff y hy).mpr hlt))
      · exact le_antisymm ((hle_iff y).mpr h.le) (not_lt.mp fun hlt => (lt_irrefl (1 : WithZero (Multiplicative ℤ)))
          (h ▸ (hlt_iff y hy).mp hlt))
    have hπ₁_lt : Place.val F K₂ (e P) (σ π₁) < 1 :=
      (hlt_iff π₁ hπ₁0).mpr (by rw [hπ₁, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hπ₂_lt : Place.val F K₁ P (σ.symm π₂) < 1 :=
      (hlt_iff (σ.symm π₂) (by simpa using hπ₂0)).mp (by
        rw [σ.apply_symm_apply, hπ₂, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hπ₁_le : Place.val F K₂ (e P) (σ π₁) ≤ WithZero.exp (-1 : ℤ) := by
      have hne : Place.val F K₂ (e P) (σ π₁) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by simpa using hπ₁0)
      rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hπ₁_lt
      rw [← WithZero.exp_log hne, WithZero.exp_le_exp]; omega
    have hπ₂_le : Place.val F K₁ P (σ.symm π₂) ≤ WithZero.exp (-1 : ℤ) := by
      have hne : Place.val F K₁ P (σ.symm π₂) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by simpa using hπ₂0)
      rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hπ₂_lt
      rw [← WithZero.exp_log hne, WithZero.exp_le_exp]; omega
    have hπ₁_eq : Place.val F K₂ (e P) (σ π₁) = WithZero.exp (-1 : ℤ) := by
      apply le_antisymm hπ₁_le
      by_contra hlt
      push Not at hlt
      have hdiv_lt : Place.val F K₂ (e P) (σ (π₁ / σ.symm π₂)) < 1 := by
        rw [map_div₀, σ.apply_symm_apply, map_div₀, hπ₂]
        have hpos : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-1 : ℤ) := WithZero.zero_lt_coe _
        exact (div_lt_one₀ hpos).mpr hlt
      have hdiv_lt1 : Place.val F K₁ P (π₁ / σ.symm π₂) < 1 :=
        (hlt_iff _ (div_ne_zero hπ₁0 (by simpa using hπ₂0))).mp hdiv_lt
      rw [map_div₀, hπ₁] at hdiv_lt1
      have hpos : (0 : WithZero (Multiplicative ℤ)) < Place.val F K₁ P (σ.symm π₂) :=
        WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr (by simpa using hπ₂0))
      have hlt_exp : WithZero.exp (-1 : ℤ) < Place.val F K₁ P (σ.symm π₂) :=
        (div_lt_one₀ hpos).mp hdiv_lt1
      exact not_lt.mpr hπ₂_le hlt_exp
    -- Now write `x = u * π₁ ^ k` with `Place.val F K₁ P u = 1`:
    let k : ℤ := Place.ord F K₁ P x
    have hk_val : Place.val F K₁ P x = WithZero.exp (-k) := by
      change Place.val F K₁ P x = WithZero.exp (-(if x = 0 then 0 else -WithZero.log (Place.val F K₁ P x)))
      rw [ite_eq_right hx0, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx0)]
    let u : K₁ := x / π₁ ^ k
    have hu0 : u ≠ 0 := div_ne_zero hx0 (zpow_ne_zero k hπ₁0)
    have hu1 : Place.val F K₁ P u = 1 := by
      dsimp only [u]
      rw [map_div₀, map_zpow₀, hk_val, hπ₁, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
        div_self (WithZero.coe_ne_zero)]
    have hu2 : Place.val F K₂ (e P) (σ u) = 1 := (heq1_iff u hu0).mpr hu1
    have hx_eq : x = u * π₁ ^ k := (div_mul_cancel₀ x (zpow_ne_zero k hπ₁0)).symm
    rw [hx_eq, map_mul, map_zpow₀, map_mul, map_zpow₀, map_mul, map_zpow₀, hu1, hu2, one_mul, one_mul, hπ₁, hπ₁_eq]
  have hord_eq : ∀ P x, Place.ord F K₂ (e P) (σ x) = Place.ord F K₁ P x := by
    intro P x
    by_cases hx0 : x = 0
    · subst hx0; simp [Place.ord]
    · have hσx0 : σ x ≠ 0 := by simpa using hx0
      unfold Place.ord
      rw [ite_eq_right hx0, ite_eq_right hσx0, hval_eq P x]
  have hdeg_eq : ∀ P, Place.deg F K₂ (e P) = Place.deg F K₁ P := by
    intro P
    let V₁ := (Place.val F K₁ P).valuationSubring
    let V₂ := (Place.val F K₂ (e P)).valuationSubring
    let : Algebra F V₁ :=
      RingHom.toAlgebra ((algebraMap F K₁).codRestrict V₁.toSubring fun c => placeValSubring_mem_F_aux P c)
    let : Algebra F V₂ :=
      RingHom.toAlgebra ((algebraMap F K₂).codRestrict V₂.toSubring fun c => placeValSubring_mem_F_aux (e P) c)
    have : IsScalarTower F V₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower F V₂ K₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [place_deg_eq_finrank_residueField P, place_deg_eq_finrank_residueField (e P)]
    let eV : V₁ ≃ₐ[F] V₂ :=
      { toFun := fun x => ⟨σ x.1, by
          change σ x.1 ∈ (Place.val F K₂ (toFun P)).valuationSubring
          rw [hto_spec]; exact ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨σ.symm y.1, by
          have hy : y.1 ∈ mapV V₁ := hto_spec P ▸ y.2
          obtain ⟨x, hx, hxy⟩ := hy
          have hxy' : σ x = y.1 := hxy
          rw [← hxy', σ.symm_apply_apply]; exact hx⟩
        left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1)
        map_mul' := fun a b => Subtype.ext (map_mul σ a.1 b.1)
        map_add' := fun a b => Subtype.ext (map_add σ a.1 b.1)
        commutes' := fun c => Subtype.ext (σ.commutes c) }
    exact (finrank_residueField_eq_of_algEquiv eV).symm
  exact ⟨e, hval_eq, hord_eq, hdeg_eq⟩

/-- The pole divisor of a nonzero element `u ∈ K` on `K / F`:
`poleDivElem F K u P = max 0 (-Place.ord F K P u)`. -/
def poleDivElem (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [Algebra F[X] K] [IsScalarTower F[X] (RatFunc F) K] [IsScalarTower F F[X] K]
    [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
    [IsScalarTower F (InftyRing F) K]
    [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K]
    (u : K) : Divisor F K :=
  (principalDiv F K u).mapRange (fun n => max 0 (-n)) (by simp)

lemma poleDivElem_apply {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [Algebra F[X] K] [IsScalarTower F[X] (RatFunc F) K] [IsScalarTower F F[X] K]
    [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
    [IsScalarTower F (InftyRing F) K]
    [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K]
    {u : K} (hu : u ≠ 0) (P : Place F K) :
    poleDivElem F K u P = max 0 (-Place.ord F K P u) := by
  simp only [poleDivElem, Finsupp.mapRange_apply, principalDiv_apply F K hu]

/-- For the generator `X = algebraMap (RatFunc F) K RatFunc.X`, `poleDivElem F K X = poleDivX F K`. -/
lemma poleDivElem_X {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [Algebra F[X] K] [IsScalarTower F[X] (RatFunc F) K] [IsScalarTower F F[X] K]
    [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
    [IsScalarTower F (InftyRing F) K]
    [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K] :
    poleDivElem F K (algebraMap (RatFunc F) K RatFunc.X) = poleDivX F K := by
  have hX0 : algebraMap (RatFunc F) K RatFunc.X ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
  ext P
  rw [poleDivElem_apply hX0]
  cases P with
  | inl v =>
    rw [poleDivX_inl]
    have hnn : 0 ≤ Place.ord F K (Sum.inl v) (algebraMap (RatFunc F) K RatFunc.X) := by
      have hle : Place.val F K (Sum.inl v) (algebraMap (RatFunc F) K RatFunc.X) ≤ 1 := by
        have hXeq : algebraMap (RatFunc F) K RatFunc.X = algebraMap F[X] K Polynomial.X := by
          rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) K, RatFunc.algebraMap_X]
        rw [hXeq]
        change v.valuation K (algebraMap F[X] K Polynomial.X) ≤ 1
        rw [IsScalarTower.algebraMap_apply F[X] (O_fin F K) K]; exact v.valuation_le_one _
      unfold Place.ord; rw [ite_eq_right hX0]
      have hne : Place.val F K (Sum.inl v) (algebraMap (RatFunc F) K RatFunc.X) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr hX0
      rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
      omega
    exact max_eq_left (by omega)
  | inr w =>
    rw [poleDivX_inr]
    have hord : Place.ord F K (Sum.inr w) (algebraMap (RatFunc F) K RatFunc.X) =
        -(w.asIdeal.ramificationIdx (InftyRing F) : ℤ) := by
      have hlo := inftyPlace_liesOver F K w
      have hval_inv : w.valuation K (algebraMap (RatFunc F) K (RatFunc.X)⁻¹) =
          WithZero.exp (-(w.asIdeal.ramificationIdx (InftyRing F) : ℤ)) := by
        have hmem_inf : (RatFunc.X : RatFunc F)⁻¹ ∈ InftyRing F := by
          rw [Valuation.mem_valuationSubring_iff, inftyVal_X_inv]
          exact WithZero.exp_le_exp.mpr (by omega)
        have h1 : algebraMap (RatFunc F) K (RatFunc.X)⁻¹ =
            algebraMap (InftyRing F) K ⟨(RatFunc.X : RatFunc F)⁻¹, hmem_inf⟩ :=
          (IsScalarTower.algebraMap_apply (InftyRing F) (RatFunc F) K ⟨(RatFunc.X : RatFunc F)⁻¹, hmem_inf⟩).symm
        rw [h1, IsScalarTower.algebraMap_apply (InftyRing F) (RatFunc F) K,
          ← HeightOneSpectrum.valuation_liesOver (A := InftyRing F) (K := RatFunc F) (L := K)
            (inftyMaxIdeal F) w,
          HeightOneSpectrum.valuation_of_algebraMap]
        have hXinv_val : (inftyMaxIdeal F).intValuation ⟨(RatFunc.X : RatFunc F)⁻¹, hmem_inf⟩ =
            WithZero.exp (-1 : ℤ) := by
          rw [← HeightOneSpectrum.valuation_of_algebraMap (K := RatFunc F),
            inftyMaxIdeal_valuation_eq_inftyVal]
          exact inftyVal_X_inv
        rw [hXinv_val, ← WithZero.exp_nsmul]
        simp
      have hval_X : Place.val F K (Sum.inr w) (algebraMap (RatFunc F) K RatFunc.X) =
          WithZero.exp (w.asIdeal.ramificationIdx (InftyRing F) : ℤ) := by
        have hinv : algebraMap (RatFunc F) K RatFunc.X =
            (algebraMap (RatFunc F) K (RatFunc.X)⁻¹)⁻¹ := by
          rw [map_inv₀, inv_inv]
        change w.valuation K (algebraMap (RatFunc F) K RatFunc.X) = _
        rw [hinv, map_inv₀, hval_inv, ← WithZero.exp_neg, neg_neg]
      unfold Place.ord; rw [ite_eq_right hX0, hval_X, WithZero.log_exp]
    rw [hord, neg_neg]
    exact max_eq_right (Nat.cast_nonneg _)

/-- **Generator-Change Pole-Degree Identity**: if `u ∈ K` is transcendental over `F` and
`K` is finite separable over `F(u)` (packaged as a `RatFunc F`-algebra structure `K₂` with
`σ : K ≃ₐ[F] K₂` sending `u ↦ X`), then `deg_F(poleDivElem F K u) = [K₂ : RatFunc F]`! -/
theorem deg_poleDivElem_eq_finrank
    {F K₁ K₂ : Type*} [Field F] [Field K₁] [Field K₂] [Algebra F K₁] [Algebra F K₂]
    [Algebra (RatFunc F) K₁] [IsScalarTower F (RatFunc F) K₁]
    [Algebra F[X] K₁] [IsScalarTower F[X] (RatFunc F) K₁] [IsScalarTower F F[X] K₁]
    [Algebra (InftyRing F) K₁] [IsScalarTower (InftyRing F) (RatFunc F) K₁]
    [IsScalarTower F (InftyRing F) K₁]
    [FiniteDimensional (RatFunc F) K₁] [Algebra.IsSeparable (RatFunc F) K₁]
    [Algebra (RatFunc F) K₂] [IsScalarTower F (RatFunc F) K₂]
    [Algebra F[X] K₂] [IsScalarTower F[X] (RatFunc F) K₂] [IsScalarTower F F[X] K₂]
    [Algebra (InftyRing F) K₂] [IsScalarTower (InftyRing F) (RatFunc F) K₂]
    [IsScalarTower F (InftyRing F) K₂]
    [FiniteDimensional (RatFunc F) K₂] [Algebra.IsSeparable (RatFunc F) K₂]
    (σ : K₁ ≃ₐ[F] K₂) (u : K₁) (hu : σ u = algebraMap (RatFunc F) K₂ RatFunc.X) :
    Divisor.deg F K₁ (poleDivElem F K₁ u) = (Module.finrank (RatFunc F) K₂ : ℤ) := by
  obtain ⟨e, _, hord, hdeg⟩ := exists_place_equiv_of_ringEquiv σ
  have hX0 : algebraMap (RatFunc F) K₂ RatFunc.X ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc F) K₂).injective).mpr RatFunc.X_ne_zero
  have hu0 : u ≠ 0 := fun h0 => hX0 (by rw [← hu, h0, map_zero])
  have heq : Divisor.deg F K₁ (poleDivElem F K₁ u) = Divisor.deg F K₂ (poleDivX F K₂) := by
    rw [← poleDivElem_X (F := F) (K := K₂)]
    have hcoeff : ∀ P : Place F K₁,
        poleDivElem F K₂ (algebraMap (RatFunc F) K₂ RatFunc.X) (e P) = poleDivElem F K₁ u P := by
      intro P
      rw [poleDivElem_apply hX0, poleDivElem_apply hu0, ← hu, hord P u]
    unfold Divisor.deg
    rw [Finsupp.sum, Finsupp.sum]
    have hsupp : (poleDivElem F K₂ (algebraMap (RatFunc F) K₂ RatFunc.X)).support =
        (poleDivElem F K₁ u).support.map e.toEmbedding := by
      ext Q
      simp only [Finsupp.mem_support_iff, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hQ
        refine ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩
        rwa [← hcoeff (e.symm Q), e.apply_symm_apply Q]
      · rintro ⟨P, hP, rfl⟩
        rwa [hcoeff P]
    rw [hsupp, Finset.sum_map]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [Equiv.toEmbedding_apply, hcoeff P, hdeg P]
  rw [heq, deg_poleDivX F K₂]

end ChangeGenerator

/-! ## Section 3: Relative Constant Field `constField F K` and Tame Pushforward Bounds -/

section ConstantFieldDef

variable (F K : Type*) [Field F] [Field K] [Algebra F K]

/-- The relative algebraic closure `F' = {x : K | IsAlgebraic F x}` of `F` in `K`. -/
def constField : IntermediateField F K where
  toSubalgebra := integralClosure F K
  inv_mem' x hx := by
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact zero_mem (integralClosure F K)
    · have halg : IsAlgebraic F x := IsIntegral.isAlgebraic hx
      exact (halg.inv).isIntegral

lemma mem_constField_iff (x : K) : x ∈ constField F K ↔ IsAlgebraic F x :=
  ⟨fun h => h.isAlgebraic, fun h => h.isIntegral⟩

/-- `constField F K` is a full field of constants inside `K`! -/
instance isConstantField_constField : IsConstantField (constField F K) K where
  mem_range_of_isAlgebraic {x} hx := by
    have : Algebra.IsIntegral F (constField F K) := ⟨fun y => isIntegral_algebraMap_iff.mp y.2⟩
    have hxF : IsIntegral F x := isIntegral_trans (R := F) (A := constField F K) x hx.isIntegral
    exact ⟨⟨x, hxF⟩, rfl⟩

/-- Opaque type synonym `ConstFiber F K` carrying `K` as a function field over `constField F K`
with zero `Algebra` instance diamonds! -/
def ConstFiber (_F K : Type*) : Type _ := K

/-- Fast high-priority `SMul` shortcut definitionally equal (`rfl`) to the default
`(ValuationSubring.instAlgebraSubtypeMem (InftyRing E)).toSMul`, avoiding expensive `Subring`
search when `E` is an `IntermediateField`. -/
instance (priority := high) instSMulInftyRingRatFunc (E : Type*) [Field E] :
    SMul (InftyRing E) (RatFunc E) :=
  (ValuationSubring.instAlgebraSubtypeMem (InftyRing E)).toSMul

private def ratFuncMapConstPoly : F[X] →+* RatFunc (constField F K) :=
  (algebraMap (Polynomial (constField F K)) (RatFunc (constField F K))).comp
    (Polynomial.mapRingHom (algebraMap F (constField F K)))

private lemma ratFuncMapConstPoly_injective : Function.Injective (ratFuncMapConstPoly F K) :=
  (IsFractionRing.injective (Polynomial (constField F K)) (RatFunc (constField F K))).comp
    (Polynomial.map_injective _ (algebraMap F (constField F K)).injective)

/-- Canonical field embedding `RatFunc F →+* RatFunc (constField F K)` lifting coefficient inclusion. -/
def ratFuncMapConst : RatFunc F →+* RatFunc (constField F K) :=
  IsFractionRing.lift (ratFuncMapConstPoly_injective F K)

lemma ratFuncMapConst_algebraMap (g : F[X]) :
    ratFuncMapConst F K (algebraMap F[X] (RatFunc F) g) =
      algebraMap (Polynomial (constField F K)) (RatFunc (constField F K))
        (g.map (algebraMap F (constField F K))) :=
  IsFractionRing.lift_algebraMap (ratFuncMapConstPoly_injective F K) g

lemma ratFuncMapConst_C (c : F) :
    ratFuncMapConst F K (RatFunc.C c) = RatFunc.C (algebraMap F (constField F K) c) := by
  change ratFuncMapConst F K (algebraMap F[X] (RatFunc F) (Polynomial.C c)) = _
  rw [ratFuncMapConst_algebraMap, Polynomial.map_C]
  rfl

lemma ratFuncMapConst_X :
    ratFuncMapConst F K RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncMapConst_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

end ConstantFieldDef

section ConstantFieldBase

variable (F K : Type*) [Field F] [Field K] [Algebra F K]
variable [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]

/-- `X_K = algebraMap (RatFunc F) K RatFunc.X` is transcendental over `constField F K`. -/
lemma transcendental_X_over_constField :
    Transcendental (constField F K) (algebraMap (RatFunc F) K RatFunc.X) := by
  intro halg
  have : Algebra.IsIntegral F (constField F K) := ⟨fun y => isIntegral_algebraMap_iff.mp y.2⟩
  have hxF : IsAlgebraic F (algebraMap (RatFunc F) K RatFunc.X) :=
    (isIntegral_trans (R := F) (A := constField F K) _ halg.isIntegral).isAlgebraic
  obtain ⟨p, hp0, hp⟩ := hxF
  have hp_rat : Polynomial.aeval (RatFunc.X : RatFunc F) p = 0 := by
    apply (algebraMap (RatFunc F) K).injective
    rw [map_zero]
    have hcomp : IsScalarTower.toAlgHom F (RatFunc F) K (Polynomial.aeval (RatFunc.X : RatFunc F) p) =
        Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X) p := by
      rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F (RatFunc F) K)]
      rfl
    exact hcomp.trans hp
  have hrat_eq : ∀ q : F[X], Polynomial.aeval (RatFunc.X : RatFunc F) q = algebraMap F[X] (RatFunc F) q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_X]
      rfl
  rw [hrat_eq p] at hp_rat
  exact hp0 ((map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mp hp_rat)

private def ratFuncConstPoly : Polynomial (constField F K) →ₐ[constField F K] K :=
  Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X)

private lemma ratFuncConstPoly_injective : Function.Injective (ratFuncConstPoly F K) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  ext p
  simp only [RingHom.mem_ker, Ideal.mem_bot]
  refine ⟨fun hp => ?_, fun h0 => by rw [h0, map_zero]⟩
  by_contra hp0
  exact transcendental_X_over_constField F K ⟨p, hp0, hp⟩

/-- Canonical `constField F K`-algebra embedding `RatFunc (constField F K) →ₐ K` sending `X ↦ X_K`. -/
def ratFuncConstToK : RatFunc (constField F K) →ₐ[constField F K] K :=
  IsFractionRing.liftAlgHom (K := RatFunc (constField F K)) (ratFuncConstPoly_injective F K)

lemma ratFuncConstToK_algebraMap (g : Polynomial (constField F K)) :
    ratFuncConstToK F K (algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)) g) =
      Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X) g :=
  IsFractionRing.lift_algebraMap (ratFuncConstPoly_injective F K) g

lemma ratFuncConstToK_X :
    ratFuncConstToK F K RatFunc.X = algebraMap (RatFunc F) K RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncConstToK_algebraMap, Polynomial.aeval_X]

lemma ratFuncConstToK_map_ratFunc (r : RatFunc F) :
    ratFuncConstToK F K (ratFuncMapConst F K r) = algebraMap (RatFunc F) K r := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := F[X]) r
  have hpoly : ∀ g : F[X],
      ratFuncConstToK F K (ratFuncMapConst F K (algebraMap F[X] (RatFunc F) g)) =
        algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) g) := by
    intro g
    rw [ratFuncMapConst_algebraMap, ratFuncConstToK_algebraMap, Polynomial.aeval_map_algebraMap]
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_X]
      congr 1
      change algebraMap F K c = algebraMap (RatFunc F) K (RatFunc.C c)
      exact IsScalarTower.algebraMap_apply F (RatFunc F) K c
  rw [map_div₀, map_div₀, map_div₀, hpoly p, hpoly q]

namespace ConstFiber

instance instField : Field (ConstFiber F K) := inferInstanceAs (Field K)

instance instAlgebraConst : Algebra (constField F K) (ConstFiber F K) :=
  inferInstanceAs (Algebra (constField F K) K)

instance instAlgebraRatFuncConst : Algebra (RatFunc (constField F K)) (ConstFiber F K) :=
  (ratFuncConstToK F K).toRingHom.toAlgebra

instance instIsScalarTowerConstRatFunc :
    IsScalarTower (constField F K) (RatFunc (constField F K)) (ConstFiber F K) :=
  IsScalarTower.of_algebraMap_eq fun c => ((ratFuncConstToK F K).commutes c).symm

instance instAlgebraPolyConst : Algebra (Polynomial (constField F K)) (ConstFiber F K) :=
  ((algebraMap (RatFunc (constField F K)) (ConstFiber F K)).comp
    (algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)))).toAlgebra

instance instIsScalarTowerPoly :
    IsScalarTower (Polynomial (constField F K)) (RatFunc (constField F K)) (ConstFiber F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instIsScalarTowerConstPoly :
    IsScalarTower (constField F K) (Polynomial (constField F K)) (ConstFiber F K) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap (constField F K) (ConstFiber F K) c =
      algebraMap (RatFunc (constField F K)) (ConstFiber F K)
        (algebraMap (Polynomial (constField F K)) (RatFunc (constField F K))
          (algebraMap (constField F K) (Polynomial (constField F K)) c))
    rw [← IsScalarTower.algebraMap_apply (constField F K) (Polynomial (constField F K)) (RatFunc (constField F K)),
      ← IsScalarTower.algebraMap_apply (constField F K) (RatFunc (constField F K)) (ConstFiber F K)]

instance instAlgebraInftyConst : Algebra (InftyRing (constField F K)) (ConstFiber F K) :=
  ((algebraMap (RatFunc (constField F K)) (ConstFiber F K)).comp
    (algebraMap (InftyRing (constField F K)) (RatFunc (constField F K)))).toAlgebra

instance instIsScalarTowerInfty :
    IsScalarTower (InftyRing (constField F K)) (RatFunc (constField F K)) (ConstFiber F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instIsScalarTowerConstInfty :
    IsScalarTower (constField F K) (InftyRing (constField F K)) (ConstFiber F K) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap (constField F K) (ConstFiber F K) c =
      algebraMap (RatFunc (constField F K)) (ConstFiber F K)
        (algebraMap (InftyRing (constField F K)) (RatFunc (constField F K))
          (algebraMap (constField F K) (InftyRing (constField F K)) c))
    rw [← IsScalarTower.algebraMap_apply (constField F K) (InftyRing (constField F K)) (RatFunc (constField F K)),
      ← IsScalarTower.algebraMap_apply (constField F K) (RatFunc (constField F K)) (ConstFiber F K)]

instance instIsConstantField : IsConstantField (constField F K) (ConstFiber F K) :=
  isConstantField_constField F K

/-- Natural `RatFunc F`-algebra structure on `RatFunc (constField F K)` via `ratFuncMapConst`. -/
@[instance_reducible]
def algRatFunc : Algebra (RatFunc F) (RatFunc (constField F K)) :=
  (ratFuncMapConst F K).toAlgebra

lemma isScalarTower_ratFunc :
    letI := algRatFunc F K
    letI : Algebra (RatFunc F) (ConstFiber F K) := inferInstanceAs (Algebra (RatFunc F) K)
    IsScalarTower (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K) := by
  let : Algebra (RatFunc F) (RatFunc (constField F K)) := algRatFunc F K
  let : Algebra (RatFunc F) (ConstFiber F K) := inferInstanceAs (Algebra (RatFunc F) K)
  exact IsScalarTower.of_algebraMap_eq fun r => (ratFuncConstToK_map_ratFunc F K r).symm

instance instFiniteDimensional [FiniteDimensional (RatFunc F) K] :
    FiniteDimensional (RatFunc (constField F K)) (ConstFiber F K) := by
  let : Algebra (RatFunc F) (RatFunc (constField F K)) := algRatFunc F K
  let : Algebra (RatFunc F) (ConstFiber F K) := inferInstanceAs (Algebra (RatFunc F) K)
  have : IsScalarTower (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K) := isScalarTower_ratFunc F K
  have : FiniteDimensional (RatFunc F) (ConstFiber F K) := inferInstanceAs (FiniteDimensional (RatFunc F) K)
  exact Module.Finite.of_restrictScalars_finite (RatFunc F) _ _

instance instIsSeparable [Algebra.IsSeparable (RatFunc F) K] :
    Algebra.IsSeparable (RatFunc (constField F K)) (ConstFiber F K) := by
  let : Algebra (RatFunc F) (RatFunc (constField F K)) := algRatFunc F K
  let : Algebra (RatFunc F) (ConstFiber F K) := inferInstanceAs (Algebra (RatFunc F) K)
  have : IsScalarTower (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K) := isScalarTower_ratFunc F K
  have : Algebra.IsSeparable (RatFunc F) (ConstFiber F K) := inferInstanceAs (Algebra.IsSeparable (RatFunc F) K)
  exact Algebra.isSeparable_tower_top_of_isSeparable (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K)

end ConstFiber

end ConstantFieldBase

section ConstantFieldReduction

variable (F K : Type*) [Field F] [Field K] [Algebra F K]
variable [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
variable [Algebra F[X] K] [IsScalarTower F[X] (RatFunc F) K] [IsScalarTower F F[X] K]
variable [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
variable [IsScalarTower F (InftyRing F) K]
variable [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K]

namespace ConstFiber

omit [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
  [IsScalarTower F (InftyRing F) K] [Algebra.IsSeparable (RatFunc F) K] in
/-- `constField F K` is finite-dimensional over `F`, and `[F' : F] = [F'(X) : F(X)]`. -/
lemma finiteDimensional_constField : FiniteDimensional F (constField F K) := by
  -- Any `F`-linearly independent family in `constField F K` is `RatFunc F`-linearly independent in `K`!
  have hli : ∀ {n : ℕ} (v : Fin n → constField F K),
      LinearIndependent F v → LinearIndependent (RatFunc F) (fun i => (v i : K)) := by
    intro n v hv
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Clear denominators in `F[X]`!
    have hex : ∀ i : Fin n, ∃ p q : F[X], q ≠ 0 ∧ g i = algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q := by
      intro i
      obtain ⟨p, q, hq, heq⟩ := IsFractionRing.div_surjective (A := F[X]) (g i)
      exact ⟨p, q, nonZeroDivisors.ne_zero hq, heq.symm⟩
    choose p q hq0 hgpq using hex
    let D : F[X] := ∏ i : Fin n, q i
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq0 i
    let a : Fin n → F[X] := fun i => p i * (∏ j ∈ Finset.univ.erase i, q j)
    have ha_eq : ∀ i : Fin n, algebraMap F[X] (RatFunc F) (a i) = algebraMap F[X] (RatFunc F) D * g i := by
      intro i
      rw [hgpq i]
      have hD_split : D = q i * ∏ j ∈ Finset.univ.erase i, q j :=
        (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
      have hqR : algebraMap F[X] (RatFunc F) (q i) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (hq0 i)
      dsimp only [a]
      rw [hD_split, map_mul, map_mul]
      field_simp [hqR]
    have hsum_poly : ∑ i : Fin n, (algebraMap F[X] K (a i)) * (v i : K) = 0 := by
      have h1 : ∑ i : Fin n, (algebraMap F[X] (RatFunc F) (a i)) • (v i : K) = 0 := by
        simp_rw [ha_eq, mul_smul, ← Finset.smul_sum, hg, smul_zero]
      simpa only [Algebra.smul_def, IsScalarTower.algebraMap_apply F[X] (RatFunc F) K] using h1
    -- View `∑ a_i(X) * v_i` as a polynomial in `(constField F K)[X]` evaluated at `X_K`!
    let P : Polynomial (constField F K) := ∑ i : Fin n, (a i).map (algebraMap F (constField F K)) * Polynomial.C (v i)
    have hP_eval : Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X) P = 0 := by
      dsimp only [P]
      rw [map_sum]
      have hterm : ∀ i : Fin n,
          Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X)
            ((a i).map (algebraMap F (constField F K)) * Polynomial.C (v i)) =
          algebraMap F[X] K (a i) * (v i : K) := fun i => by
        rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap]
        congr 1
        induction (a i) using Polynomial.induction_on' with
        | add u w hu hw => rw [map_add, map_add, hu, hw]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X]
          have hC : algebraMap F[X] K (Polynomial.C c) = algebraMap F K c :=
            (IsScalarTower.algebraMap_apply F F[X] K c).symm
          have hX : algebraMap F[X] K Polynomial.X = algebraMap (RatFunc F) K RatFunc.X := by
            rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]; rfl
          rw [hC, hX]
      simp_rw [hterm]
      exact hsum_poly
    have hP0 : P = 0 := by
      by_contra hne
      exact transcendental_X_over_constField F K ⟨P, hne, hP_eval⟩
    have ha0 : ∀ i : Fin n, a i = 0 := by
      have hcoeff : ∀ m : ℕ, ∀ i : Fin n, (a i).coeff m = 0 := by
        intro m
        have hPm : P.coeff m = 0 := by rw [hP0, Polynomial.coeff_zero]
        have hexp : P.coeff m = ∑ i : Fin n, ((a i).coeff m) • (v i) := by
          dsimp only [P]
          rw [← Polynomial.lcoeff_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def]
        rw [hexp] at hPm
        exact Fintype.linearIndependent_iff.mp hv (fun i => (a i).coeff m) hPm
      intro i
      ext m
      exact hcoeff m i
    intro i
    have hprod0 : algebraMap F[X] (RatFunc F) D * g i = 0 := by
      rw [← ha_eq i, ha0 i, map_zero]
    have hDR : algebraMap F[X] (RatFunc F) D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hD0
    exact (mul_eq_zero.mp hprod0).resolve_left hDR
  let b := Module.Basis.ofVectorSpace F (constField F K)
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex F (constField F K)) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let d := Module.finrank (RatFunc F) K
    let emb : Fin (d + 1) → Module.Basis.ofVectorSpaceIndex F (constField F K) :=
      fun i => Infinite.natEmbedding _ i.1
    have hinj : Function.Injective emb := fun i j hij =>
      Fin.ext ((Infinite.natEmbedding _).injective hij)
    have hli_d := hli (b ∘ emb) (b.linearIndependent.comp emb hinj)
    have hle := hli_d.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    omega
  let : Fintype (Module.Basis.ofVectorSpaceIndex F (constField F K)) := Fintype.ofFinite _
  exact Module.Finite.of_basis b

omit [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
  [IsScalarTower F (InftyRing F) K] [Algebra.IsSeparable (RatFunc F) K] in
private lemma ratFunc_constField_li :
    letI := finiteDimensional_constField F K
    letI := algRatFunc F K
    LinearIndependent (RatFunc F)
      (fun i : Fin (Module.finrank F (constField F K)) =>
        RatFunc.C (Module.finBasis F (constField F K) i)) := by
  let : FiniteDimensional F (constField F K) := finiteDimensional_constField F K
  let : Algebra (RatFunc F) (RatFunc (constField F K)) := algRatFunc F K
  let b := Module.finBasis F (constField F K)
  let r : ℕ := Module.finrank F (constField F K)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hK : ∑ i : Fin r, g i • (b i : K) = 0 := by
    have h1 := congr_arg (ratFuncConstToK F K) hg
    rw [map_zero, map_sum] at h1
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    · change algebraMap (RatFunc F) K (g i) = ratFuncConstToK F K (ratFuncMapConst F K (g i))
      exact (ratFuncConstToK_map_ratFunc F K (g i)).symm
    · change (b i : K) = ratFuncConstToK F K (algebraMap (constField F K) (RatFunc (constField F K)) (b i))
      rw [(ratFuncConstToK F K).commutes]
      rfl
  have hex : ∀ i : Fin r, ∃ p q : F[X], q ≠ 0 ∧ g i = algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q := by
    intro i; obtain ⟨p, q, hq, heq⟩ := IsFractionRing.div_surjective (A := F[X]) (g i)
    exact ⟨p, q, nonZeroDivisors.ne_zero hq, heq.symm⟩
  choose p q hq0 hgpq using hex
  let D : F[X] := ∏ i : Fin r, q i
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq0 i
  let a : Fin r → F[X] := fun i => p i * (∏ j ∈ Finset.univ.erase i, q j)
  have ha_eq : ∀ i : Fin r, algebraMap F[X] (RatFunc F) (a i) = algebraMap F[X] (RatFunc F) D * g i := by
    intro i; rw [hgpq i]
    have hD_split : D = q i * ∏ j ∈ Finset.univ.erase i, q j :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
    have hqR : algebraMap F[X] (RatFunc F) (q i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (hq0 i)
    dsimp only [a]; rw [hD_split, map_mul, map_mul]; field_simp [hqR]
  have hsum_poly : ∑ i : Fin r, algebraMap F[X] K (a i) * (b i : K) = 0 := by
    have h1 : ∑ i : Fin r, (algebraMap F[X] (RatFunc F) (a i)) • (b i : K) = 0 := by
      simp_rw [ha_eq, mul_smul, ← Finset.smul_sum, hK, smul_zero]
    simpa only [Algebra.smul_def, IsScalarTower.algebraMap_apply F[X] (RatFunc F) K] using h1
  let P : Polynomial (constField F K) := ∑ i : Fin r, (a i).map (algebraMap F (constField F K)) * Polynomial.C (b i)
  have hP_eval : Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X) P = 0 := by
    dsimp only [P]; rw [map_sum]
    have hterm : ∀ i : Fin r,
        Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X)
          ((a i).map (algebraMap F (constField F K)) * Polynomial.C (b i)) =
        algebraMap F[X] K (a i) * (b i : K) := fun i => by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap]; congr 1
      induction (a i) using Polynomial.induction_on' with
      | add u w hu hw => rw [map_add, map_add, hu, hw]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X]
        have hC : algebraMap F[X] K (Polynomial.C c) = algebraMap F K c :=
          (IsScalarTower.algebraMap_apply F F[X] K c).symm
        have hX : algebraMap F[X] K Polynomial.X = algebraMap (RatFunc F) K RatFunc.X := by
          rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]; rfl
        rw [hC, hX]
    simp_rw [hterm]; exact hsum_poly
  have hP0 : P = 0 := by
    by_contra hne; exact transcendental_X_over_constField F K ⟨P, hne, hP_eval⟩
  intro i
  have ha0 : a i = 0 := by
    ext m
    have hPm : P.coeff m = 0 := by rw [hP0, Polynomial.coeff_zero]
    have hexp : P.coeff m = ∑ j : Fin r, ((a j).coeff m) • (b j) := by
      dsimp only [P]
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def]
    rw [hexp] at hPm
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => (a j).coeff m) hPm i
  have hprod0 : algebraMap F[X] (RatFunc F) D * g i = 0 := by rw [← ha_eq i, ha0, map_zero]
  have hDR : algebraMap F[X] (RatFunc F) D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hD0
  exact (mul_eq_zero.mp hprod0).resolve_left hDR

omit [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
  [IsScalarTower F (InftyRing F) K] [Algebra.IsSeparable (RatFunc F) K] in
private lemma ratFunc_constField_span :
    letI := finiteDimensional_constField F K
    letI := algRatFunc F K
    Submodule.span (RatFunc F)
      (Set.range (fun i : Fin (Module.finrank F (constField F K)) =>
        RatFunc.C (Module.finBasis F (constField F K) i))) = ⊤ := by
  let : FiniteDimensional F (constField F K) := finiteDimensional_constField F K
  let : Algebra (RatFunc F) (RatFunc (constField F K)) := algRatFunc F K
  let b := Module.finBasis F (constField F K)
  let r : ℕ := Module.finrank F (constField F K)
  let M : Submodule (RatFunc F) (RatFunc (constField F K)) :=
    Submodule.span (RatFunc F) (Set.range (fun i : Fin r => RatFunc.C (b i)))
  have hC_expand : ∀ c : constField F K,
      RatFunc.C c = ∑ i : Fin r, (RatFunc.C (b.repr c i)) • RatFunc.C (b i) := by
    intro c
    conv_lhs => rw [← b.sum_repr c, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    change RatFunc.C (algebraMap F (constField F K) (b.repr c i)) =
      ratFuncMapConst F K (RatFunc.C (b.repr c i))
    exact (ratFuncMapConst_C F K (b.repr c i)).symm
  have h1_mem : (1 : RatFunc (constField F K)) ∈ M := by
    have hC1 : (1 : RatFunc (constField F K)) =
        ∑ i : Fin r, (RatFunc.C (b.repr 1 i)) • RatFunc.C (b i) := by
      rw [← map_one RatFunc.C, hC_expand 1]
    rw [hC1]
    exact Submodule.sum_mem M fun i _ => Submodule.smul_mem M _ (Submodule.subset_span ⟨i, rfl⟩)
  let S : Subalgebra (RatFunc F) (RatFunc (constField F K)) :=
    { carrier := M
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      one_mem' := h1_mem
      mul_mem' := by
        intro x y hx hy
        obtain ⟨fx, hfx⟩ := (Submodule.mem_span_range_iff_exists_fun (RatFunc F)).mp hx
        obtain ⟨fy, hfy⟩ := (Submodule.mem_span_range_iff_exists_fun (RatFunc F)).mp hy
        have hxy : x * y = ∑ k : Fin r,
            (∑ i : Fin r, ∑ j : Fin r,
              fx i * fy j * RatFunc.C (b.repr (b i * b j) k)) • RatFunc.C (b k) := by
          rw [← hfx, ← hfy, Finset.sum_mul]
          have hstep : ∀ i : Fin r,
              (fx i • RatFunc.C (b i)) * (∑ j : Fin r, fy j • RatFunc.C (b j)) =
                ∑ j : Fin r, ∑ k : Fin r,
                  (fx i * fy j * RatFunc.C (b.repr (b i * b j) k)) • RatFunc.C (b k) := by
            intro i
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_mul_smul_comm, ← map_mul, hC_expand (b i * b j), Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_smul]
          simp_rw [hstep]
          calc ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
                (fx i * fy j * RatFunc.C (b.repr (b i * b j) k)) • RatFunc.C (b k)
              = ∑ i : Fin r, ∑ k : Fin r, ∑ j : Fin r,
                  (fx i * fy j * RatFunc.C (b.repr (b i * b j) k)) • RatFunc.C (b k) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r,
                  (fx i * fy j * RatFunc.C (b.repr (b i * b j) k)) • RatFunc.C (b k) :=
                Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun k _ => by
                rw [Finset.sum_smul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_smul]
        rw [hxy]
        exact Submodule.sum_mem M fun k _ => Submodule.smul_mem M _ (Submodule.subset_span ⟨k, rfl⟩)
      algebraMap_mem' := fun f => by
        simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem M f h1_mem }
  have hfdS : FiniteDimensional (RatFunc F) S :=
    Module.Finite.span_of_finite (RatFunc F) (Set.finite_range _)
  have hS_inv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact S.zero_mem
    · have hlin : Function.Injective (LinearMap.mulLeft (RatFunc F) (⟨x, hx⟩ : S)) := fun a b hab =>
        Subtype.ext (mul_left_cancel₀ hx0 (congr_arg Subtype.val hab))
      have hsurj := LinearMap.surjective_of_injective hlin
      obtain ⟨y, hy⟩ := hsurj 1
      have hy_eq : x⁻¹ = y.1 := by
        apply mul_left_cancel₀ hx0
        rw [mul_inv_cancel₀ hx0]
        exact (congr_arg Subtype.val hy).symm
      exact hy_eq ▸ y.2
  have hpoly_S : ∀ p : Polynomial (constField F K),
      algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)) p ∈ S := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hc : algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)) (Polynomial.C c) ∈ S := by
        change RatFunc.C c ∈ M
        rw [hC_expand c]
        exact Submodule.sum_mem M fun i _ => Submodule.smul_mem M _ (Submodule.subset_span ⟨i, rfl⟩)
      have hX : algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)) Polynomial.X ∈ S := by
        rw [RatFunc.algebraMap_X]
        have h1 : (RatFunc.X : RatFunc (constField F K)) =
            algebraMap (RatFunc F) (RatFunc (constField F K)) RatFunc.X := by
          change (RatFunc.X : RatFunc (constField F K)) = ratFuncMapConst F K RatFunc.X
          exact (ratFuncMapConst_X F K).symm
        exact h1 ▸ S.algebraMap_mem RatFunc.X
      exact S.mul_mem hc (S.pow_mem hX m)
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial (constField F K)) z
  rw [div_eq_mul_inv]
  exact S.mul_mem (hpoly_S p) (hS_inv _ (hpoly_S q))

omit [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
  [IsScalarTower F (InftyRing F) K] in
/-- `[constField F K : F] * [ConstFiber F K : RatFunc (constField F K)] = [K : RatFunc F]`. -/
lemma finrank_constField_mul_constFiber :
    letI := finiteDimensional_constField F K
    Module.finrank F (constField F K) *
        Module.finrank (RatFunc (constField F K)) (ConstFiber F K) =
      Module.finrank (RatFunc F) K := by
  let : FiniteDimensional F (constField F K) := finiteDimensional_constField F K
  let : Algebra (RatFunc F) (RatFunc (constField F K)) := algRatFunc F K
  let : Algebra (RatFunc F) (ConstFiber F K) := inferInstanceAs (Algebra (RatFunc F) K)
  have : IsScalarTower (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K) := isScalarTower_ratFunc F K
  let b := Module.finBasis F (constField F K)
  let r : ℕ := Module.finrank F (constField F K)
  let bRF : Module.Basis (Fin r) (RatFunc F) (RatFunc (constField F K)) :=
    Module.Basis.mk (ratFunc_constField_li F K) (by rw [ratFunc_constField_span F K])
  have hfd_rf : FiniteDimensional (RatFunc F) (RatFunc (constField F K)) := Module.Finite.of_basis bRF
  have hfin_rf : Module.finrank (RatFunc F) (RatFunc (constField F K)) = r := by
    rw [Module.finrank_eq_card_basis bRF, Fintype.card_fin]
  have htower := Module.finrank_mul_finrank (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K)
  rw [hfin_rf] at htower
  exact htower

/-- Canonical place bijection `Place F K ≃ Place (constField F K) (ConstFiber F K)` preserving
valuations and orders, and scaling degrees by `[constField F K : F]`! -/
theorem exists_place_equiv_constField :
    letI := finiteDimensional_constField F K
    ∃ e : Place F K ≃ Place (constField F K) (ConstFiber F K),
      (∀ P x, Place.val (constField F K) (ConstFiber F K) (e P) x = Place.val F K P x) ∧
      (∀ P x, Place.ord (constField F K) (ConstFiber F K) (e P) x = Place.ord F K P x) ∧
      (∀ P, Place.deg F K P =
        Module.finrank F (constField F K) * Place.deg (constField F K) (ConstFiber F K) (e P)) := by
  let : FiniteDimensional F (constField F K) := finiteDimensional_constField F K
  have hval_ne_top_F : ∀ P : Place F K, (Place.val F K P).valuationSubring ≠ ⊤ := fun P htop => by
    obtain ⟨π, _, hπ⟩ := Place.exists_uniformizer F K P
    have hmem : π⁻¹ ∈ (Place.val F K P).valuationSubring := by rw [htop]; trivial
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg] at hmem
    have h1 : (1 : ℤ) ≤ 0 := WithZero.exp_le_exp.mp (by rw [WithZero.exp_zero]; exact hmem)
    omega
  have hval_ne_top_C : ∀ Q : Place (constField F K) (ConstFiber F K),
      (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring ≠ ⊤ := fun Q htop => by
    obtain ⟨π, _, hπ⟩ := Place.exists_uniformizer (constField F K) (ConstFiber F K) Q
    have hmem : π⁻¹ ∈ (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring := by rw [htop]; trivial
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg] at hmem
    have h1 : (1 : ℤ) ≤ 0 := WithZero.exp_le_exp.mp (by rw [WithZero.exp_zero]; exact hmem)
    omega
  have hval_F : ∀ (P : Place F K) (c : F), algebraMap F K c ∈ (Place.val F K P).valuationSubring := by
    intro P c; rw [Valuation.mem_valuationSubring_iff]
    cases P with
    | inl v =>
      change v.valuation K (algebraMap F K c) ≤ 1
      rw [IsScalarTower.algebraMap_apply F (O_fin F K) K]; exact v.valuation_le_one _
    | inr w =>
      change w.valuation K (algebraMap F K c) ≤ 1
      rw [IsScalarTower.algebraMap_apply F (O_inf F K) K]; exact w.valuation_le_one _
  have hval_F'_of_F : ∀ (V : ValuationSubring K), (∀ c : F, algebraMap F K c ∈ V) →
      ∀ c : constField F K, (c : K) ∈ V := by
    intro V hFV c
    obtain ⟨p, hp_mon, hp_eval⟩ := c.2
    have hV_int : IsIntegral V (c : K) := by
      let φ : F →+* V := (algebraMap F K).codRestrict V.toSubring hFV
      refine ⟨p.map φ, hp_mon.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap V K).comp φ = algebraMap F K := RingHom.ext fun _ => rfl
      change Polynomial.eval₂ ((algebraMap V K).comp φ) c.1 p = 0
      rw [hcomp]; exact hp_eval
    exact mem_valuationSubring_of_isIntegral V hV_int
  have hval_C : ∀ (Q : Place (constField F K) (ConstFiber F K)) (c : constField F K),
      algebraMap (constField F K) (ConstFiber F K) c ∈
        (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring := by
    intro Q c; rw [Valuation.mem_valuationSubring_iff]
    cases Q with
    | inl v =>
      change v.valuation (ConstFiber F K) (algebraMap (constField F K) (ConstFiber F K) c) ≤ 1
      rw [IsScalarTower.algebraMap_apply (constField F K) (O_fin (constField F K) (ConstFiber F K)) (ConstFiber F K)]
      exact v.valuation_le_one _
    | inr w =>
      change w.valuation (ConstFiber F K) (algebraMap (constField F K) (ConstFiber F K) c) ≤ 1
      rw [IsScalarTower.algebraMap_apply (constField F K) (O_inf (constField F K) (ConstFiber F K)) (ConstFiber F K)]
      exact w.valuation_le_one _
  have hfwd : ∀ P : Place F K, ∃! Q : Place (constField F K) (ConstFiber F K),
      (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring =
        (Place.val F K P).valuationSubring := fun P => by
    let VP : ValuationSubring (ConstFiber F K) := (Place.val F K P).valuationSubring
    exact exists_unique_place_of_valuationSubring (C := constField F K) (L := ConstFiber F K)
      VP (fun c => hval_F'_of_F _ (hval_F P) c) (hval_ne_top_F P)
  have hbwd : ∀ Q : Place (constField F K) (ConstFiber F K), ∃! P : Place F K,
      (Place.val F K P).valuationSubring =
        (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring := fun Q => by
    let VQ : ValuationSubring K := (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring
    exact exists_unique_place_of_valuationSubring (C := F) (L := K)
      VQ (fun c => hval_C Q (algebraMap F (constField F K) c)) (hval_ne_top_C Q)
  let toFun : Place F K → Place (constField F K) (ConstFiber F K) := fun P => (hfwd P).choose
  let invFun : Place (constField F K) (ConstFiber F K) → Place F K := fun Q => (hbwd Q).choose
  have hto_spec : ∀ P, (Place.val (constField F K) (ConstFiber F K) (toFun P)).valuationSubring =
      (Place.val F K P).valuationSubring := fun P => (hfwd P).choose_spec.1
  have hinv_spec : ∀ Q, (Place.val F K (invFun Q)).valuationSubring =
      (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring := fun Q => (hbwd Q).choose_spec.1
  let e : Place F K ≃ Place (constField F K) (ConstFiber F K) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun P =>
        (exists_unique_place_of_valuationSubring (C := F) (L := K)
          (Place.val F K P).valuationSubring (hval_F P) (hval_ne_top_F P)).unique
          (by rw [hinv_spec, hto_spec]) rfl
      right_inv := fun Q =>
        (exists_unique_place_of_valuationSubring (C := constField F K) (L := ConstFiber F K)
          (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring (hval_C Q) (hval_ne_top_C Q)).unique
          (by rw [hto_spec, hinv_spec]) rfl }
  have hval_eq : ∀ P x, Place.val (constField F K) (ConstFiber F K) (e P) x = Place.val F K P x := by
    intro P x
    let xK : K := x
    change Place.val (constField F K) (ConstFiber F K) (e P) x = Place.val F K P xK
    by_cases hx0 : x = 0
    · have hxK0 : xK = 0 := hx0
      rw [hx0, hxK0, map_zero, map_zero]
    have hxK0 : xK ≠ 0 := hx0
    obtain ⟨π₁, hπ₁0, hπ₁⟩ := Place.exists_uniformizer F K P
    obtain ⟨π₂, hπ₂0, hπ₂⟩ := Place.exists_uniformizer (constField F K) (ConstFiber F K) (e P)
    have hle_iff : ∀ y : ConstFiber F K,
        let yK : K := y
        Place.val (constField F K) (ConstFiber F K) (e P) y ≤ 1 ↔ Place.val F K P yK ≤ 1 := by
      intro y
      change y ∈ (Place.val (constField F K) (ConstFiber F K) (toFun P)).valuationSubring ↔
        (y : K) ∈ (Place.val F K P).valuationSubring
      rw [hto_spec P]
      exact Iff.rfl
    have hlt_iff : ∀ y : ConstFiber F K, y ≠ 0 →
        let yK : K := y
        (Place.val (constField F K) (ConstFiber F K) (e P) y < 1 ↔ Place.val F K P yK < 1) := by
      intro y hy
      let yK : K := y
      have hyK : yK ≠ 0 := hy
      have h1 : Place.val F K P yK < 1 ↔ ¬ Place.val F K P yK⁻¹ ≤ 1 := by
        rw [map_inv₀, not_le]
        exact (one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hyK))).symm
      have h2 : Place.val (constField F K) (ConstFiber F K) (e P) y < 1 ↔
          ¬ Place.val (constField F K) (ConstFiber F K) (e P) y⁻¹ ≤ 1 := by
        rw [map_inv₀, not_le]
        exact (one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy))).symm
      change Place.val (constField F K) (ConstFiber F K) (e P) y < 1 ↔ Place.val F K P yK < 1
      rw [h1, h2]
      exact not_congr (hle_iff y⁻¹)
    have heq1_iff : ∀ y : ConstFiber F K, y ≠ 0 →
        let yK : K := y
        (Place.val (constField F K) (ConstFiber F K) (e P) y = 1 ↔ Place.val F K P yK = 1) := by
      intro y hy; constructor <;> intro h
      · exact le_antisymm ((hle_iff y).mp h.le) (not_lt.mp fun hlt => (lt_irrefl (1 : WithZero (Multiplicative ℤ)))
          (h ▸ (hlt_iff y hy).mpr hlt))
      · exact le_antisymm ((hle_iff y).mpr h.le) (not_lt.mp fun hlt => (lt_irrefl (1 : WithZero (Multiplicative ℤ)))
          (h ▸ (hlt_iff y hy).mp hlt))
    let π₁' : ConstFiber F K := π₁
    let π₂K : K := π₂
    have hπ₁'0 : π₁' ≠ 0 := hπ₁0
    have hπ₂K0 : π₂K ≠ 0 := hπ₂0
    have hπ₁_lt : Place.val (constField F K) (ConstFiber F K) (e P) π₁' < 1 :=
      (hlt_iff π₁' hπ₁'0).mpr (by change Place.val F K P π₁ < 1; rw [hπ₁, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hπ₂_lt : Place.val F K P π₂K < 1 :=
      (hlt_iff π₂ hπ₂0).mp (by rw [hπ₂, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hπ₁_le : Place.val (constField F K) (ConstFiber F K) (e P) π₁' ≤ WithZero.exp (-1 : ℤ) := by
      have hne : Place.val (constField F K) (ConstFiber F K) (e P) π₁' ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ₁'0
      rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hπ₁_lt
      rw [← WithZero.exp_log hne, WithZero.exp_le_exp]; omega
    have hπ₂_le : Place.val F K P π₂K ≤ WithZero.exp (-1 : ℤ) := by
      have hne : Place.val F K P π₂K ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ₂K0
      rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hπ₂_lt
      rw [← WithZero.exp_log hne, WithZero.exp_le_exp]; omega
    have hπ₁_eq : Place.val (constField F K) (ConstFiber F K) (e P) π₁' = WithZero.exp (-1 : ℤ) := by
      apply le_antisymm hπ₁_le
      by_contra hlt; push Not at hlt
      have hdiv_lt : Place.val (constField F K) (ConstFiber F K) (e P) (π₁' / π₂) < 1 := by
        rw [map_div₀, hπ₂]
        exact (div_lt_one₀ (WithZero.zero_lt_coe _)).mpr hlt
      have hdiv_lt1 : Place.val F K P (π₁ / π₂K) < 1 :=
        (hlt_iff (π₁' / π₂) (div_ne_zero hπ₁'0 hπ₂0)).mp hdiv_lt
      rw [map_div₀, hπ₁] at hdiv_lt1
      have hpos : (0 : WithZero (Multiplicative ℤ)) < Place.val F K P π₂K :=
        WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hπ₂K0)
      exact not_lt.mpr hπ₂_le ((div_lt_one₀ hpos).mp hdiv_lt1)
    let k : ℤ := Place.ord F K P xK
    have hk_val : Place.val F K P xK = WithZero.exp (-k) := by
      change Place.val F K P xK = WithZero.exp (-(if xK = 0 then 0 else -WithZero.log (Place.val F K P xK)))
      rw [ite_eq_right hxK0, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hxK0)]
    let u : ConstFiber F K := x / π₁' ^ k
    let uK : K := u
    have hu0 : u ≠ 0 := div_ne_zero hx0 (zpow_ne_zero k hπ₁'0)
    have hu1 : Place.val F K P uK = 1 := by
      change Place.val F K P (xK / π₁ ^ k) = 1
      rw [map_div₀, map_zpow₀, hk_val, hπ₁, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
        div_self WithZero.coe_ne_zero]
    have hu2 : Place.val (constField F K) (ConstFiber F K) (e P) u = 1 := (heq1_iff u hu0).mpr hu1
    have hx_eq : x = u * π₁' ^ k := (div_mul_cancel₀ x (zpow_ne_zero k hπ₁'0)).symm
    have hxK_eq : xK = uK * π₁ ^ k := hx_eq
    rw [hx_eq, hxK_eq, map_mul, map_zpow₀, map_mul, map_zpow₀, hu1, hu2, one_mul, one_mul, hπ₁, hπ₁_eq]
  have hord_eq : ∀ P x, Place.ord (constField F K) (ConstFiber F K) (e P) x = Place.ord F K P x := by
    intro P x
    let xK : K := x
    change Place.ord (constField F K) (ConstFiber F K) (e P) x = Place.ord F K P xK
    by_cases hx0 : x = 0
    · have hxK : xK = 0 := hx0
      unfold Place.ord
      rw [ite_eq_left hx0, ite_eq_left hxK]
    · have hxK : xK ≠ 0 := hx0
      unfold Place.ord
      rw [ite_eq_right hx0, ite_eq_right hxK]
      exact congr_arg (fun v => -WithZero.log v) (hval_eq P x)
  have hdeg_eq : ∀ P, Place.deg F K P =
      Module.finrank F (constField F K) * Place.deg (constField F K) (ConstFiber F K) (e P) := by
    intro P
    let V := (Place.val F K P).valuationSubring
    let V' := (Place.val (constField F K) (ConstFiber F K) (e P)).valuationSubring
    have hV : V' = V := hto_spec P
    let : Algebra F V :=
      RingHom.toAlgebra ((algebraMap F K).codRestrict V.toSubring fun c => hval_F P c)
    let : Algebra (constField F K) V :=
      RingHom.toAlgebra ((algebraMap (constField F K) K).codRestrict V.toSubring
        fun c => hval_F'_of_F V (hval_F P) c)
    let : Algebra (constField F K) V' :=
      RingHom.toAlgebra ((algebraMap (constField F K) (ConstFiber F K)).codRestrict V'.toSubring
        fun c => hval_C (e P) c)
    have : IsScalarTower F V K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower (constField F K) V' (ConstFiber F K) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower F (constField F K) V :=
      IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
    have : IsScalarTower F (constField F K) (IsLocalRing.ResidueField V) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [place_deg_eq_finrank_residueField P, place_deg_eq_finrank_residueField (e P)]
    have hres_eq : Module.finrank (constField F K) (IsLocalRing.ResidueField V') =
        Module.finrank (constField F K) (IsLocalRing.ResidueField V) := by
      let eVV : V' ≃ₐ[constField F K] V :=
        { toFun := fun x => ⟨x.1, hV ▸ x.2⟩
          invFun := fun y => ⟨y.1, hV.symm ▸ y.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl
          map_mul' := fun _ _ => Subtype.ext rfl
          map_add' := fun _ _ => Subtype.ext rfl
          commutes' := fun _ => Subtype.ext rfl }
      exact finrank_residueField_eq_of_algEquiv eVV
    have hfd_res : FiniteDimensional (constField F K) (IsLocalRing.ResidueField V) := by
      have hpos : 0 < Place.deg (constField F K) (ConstFiber F K) (e P) := Place.deg_pos _ _ (e P)
      rw [place_deg_eq_finrank_residueField (e P), hres_eq] at hpos
      exact Module.finite_of_finrank_pos hpos
    rw [hres_eq]
    exact (Module.finrank_mul_finrank F (constField F K) (IsLocalRing.ResidueField V)).symm
  exact ⟨e, hval_eq, hord_eq, hdeg_eq⟩

/-- If `F' / F` is a finite separable field extension and `f ∈ F[X]` is irreducible, then
`f.map (algebraMap F F')` is not divisible by `g^2` for any prime `g ∈ F'[X]`. -/
private lemma not_sq_dvd_map_of_separable {E E' : Type*} [Field E] [Field E'] [Algebra E E']
    [FiniteDimensional E E'] [Algebra.IsSeparable E E']
    {f : E[X]} (hf_irr : Irreducible f) {g : E'[X]} (hg_prime : Prime g) :
    ¬ g ^ 2 ∣ f.map (algebraMap E E') := by
  intro hsq
  have hf0 : f ≠ 0 := hf_irr.ne_zero
  have hg0 : g ≠ 0 := hg_prime.ne_zero
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E E'
  let m : E[X] := minpoly E α
  have hm_sep : m.Separable := Algebra.IsSeparable.isSeparable E α
  let bα := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := E) α)
  let eTop : IntermediateField.adjoin E ({α} : Set E') ≃ₐ[E] E' :=
    (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
  let pb : PowerBasis E E' := bα.map eTop
  have hpb_gen : pb.gen = α := rfl
  have hpb_dim : pb.dim = m.natDegree := rfl
  let pf : Ideal E[X] := Ideal.span ({f} : Set E[X])
  have : pf.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hf_irr
  let Lf := E[X] ⧸ pf
  let : Field Lf := Ideal.Quotient.field pf
  let q_f : E[X] →+* Lf := Ideal.Quotient.mk pf
  let mL : Polynomial Lf := m.map (algebraMap E Lf)
  have hmL_sep : mL.Separable := hm_sep.map
  have hmin_map : ∀ c : E', ∃ u : E[X], Polynomial.aeval α u = c := by
    intro c
    refine ⟨∑ i : Fin pb.dim, Polynomial.monomial (i : ℕ) (pb.basis.repr c i), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← pb.basis.sum_repr c]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.smul_def, pb.basis_eq_pow, hpb_gen]
  let mL_id : Ideal (Polynomial Lf) := Ideal.span ({mL} : Set (Polynomial Lf))
  let Rquot := Polynomial Lf ⧸ mL_id
  let eval_α : E[X] →ₐ[E] E' := Polynomial.aeval α
  have heval_surj : Function.Surjective eval_α := fun c => hmin_map c
  have heval_ker : RingHom.ker eval_α.toRingHom = Ideal.span ({m} : Set E[X]) := by
    ext u; rw [RingHom.mem_ker, Ideal.mem_span_singleton]; exact minpoly.dvd_iff.symm
  let toRquot : E[X] →ₐ[E] Rquot :=
    (Ideal.Quotient.mkₐ Lf mL_id |>.restrictScalars E).comp (Polynomial.mapAlgHom (Algebra.ofId E Lf))
  have hto_ker : Ideal.span ({m} : Set E[X]) ≤ RingHom.ker toRquot.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change Ideal.Quotient.mk mL_id mL = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_singleton mL)
  let eF' : (E[X] ⧸ Ideal.span ({m} : Set E[X])) ≃ₐ[E] E' :=
    ((Ideal.quotientKerAlgEquivOfSurjective heval_surj).symm.trans
      (Ideal.quotientEquivAlgOfEq E heval_ker)).symm
  let ιF' : E' →ₐ[E] Rquot :=
    (Ideal.Quotient.liftₐ (Ideal.span ({m} : Set E[X])) toRquot fun u hu => hto_ker hu).comp eF'.symm.toAlgHom
  let Ψ : Polynomial E' →+* Rquot :=
    Polynomial.eval₂RingHom ιF'.toRingHom (Ideal.Quotient.mk mL_id (Polynomial.C (q_f Polynomial.X)))
  have hcomp_ι : ιF'.toRingHom.comp (algebraMap E E') =
      (Ideal.Quotient.mk mL_id).comp (Polynomial.C.comp (algebraMap E Lf)) := by
    ext c
    change (Ideal.Quotient.liftₐ (Ideal.span ({m} : Set E[X])) toRquot fun u hu => hto_ker hu)
      (eF'.symm (algebraMap E E' c)) = _
    rw [AlgEquiv.commutes]
    change toRquot (Polynomial.C c) = Ideal.Quotient.mk mL_id (Polynomial.C (algebraMap E Lf c))
    change Ideal.Quotient.mk mL_id (Polynomial.map (algebraMap E Lf) (Polynomial.C c)) = _
    rw [Polynomial.map_C]
  have hΨ_map : ∀ q : E[X], Ψ (q.map (algebraMap E E')) = Ideal.Quotient.mk mL_id (Polynomial.C (q_f q)) := by
    intro q
    dsimp only [Ψ]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, hcomp_ι]
    change Polynomial.eval₂RingHom ((Ideal.Quotient.mk mL_id).comp (Polynomial.C.comp (algebraMap E Lf)))
      (Ideal.Quotient.mk mL_id (Polynomial.C (q_f Polynomial.X))) q = _
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
      rfl
  let f' : E'[X] := f.map (algebraMap E E')
  have hΨ_f' : Ψ f' = 0 := by
    rw [hΨ_map f]
    have hqf0 : q_f f = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_singleton f)
    rw [hqf0, map_zero, map_zero]
  obtain ⟨k, hk⟩ := hsq
  let h : E'[X] := g * k
  have hh2 : f' ∣ h ^ 2 := ⟨k, by dsimp only [h, f']; rw [hk]; ring⟩
  have hΨh2 : (Ψ h) ^ 2 = 0 := by
    obtain ⟨u, hu⟩ := hh2
    rw [← map_pow, hu, map_mul, hΨ_f', ← map_zero Ψ, ← map_mul, zero_mul, map_zero]
  have hΨh0 : Ψ h = 0 := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Ψ h)
    rw [← hr] at hΨh2 ⊢
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hΨh2
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hmL_sqf : Squarefree mL := hmL_sep.squarefree
    by_cases hr0 : r = 0
    · subst hr0; exact dvd_zero mL
    · rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hmL_sep.ne_zero
        (pow_ne_zero 2 hr0)] at hΨh2
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hmL_sep.ne_zero hr0]
      rw [Multiset.le_iff_count]
      intro q
      have hq_le1 : (UniqueFactorizationMonoid.normalizedFactors mL).count q ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hq_mem : q ∈ UniqueFactorizationMonoid.normalizedFactors mL :=
          Multiset.count_pos.mp (by omega)
        have hq_irr : Irreducible q :=
          UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem
        have hq2_dvd : q ^ 2 ∣ mL := by
          have h2le : Multiset.replicate 2 q ≤ UniqueFactorizationMonoid.normalizedFactors mL := by
            rw [Multiset.le_iff_count]
            intro x
            rw [Multiset.count_replicate]
            split_ifs with hx
            · subst hx; omega
            · omega
          have hprod := Multiset.prod_dvd_prod_of_le h2le
          rw [Multiset.prod_replicate] at hprod
          exact hprod.trans (UniqueFactorizationMonoid.prod_normalizedFactors hmL_sep.ne_zero).dvd
        exact hq_irr.not_isUnit (hmL_sqf q (by simpa [sq] using hq2_dvd))
      have hq2 := Multiset.le_iff_count.mp hΨh2 q
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul] at hq2
      omega
  have hg_deg_pos : 0 < g.natDegree := by
    by_contra h0
    have hg0' : g.natDegree = 0 := by omega
    have hgu : IsUnit g := Polynomial.isUnit_iff.mpr ⟨g.coeff 0,
      isUnit_iff_ne_zero.mpr (fun h0 => hg0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg0', h0, map_zero])),
      (Polynomial.eq_C_of_natDegree_eq_zero hg0').symm⟩
    exact hg_prime.not_isUnit hgu
  have hh0 : h ≠ 0 := fun hh0' => by
    have : f' = 0 := by dsimp only [f']; rw [hk, show g ^ 2 * k = g * h from by dsimp only [h]; ring, hh0', mul_zero]
    exact hf0 (Polynomial.map_injective (algebraMap E E') (algebraMap E E').injective (by simpa [f'] using this))
  have hh_lt : h.natDegree < f.natDegree := by
    have hdeg_f' : f'.natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap E E').injective f
    have hdeg_mul : f'.natDegree = g.natDegree + h.natDegree := by
      have : f' = g * h := by dsimp only [f', h]; rw [hk]; ring
      rw [this, Polynomial.natDegree_mul hg0 hh0]
    omega
  let u : Fin pb.dim → E[X] := fun i =>
    ∑ j ∈ Finset.range f.natDegree, Polynomial.monomial j (pb.basis.repr (h.coeff j) i)
  have hu_lt : ∀ i, (u i).natDegree < f.natDegree := fun i => by
    have hf_pos : 0 < f.natDegree := by omega
    have hle : (u i).natDegree ≤ f.natDegree - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
    omega
  have hh_decomp : h = ∑ i : Fin pb.dim, (u i).map (algebraMap E E') * Polynomial.C (α ^ (i : ℕ)) := by
    ext j
    conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hj : j < f.natDegree
    · have hterm : ∀ i : Fin pb.dim,
          ((u i).map (algebraMap E E') * Polynomial.C (α ^ (i : ℕ))).coeff j =
          (pb.basis.repr (h.coeff j) i) • (pb.basis i) := fun i => by
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_map]
        have huc : (u i).coeff j = pb.basis.repr (h.coeff j) i := by
          dsimp only [u]
          rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single j]
          · simp [Polynomial.lcoeff_apply]
          · intro k _ hkj; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hkj]
          · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
        rw [huc, Algebra.smul_def]
        congr 1
        exact (pb.basis_eq_pow i).symm
      simp_rw [hterm]
      exact (pb.basis.sum_repr (h.coeff j)).symm
    · have hhj : h.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hhj]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map,
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hu_lt i).trans_le (not_lt.mp hj)),
        map_zero, zero_mul]
  have hι_α : ιF' α = Ideal.Quotient.mk mL_id Polynomial.X := by
    have hX : eF'.symm α = Ideal.Quotient.mk (Ideal.span ({m} : Set E[X])) Polynomial.X := by
      apply eF'.injective
      rw [eF'.apply_symm_apply]
      have h1 : eF' (Ideal.Quotient.mk (Ideal.span ({m} : Set E[X])) Polynomial.X) = eval_α Polynomial.X := by
        dsimp only [eF']
        simp [Ideal.quotientKerAlgEquivOfSurjective, Ideal.quotientEquivAlgOfEq]
        rfl
      rw [h1]
      exact (Polynomial.aeval_X α).symm
    change (Ideal.Quotient.liftₐ (Ideal.span ({m} : Set E[X])) toRquot fun u hu => hto_ker hu) (eF'.symm α) = _
    rw [hX]
    change Ideal.Quotient.mk mL_id (Polynomial.map (algebraMap E Lf) Polynomial.X) = _
    rw [Polynomial.map_X]
  let Rpoly : Polynomial Lf := ∑ i : Fin pb.dim, Polynomial.monomial (i : ℕ) (q_f (u i))
  have hΨ_eq : Ψ h = Ideal.Quotient.mk mL_id Rpoly := by
    rw [hh_decomp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hΨ_map (u i)]
    have hC : Ψ (Polynomial.C (α ^ (i : ℕ))) = Ideal.Quotient.mk mL_id (Polynomial.X ^ (i : ℕ)) := by
      dsimp only [Ψ]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, map_pow]
      change (ιF' α) ^ (i : ℕ) = _
      rw [hι_α, ← map_pow]
    rw [hC, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hΨ_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hΨh0
  have hRpoly0 : Rpoly = 0 := by
    by_contra hne
    obtain ⟨q_r, hqr⟩ := hΨh0
    have hqr0 : q_r ≠ 0 := fun h0 => hne (by rw [hqr, h0, mul_zero])
    have hdeg_mL : mL.natDegree = pb.dim := by
      rw [hpb_dim]
      exact Polynomial.natDegree_map_eq_of_injective (algebraMap E Lf).injective m
    have hdeg_le : mL.natDegree ≤ Rpoly.natDegree := by
      rw [hqr, Polynomial.natDegree_mul hmL_sep.ne_zero hqr0]; omega
    have hdim_pos : 0 < pb.dim := by
      rw [hpb_dim]; exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := E) α)
    have hdeg_lt : Rpoly.natDegree ≤ pb.dim - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt i.2)
    omega
  have hu0 : ∀ i : Fin pb.dim, u i = 0 := by
    intro i
    have hc : Rpoly.coeff (i : ℕ) = 0 := by rw [hRpoly0, Polynomial.coeff_zero]
    have hcoeff_eq : Rpoly.coeff (i : ℕ) = q_f (u i) := by
      dsimp only [Rpoly]
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single i]
      · simp [Polynomial.lcoeff_apply]
      · intro j _ hji
        have : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, this]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hcoeff_eq] at hc
    have hf_dvd : f ∣ u i := by
      rw [← Ideal.mem_span_singleton]
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hc
    by_contra hui0
    have hle := Polynomial.natDegree_le_of_dvd hf_dvd hui0
    exact not_lt.mpr hle (hu_lt i)
  apply hh0
  rw [hh_decomp]
  exact Finset.sum_eq_zero fun i _ => by rw [hu0 i, Polynomial.map_zero, zero_mul]

/-- Under tame degree `htame`, the ramification index of every place is unchanged when passing
from `F` to `constField F K` (because `F'/F` is finite separable, so `F'[X]/F[X]` and
`InftyRing F' / InftyRing F` are unramified!). -/
lemma ramificationIdx_constField_eq
    (htame : ringChar F = 0 ∨ Module.finrank (RatFunc F) K < ringChar F)
    (e : Place F K ≃ Place (constField F K) (ConstFiber F K))
    (hord : ∀ P x, Place.ord (constField F K) (ConstFiber F K) (e P) x = Place.ord F K P x)
    (P : Place F K) :
    Place.ramificationIdx F K P =
      Place.ramificationIdx (constField F K) (ConstFiber F K) (e P) := by
  let : FiniteDimensional F (constField F K) := finiteDimensional_constField F K
  -- `constField F K` is finite separable over `F` because `[F' : F] ∣ [K : F(X)] < char F`!
  have hF'_le : Module.finrank F (constField F K) ≤ Module.finrank (RatFunc F) K := by
    have hmul := finrank_constField_mul_constFiber F K
    have hpos : 1 ≤ Module.finrank (RatFunc (constField F K)) (ConstFiber F K) := Module.finrank_pos
    nlinarith
  have hF'_sep : Algebra.IsSeparable F (constField F K) := by
    apply isSeparable_of_finrank_lt_char
    rcases htame with h0 | hlt
    · exact Or.inl h0
    · exact Or.inr (lt_of_le_of_lt hF'_le hlt)
  -- Characterize `Place.ramificationIdx` as `Place.ord P (uniformizer below)`!
  -- Split on whether `P` is finite or infinite!
  cases hP : P with
  | inr w =>
    -- At `∞`, `X⁻¹` has `ord = ramificationIdx` in BOTH `K / F` and `K / F'`!
    have hQ_inr : ∃ w' : HeightOneSpectrum (O_inf (constField F K) (ConstFiber F K)), e (Sum.inr w) = Sum.inr w' := by
      cases hQ : e (Sum.inr w) with
      | inr w' => exact ⟨w', rfl⟩
      | inl v' =>
        exfalso
        have hord_X : Place.ord F K (Sum.inr w) (algebraMap (RatFunc F) K RatFunc.X) < 0 := by
          have h1 := poleDivElem_X (F := F) (K := K)
          have h2 := congr_arg (fun D : Divisor F K => D (Sum.inr w)) h1
          have hX0 : algebraMap (RatFunc F) K RatFunc.X ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
          rw [poleDivElem_apply hX0, poleDivX_inr] at h2
          have hpos := Place.ramificationIdx_pos F K (Sum.inr w)
          change 1 ≤ w.asIdeal.ramificationIdx (InftyRing F) at hpos
          omega
        have hord_X' : 0 ≤ Place.ord (constField F K) (ConstFiber F K) (Sum.inl v')
            (algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X) := by
          have h1 := poleDivElem_X (F := constField F K) (K := ConstFiber F K)
          have h2 := congr_arg (fun D : Divisor (constField F K) (ConstFiber F K) => D (Sum.inl v')) h1
          have hX0' : algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (RatFunc (constField F K)) (ConstFiber F K)).injective).mpr RatFunc.X_ne_zero
          rw [poleDivElem_apply hX0', poleDivX_inl] at h2
          omega
        have hXeq : (algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X : K) =
            algebraMap (RatFunc F) K RatFunc.X := ratFuncConstToK_X F K
        rw [← hQ, hord (Sum.inr w), hXeq] at hord_X'
        omega
    obtain ⟨w', hw'⟩ := hQ_inr
    rw [hw']
    have h1 := congr_arg (fun D : Divisor F K => D (Sum.inr w)) (poleDivElem_X (F := F) (K := K))
    have h2 := congr_arg (fun D : Divisor (constField F K) (ConstFiber F K) => D (Sum.inr w'))
      (poleDivElem_X (F := constField F K) (K := ConstFiber F K))
    have hX0 : algebraMap (RatFunc F) K RatFunc.X ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
    have hX0' : algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc (constField F K)) (ConstFiber F K)).injective).mpr RatFunc.X_ne_zero
    rw [poleDivElem_apply hX0, poleDivX_inr] at h1
    rw [poleDivElem_apply hX0', poleDivX_inr] at h2
    have hXeq : (algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X : K) =
        algebraMap (RatFunc F) K RatFunc.X := ratFuncConstToK_X F K
    rw [← hw', hord (Sum.inr w), hXeq] at h2
    have he1 : (w.asIdeal.ramificationIdx (InftyRing F) : ℤ) =
        (w'.asIdeal.ramificationIdx (InftyRing (constField F K)) : ℤ) := h1.symm.trans h2
    exact Int.ofNat.inj he1
  | inl v =>
    -- At a finite place `v`, `e (Sum.inl v) = Sum.inl v'` is also finite!
    have hQ_inl : ∃ v' : HeightOneSpectrum (O_fin (constField F K) (ConstFiber F K)), e (Sum.inl v) = Sum.inl v' := by
      cases hQ : e (Sum.inl v) with
      | inl v' => exact ⟨v', rfl⟩
      | inr w' =>
        exfalso
        have hord_X : 0 ≤ Place.ord F K (Sum.inl v) (algebraMap (RatFunc F) K RatFunc.X) := by
          have h1 := congr_arg (fun D : Divisor F K => D (Sum.inl v)) (poleDivElem_X (F := F) (K := K))
          have hX0 : algebraMap (RatFunc F) K RatFunc.X ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
          rw [poleDivElem_apply hX0, poleDivX_inl] at h1
          omega
        have hord_X' : Place.ord (constField F K) (ConstFiber F K) (Sum.inr w')
            (algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X) < 0 := by
          have h1 := congr_arg (fun D : Divisor (constField F K) (ConstFiber F K) => D (Sum.inr w'))
            (poleDivElem_X (F := constField F K) (K := ConstFiber F K))
          have hX0' : algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (RatFunc (constField F K)) (ConstFiber F K)).injective).mpr RatFunc.X_ne_zero
          rw [poleDivElem_apply hX0', poleDivX_inr] at h1
          have hpos := Place.ramificationIdx_pos (constField F K) (ConstFiber F K) (Sum.inr w')
          change 1 ≤ w'.asIdeal.ramificationIdx (InftyRing (constField F K)) at hpos
          omega
        have hXeq : (algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X : K) =
            algebraMap (RatFunc F) K RatFunc.X := ratFuncConstToK_X F K
        rw [← hQ, hord (Sum.inl v), hXeq] at hord_X'
        omega
    obtain ⟨v', hv'⟩ := hQ_inl
    rw [hv']
    -- Let `p = v.asIdeal ∩ F[X] = (f)` (`f` monic irreducible in `F[X]`) and `p' = v'.asIdeal ∩ F'[X] = (g)`.
    -- Then `v(f) = exp(-e_v)` and `v'(g) = exp(-e_{v'})`, and since `F'/F` is finite separable,
    -- `f` is squarefree in `F'[X]`, so `g ∣ f` with `g^2 ∤ f`, hence `v'(f) = v'(g)` => `e_v = e_{v'}`!
    have hp_ne : v.asIdeal.under F[X] ≠ ⊥ := by
      intro hbot
      have : Algebra.IsIntegral F[X] (O_fin F K) := IsIntegralClosure.isIntegral_algebra F[X] K
      exact v.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
    let p : HeightOneSpectrum F[X] := ⟨v.asIdeal.under F[X], inferInstance, hp_ne⟩
    have : v.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
    obtain ⟨f, hf_gen⟩ := IsPrincipalIdealRing.principal p.asIdeal
    have hf_span : p.asIdeal = Ideal.span ({f} : Set F[X]) := by simpa [Ideal.submodule_span_eq] using hf_gen
    have hf0 : f ≠ 0 := fun h0 => hp_ne (by rw [show v.asIdeal.under F[X] = p.asIdeal from rfl, hf_span, h0, Ideal.span_singleton_zero])
    have hf_prime : Prime f := (Ideal.span_singleton_prime hf0).mp (hf_span ▸ p.isPrime)
    have hf_irr : Irreducible f := hf_prime.irreducible
    have hp'_ne : v'.asIdeal.under (Polynomial (constField F K)) ≠ ⊥ := by
      intro hbot
      have : Algebra.IsIntegral (Polynomial (constField F K)) (O_fin (constField F K) (ConstFiber F K)) :=
        IsIntegralClosure.isIntegral_algebra (Polynomial (constField F K)) (ConstFiber F K)
      exact v'.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
    let p' : HeightOneSpectrum (Polynomial (constField F K)) := ⟨v'.asIdeal.under _, inferInstance, hp'_ne⟩
    have : v'.asIdeal.LiesOver p'.asIdeal := ⟨rfl⟩
    obtain ⟨g, hg_gen⟩ := IsPrincipalIdealRing.principal p'.asIdeal
    have hg_span : p'.asIdeal = Ideal.span ({g} : Set (Polynomial (constField F K))) := by
      simpa [Ideal.submodule_span_eq] using hg_gen
    have hg0 : g ≠ 0 := fun h0 => hp'_ne (by rw [show v'.asIdeal.under _ = p'.asIdeal from rfl, hg_span, h0, Ideal.span_singleton_zero])
    have hg_prime : Prime g := (Ideal.span_singleton_prime hg0).mp (hg_span ▸ p'.isPrime)
    -- `f.map ι` equals `f` inside `K`!
    let f' : Polynomial (constField F K) := f.map (algebraMap F (constField F K))
    have hf'_eq : algebraMap (Polynomial (constField F K)) (ConstFiber F K) f' = algebraMap F[X] K f := by
      have h1 := ratFuncConstToK_map_ratFunc F K (algebraMap F[X] (RatFunc F) f)
      rw [ratFuncMapConst_algebraMap F K f] at h1
      change ratFuncConstToK F K (algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)) f') =
        algebraMap F[X] K f
      rw [h1, IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]
    -- Compute `ord_v(f) = e_v`:
    have hord_f : Place.ord F K (Sum.inl v) (algebraMap F[X] K f) = (v.asIdeal.ramificationIdx F[X] : ℤ) := by
      have hval_p : p.intValuation f = WithZero.exp (-1 : ℤ) := by
        have hirr : Irreducible p.asIdeal := (Ideal.prime_of_isPrime p.ne_bot p.isPrime).irreducible
        rw [p.intValuation_if_neg hf0, ← hf_span,
          Ideal.count_associates_factors_eq p.ne_bot p.isPrime p.ne_bot,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hirr,
          normalize_eq, Multiset.count_singleton_self]
        simp
      have hval_f : v.valuation K (algebraMap F[X] K f) =
          WithZero.exp (-(v.asIdeal.ramificationIdx F[X] : ℤ)) := by
        rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) K,
          ← HeightOneSpectrum.valuation_liesOver (A := F[X]) (K := RatFunc F) (L := K) p v,
          HeightOneSpectrum.valuation_of_algebraMap, hval_p, ← WithZero.exp_nsmul]
        simp
      have hfK : algebraMap F[X] K f ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]
        exact (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hf0)
      unfold Place.ord; rw [ite_eq_right hfK]
      change -WithZero.log (v.valuation K (algebraMap F[X] K f)) = _
      rw [hval_f, WithZero.log_exp, neg_neg]
    -- Show `g ∣ f'` and `¬ g ^ 2 ∣ f'`!
    have hgf' : g ∣ f' := by
      rw [← Ideal.mem_span_singleton, ← hg_span]
      change algebraMap (Polynomial (constField F K)) (O_fin (constField F K) (ConstFiber F K)) f' ∈ v'.asIdeal
      rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem,
        ← HeightOneSpectrum.valuation_of_algebraMap (K := ConstFiber F K)]
      change v'.valuation (ConstFiber F K)
        (algebraMap (O_fin (constField F K) (ConstFiber F K)) (ConstFiber F K)
          (algebraMap (Polynomial (constField F K)) (O_fin (constField F K) (ConstFiber F K)) f')) < 1
      rw [← IsScalarTower.algebraMap_apply (Polynomial (constField F K))
        (O_fin (constField F K) (ConstFiber F K)) (ConstFiber F K)]
      have hord_pos : 0 < Place.ord (constField F K) (ConstFiber F K) (Sum.inl v')
          (algebraMap (Polynomial (constField F K)) (ConstFiber F K) f') := by
        rw [← hv', hord (Sum.inl v), hf'_eq, hord_f]
        exact Nat.cast_pos.mpr (Place.ramificationIdx_pos F K (Sum.inl v))
      have hfK' : algebraMap (Polynomial (constField F K)) (ConstFiber F K) f' ≠ 0 := by
        rw [hf'_eq, IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]
        exact (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hf0)
      unfold Place.ord at hord_pos; rw [ite_eq_right hfK'] at hord_pos
      change 0 < -WithZero.log (v'.valuation (ConstFiber F K)
        (algebraMap (Polynomial (constField F K)) (ConstFiber F K) f')) at hord_pos
      have hne : v'.valuation (ConstFiber F K)
          (algebraMap (Polynomial (constField F K)) (ConstFiber F K) f') ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr hfK'
      rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have hnot_g2 : ¬ g ^ 2 ∣ f' := not_sq_dvd_map_of_separable hf_irr hg_prime
    -- Now `ord_{v'}(f') = e_{v'} * ord_{p'}(f') = e_{v'} * 1 = e_{v'}`!
    have hval_p' : p'.intValuation f' = WithZero.exp (-1 : ℤ) := by
      obtain ⟨k, hk⟩ := hgf'
      have hk_not_g : ¬ g ∣ k := fun hgk => hnot_g2 (by
        obtain ⟨t, rfl⟩ := hgk; exact ⟨t, by rw [hk]; ring⟩)
      have hk_not_p' : k ∉ p'.asIdeal := by rw [hg_span, Ideal.mem_span_singleton]; exact hk_not_g
      have hg_val : p'.intValuation g = WithZero.exp (-1 : ℤ) := by
        have hirr : Irreducible p'.asIdeal := (Ideal.prime_of_isPrime p'.ne_bot p'.isPrime).irreducible
        rw [p'.intValuation_if_neg hg0, ← hg_span,
          Ideal.count_associates_factors_eq p'.ne_bot p'.isPrime p'.ne_bot,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hirr,
          normalize_eq, Multiset.count_singleton_self]
        simp
      have hk_val : p'.intValuation k = 1 := p'.intValuation_eq_one_iff.mpr hk_not_p'
      rw [hk, map_mul, hg_val, hk_val, mul_one]
    have hord_f' : Place.ord (constField F K) (ConstFiber F K) (Sum.inl v')
        (algebraMap (Polynomial (constField F K)) (ConstFiber F K) f') =
        (v'.asIdeal.ramificationIdx (Polynomial (constField F K)) : ℤ) := by
      have hval_f' : v'.valuation (ConstFiber F K) (algebraMap (Polynomial (constField F K)) (ConstFiber F K) f') =
          WithZero.exp (-(v'.asIdeal.ramificationIdx (Polynomial (constField F K)) : ℤ)) := by
        rw [IsScalarTower.algebraMap_apply (Polynomial (constField F K)) (RatFunc (constField F K)) (ConstFiber F K),
          ← HeightOneSpectrum.valuation_liesOver (A := Polynomial (constField F K))
            (K := RatFunc (constField F K)) (L := ConstFiber F K) p' v',
          HeightOneSpectrum.valuation_of_algebraMap, hval_p', ← WithZero.exp_nsmul]
        simp
      have hfK : algebraMap (Polynomial (constField F K)) (ConstFiber F K) f' ≠ 0 := by
        rw [hf'_eq, IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]
        exact (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hf0)
      unfold Place.ord; rw [ite_eq_right hfK]
      change -WithZero.log (v'.valuation (ConstFiber F K) _) = _
      rw [hval_f', WithZero.log_exp, neg_neg]
    rw [← hv', hord (Sum.inl v), hf'_eq, hord_f] at hord_f'
    exact Int.ofNat.inj hord_f'

/-- **Tame Riemann-Hurwitz Degree Without `[IsConstantField F K]`**:
`deg_F(diffDiv F K) = 2 * [F' : F] * (g' - 1) + 2 * [K : F(X)]` where `F' = constField F K`. -/
lemma deg_diffDiv_constField
    (htame : ringChar F = 0 ∨ Module.finrank (RatFunc F) K < ringChar F) :
    letI := finiteDimensional_constField F K
    Divisor.deg F K (diffDiv F K) =
      2 * (Module.finrank F (constField F K) : ℤ) * ((genus (constField F K) (ConstFiber F K) : ℤ) - 1) +
        2 * (Module.finrank (RatFunc F) K : ℤ) := by
  let : FiniteDimensional F (constField F K) := finiteDimensional_constField F K
  obtain ⟨e, _, hord, hdeg⟩ := exists_place_equiv_constField F K
  have hchar : ringChar (constField F K) = ringChar F := by
    have : CharP (constField F K) (ringChar F) :=
      (RingHom.charP_iff_charP (algebraMap F (constField F K)) (ringChar F)).mp (ringChar.charP F)
    exact ringChar.eq (constField F K) (ringChar F)
  have htame' : ringChar (constField F K) = 0 ∨
      Module.finrank (RatFunc (constField F K)) (ConstFiber F K) < ringChar (constField F K) := by
    rw [hchar]
    have hmul := finrank_constField_mul_constFiber F K
    have hpos : 1 ≤ Module.finrank F (constField F K) := Module.finrank_pos
    rcases htame with h0 | hlt
    · exact Or.inl h0
    · exact Or.inr (by nlinarith)
  have hdiff_eq : ∀ P, diffDiv (constField F K) (ConstFiber F K) (e P) = diffDiv F K P := fun P => by
    rw [tame_diffDiv_apply F K htame P,
      tame_diffDiv_apply (constField F K) (ConstFiber F K) htame' (e P),
      ramificationIdx_constField_eq F K htame e hord P]
  have hdeg_scale : Divisor.deg F K (diffDiv F K) =
      (Module.finrank F (constField F K) : ℤ) *
        Divisor.deg (constField F K) (ConstFiber F K) (diffDiv (constField F K) (ConstFiber F K)) := by
    unfold Divisor.deg
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    have hsupp : (diffDiv (constField F K) (ConstFiber F K)).support =
        (diffDiv F K).support.map e.toEmbedding := by
      ext Q; simp only [Finsupp.mem_support_iff, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hQ; refine ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩
        rwa [← hdiff_eq (e.symm Q), e.apply_symm_apply Q]
      · rintro ⟨P, hP, rfl⟩; rwa [hdiff_eq P]
    rw [hsupp, Finset.sum_map]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [Equiv.toEmbedding_apply, hdiff_eq P, hdeg P, Nat.cast_mul]; ring
  rw [hdeg_scale, riemannHurwitz_different (constField F K) (ConstFiber F K)]
  have hmul_z : ((Module.finrank F (constField F K) : ℤ) *
      (Module.finrank (RatFunc (constField F K)) (ConstFiber F K) : ℤ)) =
      (Module.finrank (RatFunc F) K : ℤ) := by
    exact_mod_cast finrank_constField_mul_constFiber F K
  linear_combination 2 * hmul_z

/-- **`G = 0` Structure Lemma**: if `deg_F(diffDiv F K) = 0` under tame degree `htame`, then
`[ConstFiber F K : RatFunc (constField F K)] = 1` (so `K ≃ F'(X)`)! -/
theorem finrank_constFiber_eq_one_of_deg_diffDiv_eq_zero
    (htame : ringChar F = 0 ∨ Module.finrank (RatFunc F) K < ringChar F)
    (h0 : Divisor.deg F K (diffDiv F K) = 0) :
    Module.finrank (RatFunc (constField F K)) (ConstFiber F K) = 1 := by
  let : FiniteDimensional F (constField F K) := finiteDimensional_constField F K
  have hRH := deg_diffDiv_constField F K htame
  rw [h0] at hRH
  have hmul : (Module.finrank F (constField F K) : ℤ) *
      (Module.finrank (RatFunc (constField F K)) (ConstFiber F K) : ℤ) =
      (Module.finrank (RatFunc F) K : ℤ) := by
    exact_mod_cast finrank_constField_mul_constFiber F K
  have hpos_r : (1 : ℤ) ≤ (Module.finrank F (constField F K) : ℤ) :=
    Nat.one_le_cast.mpr Module.finrank_pos
  have hpos_d' : (1 : ℤ) ≤ (Module.finrank (RatFunc (constField F K)) (ConstFiber F K) : ℤ) :=
    Nat.one_le_cast.mpr Module.finrank_pos
  have hg_nn : (0 : ℤ) ≤ (genus (constField F K) (ConstFiber F K) : ℤ) := Nat.cast_nonneg _
  have hfac : (Module.finrank F (constField F K) : ℤ) *
      (2 * (genus (constField F K) (ConstFiber F K) : ℤ) - 2 +
        2 * (Module.finrank (RatFunc (constField F K)) (ConstFiber F K) : ℤ)) = 0 := by
    linear_combination -hRH + 2 * hmul
  have hzero : 2 * (genus (constField F K) (ConstFiber F K) : ℤ) - 2 +
      2 * (Module.finrank (RatFunc (constField F K)) (ConstFiber F K) : ℤ) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (by omega)
  omega

/-- **Constant-field-free Pushforward Linear-Independence Bound**:
same bound `2 * r + deg_F(diffDiv F K) ≤ 2 * deg_F(Δ)` without `[IsConstantField F K]`,
assuming only tame degree `htame`! -/
lemma pushforward_coker_linearIndependent_bound_tame
    (htame : ringChar F = 0 ∨ Module.finrank (RatFunc F) K < ringChar F)
    {Δ : Divisor F K} {s : Fin (Module.finrank (RatFunc F) K) → K}
    (hs_indep : LinearIndependent (RatFunc F) s)
    (hs_mem : ∀ i, s i ∈ rrSpace F K Δ)
    {r : ℕ} (q : Fin r → pushforwardCoker F K Δ s)
    (hq : letI := isScalarTower_F_poly_K F K; LinearIndependent F q) :
    2 * (r : ℤ) + Divisor.deg F K (diffDiv F K) ≤ 2 * Divisor.deg F K Δ := by
  let : IsScalarTower F F[X] K := isScalarTower_F_poly_K F K
  let : FiniteDimensional F (constField F K) := finiteDimensional_constField F K
  let d : ℕ := Module.finrank (RatFunc F) K
  have hd_pos : 1 ≤ d := Module.finrank_pos
  obtain ⟨e, hval_e, hord_e, hdeg_e⟩ := exists_place_equiv_constField F K
  let F' := constField F K
  let K' := ConstFiber F K
  let c_dim : ℕ := Module.finrank F F'
  have hc_pos : 1 ≤ c_dim := Module.finrank_pos
  let d' : ℕ := Module.finrank (RatFunc F') K'
  have hmul_cd : c_dim * d' = d := finrank_constField_mul_constFiber F K
  -- Lift `q : Fin r → pushforwardCoker` to representatives `y : Fin r → finiteRRSpace F K Δ`
  have hlift : ∀ j : Fin r, ∃ y : finiteRRSpace F K Δ, Submodule.Quotient.mk y = q j :=
    fun j => Submodule.Quotient.mk_surjective _ (q j)
  choose y hy using hlift
  have hinf_fin : Finite (HeightOneSpectrum (O_inf F K)) := finite_inftyPlaces F K
  let : Fintype (HeightOneSpectrum (O_inf F K)) := Fintype.ofFinite _
  let m_inf : ℕ :=
    (Finset.univ.sup fun j : Fin r => Finset.univ.sup fun w : HeightOneSpectrum (O_inf F K) =>
      (WithZero.log (w.valuation K (y j).1) - Δ (Sum.inr w)).toNat)
  let g' : ℕ := genus F' K'
  -- Map `Δ` to `Δ' : Divisor F' K'`:
  let Δ' : Divisor F' K' := Finsupp.equivMapDomain e Δ
  have hΔ'_apply : ∀ P : Place F K, Δ' (e P) = Δ P := fun P => by
    simp only [Δ', Finsupp.equivMapDomain_apply, e.symm_apply_apply]
  have hdeg_Δ : Divisor.deg F K Δ = (c_dim : ℤ) * Divisor.deg F' K' Δ' := by
    unfold Divisor.deg
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    have hsupp : Δ'.support = Δ.support.map e.toEmbedding := by
      ext Q; simp only [Finsupp.mem_support_iff, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hQ; refine ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩
        rwa [← hΔ'_apply (e.symm Q), e.apply_symm_apply Q]
      · rintro ⟨P, hP, rfl⟩; rwa [hΔ'_apply P]
    rw [hsupp, Finset.sum_map]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [Equiv.toEmbedding_apply, hΔ'_apply P, hdeg_e P, Nat.cast_mul]; ring
  let n : ℕ := max m_inf (2 * g' + (|Divisor.deg F' K' Δ'|).toNat + 1)
  let D_n : Divisor F K := Δ + (n : ℤ) • poleDivX F K
  let D'_n : Divisor F' K' := Δ' + (n : ℤ) • poleDivX F' K'
  have hD'_apply : ∀ P : Place F K, D'_n (e P) = D_n P := by
    intro P
    simp only [D_n, D'_n, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hΔ'_apply P]
    congr 2
    rw [← poleDivElem_X (F := F) (K := K), ← poleDivElem_X (F := F') (K := K')]
    have hX0 : algebraMap (RatFunc F) K RatFunc.X ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
    have hX0' : algebraMap (RatFunc F') K' RatFunc.X ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc F') K').injective).mpr RatFunc.X_ne_zero
    rw [poleDivElem_apply hX0, poleDivElem_apply hX0', hord_e P]
    have hXeq : (algebraMap (RatFunc F') K' RatFunc.X : K) = algebraMap (RatFunc F) K RatFunc.X :=
      ratFuncConstToK_X F K
    rw [hXeq]
  -- `rrSpace F K D_n` and `rrSpace F' K' D'_n` are the EXACT SAME set of elements of `K`!
  have hrr_mem_iff : ∀ x : K, x ∈ rrSpace F K D_n ↔ (x : K') ∈ rrSpace F' K' D'_n := by
    intro x; constructor
    · intro hx Q
      have h1 := hx (e.symm Q)
      rw [← hval_e (e.symm Q) x, ← hD'_apply (e.symm Q), e.apply_symm_apply Q] at h1
      exact h1
    · intro hx P
      have h1 := hx (e P)
      rw [hval_e P x, hD'_apply P] at h1
      exact h1
  -- Build the injective `F`-linear map `Φ : (Fin d × Fin (n + 1) → F) × (Fin r → F) → rrSpace F K D_n`:
  have hmem_sX : ∀ (i : Fin d) (k : Fin (n + 1)),
      algebraMap F[X] K (Polynomial.X ^ (k : ℕ)) * s i ∈ rrSpace F K D_n := by
    intro i k P
    cases P with
    | inl v =>
      change v.valuation K (algebraMap F[X] K (Polynomial.X ^ (k : ℕ)) * s i) ≤
        WithZero.exp (D_n (Sum.inl v))
      rw [map_mul, IsScalarTower.algebraMap_apply F[X] (O_fin F K) K]
      have hD : D_n (Sum.inl v) = Δ (Sum.inl v) := by simp [D_n, poleDivX_inl]
      rw [hD]
      exact (mul_le_mul' (v.valuation_le_one _) (hs_mem i (Sum.inl v))).trans (by rw [one_mul])
    | inr w =>
      change w.valuation K (algebraMap F[X] K (Polynomial.X ^ (k : ℕ)) * s i) ≤
        WithZero.exp (D_n (Sum.inr w))
      rw [map_mul]
      have hX_val : w.valuation K (algebraMap F[X] K (Polynomial.X ^ (k : ℕ))) =
          WithZero.exp ((k : ℤ) * (w.asIdeal.ramificationIdx (InftyRing F) : ℤ)) := by
        rw [map_pow, map_pow]
        have h1 : Place.val F K (Sum.inr w) (algebraMap F[X] K Polynomial.X) =
            WithZero.exp (w.asIdeal.ramificationIdx (InftyRing F) : ℤ) := by
          have hX0 : algebraMap (RatFunc F) K RatFunc.X ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
          have hXeq : algebraMap F[X] K Polynomial.X = algebraMap (RatFunc F) K RatFunc.X := by
            rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]; rfl
          have hp := congr_arg (fun D : Divisor F K => D (Sum.inr w)) (poleDivElem_X (F := F) (K := K))
          rw [poleDivElem_apply hX0, poleDivX_inr] at hp
          have hpos : 0 ≤ (w.asIdeal.ramificationIdx (InftyRing F) : ℤ) := Nat.cast_nonneg _
          have hord : Place.ord F K (Sum.inr w) (algebraMap (RatFunc F) K RatFunc.X) =
              -(w.asIdeal.ramificationIdx (InftyRing F) : ℤ) := by
            have h1 := Place.ramificationIdx_pos F K (Sum.inr w)
            change 1 ≤ w.asIdeal.ramificationIdx (InftyRing F) at h1
            omega
          unfold Place.ord at hord; rw [ite_eq_right hX0] at hord
          have hval_ne : Place.val F K (Sum.inr w) (algebraMap (RatFunc F) K RatFunc.X) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr hX0
          rw [hXeq, ← WithZero.exp_log hval_ne]
          congr 1; omega
        change (Place.val F K (Sum.inr w) (algebraMap F[X] K Polynomial.X)) ^ (k : ℕ) = _
        rw [h1, ← WithZero.exp_nsmul, nsmul_eq_mul]
      rw [hX_val]
      have h2 := hs_mem i (Sum.inr w)
      calc WithZero.exp ((k : ℤ) * (w.asIdeal.ramificationIdx (InftyRing F) : ℤ)) * w.valuation K (s i)
          ≤ WithZero.exp ((k : ℤ) * (w.asIdeal.ramificationIdx (InftyRing F) : ℤ)) *
              WithZero.exp (Δ (Sum.inr w)) := mul_le_mul' le_rfl h2
        _ = WithZero.exp (Δ (Sum.inr w) + (k : ℤ) * (w.asIdeal.ramificationIdx (InftyRing F) : ℤ)) := by
            rw [← WithZero.exp_add]; congr 1; ring
        _ ≤ WithZero.exp (D_n (Sum.inr w)) := by
            rw [WithZero.exp_le_exp]
            simp only [D_n, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, poleDivX_inr]
            have hk_le : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ k.2
            have he_nn : (0 : ℤ) ≤ (w.asIdeal.ramificationIdx (InftyRing F) : ℤ) := Nat.cast_nonneg _
            nlinarith
  have hmem_y : ∀ j : Fin r, (y j).1 ∈ rrSpace F K D_n := by
    intro j P
    cases P with
    | inl v =>
      have hD : D_n (Sum.inl v) = Δ (Sum.inl v) := by simp [D_n, poleDivX_inl]
      rw [hD]; exact (y j).2 v
    | inr w =>
      by_cases hy0 : (y j).1 = 0
      · rw [hy0]; simp
      · have hle_m : ((WithZero.log (w.valuation K (y j).1) - Δ (Sum.inr w)).toNat : ℤ) ≤ (n : ℤ) := by
          have h1 : (WithZero.log (w.valuation K (y j).1) - Δ (Sum.inr w)).toNat ≤ m_inf := by
            refine le_trans ?_ (Finset.le_sup (f := fun j' : Fin r =>
              Finset.univ.sup fun w' : HeightOneSpectrum (O_inf F K) =>
                (WithZero.log (w'.valuation K (y j').1) - Δ (Sum.inr w')).toNat) (Finset.mem_univ j))
            exact Finset.le_sup (f := fun w' : HeightOneSpectrum (O_inf F K) =>
              (WithZero.log (w'.valuation K (y j).1) - Δ (Sum.inr w')).toNat) (Finset.mem_univ w)
          exact_mod_cast h1.trans (le_max_left _ _)
        have hne : w.valuation K (y j).1 ≠ 0 := (Valuation.ne_zero_iff _).mpr hy0
        change w.valuation K (y j).1 ≤ WithZero.exp (D_n (Sum.inr w))
        rw [← WithZero.exp_log hne, WithZero.exp_le_exp]
        simp only [D_n, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, poleDivX_inr]
        have he_pos : (1 : ℤ) ≤ (w.asIdeal.ramificationIdx (InftyRing F) : ℤ) := by
          exact_mod_cast Place.ramificationIdx_pos F K (Sum.inr w)
        have htoNat := Int.self_le_toNat (WithZero.log (w.valuation K (y j).1) - Δ (Sum.inr w))
        nlinarith
  let Φ : (Fin d × Fin (n + 1) → F) × (Fin r → F) →ₗ[F] rrSpace F K D_n :=
    { toFun := fun ⟨a, b⟩ =>
        ⟨(∑ p : Fin d × Fin (n + 1), a p • (algebraMap F[X] K (Polynomial.X ^ (p.2 : ℕ)) * s p.1)) +
         (∑ j : Fin r, b j • (y j).1),
          add_mem (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hmem_sX p.1 p.2))
            (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem_y j))⟩
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => Subtype.ext (by
        change (∑ p, (a₁ p + a₂ p) • _) + (∑ j, (b₁ j + b₂ j) • _) =
          ((∑ p, a₁ p • _) + (∑ j, b₁ j • _)) + ((∑ p, a₂ p • _) + (∑ j, b₂ j • _))
        simp only [add_smul, Finset.sum_add_distrib]
        abel)
      map_smul' := fun c ⟨a, b⟩ => Subtype.ext (by
        change (∑ p, (c * a p) • _) + (∑ j, (c * b j) • _) =
          c • ((∑ p, a p • _) + (∑ j, b j • _))
        simp only [mul_smul, ← Finset.smul_sum, smul_add]) }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hval : (∑ p : Fin d × Fin (n + 1), a p • (algebraMap F[X] K (Polynomial.X ^ (p.2 : ℕ)) * s p.1)) +
        (∑ j : Fin r, b j • (y j).1) = 0 := congr_arg Subtype.val hab
    let poly : Fin d → F[X] := fun i => ∑ k : Fin (n + 1), Polynomial.C (a (i, k)) * Polynomial.X ^ (k : ℕ)
    have hsum_poly : ∑ p : Fin d × Fin (n + 1), a p • (algebraMap F[X] K (Polynomial.X ^ (p.2 : ℕ)) * s p.1) =
        ∑ i : Fin d, (poly i) • s i := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [poly]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      congr 1
      change algebraMap F K (a (i, k)) = algebraMap F[X] K (algebraMap F F[X] (a (i, k)))
      exact IsScalarTower.algebraMap_apply F F[X] K _
    rw [hsum_poly] at hval
    have hq_zero : ∑ j : Fin r, b j • q j = 0 := by
      have hmem_push : ∑ j : Fin r, b j • (y j).1 ∈ pushforwardSubmod F K s := by
        have hneg : ∑ j : Fin r, b j • (y j).1 = -(∑ i : Fin d, (poly i) • s i) :=
          eq_neg_of_add_eq_zero_right hval
        rw [hneg]
        exact neg_mem (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ (poly i) (Submodule.subset_span ⟨i, rfl⟩))
      let S_sub := (pushforwardSubmod F K s).comap (finiteRRSpace F K Δ).subtype
      have hsub_eq : ∑ j : Fin r, b j • q j =
          S_sub.mkQ (∑ j : Fin r, b j • y j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hy j]
        change b j • S_sub.mkQ (y j) = S_sub.mkQ (b j • y j)
        exact (map_smul (S_sub.restrictScalars F).mkQ (b j) (y j)).symm
      rw [hsub_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change (∑ j : Fin r, b j • y j).1 ∈ pushforwardSubmod F K s
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hmem_push
    have hb0 : b = 0 := funext fun j => Fintype.linearIndependent_iff.mp hq b hq_zero j
    rw [hb0] at hval
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hval
    have hrat_zero : ∑ i : Fin d, (algebraMap F[X] (RatFunc F) (poly i)) • s i = 0 := by
      simpa only [Algebra.smul_def, ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) K] using hval
    have hpoly0 : ∀ i : Fin d, poly i = 0 := fun i =>
      (map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mp
        (Fintype.linearIndependent_iff.mp hs_indep _ hrat_zero i)
    have ha0 : a = 0 := by
      funext ⟨i, k⟩
      have hc := congr_arg (fun p : F[X] => p.coeff (k : ℕ)) (hpoly0 i)
      dsimp only [poly] at hc
      rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single k] at hc
      · simpa [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] using hc
      · intro k' _ hne
        have hne' : (k : ℕ) ≠ (k' : ℕ) := fun h => hne (Fin.ext h.symm)
        simp [Polynomial.lcoeff_apply, hne']
      · intro hk_not; exact absurd (Finset.mem_univ k) hk_not
    exact Prod.ext ha0 hb0
  -- Compare `Module.finrank F (rrSpace F K D_n)` with `c_dim * rrDim F' K' D'_n`!
  let : Module F (rrSpace F' K' D'_n) := Module.compHom (rrSpace F' K' D'_n) (algebraMap F F')
  have : IsScalarTower F F' (rrSpace F' K' D'_n) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let eRR : rrSpace F K D_n ≃ₗ[F] rrSpace F' K' D'_n :=
    { toFun := fun x => ⟨x.1, (hrr_mem_iff x.1).mp x.2⟩
      invFun := fun y => ⟨y.1, (hrr_mem_iff y.1).mpr y.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun c x => Subtype.ext (by
        change c • x.1 = (algebraMap F F' c) • (x.1 : K')
        rw [Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply F F' K]) }
  have hfd_RR' : FiniteDimensional F' (rrSpace F' K' D'_n) := finiteDimensional_rrSpace F' K' D'_n
  have hfd_RR'_F : FiniteDimensional F (rrSpace F' K' D'_n) :=
    Module.Finite.trans F' (rrSpace F' K' D'_n)
  have hfd_RR : FiniteDimensional F (rrSpace F K D_n) :=
    Module.Finite.equiv eRR.symm
  have hfin_RR : Module.finrank F (rrSpace F K D_n) = c_dim * rrDim F' K' D'_n := by
    rw [eRR.finrank_eq]
    exact (Module.finrank_mul_finrank F F' (rrSpace F' K' D'_n)).symm
  have hfin_le := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype, hfin_RR] at hfin_le
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, mul_one] at hfin_le
  -- Compute `rrDim F' K' D'_n` via Riemann-Roch over `F'`!
  have hdeg_D'n : Divisor.deg F' K' D'_n = Divisor.deg F' K' Δ' + (n : ℤ) * (d' : ℤ) := by
    rw [Divisor.deg_add, Divisor.deg_smul, deg_poleDivX F' K']
  have hdeg_W_sub : Divisor.deg F' K' (canonicalDiv F' K' - D'_n) < 0 := by
    rw [Divisor.deg_sub, deg_canonicalDiv F' K', hdeg_D'n]
    have habs : -(|Divisor.deg F' K' Δ'|) ≤ Divisor.deg F' K' Δ' := neg_abs_le _
    have hn2 : 2 * g' + (|Divisor.deg F' K' Δ'|).toNat + 1 ≤ n := le_max_right _ _
    have hn2_z : 2 * (g' : ℤ) + |Divisor.deg F' K' Δ'| + 1 ≤ (n : ℤ) := by
      have hcast : ((2 * g' + (|Divisor.deg F' K' Δ'|).toNat + 1 : ℕ) : ℤ) ≤ (n : ℤ) := Nat.cast_le.mpr hn2
      simpa [Int.toNat_of_nonneg (abs_nonneg _)] using hcast
    have hd'_z : (1 : ℤ) ≤ (d' : ℤ) := Nat.one_le_cast.mpr Module.finrank_pos
    nlinarith
  have hrr_W : rrDim F' K' (canonicalDiv F' K' - D'_n) = 0 :=
    rrDim_eq_zero_of_deg_lt_zero F' K' hdeg_W_sub
  have hRR := riemannRoch F' K' D'_n
  rw [hrr_W, Nat.cast_zero, sub_zero, hdeg_D'n] at hRR
  have hle_z : ((d * (n + 1) + r : ℕ) : ℤ) ≤ ((c_dim * rrDim F' K' D'_n : ℕ) : ℤ) :=
    Nat.cast_le.mpr hfin_le
  push_cast at hle_z
  rw [hRR] at hle_z
  have hRH := deg_diffDiv_constField F K htame
  have hmul_z : (c_dim : ℤ) * (d' : ℤ) = (d : ℤ) := by exact_mod_cast hmul_cd
  have hmul_c : (c_dim : ℤ) * (Divisor.deg F' K' Δ' + (n : ℤ) * (d' : ℤ) + 1 - (g' : ℤ)) =
      Divisor.deg F K Δ + (n : ℤ) * (d : ℤ) + (c_dim : ℤ) * (1 - (g' : ℤ)) := by
    rw [hdeg_Δ]; linear_combination (n : ℤ) * hmul_z
  rw [hmul_c] at hle_z
  change Divisor.deg F K (diffDiv F K) = 2 * (c_dim : ℤ) * ((g' : ℤ) - 1) + 2 * (d : ℤ) at hRH
  linarith

/-- **Constant-field-free Pushforward Cokernel Bound (Tame)**. -/
theorem pushforward_cokernel_bound_tame
    (htame : ringChar F = 0 ∨ Module.finrank (RatFunc F) K < ringChar F)
    {Δ : Divisor F K} {s : Fin (Module.finrank (RatFunc F) K) → K}
    (hs_indep : LinearIndependent (RatFunc F) s)
    (hs_mem : ∀ i, s i ∈ rrSpace F K Δ) :
    letI := isScalarTower_F_poly_K F K
    FiniteDimensional F (pushforwardCoker F K Δ s) ∧
      2 * (Module.finrank F (pushforwardCoker F K Δ s) : ℤ) + Divisor.deg F K (diffDiv F K) ≤
        2 * Divisor.deg F K Δ := by
  let : IsScalarTower F F[X] K := isScalarTower_F_poly_K F K
  let b := Module.Basis.ofVectorSpace F (pushforwardCoker F K Δ s)
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex F (pushforwardCoker F K Δ s)) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let B : ℕ := (2 * |Divisor.deg F K Δ|).toNat + 1
    let emb : Fin B → Module.Basis.ofVectorSpaceIndex F (pushforwardCoker F K Δ s) :=
      fun i => Infinite.natEmbedding _ i.1
    have hemb_inj : Function.Injective emb := fun i j hij =>
      Fin.ext ((Infinite.natEmbedding _).injective hij)
    have hli : LinearIndependent F (b ∘ emb) := b.linearIndependent.comp emb hemb_inj
    have hbound := pushforward_coker_linearIndependent_bound_tame F K htame hs_indep hs_mem (b ∘ emb) hli
    have hdiff_nn : 0 ≤ Divisor.deg F K (diffDiv F K) := by
      unfold Divisor.deg; rw [Finsupp.sum]
      exact Finset.sum_nonneg fun P _ => mul_nonneg (diffDiv_nonneg F K P) (Nat.cast_nonneg _)
    have hle_abs : Divisor.deg F K Δ ≤ |Divisor.deg F K Δ| := le_abs_self _
    have hB_cast : (B : ℤ) = 2 * |Divisor.deg F K Δ| + 1 := by
      simp only [B, Nat.cast_add, Nat.cast_one]
      rw [Int.toNat_of_nonneg (by positivity)]
    linarith
  let : Fintype (Module.Basis.ofVectorSpaceIndex F (pushforwardCoker F K Δ s)) := Fintype.ofFinite _
  have hfd : FiniteDimensional F (pushforwardCoker F K Δ s) := Module.Finite.of_basis b
  let e := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex F (pushforwardCoker F K Δ s))
  let b' := b.reindex e
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex F (pushforwardCoker F K Δ s)) =
      Module.finrank F (pushforwardCoker F K Δ s) := (Module.finrank_eq_card_basis b).symm
  have hbound := pushforward_coker_linearIndependent_bound_tame F K htame hs_indep hs_mem b' b'.linearIndependent
  rw [hcard] at hbound
  exact ⟨hfd, hbound⟩

/-- **Constant-field-free Separating System Different Bound (`H ≤ 2a` and `G ≤ 2 b_0`)**. -/
theorem different_deg_le_two_mul_deg_of_span_tame
    (htame : ringChar F = 0 ∨ Module.finrank (RatFunc F) K < ringChar F)
    {Δ : Divisor F K} {S : Set K}
    (hS_mem : S ⊆ rrSpace F K Δ)
    (hS_span : Submodule.span (RatFunc F) S = ⊤) :
    Divisor.deg F K (diffDiv F K) ≤ 2 * Divisor.deg F K Δ := by
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent (RatFunc F) S
  let b_basis : Module.Basis b (RatFunc F) K :=
    Module.Basis.mk hb_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, hS_span])
  have : Finite b := Module.Finite.finite_basis b_basis
  let : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Module.finrank (RatFunc F) K :=
    (Module.finrank_eq_card_basis b_basis).symm
  let e : Fin (Module.finrank (RatFunc F) K) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  let s : Fin (Module.finrank (RatFunc F) K) → K := fun i => (e i : K)
  have h := (pushforward_cokernel_bound_tame F K htame (hb_li.comp e e.injective)
    (fun i => hS_mem (hb_sub (e i).2))).2
  linarith [Nat.cast_nonneg (α := ℤ)
    (letI := isScalarTower_F_poly_K F K; Module.finrank F (pushforwardCoker F K Δ s))]

/-- **Constant-field-free Bad Fibers Bound (Tame)**. -/
theorem bad_fibers_bound_tame
    (htame : ringChar F = 0 ∨ Module.finrank (RatFunc F) K < ringChar F)
    {Δ : Divisor F K} {s : Fin (Module.finrank (RatFunc F) K) → K}
    (hs_indep : LinearIndependent (RatFunc F) s)
    (hs_mem : ∀ i, s i ∈ rrSpace F K Δ)
    (T : Finset (HeightOneSpectrum F[X]))
    (hT : ∀ p ∈ T, ∃ y ∈ finiteRRSpace F K Δ,
      y ∉ pushforwardSubmod F K s ⊔ p.asIdeal • finiteRRSpace F K Δ) :
    2 * (∑ p ∈ T, Module.finrank F (F[X] ⧸ p.asIdeal) : ℤ) + Divisor.deg F K (diffDiv F K) ≤
      2 * Divisor.deg F K Δ := by
  classical
  let : IsScalarTower F F[X] K := isScalarTower_F_poly_K F K
  obtain ⟨hfdQ, hboundQ⟩ := pushforward_cokernel_bound_tame F K htame hs_indep hs_mem
  let S_sub := (pushforwardSubmod F K s).comap (finiteRRSpace F K Δ).subtype
  let pQ : HeightOneSpectrum F[X] → Submodule F[X] (pushforwardCoker F K Δ s) :=
    fun p => p.asIdeal • (⊤ : Submodule F[X] (pushforwardCoker F K Δ s))
  have hQp_nontriv : ∀ p : T, ∃ u : pushforwardCoker F K Δ s ⧸ pQ p.1, u ≠ 0 := by
    intro p
    obtain ⟨y, hyN, hy_not⟩ := hT p.1 p.2
    let q : pushforwardCoker F K Δ s := Submodule.Quotient.mk ⟨y, hyN⟩
    refine ⟨Submodule.Quotient.mk q, ?_⟩
    rw [ne_eq, Submodule.Quotient.mk_eq_zero]
    intro hmem
    apply hy_not
    have hsmul_le : ∀ z : pushforwardCoker F K Δ s, z ∈ pQ p.1 →
        ∀ w : finiteRRSpace F K Δ, Submodule.Quotient.mk w = z →
          w.1 ∈ pushforwardSubmod F K s ⊔ p.1.asIdeal • finiteRRSpace F K Δ := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro a ha z' _ w hw
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z'
        have hdiff : (w - a • u).1 ∈ pushforwardSubmod F K s := by
          have : Submodule.Quotient.mk (p := S_sub) (w - a • u) = 0 := by
            rw [Submodule.Quotient.mk_sub, hw, Submodule.Quotient.mk_smul, sub_self]
          exact (Submodule.Quotient.mk_eq_zero S_sub).mp this
        have hdecomp : w.1 = (w - a • u).1 + a • u.1 := by change w.1 = (w.1 - a • u.1) + a • u.1; abel
        rw [hdecomp]
        exact Submodule.add_mem_sup hdiff (Submodule.smul_mem_smul ha u.2)
      · intro z₁ z₂ ih₁ ih₂ w hw
        obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
        obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
        have hdiff : (w - (u₁ + u₂)).1 ∈ pushforwardSubmod F K s := by
          have : Submodule.Quotient.mk (p := S_sub) (w - (u₁ + u₂)) = 0 := by
            rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add, hw, sub_self]
          exact (Submodule.Quotient.mk_eq_zero S_sub).mp this
        have hdecomp : w.1 = (w - (u₁ + u₂)).1 + (u₁.1 + u₂.1) := by
          change w.1 = (w.1 - (u₁.1 + u₂.1)) + (u₁.1 + u₂.1); abel
        rw [hdecomp]
        exact add_mem (Submodule.mem_sup_left hdiff) (add_mem (ih₁ u₁ rfl) (ih₂ u₂ rfl))
    exact hsmul_le q hmem ⟨y, hyN⟩ rfl
  let : ∀ p : T, AddCommGroup (pushforwardCoker F K Δ s ⧸ pQ p.1) :=
    fun p => Submodule.Quotient.addCommGroup (pQ p.1)
  let : AddCommGroup (∀ p : T, pushforwardCoker F K Δ s ⧸ pQ p.1) := Pi.addCommGroup
  let : ∀ p : T, Module F (pushforwardCoker F K Δ s ⧸ pQ p.1) :=
    fun p => Submodule.Quotient.module' (pQ p.1)
  let : Module F (∀ p : T, pushforwardCoker F K Δ s ⧸ pQ p.1) := Pi.module _ _ _
  let Ψ : pushforwardCoker F K Δ s →ₗ[F] (∀ p : T, pushforwardCoker F K Δ s ⧸ pQ p.1) :=
    { toFun := fun q p => Submodule.Quotient.mk q
      map_add' := fun _ _ => by ext p; rfl
      map_smul' := fun _ _ => by ext p; rfl }
  have hΨ_surj : Function.Surjective Ψ := by
    intro target
    choose x hx using fun p : T => Submodule.Quotient.mk_surjective (pQ p.1) (target p)
    have hcrt : ∀ p : T, ∃ e : F[X],
        (1 - e ∈ p.1.asIdeal) ∧ (∀ q : T, q ≠ p → e ∈ q.1.asIdeal) := by
      intro p
      let J : Ideal F[X] := ∏ q ∈ T.erase p.1, q.asIdeal
      have hcop : p.1.asIdeal ⊔ J = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.mp (IsCoprime.prod_right fun q hq =>
          Ideal.isCoprime_iff_sup_eq.mpr (p.1.isMaximal.coprime_of_ne q.isMaximal
            (fun h => (Finset.mem_erase.mp hq).1.symm (HeightOneSpectrum.ext h))))
      obtain ⟨a, ha, e, he, hae⟩ := Submodule.mem_sup.mp (show (1 : F[X]) ∈ p.1.asIdeal ⊔ J by rw [hcop]; trivial)
      refine ⟨e, ?_, fun q hqp => ?_⟩
      · have : 1 - e = a := by linear_combination -hae
        rw [this]; exact ha
      · have hq_mem : q.1 ∈ T.erase p.1 := Finset.mem_erase.mpr ⟨fun h => hqp (Subtype.ext h), q.2⟩
        have hJ_le : J ≤ q.1.asIdeal := by
          change ∏ r ∈ T.erase p.1, r.asIdeal ≤ q.1.asIdeal
          rw [← Finset.mul_prod_erase (T.erase p.1) (fun r => r.asIdeal) hq_mem]
          exact Ideal.mul_le_left
        exact hJ_le he
    choose e he_self he_other using hcrt
    refine ⟨∑ p : T, (e p) • x p, ?_⟩
    ext q
    change (pQ q.1).mkQ (∑ p : T, (e p) • x p) = target q
    rw [map_sum, Finset.sum_eq_single q]
    · rw [← hx q]
      change (pQ q.1).mkQ ((e q) • x q) = (pQ q.1).mkQ (x q)
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hrew : (e q) • x q - x q = -((1 - e q) • x q) := by rw [sub_smul, one_smul]; abel
      rw [hrew]
      exact neg_mem (Submodule.smul_mem_smul (he_self q) Submodule.mem_top)
    · intro p _ hpq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (he_other p q hpq.symm) Submodule.mem_top
    · intro hnot; exact absurd (Finset.mem_univ q) hnot
  have hfd_pi : FiniteDimensional F (∀ p : T, pushforwardCoker F K Δ s ⧸ pQ p.1) :=
    Module.Finite.of_surjective Ψ hΨ_surj
  have hfd_Qp : ∀ p : T, FiniteDimensional F (pushforwardCoker F K Δ s ⧸ pQ p.1) := fun p =>
    Module.Finite.of_surjective ((pQ p.1).restrictScalars F).mkQ (Submodule.Quotient.mk_surjective _)
  have hdim_Qp : ∀ p : T, Module.finrank F (F[X] ⧸ p.1.asIdeal) ≤
      Module.finrank F (pushforwardCoker F K Δ s ⧸ pQ p.1) := by
    intro p
    obtain ⟨u₀, hu₀⟩ := hQp_nontriv p
    let φ : (F[X] ⧸ p.1.asIdeal) →ₗ[F] (pushforwardCoker F K Δ s ⧸ pQ p.1) :=
      { toFun := fun c => Quotient.liftOn' c (fun f => f • u₀) (fun f₁ f₂ h => by
          have hsub : f₁ - f₂ ∈ p.1.asIdeal := (Submodule.quotientRel_def p.1.asIdeal).mp h
          change f₁ • u₀ = f₂ • u₀
          rw [← sub_eq_zero, ← sub_smul]
          obtain ⟨q₀, rfl⟩ := Submodule.Quotient.mk_surjective _ u₀
          change Submodule.Quotient.mk (p := pQ p.1) ((f₁ - f₂) • q₀) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul hsub Submodule.mem_top)
        map_add' := fun c₁ c₂ => Quotient.inductionOn' c₁ fun f₁ => Quotient.inductionOn' c₂ fun f₂ =>
          add_smul f₁ f₂ u₀
        map_smul' := fun a c => Quotient.inductionOn' c fun f => by
          have hmk_f : (Quotient.mk'' f : F[X] ⧸ p.1.asIdeal) = Ideal.Quotient.mk p.1.asIdeal f := rfl
          have hmk : a • Ideal.Quotient.mk p.1.asIdeal f =
              Ideal.Quotient.mk p.1.asIdeal (Polynomial.C a * f) := by
            change Ideal.Quotient.mk p.1.asIdeal (a • f) = _
            rw [Polynomial.smul_eq_C_mul]
          dsimp only [RingHom.id_apply]
          rw [hmk_f, hmk]
          change (Polynomial.C a * f) • u₀ = a • (f • u₀)
          rw [mul_smul]
          have : (Polynomial.C a : F[X]) = algebraMap F F[X] a := rfl
          rw [this, algebraMap_smul] }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      induction c using Quotient.inductionOn' with
      | h f =>
        change Ideal.Quotient.mk p.1.asIdeal f = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        by_contra hf_not
        have hsup : Ideal.span ({f} : Set F[X]) ⊔ p.1.asIdeal = ⊤ := by
          rw [sup_comm]
          by_contra hne
          have heq := p.1.isMaximal.eq_of_le hne le_sup_left
          exact hf_not (heq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f)))
        obtain ⟨u, hu, g, hg, hug⟩ := Submodule.mem_sup.mp
          (show (1 : F[X]) ∈ Ideal.span ({f} : Set F[X]) ⊔ p.1.asIdeal by rw [hsup]; trivial)
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu
        apply hu₀
        have hg0 : g • u₀ = 0 := by
          obtain ⟨q₀, rfl⟩ := Submodule.Quotient.mk_surjective _ u₀
          change Submodule.Quotient.mk (p := pQ p.1) (g • q₀) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul hg Submodule.mem_top
        have hfc : f • u₀ = 0 := hc
        calc u₀ = (1 : F[X]) • u₀ := (one_smul _ _).symm
          _ = (f * a + g) • u₀ := by rw [hug]
          _ = a • (f • u₀) + g • u₀ := by rw [add_smul, mul_comm f a, mul_smul]
          _ = 0 := by rw [hfc, smul_zero, hg0, add_zero]
    exact LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hpi_le_Q : Module.finrank F (∀ p : T, pushforwardCoker F K Δ s ⧸ pQ p.1) ≤
      Module.finrank F (pushforwardCoker F K Δ s) := by
    have h := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top] at h
    omega
  have hsum_le : ∑ p ∈ T, Module.finrank F (F[X] ⧸ p.asIdeal) ≤
      Module.finrank F (pushforwardCoker F K Δ s) := by
    have h1 : ∑ p ∈ T, Module.finrank F (F[X] ⧸ p.asIdeal) =
        ∑ p : T, Module.finrank F (F[X] ⧸ p.1.asIdeal) := (Finset.sum_coe_sort T _).symm
    rw [h1]
    calc ∑ p : T, Module.finrank F (F[X] ⧸ p.1.asIdeal)
        ≤ ∑ p : T, Module.finrank F (pushforwardCoker F K Δ s ⧸ pQ p.1) :=
          Finset.sum_le_sum fun p _ => hdim_Qp p
      _ = Module.finrank F (∀ p : T, pushforwardCoker F K Δ s ⧸ pQ p.1) :=
          (Module.finrank_pi_fintype F).symm
      _ ≤ Module.finrank F (pushforwardCoker F K Δ s) := hpi_le_Q
  have hsum_z : (∑ p ∈ T, Module.finrank F (F[X] ⧸ p.asIdeal) : ℤ) ≤
      (Module.finrank F (pushforwardCoker F K Δ s) : ℤ) := by exact_mod_cast hsum_le
  linarith

/-- **Constant-field-free Missing `F`-Rational Lifts Bound (Tame)**:
`2 * T.card + deg_F(diffDiv F K) ≤ 2 * deg_F(Δ)` without `[IsConstantField F K]`! -/
theorem missing_rational_lifts_bound_tame
    (htame : ringChar F = 0 ∨ Module.finrank (RatFunc F) K < ringChar F)
    {Δ : Divisor F K} {s : Fin (Module.finrank (RatFunc F) K) → K}
    (hs_indep : LinearIndependent (RatFunc F) s)
    (hs_mem : ∀ i, s i ∈ rrSpace F K Δ)
    (T : Finset F)
    (hT : ∀ t₀ ∈ T, ∃ v : HeightOneSpectrum (O_fin F K),
      v.asIdeal.under F[X] = Ideal.span ({Polynomial.X - Polynomial.C t₀} : Set F[X]) ∧
      ((∀ i, v.valuation K (s i) < WithZero.exp (Δ (Sum.inl v))) ∨
       (Δ (Sum.inl v) = 0 ∧ 2 ≤ Place.deg F K (Sum.inl v) ∧
         ∀ i, ∃ c : F, v.valuation K (s i - algebraMap F K c) < 1))) :
    2 * (T.card : ℤ) + Divisor.deg F K (diffDiv F K) ≤ 2 * Divisor.deg F K Δ := by
  classical
  let mkP : F → HeightOneSpectrum F[X] := fun t₀ =>
    let hirr : Irreducible (Polynomial.X - Polynomial.C t₀) := Polynomial.irreducible_X_sub_C t₀
    ⟨Ideal.span ({Polynomial.X - Polynomial.C t₀} : Set F[X]),
      (PrincipalIdealRing.isMaximal_of_irreducible hirr).isPrime,
      by simp [Polynomial.X_sub_C_ne_zero]⟩
  have hmkP_inj : Function.Injective mkP := fun t₁ t₂ h => by
    have hspan : Ideal.span ({Polynomial.X - Polynomial.C t₁} : Set F[X]) =
        Ideal.span ({Polynomial.X - Polynomial.C t₂} : Set F[X]) := congr_arg HeightOneSpectrum.asIdeal h
    have hmem : Polynomial.X - Polynomial.C t₁ ∈ Ideal.span ({Polynomial.X - Polynomial.C t₂} : Set F[X]) := by
      rw [← hspan]; exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have heval := congr_arg (Polynomial.eval t₂) hq
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
      sub_self, zero_mul] at heval
    exact (sub_eq_zero.mp heval).symm
  let TP : Finset (HeightOneSpectrum F[X]) := T.image mkP
  have hTP_bad : ∀ p ∈ TP, ∃ y ∈ finiteRRSpace F K Δ,
      y ∉ pushforwardSubmod F K s ⊔ p.asIdeal • finiteRRSpace F K Δ := by
    intro p hp
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, hv_under, hcase⟩ := hT t₀ ht₀
    have hv_Xsub : v.valuation K (algebraMap F[X] K (Polynomial.X - Polynomial.C t₀)) < 1 := by
      rw [IsScalarTower.algebraMap_apply F[X] (O_fin F K) K, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_lt_one_iff_mem]
      have hmem : Polynomial.X - Polynomial.C t₀ ∈ v.asIdeal.under F[X] := by
        rw [hv_under]; exact Ideal.subset_span (Set.mem_singleton _)
      exact hmem
    have hv_p_lt : ∀ g ∈ (mkP t₀).asIdeal, v.valuation K (algebraMap F[X] K g) < 1 := by
      intro g hg
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
      rw [map_mul, map_mul]
      have hqv : v.valuation K (algebraMap F[X] K q) ≤ 1 := by
        rw [IsScalarTower.algebraMap_apply F[X] (O_fin F K) K]; exact v.valuation_le_one _
      exact (mul_le_mul' le_rfl hqv).trans_lt (by rw [mul_one]; exact hv_Xsub)
    rcases hcase with hdrop | ⟨hΔ0, hdeg2, hresF⟩
    · obtain ⟨π_v, hπv0, hπv_val⟩ := Place.exists_uniformizer F K (Sum.inl v)
      let y₀ : K := π_v ^ (-Δ (Sum.inl v))
      have hy₀_val : v.valuation K y₀ = WithZero.exp (Δ (Sum.inl v)) := by
        change Place.val F K (Sum.inl v) (π_v ^ (-Δ (Sum.inl v))) = _
        rw [map_zpow₀, hπv_val, ← WithZero.exp_zsmul]; simp
      have hbad_fin : { u : HeightOneSpectrum (O_fin F K) |
          WithZero.exp (Δ (Sum.inl u)) < u.valuation K y₀ }.Finite := by
        have h1 : { u : HeightOneSpectrum (O_fin F K) | 1 < u.valuation K y₀ }.Finite :=
          HeightOneSpectrum.Support.finite (O_fin F K) y₀
        have h2 : { u : HeightOneSpectrum (O_fin F K) | Δ (Sum.inl u) < 0 }.Finite :=
          Set.Finite.of_finite_image (f := Sum.inl)
            (Δ.support.finite_toSet.subset fun _ ⟨u, hu, heq⟩ =>
              heq ▸ Finsupp.mem_support_iff.mpr (ne_of_lt hu))
            (fun _ _ _ _ h => Sum.inl.inj h)
        refine (h1.union h2).subset fun u hu => ?_
        by_cases hΔ : Δ (Sum.inl u) < 0
        · exact Or.inr hΔ
        · left; push Not at hΔ
          exact lt_of_le_of_lt (show (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (Δ (Sum.inl u)) by
            rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact hΔ) hu
      let S : Finset (HeightOneSpectrum (O_fin F K)) := insert v hbad_fin.toFinset
      let target : S → K := fun u => if u.1 = v then 1 else 0
      let prec : S → ℕ := fun u =>
        if u.1 = v then 1 else (WithZero.log (u.1.valuation K y₀) - Δ (Sum.inl u.1)).toNat
      obtain ⟨z, hz⟩ := dedekind_crt_approx (K := K) (R := O_fin F K) S target prec
        (fun u => by simp only [target]; split_ifs <;> simp)
      let y : K := algebraMap (O_fin F K) K z * y₀
      have hzv : v.valuation K (algebraMap (O_fin F K) K z) = 1 := by
        have hsub := hz ⟨v, Finset.mem_insert_self v _⟩
        simp only [target, prec, ↓reduceIte] at hsub
        have hlt1 : v.valuation K (algebraMap (O_fin F K) K z - 1) < 1 :=
          hsub.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
        have hrew : algebraMap (O_fin F K) K z = 1 + (algebraMap (O_fin F K) K z - 1) := by ring
        rw [hrew, Valuation.map_add_of_distinct_val (v.valuation K) (by rw [map_one]; exact ne_of_gt hlt1),
          map_one, max_eq_left (le_of_lt hlt1)]
      have hy_val_v : v.valuation K y = WithZero.exp (Δ (Sum.inl v)) := by
        rw [map_mul, hzv, one_mul, hy₀_val]
      have hy_mem : y ∈ finiteRRSpace F K Δ := by
        intro u
        by_cases huv : u = v
        · subst huv; exact le_of_eq hy_val_v
        · by_cases hu_bad : WithZero.exp (Δ (Sum.inl u)) < u.valuation K y₀
          · have hzu := hz ⟨u, Finset.mem_insert_of_mem (hbad_fin.mem_toFinset.mpr hu_bad)⟩
            simp only [target, prec, huv, ↓reduceIte, sub_zero] at hzu
            have hu_ne : u.valuation K y₀ ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hu_bad)
            rw [map_mul]
            calc u.valuation K (algebraMap (O_fin F K) K z) * u.valuation K y₀
                ≤ WithZero.exp (-((WithZero.log (u.valuation K y₀) - Δ (Sum.inl u)).toNat : ℤ)) *
                    WithZero.exp (WithZero.log (u.valuation K y₀)) := by
                  rw [WithZero.exp_log hu_ne]; exact mul_le_mul' hzu le_rfl
              _ = WithZero.exp (WithZero.log (u.valuation K y₀) -
                    ((WithZero.log (u.valuation K y₀) - Δ (Sum.inl u)).toNat : ℤ)) := by
                  rw [← WithZero.exp_add]; congr 1; ring
              _ ≤ WithZero.exp (Δ (Sum.inl u)) := by
                  rw [WithZero.exp_le_exp]
                  linarith [Int.self_le_toNat (WithZero.log (u.valuation K y₀) - Δ (Sum.inl u))]
          · push Not at hu_bad
            rw [map_mul]; exact (mul_le_mul' (u.valuation_le_one z) hu_bad).trans (by rw [one_mul])
      refine ⟨y, hy_mem, fun hmem => ?_⟩
      have hlt_all : ∀ w ∈ pushforwardSubmod F K s ⊔ (mkP t₀).asIdeal • finiteRRSpace F K Δ,
          v.valuation K w < WithZero.exp (Δ (Sum.inl v)) := by
        intro w hw
        obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
        refine (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ?_ ?_)
        · refine Submodule.span_induction
            (p := fun x _ => v.valuation K x < WithZero.exp (Δ (Sum.inl v))) ?_ ?_ ?_ ?_ hw₁
          · rintro _ ⟨i, rfl⟩; exact hdrop i
          · simp
          · intro a b _ _ ha hb; exact (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ha hb)
          · intro f a _ ha
            rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply F[X] (O_fin F K) K]
            exact (mul_le_mul' (v.valuation_le_one _) le_rfl).trans_lt (by rw [one_mul]; exact ha)
        · refine Submodule.smul_induction_on hw₂ ?_ ?_
          · intro g hg u hu
            rw [Algebra.smul_def, map_mul]
            have h1 : v.valuation K (algebraMap F[X] K g) ≤ WithZero.exp (-1) :=
              (withZero_lt_one_iff_le_exp_neg_one _).mp (hv_p_lt g hg)
            calc v.valuation K (algebraMap F[X] K g) * v.valuation K u
                ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (Δ (Sum.inl v)) := mul_le_mul' h1 (hu v)
              _ = WithZero.exp (Δ (Sum.inl v) - 1) := by rw [← WithZero.exp_add]; congr 1; ring
              _ < WithZero.exp (Δ (Sum.inl v)) := WithZero.exp_lt_exp.mpr (by omega)
          · intro a b ha hb; exact (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ha hb)
      exact (lt_irrefl _) (hy_val_v ▸ hlt_all y hmem)
    · have : v.asIdeal.IsMaximal := v.isMaximal
      let : Field (O_fin F K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
      have hnot_surj : ¬ Function.Surjective (algebraMap F (O_fin F K ⧸ v.asIdeal)) := fun hsurj => by
        have h := LinearMap.finrank_range_add_finrank_ker (Algebra.linearMap F (O_fin F K ⧸ v.asIdeal))
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h
        change 2 ≤ Module.finrank F (O_fin F K ⧸ v.asIdeal) at hdeg2
        omega
      rw [Function.Surjective] at hnot_surj; push Not at hnot_surj
      obtain ⟨q₀, hq₀⟩ := hnot_surj
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q₀
      have hneg_fin : { u : HeightOneSpectrum (O_fin F K) | Δ (Sum.inl u) < 0 }.Finite :=
        Set.Finite.of_finite_image (f := Sum.inl)
          (Δ.support.finite_toSet.subset fun _ ⟨u, hu, heq⟩ =>
            heq ▸ Finsupp.mem_support_iff.mpr (ne_of_lt hu))
          (fun _ _ _ _ h => Sum.inl.inj h)
      let S : Finset (HeightOneSpectrum (O_fin F K)) := insert v hneg_fin.toFinset
      let target : S → K := fun u => if u.1 = v then 1 else 0
      let prec : S → ℕ := fun u => if u.1 = v then 1 else (-Δ (Sum.inl u.1)).toNat
      obtain ⟨z, hz⟩ := dedekind_crt_approx (K := K) (R := O_fin F K) S target prec
        (fun u => by simp only [target]; split_ifs <;> simp)
      have hz_sub : z - 1 ∈ v.asIdeal := by
        have h1 := hz ⟨v, Finset.mem_insert_self v _⟩
        simp only [target, prec, ↓reduceIte] at h1
        rw [← map_one (algebraMap (O_fin F K) K), ← map_sub,
          HeightOneSpectrum.valuation_of_algebraMap] at h1
        exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v _).mp
          (h1.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
      let y : K := algebraMap (O_fin F K) K (z * b)
      have hy_mem : y ∈ finiteRRSpace F K Δ := by
        intro u
        by_cases huv : u = v
        · rw [huv, hΔ0, WithZero.exp_zero]; exact v.valuation_le_one (z * b)
        · by_cases hΔ : Δ (Sum.inl u) < 0
          · have hzu := hz ⟨u, Finset.mem_insert_of_mem (hneg_fin.mem_toFinset.mpr hΔ)⟩
            simp only [target, prec, huv, ↓reduceIte, sub_zero] at hzu
            simp only [y, map_mul]
            calc u.valuation K (algebraMap (O_fin F K) K z) * u.valuation K (algebraMap (O_fin F K) K b)
                ≤ WithZero.exp (-((-Δ (Sum.inl u)).toNat : ℤ)) * 1 := mul_le_mul' hzu (u.valuation_le_one b)
              _ = WithZero.exp (-((-Δ (Sum.inl u)).toNat : ℤ)) := mul_one _
              _ ≤ WithZero.exp (Δ (Sum.inl u)) := by
                  rw [WithZero.exp_le_exp]; linarith [Int.self_le_toNat (-Δ (Sum.inl u))]
          · push Not at hΔ
            exact (u.valuation_le_one (z * b)).trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact hΔ)
      refine ⟨y, hy_mem, fun hmem => ?_⟩
      have hres_all : ∀ w ∈ pushforwardSubmod F K s ⊔ (mkP t₀).asIdeal • finiteRRSpace F K Δ,
          ∃ c : F, v.valuation K (w - algebraMap F K c) < 1 := by
        intro w hw
        obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
        have hw₁_res : ∃ c : F, v.valuation K (w₁ - algebraMap F K c) < 1 := by
          refine Submodule.span_induction
            (p := fun x _ => ∃ c : F, v.valuation K (x - algebraMap F K c) < 1) ?_ ?_ ?_ ?_ hw₁
          · rintro _ ⟨i, rfl⟩; exact hresF i
          · exact ⟨0, by simp⟩
          · rintro a₁ a₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
            refine ⟨c₁ + c₂, ?_⟩
            have hrew : (a₁ + a₂) - algebraMap F K (c₁ + c₂) =
                (a₁ - algebraMap F K c₁) + (a₂ - algebraMap F K c₂) := by rw [map_add]; ring
            rw [hrew]; exact (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt hc₁ hc₂)
          · rintro f a ha_mem ⟨c, hc⟩
            refine ⟨f.eval t₀ * c, ?_⟩
            obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show (f - Polynomial.C (f.eval t₀)).IsRoot t₀ by simp)
            have ha_le1 : v.valuation K a ≤ 1 := by
              have := pushforwardSubmod_le_finiteRRSpace F K hs_mem ha_mem v
              simpa [hΔ0] using this
            have hrew : f • a - algebraMap F K (f.eval t₀ * c) =
                algebraMap F[X] K (f - Polynomial.C (f.eval t₀)) * a +
                algebraMap F K (f.eval t₀) * (a - algebraMap F K c) := by
              rw [Algebra.smul_def, map_sub, map_mul, IsScalarTower.algebraMap_apply F F[X] K]
              change algebraMap F[X] K f * a - algebraMap F[X] K (Polynomial.C (f.eval t₀)) * algebraMap F K c =
                (algebraMap F[X] K f - algebraMap F[X] K (Polynomial.C (f.eval t₀))) * a +
                algebraMap F[X] K (Polynomial.C (f.eval t₀)) * (a - algebraMap F K c)
              ring
            rw [hrew]
            refine (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ?_ ?_)
            · rw [hq, map_mul, map_mul, map_mul]
              have hq_le : v.valuation K (algebraMap F[X] K q) ≤ 1 := by
                rw [IsScalarTower.algebraMap_apply F[X] (O_fin F K) K]; exact v.valuation_le_one _
              exact (mul_le_mul' (mul_le_mul' le_rfl hq_le) ha_le1).trans_lt (by simpa using hv_Xsub)
            · rw [map_mul]
              have hc_le : v.valuation K (algebraMap F K (f.eval t₀)) ≤ 1 := by
                rw [IsScalarTower.algebraMap_apply F (O_fin F K) K]; exact v.valuation_le_one _
              exact (mul_le_mul' hc_le le_rfl).trans_lt (by rw [one_mul]; exact hc)
        have hw₂_lt : v.valuation K w₂ < 1 := by
          refine Submodule.smul_induction_on hw₂ ?_ ?_
          · intro g hg u hu
            rw [Algebra.smul_def, map_mul]
            have hu1 : v.valuation K u ≤ 1 := by simpa [hΔ0] using hu v
            exact (mul_le_mul' le_rfl hu1).trans_lt (by rw [mul_one]; exact hv_p_lt g hg)
          · intro a b ha hb; exact (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ha hb)
        obtain ⟨c, hc⟩ := hw₁_res
        refine ⟨c, ?_⟩
        have hrew : (w₁ + w₂) - algebraMap F K c = (w₁ - algebraMap F K c) + w₂ := by ring
        rw [hrew]; exact (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt hc hw₂_lt)
      obtain ⟨c, hc⟩ := hres_all y hmem
      have hmem_v : z * b - algebraMap F (O_fin F K) c ∈ v.asIdeal := by
        rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem,
          ← HeightOneSpectrum.valuation_of_algebraMap (K := K)]
        change v.valuation K (algebraMap (O_fin F K) K (z * b - algebraMap F (O_fin F K) c)) < 1
        rw [map_sub, ← IsScalarTower.algebraMap_apply F (O_fin F K) K]; exact hc
      apply hq₀ c
      have h1 : Ideal.Quotient.mk v.asIdeal (z * b) = algebraMap F (O_fin F K ⧸ v.asIdeal) c := by
        rw [← sub_eq_zero]
        change Ideal.Quotient.mk v.asIdeal (z * b) - Ideal.Quotient.mk v.asIdeal (algebraMap F (O_fin F K) c) = 0
        rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hmem_v
      have h2 : Ideal.Quotient.mk v.asIdeal (z * b) = Ideal.Quotient.mk v.asIdeal b := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        have : z * b - b = (z - 1) * b := by ring
        rw [this]; exact Ideal.mul_mem_right b _ hz_sub
      exact h1.symm.trans h2
  have hbound := bad_fibers_bound_tame F K htame hs_indep hs_mem TP hTP_bad
  have hsum_eq : (∑ p ∈ TP, Module.finrank F (F[X] ⧸ p.asIdeal) : ℤ) = (T.card : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h => hmkP_inj h)]
    have h1 : ∀ t₀ ∈ T, Module.finrank F (F[X] ⧸ (mkP t₀).asIdeal) = 1 := fun t₀ _ => by
      change Module.finrank F (F[X] ⧸ Ideal.span ({Polynomial.X - Polynomial.C t₀} : Set F[X])) = 1
      rw [finrank_poly_quotient_eq_natDegree F (Polynomial.irreducible_X_sub_C t₀),
        Polynomial.natDegree_X_sub_C]
    rw [← Nat.cast_sum, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_eq] at hbound
  exact hbound

end ConstFiber

end ConstantFieldReduction

end

end CurveRRConst7000
