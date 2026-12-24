import ProximityPrize.SubmissionLower.StaticDiff7000
import ProximityPrize.SubmissionLower.Anchor25QLocal
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.Minpoly.Field
import ArkLib.ToMathlib.RingTheory.MvPolynomial.CoefficientEvaluation

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Static Positive-`E` Surface Bound (`StaticSurface7000.lean`)

Proves the static positive-`E` surface count `|Γ_R| ≤ csConst k * J4 P` (`csConst k = (k + 1) * Cstat k`)
for every irreducible `z`-free positive-`E` factor `R ∈ Poly4` of 4-cap `P = (d, t, u, w)` with `TrueWeightLT R k p7000`,
together with the product bound `static_surface_product_count` and the donor-weight transfer
`trueWeightLT_of_dvd_zvCoeff4`.

All polynomial-family degree comparisons stay inside `BaseField = Frac(L[X])` with zero auxiliary field
extensions:
1. Generic linear cut lower bound `affineDegree A ≤ affineDegree (A ⊔ ⟨L - C a⟩)` from a non-zerodivisor
   modulo the saturated initial ideal `satInit A`, instantiated by McCoy's theorem for `L_X` on ideals
   extended from `L[c]` and by `associatedPrimes.finite` + `Matrix.det_vandermonde` for `L_{t2}` on
   arbitrary `BaseField[c]` ideals.
2. 1D and 2D polynomial-family incidence counts (`3 * affineDegree A` and `1 + 6 * affineDegree A`).
3. Unified differential-invariant trajectory reconstruction (`Case 1c` and `Case 2`) with the char-`p`
   transcendence proof via `TrueWeightLT R k p7000` and Artinian localization `finrank (B[1/s]) ≤ finrank B`.
-/

namespace Koala7000.StaticSurface

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (OfDim sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal positiveDiagonal_apply)
open Low48BentCycle (diagonalExponents mixedDegree)
open Koala6971.Order2 (Source2 hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (toGeo5 ext5 ext5_colon ext5_sup_span LengthAt4 DimLE4 OfDim4
  dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open scoped Polynomial BigOperators

noncomputable section

/-! ### 1. Generic Field-Level Algebra Helpers (Artinian Localization, Initial Ideals, Linear Cuts) -/

/-- Generic quotient-to-algebra ring homomorphism (avoids `OreLocalization` ring diamonds on `BaseField`). -/
private def mkQuotAlgHom {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) [Algebra (R ⧸ I) S] : R →+* S :=
  (algebraMap (R ⧸ I) S).comp (Ideal.Quotient.mk I)

private lemma mkQuotAlgHom_apply {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) [Algebra (R ⧸ I) S] (u : R) :
    mkQuotAlgHom (S := S) I u = algebraMap (R ⧸ I) S (Ideal.Quotient.mk I u) := rfl

/-- Over any field `F`, the canonical algebra map from a finite-dimensional `F`-algebra `B` to
`Localization.Away s` is surjective (`s^N B = s^{N+1} B`). -/
lemma localization_away_surjective {F B : Type*} [Field F] [CommRing B] [Algebra F B]
    [Module.Finite F B] (s : B) :
    Function.Surjective (IsScalarTower.toAlgHom F B (Localization.Away s)) := by
  let f : B →ₗ[F] B := LinearMap.mulLeft F s
  let dims : Set ℕ := Set.range (fun n : ℕ => Module.finrank F (LinearMap.range (f ^ n)))
  have hne : dims.Nonempty := ⟨Module.finrank F (LinearMap.range (f ^ 0)), 0, rfl⟩
  let m0 := WellFounded.min wellFounded_lt dims hne
  obtain ⟨N, hN⟩ := WellFounded.min_mem wellFounded_lt dims hne
  have hle_sub : LinearMap.range (f ^ (N + 1)) ≤ LinearMap.range (f ^ N) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨f x, ?_⟩
    rw [pow_succ, mul_apply_eq_comp]
  have hdim_le : Module.finrank F (LinearMap.range (f ^ (N + 1))) ≤
      Module.finrank F (LinearMap.range (f ^ N)) := Submodule.finrank_mono hle_sub
  have hdim_ge : Module.finrank F (LinearMap.range (f ^ N)) ≤
      Module.finrank F (LinearMap.range (f ^ (N + 1))) := by
    dsimp only at hN
    rw [hN]
    exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt (s := dims) (⟨N + 1, rfl⟩ : _ ∈ dims))
  have hrange_eq : LinearMap.range (f ^ (N + 1)) = LinearMap.range (f ^ N) :=
    Submodule.eq_of_le_of_finrank_eq hle_sub (le_antisymm hdim_le hdim_ge)
  -- Hence `s ^ N ∈ range (f ^ (N + 1))`, giving `t : B` with `s ^ (N + 1) * t = s ^ N`.
  have hpow_app : ∀ (n : ℕ) (x : B), (f ^ n) x = s ^ n * x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']; simp [f, mul_assoc]
  have hmemN : s ^ N ∈ LinearMap.range (f ^ (N + 1)) := by
    rw [hrange_eq]; exact ⟨1, by rw [hpow_app, mul_one]⟩
  obtain ⟨t, ht⟩ := hmemN
  rw [hpow_app] at ht
  -- Show `algebraMap B (Localization.Away s)` is surjective!
  have hmul_eq : ∀ k : ℕ, s ^ N * (s ^ k * t ^ k) = s ^ N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc s ^ N * (s ^ (k + 1) * t ^ (k + 1))
          = (s ^ (N + 1) * t) * (s ^ k * t ^ k) := by rw [pow_succ, pow_succ, pow_succ]; ring
        _ = s ^ N * (s ^ k * t ^ k) := by rw [ht]
        _ = s ^ N := ih
  intro y
  obtain ⟨⟨b, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) y
  obtain ⟨k, hk⟩ := m.2
  refine ⟨b * t ^ k, ?_⟩
  change algebraMap B (Localization.Away s) (b * t ^ k) = IsLocalization.mk' (Localization.Away s) b m
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  have huN : IsUnit (algebraMap B (Localization.Away s) (s ^ N)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).pow N
  apply huN.mul_left_cancel
  rw [← map_mul, ← map_mul, ← map_mul]
  congr 1
  rw [← hk]
  calc s ^ N * (b * t ^ k * s ^ k) = b * (s ^ N * (s ^ k * t ^ k)) := by ring
    _ = b * s ^ N := by rw [hmul_eq k]
    _ = s ^ N * b := by ring

/-- Over any field `F`, localizing a finite-dimensional `F`-algebra `B` away from any element `s`
never increases `F`-vector-space dimension (`s^N B = s^{N+1} B` forces `algebraMap B B[1/s]` to be surjective). -/
lemma finrank_localization_le {F B : Type*} [Field F] [CommRing B] [Algebra F B]
    [Module.Finite F B] (s : B) :
    Module.finrank F (Localization.Away s) ≤ Module.finrank F B :=
  LinearMap.finrank_le_finrank_of_surjective (f := (IsScalarTower.toAlgHom F B (Localization.Away s)).toLinearMap)
    (localization_away_surjective (F := F) s)

private noncomputable def fracLiftQuot {R S : Type*} [CommRing R] [Field S]
    (P : Ideal R) [P.IsPrime] (f : R →+* S) (hf : ∀ x ∈ P, f x = 0)
    (hinj : ∀ x, f x = 0 → x ∈ P) : FractionRing (R ⧸ P) →+* S :=
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  IsFractionRing.lift (g := Ideal.Quotient.lift P f hf) fun a b hab => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]; exact hinj (x - y) (by rw [map_sub, sub_eq_zero]; exact hab)

private lemma fracLiftQuot_mk {R S : Type*} [CommRing R] [Field S]
    (P : Ideal R) [P.IsPrime] (f : R →+* S) (hf : ∀ x ∈ P, f x = 0)
    (hinj : ∀ x, f x = 0 → x ∈ P) (x : R) :
    fracLiftQuot P f hf hinj (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P x)) = f x := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  exact IsFractionRing.lift_algebraMap _ (Ideal.Quotient.mk P x)

private lemma fracQuot_algebraMap_apply {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    {L : Type*} [CommRing L] [Algebra L R] (a : L) :
    algebraMap L (FractionRing (R ⧸ P)) a =
      algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P (algebraMap L R a)) := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  rw [IsScalarTower.algebraMap_apply L (R ⧸ P) (FractionRing (R ⧸ P))]
  rfl

private lemma fracQuot_algebraMap_mvPoly {L B σ : Type*} [CommRing L] [CommRing B] [Algebra L B]
    (P : Ideal (MvPolynomial σ B)) [P.IsPrime] (a : L) :
    letI : IsDomain (MvPolynomial σ B ⧸ P) := Ideal.Quotient.isDomain P
    algebraMap L (FractionRing (MvPolynomial σ B ⧸ P)) a =
      algebraMap (MvPolynomial σ B ⧸ P) (FractionRing (MvPolynomial σ B ⧸ P))
        (Ideal.Quotient.mk P (MvPolynomial.C (algebraMap L B a))) := by
  letI : IsDomain (MvPolynomial σ B ⧸ P) := Ideal.Quotient.isDomain P
  rw [IsScalarTower.algebraMap_apply L B (FractionRing (MvPolynomial σ B ⧸ P)),
    IsScalarTower.algebraMap_apply B (MvPolynomial σ B ⧸ P) (FractionRing (MvPolynomial σ B ⧸ P))]
  rfl

private lemma fracPoly_algebraMap_apply {L E : Type*} [CommRing L] [Field E] [Algebra L E] (a : L) :
    algebraMap L (FractionRing (Polynomial E)) a =
      algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.C (algebraMap L E a)) := by
  rw [IsScalarTower.algebraMap_apply L E (FractionRing (Polynomial E)),
    IsScalarTower.algebraMap_apply E (Polynomial E) (FractionRing (Polynomial E)),
    Polynomial.algebraMap_eq]

private lemma fracQuot_localization_mk {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (a : R ⧸ P) (b : nonZeroDivisors (R ⧸ P)) :
    letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    Localization.mk a b =
      algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) a *
        (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) b.1)⁻¹ := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  have hb : algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) b.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P)))).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1; apply mul_left_cancel₀ hb
  rw [mul_inv_cancel₀ hb, ← map_one (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)))]
  exact IsLocalization.mk'_spec' (FractionRing (R ⧸ P)) (1 : R ⧸ P) b

private lemma trdeg_eq_of_ringEquiv.{u, v} {L : Type v} {K1 K2 : Type u} [Field L] [Field K1] [Field K2]
    [Algebra L K1] [Algebra L K2] (f : K1 →+* K2) (hbij : Function.Bijective f)
    (hcomm : ∀ a : L, f (algebraMap L K1 a) = algebraMap L K2 a) :
    Algebra.trdeg L K1 = Algebra.trdeg L K2 :=
  (AlgEquiv.ofBijective { toRingHom := f, commutes' := hcomm } hbij).trdeg_eq

private lemma trdeg_eq_of_fracLiftQuot.{u} {L B σ KT : Type u}
    [Field L] [CommRing B] [Field KT] [Algebra L B] [Algebra L KT]
    (P : Ideal (MvPolynomial σ B)) [P.IsPrime]
    (f : MvPolynomial σ B →+* KT) (hf : ∀ x ∈ P, f x = 0) (hinj : ∀ x, f x = 0 → x ∈ P)
    (hsurj : Function.Surjective (fracLiftQuot P f hf hinj))
    (hcomm : ∀ a : L, f (MvPolynomial.C (algebraMap L B a)) = algebraMap L KT a) :
    Algebra.trdeg L (FractionRing (MvPolynomial σ B ⧸ P)) = Algebra.trdeg L KT := by
  letI : IsDomain (MvPolynomial σ B ⧸ P) := Ideal.Quotient.isDomain P
  exact trdeg_eq_of_ringEquiv (fracLiftQuot P f hf hinj)
    ⟨RingHom.injective _, hsurj⟩ fun a => by
      rw [fracQuot_algebraMap_mvPoly P a, fracLiftQuot_mk, hcomm a]

private lemma isAlgebraic_aeval {E K : Type*} [Field E] [Field K] [Algebra E K]
    {x : K} (hx : IsAlgebraic E x) (p : Polynomial E) :
    IsAlgebraic E (Polynomial.aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [map_add]; exact h1.add h2
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact (isAlgebraic_algebraMap c).mul (hx.pow n)

private lemma isAlgebraic_poly4_of_gens {K : Type*} [Field K] [Algebra L K]
    (E : IntermediateField L K) (f : Poly4 →+* K)
    (hL : ∀ a : L, f (MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C a))) =
      algebraMap E K (algebraMap L E a))
    (hX : IsAlgebraic E (f (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X))))
    (h0 : IsAlgebraic E (f (MvPolynomial.X 0)))
    (h1 : IsAlgebraic E (f (MvPolynomial.X 1)))
    (h2 : IsAlgebraic E (f (MvPolynomial.X 2)))
    (h3 : IsAlgebraic E (f (MvPolynomial.X 3)))
    (p : Poly4) : IsAlgebraic E (f p) := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    refine Localization.induction_on b fun ⟨num, den⟩ => ?_
    have hpoly : ∀ s : Polynomial L,
        IsAlgebraic E (f (MvPolynomial.C (algebraMap (Polynomial L) BaseField s))) := by
      intro s
      induction s using Polynomial.induction_on' with
      | add a1 a2 h1 h2 => rw [map_add, map_add, map_add]; exact h1.add h2
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hL a]
        exact (isAlgebraic_algebraMap (algebraMap L E a)).mul (hX.pow n)
    have hden_ne : f (MvPolynomial.C (algebraMap (Polynomial L) BaseField den.1)) ≠ 0 := by
      have hdB : algebraMap (Polynomial L) BaseField den.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp den.2)
      exact (isUnit_iff_ne_zero.mpr hdB |>.map (f.comp MvPolynomial.C)).ne_zero
    have hmk : f (MvPolynomial.C (Localization.mk num den)) =
        f (MvPolynomial.C (algebraMap (Polynomial L) BaseField num)) *
          (f (MvPolynomial.C (algebraMap (Polynomial L) BaseField den.1)))⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one, map_mul, map_mul]
      congr 1; apply mul_left_cancel₀ hden_ne
      rw [mul_inv_cancel₀ hden_ne, ← map_mul, ← map_mul, IsLocalization.mk'_spec', map_one, map_one, map_one]
    rw [hmk]
    exact (hpoly num).mul (hpoly den.1).inv
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | mul_X a i ha =>
    rw [map_mul]; refine ha.mul ?_
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3

private lemma isAlgebraic_fractionRing_quot {E R : Type*} [Field E] [CommRing R]
    (P : Ideal R) [P.IsPrime]
    [Algebra E (FractionRing (R ⧸ P))]
    (h : ∀ f : R, IsAlgebraic E (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P f))) :
    Algebra.IsAlgebraic E (FractionRing (R ⧸ P)) := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  refine ⟨fun z => ?_⟩
  refine Localization.induction_on z fun ⟨a, b⟩ => ?_
  obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective b.1
  rw [fracQuot_localization_mk P (Ideal.Quotient.mk P fa) b, ← hfb]
  exact (h fa).mul (h fb).inv

private lemma subfield_eq_top_of_fracQuot_mk {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (Rng : Subfield (FractionRing (R ⧸ P)))
    (h : ∀ r : R, algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P r) ∈ Rng) :
    ∀ z : FractionRing (R ⧸ P), z ∈ Rng := by
  letI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  intro z
  refine Localization.induction_on z fun ⟨a, b⟩ => ?_
  obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective b.1
  rw [fracQuot_localization_mk P (Ideal.Quotient.mk P fa) b, ← hfb]
  exact Rng.mul_mem (h fa) (Rng.inv_mem (h fb))

private lemma adjoin_ringHom_mem_subfield {L K KT : Type*} [Field L] [Field K] [Field KT]
    [Algebra L K] (s : Set K) (φ : IntermediateField.adjoin L s →+* KT) (Rng : Subfield KT)
    (hL : ∀ a : L, φ (algebraMap L _ a) ∈ Rng)
    (hs : ∀ x (hx : x ∈ s), φ ⟨x, IntermediateField.subset_adjoin L s hx⟩ ∈ Rng)
    (e : IntermediateField.adjoin L s) : φ e ∈ Rng := by
  let E := IntermediateField.adjoin L s
  let S0_sf : Subfield K :=
    { carrier := { x | ∃ hx : x ∈ E, φ ⟨x, hx⟩ ∈ Rng }
      zero_mem' := ⟨E.zero_mem, by change φ 0 ∈ Rng; rw [map_zero]; exact Rng.zero_mem⟩
      one_mem' := ⟨E.one_mem, by change φ 1 ∈ Rng; rw [map_one]; exact Rng.one_mem⟩
      add_mem' := fun {x y} ⟨hx, hxR⟩ ⟨hy, hyR⟩ => ⟨E.add_mem hx hy, by
        change φ (⟨x, hx⟩ + ⟨y, hy⟩) ∈ Rng; rw [map_add]; exact Rng.add_mem hxR hyR⟩
      neg_mem' := fun {x} ⟨hx, hxR⟩ => ⟨E.neg_mem hx, by
        change φ (-⟨x, hx⟩) ∈ Rng; rw [map_neg]; exact Rng.neg_mem hxR⟩
      mul_mem' := fun {x y} ⟨hx, hxR⟩ ⟨hy, hyR⟩ => ⟨E.mul_mem hx hy, by
        change φ (⟨x, hx⟩ * ⟨y, hy⟩) ∈ Rng; rw [map_mul]; exact Rng.mul_mem hxR hyR⟩
      inv_mem' := fun {x} ⟨hx, hxR⟩ => ⟨E.inv_mem hx, by
        change φ (⟨x, hx⟩⁻¹) ∈ Rng; rw [map_inv₀]; exact Rng.inv_mem hxR⟩ }
  let S0 : IntermediateField L K :=
    { S0_sf with algebraMap_mem' := fun a => ⟨E.algebraMap_mem a, hL a⟩ }
  have hle : E ≤ S0 := IntermediateField.adjoin_le_iff.mpr fun x hx =>
    ⟨IntermediateField.subset_adjoin L s hx, hs x hx⟩
  exact (hle e.2).2

private lemma trdeg_intermediate_of_isAlgebraic.{u} {L K : Type u} [Field L] [Field K] [Algebra L K]
    (E : IntermediateField L K) (hE : Algebra.IsAlgebraic E K) :
    Algebra.trdeg L E = Algebra.trdeg L K := by
  have : FaithfulSMul L E :=
    ⟨fun {a b} hab => (algebraMap L E).injective (by simpa [Algebra.smul_def] using hab (1 : E))⟩
  have : FaithfulSMul E K :=
    ⟨fun {a b} hab => (algebraMap E K).injective (by simpa [Algebra.smul_def] using hab (1 : K))⟩
  have h1 := trdeg_add_eq (A := K) L E
  have h0 : Algebra.trdeg E K = 0 := trdeg_eq_zero
  rw [h0, add_zero] at h1
  exact h1

private noncomputable def clearDenom {F R σ : Type*} [CommRing F] [CommRing R] [Algebra F R] [Fintype σ]
    (S_pow : R) (num : σ → R) (p : MvPolynomial σ F) : R :=
  ∑ m ∈ p.support, algebraMap F R (p.coeff m) * S_pow ^ (p.totalDegree - m.sum fun _ e => e) *
    ∏ j : σ, num j ^ m j

private lemma map_clearDenom {F R K σ : Type*} [CommRing F] [CommRing R] [CommRing K]
    [Algebra F R] [Algebra F K] [Fintype σ] (ψ : R →+* K)
    (hψF : ∀ b : F, ψ (algebraMap F R b) = algebraMap F K b)
    (S_pow : R) (num : σ → R) (pt : σ → K) (hnum : ∀ j, ψ (num j) = ψ S_pow * pt j)
    (p : MvPolynomial σ F) :
    ψ (clearDenom S_pow num p) = ψ S_pow ^ p.totalDegree * MvPolynomial.eval₂ (algebraMap F K) pt p := by
  classical
  dsimp only [clearDenom]
  rw [map_sum, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, map_mul, hψF, map_pow, map_prod]
  have hprod : ∏ j : σ, ψ (num j ^ m j) =
      ψ S_pow ^ (m.sum fun _ e => e) * ∏ j : σ, pt j ^ m j := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, hnum j, mul_pow]
  rw [hprod]
  have hle : (m.sum fun _ e => e) ≤ p.totalDegree := Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hm
  have hpow : ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) * ψ S_pow ^ (m.sum fun _ e => e) =
      ψ S_pow ^ p.totalDegree := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc algebraMap F K (p.coeff m) * ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) *
        (ψ S_pow ^ (m.sum fun _ e => e) * ∏ j : σ, pt j ^ m j)
      = algebraMap F K (p.coeff m) *
          (ψ S_pow ^ (p.totalDegree - m.sum fun _ e => e) * ψ S_pow ^ (m.sum fun _ e => e)) *
          ∏ j : σ, pt j ^ m j := by ring
    _ = algebraMap F K (p.coeff m) * ψ S_pow ^ p.totalDegree * ∏ j : σ, pt j ^ m j := by rw [hpow]
    _ = ψ S_pow ^ p.totalDegree * (algebraMap F K (p.coeff m) * ∏ j : σ, pt j ^ m j) := by ring

private lemma finrank_quot_le_of_away_gen {F R σ : Type*}
    [Field F] [CommRing R] [Algebra F R]
    (I : Ideal R) (A : Ideal (MvPolynomial σ F))
    (φ : R →ₐ[F] MvPolynomial σ F) (hker : ∀ r ∈ I, Ideal.Quotient.mk A (φ r) = 0)
    (S_el : R) (N : ℕ) (huS : IsUnit (Ideal.Quotient.mk A (φ S_el)))
    (num : σ → R)
    (hgen_rel : ∀ j : σ, φ (num j) - φ S_el ^ N * MvPolynomial.X j ∈ A)
    [Module.Finite F (R ⧸ I)] :
    Module.finrank F (MvPolynomial σ F ⧸ A) ≤ Module.finrank F (R ⧸ I) := by
  let B := MvPolynomial σ F ⧸ A
  let π : R →ₐ[F] B := (Ideal.Quotient.mkₐ F A).comp φ
  let πQ : (R ⧸ I) →ₐ[F] B := Ideal.Quotient.liftₐ I π hker
  let S1 : R ⧸ I := Ideal.Quotient.mk I S_el
  let πLoc : Localization.Away S1 →ₐ[F] B :=
    { toRingHom := IsLocalization.Away.lift S1 (g := πQ.toRingHom) (show IsUnit (πQ S1) from huS)
      commutes' := fun b => by
        change IsLocalization.Away.lift S1 (g := πQ.toRingHom) (show IsUnit (πQ S1) from huS)
          (algebraMap (R ⧸ I) _ (algebraMap F (R ⧸ I) b)) = _
        rw [IsLocalization.Away.lift_eq]; exact πQ.commutes b }
  have hπLoc_eq : ∀ x : R ⧸ I, πLoc (algebraMap (R ⧸ I) (Localization.Away S1) x) = πQ x := fun x =>
    IsLocalization.Away.lift_eq (x := S1) (show IsUnit (πQ S1) from huS) x
  have hsurj : Function.Surjective πLoc := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hgen : ∀ j : σ, Ideal.Quotient.mk A (MvPolynomial.X j) ∈ Set.range πLoc := fun j => by
      let sN : Submonoid.powers S1 := ⟨S1 ^ N, ⟨N, rfl⟩⟩
      refine ⟨IsLocalization.mk' (Localization.Away S1) (Ideal.Quotient.mk I (num j)) sN, ?_⟩
      have hu_pow : IsUnit (Ideal.Quotient.mk A (φ S_el ^ N)) := by rw [map_pow]; exact huS.pow N
      apply hu_pow.mul_left_cancel
      have hspec := congrArg πLoc (IsLocalization.mk'_spec' (Localization.Away S1)
        (Ideal.Quotient.mk I (num j)) sN)
      rw [map_mul, hπLoc_eq, hπLoc_eq] at hspec
      have hSp : πQ (S1 ^ N) = Ideal.Quotient.mk A (φ S_el ^ N) := by rw [map_pow, map_pow]; rfl
      rw [hSp] at hspec
      rw [hspec]
      change Ideal.Quotient.mk A (φ (num j)) =
        Ideal.Quotient.mk A (φ S_el ^ N) * Ideal.Quotient.mk A (MvPolynomial.X j)
      rw [← map_mul, Ideal.Quotient.eq]
      exact hgen_rel j
    induction p using MvPolynomial.induction_on with
    | C b => refine ⟨algebraMap F _ b, ?_⟩; rw [AlgHom.commutes]; rfl
    | add a b ha hb =>
      obtain ⟨xa, hxa⟩ := ha; obtain ⟨xb, hxb⟩ := hb
      exact ⟨xa + xb, by rw [map_add, map_add, hxa, hxb]⟩
    | mul_X a j ha =>
      obtain ⟨xa, hxa⟩ := ha; obtain ⟨xj, hxj⟩ := hgen j
      exact ⟨xa * xj, by rw [map_mul, map_mul, hxa, hxj]⟩
  have hπQ_surj : Function.Surjective πQ := by
    intro y
    obtain ⟨z, rfl⟩ := hsurj y
    obtain ⟨x, rfl⟩ := localization_away_surjective (F := F) S1 z
    exact ⟨x, (hπLoc_eq x).symm⟩
  exact LinearMap.finrank_le_finrank_of_surjective (f := πQ.toLinearMap) hπQ_surj

private noncomputable def awayLiftAlg {F R R_B : Type*} [CommSemiring F] [CommRing R] [CommRing R_B]
    [Algebra F R] [Algebra F R_B] (I : Ideal R_B) (f : R →ₐ[F] R_B ⧸ I) (s : R) (hs : IsUnit (f s)) :
    Localization.Away s →ₐ[F] R_B ⧸ I :=
  { toRingHom := IsLocalization.Away.lift s (g := f.toRingHom) hs
    commutes' := fun b => by
      change IsLocalization.Away.lift s (g := f.toRingHom) hs (algebraMap R _ (algebraMap F R b)) = _
      rw [IsLocalization.Away.lift_eq]; exact f.commutes b }

private lemma awayLiftAlg_eq {F R R_B : Type*} [CommSemiring F] [CommRing R] [CommRing R_B]
    [Algebra F R] [Algebra F R_B] (I : Ideal R_B) (f : R →ₐ[F] R_B ⧸ I) (s : R) (hs : IsUnit (f s)) (x : R) :
    awayLiftAlg I f s hs (algebraMap R (Localization.Away s) x) = f x :=
  IsLocalization.Away.lift_eq (x := s) hs x

/-- Over an infinite field `F`, if `F[Fin m] ⧸ (I ⊔ ⟨s⟩)` is finite-dimensional over `F`,
then avoiding any finite set `bad` we can choose `a : F` so that `s` becomes a unit modulo `I ⊔ ⟨L - C a⟩`. -/
lemma exists_scalar_making_unit {F : Type*} [Field F] [Infinite F] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) F)) (s L : MvPolynomial (Fin m) F)
    (hfin : Module.Finite F (MvPolynomial (Fin m) F ⧸ (I ⊔ Ideal.span {s})))
    (bad : Finset F) :
    ∃ a : F, a ∉ bad ∧ IsUnit (Ideal.Quotient.mk (I ⊔ Ideal.span {L - MvPolynomial.C a}) s) := by
  classical
  let Q := MvPolynomial (Fin m) F ⧸ (I ⊔ Ideal.span {s})
  obtain ⟨p, hp_mon, hp_ev⟩ := (Algebra.IsIntegral.of_finite F Q).isIntegral (Ideal.Quotient.mk (I ⊔ Ideal.span {s}) L)
  have hp_ne : p ≠ 0 := hp_mon.ne_zero
  -- Pick `a ∉ bad` with `p.eval a ≠ 0`.
  obtain ⟨Sfin, hScard⟩ := Infinite.exists_subset_card_eq F (bad.card + p.natDegree + 1)
  have hex_a : ∃ a ∈ Sfin, a ∉ bad ∧ p.eval a ≠ 0 := by
    by_contra! hall
    have hsub : Sfin ⊆ bad ∪ p.roots.toFinset := by
      intro a ha
      by_cases hb : a ∈ bad
      · exact Finset.mem_union_left _ hb
      · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hp_ne).mpr (hall a ha hb)))
    have hcard := Finset.card_le_card hsub
    have hun := Finset.card_union_le bad p.roots.toFinset
    have hroots := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
    omega
  obtain ⟨a, _, ha_bad, ha_ne⟩ := hex_a
  refine ⟨a, ha_bad, ?_⟩
  let J := I ⊔ Ideal.span {L - MvPolynomial.C a}
  have hpL_mem : Polynomial.eval₂ MvPolynomial.C L p ∈ I ⊔ Ideal.span {s} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hev : ∀ q : Polynomial F,
        Polynomial.aeval (Ideal.Quotient.mk (I ⊔ Ideal.span {s}) L) q =
          Ideal.Quotient.mk (I ⊔ Ideal.span {s}) (Polynomial.eval₂ MvPolynomial.C L q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 => rw [map_add, Polynomial.eval₂_add, map_add, h1, h2]
      | monomial n c =>
        rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]
        rfl
    rwa [← hev p]
  -- Modulo `J`, `L = C a`, so `eval₂ C L p - C (p.eval a) ∈ J`.
  have hsub_mem : Polynomial.eval₂ MvPolynomial.C L p - MvPolynomial.C (p.eval a) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    have hLa : Ideal.Quotient.mk J L = Ideal.Quotient.mk J (MvPolynomial.C a) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hev : ∀ q : Polynomial F,
        Ideal.Quotient.mk J (Polynomial.eval₂ MvPolynomial.C L q) =
          Ideal.Quotient.mk J (MvPolynomial.C (q.eval a)) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 =>
        rw [Polynomial.eval₂_add, map_add, Polynomial.eval_add, map_add, map_add, h1, h2]
      | monomial n c =>
        rw [Polynomial.eval₂_monomial, Polynomial.eval_monomial, map_mul, map_pow, hLa,
          ← map_pow, ← map_mul, ← map_pow, ← map_mul]
    rw [hev p, sub_self]
  -- Write `eval₂ C L p = f + q * s` (`f ∈ I`), so `C (p.eval a) + J = q * s + J`!
  obtain ⟨f, hfI, gs, hgs, hfeq⟩ := Submodule.mem_sup.mp hpL_mem
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hgs
  have hmul_eq : Ideal.Quotient.mk J (MvPolynomial.C (p.eval a)⁻¹ * q) * Ideal.Quotient.mk J s = 1 := by
    have hJ0 : Ideal.Quotient.mk J (Polynomial.eval₂ MvPolynomial.C L p - MvPolynomial.C (p.eval a)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hsub_mem
    have hf0 : Ideal.Quotient.mk J f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hfI)
    have hqs : Ideal.Quotient.mk J q * Ideal.Quotient.mk J s = Ideal.Quotient.mk J (MvPolynomial.C (p.eval a)) := by
      have h1 := congrArg (Ideal.Quotient.mk J) hfeq
      rw [map_add, hf0, zero_add, map_mul, mul_comm (Ideal.Quotient.mk J s)] at h1
      rw [map_sub, sub_eq_zero] at hJ0
      exact h1.trans hJ0
    rw [map_mul, mul_assoc, hqs, ← map_mul, ← map_mul, inv_mul_cancel₀ ha_ne, map_one, map_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans hmul_eq⟩

private lemma homogeneousComponent_eq_self_of_isHomogeneous {F : Type*} [Field F] {σ : Type*}
    {p : MvPolynomial σ F} {d : ℕ} (hp : p.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent d p = p := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases h : m.degree = d
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, hp.coeff_eq_zero h]

private lemma totalDegree_lt_of_forall {F : Type*} [Field F] {σ : Type*} {p : MvPolynomial σ F} {d : ℕ}
    (hd : 0 < d) (h : ∀ m ∈ p.support, m.degree < d) : p.totalDegree < d := by
  change p.support.sup (fun m : σ →₀ ℕ => m.sum fun _ e => e) < d
  rw [Finset.sup_lt_iff hd]
  exact h

private lemma finsupp_degree_single {σ : Type*} (i : σ) (k : ℕ) : (Finsupp.single i k).degree = k := by
  classical
  change ∑ j ∈ (Finsupp.single i k).support, (Finsupp.single i k) j = k
  by_cases hk : k = 0
  · subst hk; simp
  · rw [Finsupp.support_single i hk, Finset.sum_singleton, Finsupp.single_eq_same]

private lemma finsupp_split_degree {σ : Type*} (u : σ →₀ ℕ) (k : ℕ) (hle : k ≤ u.degree) :
    ∃ u1 u2 : σ →₀ ℕ, u1 + u2 = u ∧ u1.degree = k := by
  classical
  induction k generalizing u with
  | zero => exact ⟨0, u, zero_add u, by simp⟩
  | succ k ih =>
    have hne : u ≠ 0 := by intro h0; subst h0; simp at hle
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hui : 0 < u i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let u' := u - Finsupp.single i 1
    have hu_eq : u' + Finsupp.single i 1 = u := by
      ext j; simp only [u', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hj : i = j
      · subst hj; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right hj]; omega
    have hu'_deg : u'.degree + 1 = u.degree := by
      have := congrArg Finsupp.degree hu_eq
      rw [map_add, finsupp_degree_single] at this
      exact this
    obtain ⟨u1, u2, hu12, hdeg1⟩ := ih u' (by omega)
    exact ⟨u1 + Finsupp.single i 1, u2, by rw [add_right_comm, hu12, hu_eq],
      by rw [map_add, finsupp_degree_single, hdeg1]⟩

/-- Top-degree homogeneous component of a nonzero polynomial. -/
private def topHom {F : Type*} [Field F] {σ : Type*} (f : MvPolynomial σ F) : MvPolynomial σ F :=
  MvPolynomial.homogeneousComponent f.totalDegree f

private lemma topHom_isHomogeneous {F : Type*} [Field F] {σ : Type*} (f : MvPolynomial σ F) :
    (topHom f).IsHomogeneous f.totalDegree :=
  MvPolynomial.homogeneousComponent_isHomogeneous f.totalDegree f

private lemma topHom_ne_zero {F : Type*} [Field F] {σ : Type*} {f : MvPolynomial σ F} (hf : f ≠ 0) :
    topHom f ≠ 0 := by
  obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hf)
    (fun m : σ →₀ ℕ => m.sum fun _ e => e)
  intro h0
  have hc := congrArg (fun q : MvPolynomial σ F => q.coeff m) h0
  rw [topHom, MvPolynomial.coeff_homogeneousComponent] at hc
  have htd : f.totalDegree = m.degree := by
    change f.support.sup (fun u : σ →₀ ℕ => u.sum fun _ e => e) = m.sum fun _ e => e
    rw [← Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hf)]
    exact hdeg
  rw [ite_eq_left htd.symm] at hc
  exact MvPolynomial.mem_support_iff.mp hm (by simpa using hc)

private lemma totalDegree_sub_topHom_lt {F : Type*} [Field F] {σ : Type*} {f : MvPolynomial σ F}
    (hf : 0 < f.totalDegree) : (f - topHom f).totalDegree < f.totalDegree := by
  refine totalDegree_lt_of_forall hf fun m hm => ?_
  have hc : (f - topHom f).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_sub, topHom, MvPolynomial.coeff_homogeneousComponent] at hc
  by_cases hmd : m.degree = f.totalDegree
  · rw [ite_eq_left hmd, sub_self] at hc; exact (hc rfl).elim
  · have hle : m.degree ≤ f.totalDegree := by
      have hm_f : m ∈ f.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0; rw [h0, ite_eq_right hmd, sub_zero] at hc; exact hc rfl
      exact Finset.le_sup (f := fun m : σ →₀ ℕ => m.sum fun _ e => e) hm_f
    exact lt_of_le_of_ne hle hmd

private lemma homogeneousComponent_mul_top {F : Type*} [Field F] {σ : Type*}
    {p q : MvPolynomial σ F} {dp dq : ℕ} (hp : p.totalDegree ≤ dp) (hq : q.totalDegree ≤ dq) :
    MvPolynomial.homogeneousComponent (dp + dq) (p * q) =
      MvPolynomial.homogeneousComponent dp p * MvPolynomial.homogeneousComponent dq q := by
  classical
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  by_cases hmd : m.degree = dp + dq
  · rw [ite_eq_left hmd]
    refine Finset.sum_congr rfl fun xy hxy => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases h1 : xy.1.degree = dp
    · have h2 : xy.2.degree = dq := by
        have hadd : (xy.1 + xy.2).degree = xy.1.degree + xy.2.degree := map_add Finsupp.degree _ _
        rw [Finset.mem_antidiagonal.mp hxy] at hadd; omega
      rw [ite_eq_left h1, ite_eq_left h2]
    · by_cases hx1 : xy.1 ∈ p.support
      · have hle1 : xy.1.degree ≤ dp := (Finset.le_sup (f := fun u : σ →₀ ℕ => u.sum fun _ e => e) hx1).trans hp
        have hlt1 : xy.1.degree < dp := lt_of_le_of_ne hle1 h1
        have hgt2 : dq < xy.2.degree := by
          have hadd : (xy.1 + xy.2).degree = xy.1.degree + xy.2.degree := map_add Finsupp.degree _ _
          rw [Finset.mem_antidiagonal.mp hxy] at hadd; omega
        have hx2 : xy.2 ∉ q.support := fun hx2 =>
          not_lt.mpr ((Finset.le_sup (f := fun u : σ →₀ ℕ => u.sum fun _ e => e) hx2).trans hq) hgt2
        rw [MvPolynomial.notMem_support_iff.mp hx2, ite_eq_right h1, zero_mul, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hx1, ite_eq_right h1, zero_mul, zero_mul]
  · rw [ite_eq_right hmd]
    symm
    refine Finset.sum_eq_zero fun xy hxy => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases h1 : xy.1.degree = dp
    · have h2 : xy.2.degree ≠ dq := by
        intro h2; apply hmd
        have hadd : (xy.1 + xy.2).degree = xy.1.degree + xy.2.degree := map_add Finsupp.degree _ _
        rw [Finset.mem_antidiagonal.mp hxy] at hadd; omega
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- The initial (top-degree homogeneous) ideal of an ideal `A ⊆ F[σ]`. -/
def initIdeal {F : Type*} [Field F] {σ : Type*} (A : Ideal (MvPolynomial σ F)) :
    Ideal (MvPolynomial σ F) :=
  Ideal.span { p | ∃ f ∈ A, f ≠ 0 ∧ p = topHom f }

/-- Every homogeneous element of `initIdeal A` of degree `d` is the degree-`d` component of some `g ∈ A`
with `g.totalDegree ≤ d`. -/
lemma exists_mem_of_mem_initIdeal {F : Type*} [Field F] {σ : Type*}
    {A : Ideal (MvPolynomial σ F)} {d : ℕ} {q : MvPolynomial σ F}
    (hq_hom : q.IsHomogeneous d) (hq_mem : q ∈ initIdeal A) :
    ∃ g ∈ A, g.totalDegree ≤ d ∧ MvPolynomial.homogeneousComponent d g = q := by
  classical
  have hall : ∀ p ∈ initIdeal A, ∀ n : ℕ,
      ∃ g ∈ A, g.totalDegree ≤ n ∧ MvPolynomial.homogeneousComponent n g = MvPolynomial.homogeneousComponent n p := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨f, hfA, _, rfl⟩ n
      by_cases hn : n = f.totalDegree
      · subst hn
        exact ⟨f, hfA, le_rfl,
          (homogeneousComponent_eq_self_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous f.totalDegree f)).symm⟩
      · refine ⟨0, Ideal.zero_mem A, by simp, ?_⟩
        rw [map_zero]
        symm
        ext m; rw [MvPolynomial.coeff_homogeneousComponent]
        by_cases hmd : m.degree = n
        · rw [ite_eq_left hmd, (topHom_isHomogeneous f).coeff_eq_zero (by omega)]; simp
        · rw [ite_eq_right hmd]; simp
    · intro n; exact ⟨0, Ideal.zero_mem A, by simp, by simp⟩
    · intro a b _ _ ha hb n
      obtain ⟨ga, hgaA, hgad, hga_eq⟩ := ha n
      obtain ⟨gb, hgbA, hgbd, hgb_eq⟩ := hb n
      exact ⟨ga + gb, Ideal.add_mem A hgaA hgbA, (MvPolynomial.totalDegree_add _ _).trans (max_le hgad hgbd),
        by rw [map_add, map_add, hga_eq, hgb_eq]⟩
    · intro r a _ ha n
      have hcomp_mul : MvPolynomial.homogeneousComponent n (r * a) =
          ∑ i ∈ Finset.range (n + 1),
            MvPolynomial.homogeneousComponent i r * MvPolynomial.homogeneousComponent (n - i) a := by
        ext m
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul]
        by_cases hmd : m.degree = n
        · rw [ite_eq_left hmd]
          simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xy hxy => ?_
          have hadd : xy.1.degree + xy.2.degree = n := by
            have := Finset.mem_antidiagonal.mp hxy
            have h1 : (xy.1 + xy.2).degree = xy.1.degree + xy.2.degree := map_add Finsupp.degree _ _
            rw [this] at h1; omega
          rw [Finset.sum_eq_single xy.1.degree]
          · rw [ite_eq_left rfl, ite_eq_left (by omega)]
          · intro i _ hi; rw [ite_eq_right (Ne.symm hi), zero_mul]
          · intro hni; exact (hni (Finset.mem_range.mpr (by omega))).elim
        · rw [ite_eq_right hmd]
          symm
          refine Finset.sum_eq_zero fun i hi => ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun xy hxy => ?_
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
          by_cases h1 : xy.1.degree = i
          · have h2 : xy.2.degree ≠ n - i := by
              intro h2; apply hmd
              have hadd : (xy.1 + xy.2).degree = xy.1.degree + xy.2.degree := map_add Finsupp.degree _ _
              rw [Finset.mem_antidiagonal.mp hxy] at hadd; omega
            rw [ite_eq_right h2, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
      have hterm : ∀ i ∈ Finset.range (n + 1),
          ∃ gi ∈ A, gi.totalDegree ≤ n ∧
            MvPolynomial.homogeneousComponent n gi =
              MvPolynomial.homogeneousComponent i r * MvPolynomial.homogeneousComponent (n - i) a := by
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        obtain ⟨ga, hgaA, hgad, hga_eq⟩ := ha (n - i)
        let ri := MvPolynomial.homogeneousComponent i r
        have hri_deg : ri.totalDegree ≤ i := (MvPolynomial.homogeneousComponent_isHomogeneous i r).totalDegree_le
        refine ⟨ri * ga, Ideal.mul_mem_left A ri hgaA, ?_, ?_⟩
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
        · have htop := homogeneousComponent_mul_top (p := ri) (q := ga) hri_deg hgad
          rw [Nat.add_sub_of_le hin] at htop
          rw [htop, hga_eq]
          congr 1
          exact homogeneousComponent_eq_self_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous i r)
      choose gi hgiA hgid hgi_eq using hterm
      refine ⟨∑ i ∈ (Finset.range (n + 1)).attach, gi i.1 i.2, Ideal.sum_mem A fun i _ => hgiA i.1 i.2, ?_, ?_⟩
      · exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => hgid i.1 i.2)
      · rw [smul_eq_mul, map_sum, hcomp_mul, ← Finset.sum_attach (Finset.range (n + 1))]
        exact Finset.sum_congr rfl fun i _ => hgi_eq i.1 i.2
  obtain ⟨g, hgA, hgd, hgeq⟩ := hall q hq_mem d
  refine ⟨g, hgA, hgd, hgeq.trans ?_⟩
  exact homogeneousComponent_eq_self_of_isHomogeneous hq_hom

/-- Universal version: every homogeneous component of `p ∈ initIdeal A` lies in `initIdeal A`. -/
private lemma mem_initIdeal_homogeneousComponent {F : Type*} [Field F] {σ : Type*}
    {A : Ideal (MvPolynomial σ F)} {p : MvPolynomial σ F} (hp : p ∈ initIdeal A) :
    ∀ n : ℕ, MvPolynomial.homogeneousComponent n p ∈ initIdeal A := by
  classical
  refine Submodule.span_induction ?_ (fun n => by simp)
    (fun a b _ _ ha hb n => by rw [map_add]; exact Ideal.add_mem _ (ha n) (hb n))
    (fun r a _ ha n => ?_) hp
  · rintro _ ⟨f, hfA, hfne, rfl⟩ n
    by_cases hn : n = f.totalDegree
    · subst hn
      rw [topHom, homogeneousComponent_eq_self_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous f.totalDegree f)]
      exact Ideal.subset_span ⟨f, hfA, hfne, rfl⟩
    · have h0 : MvPolynomial.homogeneousComponent n (topHom f) = 0 := by
        ext m; rw [MvPolynomial.coeff_homogeneousComponent]
        by_cases hmd : m.degree = n
        · rw [ite_eq_left hmd, (topHom_isHomogeneous f).coeff_eq_zero (by omega)]; simp
        · rw [ite_eq_right hmd]; simp
      rw [h0]; exact Ideal.zero_mem _
  · have hcomp_mul : MvPolynomial.homogeneousComponent n (r * a) =
        ∑ i ∈ Finset.range (n + 1),
          MvPolynomial.homogeneousComponent i r * MvPolynomial.homogeneousComponent (n - i) a := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul]
      by_cases hmd : m.degree = n
      · rw [ite_eq_left hmd]
        simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xy hxy => ?_
        have hadd : xy.1.degree + xy.2.degree = n := by
          have := Finset.mem_antidiagonal.mp hxy
          have h1 : (xy.1 + xy.2).degree = xy.1.degree + xy.2.degree := map_add Finsupp.degree _ _
          rw [this] at h1; omega
        rw [Finset.sum_eq_single xy.1.degree]
        · rw [ite_eq_left rfl, ite_eq_left (by omega)]
        · intro i _ hi; rw [ite_eq_right (Ne.symm hi), zero_mul]
        · intro hni; exact (hni (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right hmd]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun xy hxy => ?_
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
        by_cases h1 : xy.1.degree = i
        · have h2 : xy.2.degree ≠ n - i := by
            intro h2; apply hmd
            have hadd : (xy.1 + xy.2).degree = xy.1.degree + xy.2.degree := map_add Finsupp.degree _ _
            rw [Finset.mem_antidiagonal.mp hxy] at hadd; omega
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    rw [smul_eq_mul, hcomp_mul]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (ha (n - i))

/-- Saturation of `initIdeal A` with respect to the irrelevant maximal ideal `⟨X_j⟩`. -/
def satInit {F : Type*} [Field F] {σ : Type*} (A : Ideal (MvPolynomial σ F)) :
    Ideal (MvPolynomial σ F) where
  carrier := { q | ∃ N : ℕ, ∀ m : σ →₀ ℕ, m.degree = N → MvPolynomial.monomial m 1 * q ∈ initIdeal A }
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  add_mem' := by
    rintro a b ⟨Na, ha⟩ ⟨Nb, hb⟩
    refine ⟨Na + Nb, fun m hm => ?_⟩
    obtain ⟨m1, m2, hm12, hm1d⟩ := finsupp_split_degree m Na (by omega)
    have hm2d : m2.degree = Nb := by
      have := congrArg Finsupp.degree hm12
      rw [map_add] at this; omega
    rw [← hm12, show MvPolynomial.monomial (m1 + m2) (1 : F) = MvPolynomial.monomial m1 1 * MvPolynomial.monomial m2 1 by
      rw [MvPolynomial.monomial_mul_monomial, mul_one], mul_add]
    refine Ideal.add_mem _ ?_ ?_
    · rw [mul_comm (MvPolynomial.monomial m1 1), mul_assoc]
      exact Ideal.mul_mem_left _ _ (ha m1 hm1d)
    · rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ (hb m2 hm2d)
  smul_mem' := by
    rintro r a ⟨N, ha⟩
    refine ⟨N, fun m hm => ?_⟩
    change MvPolynomial.monomial m 1 * (r * a) ∈ initIdeal A
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (ha m hm)

lemma initIdeal_le_satInit {F : Type*} [Field F] {σ : Type*} (A : Ideal (MvPolynomial σ F)) :
    initIdeal A ≤ satInit A := fun q hq => ⟨0, fun m hm => by
  have hm0 : m = 0 := by
    ext i; by_contra hne
    have hpos : 0 < m i := Nat.pos_of_ne_zero hne
    have hle : m i ≤ m.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
    omega
  subst hm0; simpa using hq⟩

lemma mem_satInit_homogeneousComponent {F : Type*} [Field F] {σ : Type*}
    {A : Ideal (MvPolynomial σ F)} {p : MvPolynomial σ F} (hp : p ∈ satInit A) (n : ℕ) :
    MvPolynomial.homogeneousComponent n p ∈ satInit A := by
  obtain ⟨N, hN⟩ := hp
  refine ⟨N, fun m hm => ?_⟩
  have h1 := mem_initIdeal_homogeneousComponent (hN m hm) (N + n)
  have heq : MvPolynomial.homogeneousComponent (N + n) (MvPolynomial.monomial m (1 : F) * p) =
      MvPolynomial.monomial m 1 * MvPolynomial.homogeneousComponent n p := by
    ext u
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial_mul',
      MvPolynomial.coeff_monomial_mul', one_mul, one_mul]
    by_cases hmu : m ≤ u
    · rw [ite_eq_left hmu, ite_eq_left hmu, MvPolynomial.coeff_homogeneousComponent]
      have hdeg_sub : (u - m).degree + m.degree = u.degree := by
        have hadd := tsub_add_cancel_of_le hmu
        have := congrArg Finsupp.degree hadd
        rwa [map_add] at this
      by_cases hud : u.degree = N + n
      · rw [ite_eq_left hud, ite_eq_left (by omega)]
      · rw [ite_eq_right hud, ite_eq_right (by omega)]
    · rw [ite_eq_right hmu, ite_eq_right hmu]
      by_cases hud : u.degree = N + n
      · rw [ite_eq_left hud]
      · rw [ite_eq_right hud]
  rwa [heq] at h1

/-- Over a finite variable set `σ`, `satInit A` is saturated with respect to `⟨X i⟩`. -/
lemma satInit_saturated_of_finite {F : Type*} [Field F] {σ : Type*} [Finite σ]
    (A : Ideal (MvPolynomial σ F)) {q : MvPolynomial σ F}
    (hX : ∀ i : σ, MvPolynomial.X i * q ∈ satInit A) :
    q ∈ satInit A := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  choose N hN using hX
  let Nmax := Finset.univ.sup N
  refine ⟨Nmax + 1, fun m hm => ?_⟩
  have hne : m ≠ 0 := by intro h0; subst h0; simp at hm
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hmi : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let m' := m - Finsupp.single i 1
  have hm_eq : m' + Finsupp.single i 1 = m := by
    ext j; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : i = j
    · subst hj; rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right hj]; omega
  have hm'_deg : m'.degree = Nmax := by
    have := congrArg Finsupp.degree hm_eq
    rw [map_add, finsupp_degree_single] at this; omega
  have hNi : N i ≤ m'.degree := hm'_deg ▸ Finset.le_sup (Finset.mem_univ i)
  obtain ⟨m1, m2, hm12, hm1d⟩ := finsupp_split_degree m' (N i) hNi
  rw [← hm_eq, ← hm12,
    show MvPolynomial.monomial (m1 + m2 + Finsupp.single i 1) (1 : F) =
      MvPolynomial.monomial m2 1 * MvPolynomial.monomial m1 1 * MvPolynomial.X i by
      have hX_mon : (MvPolynomial.X i : MvPolynomial σ F) = MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
      rw [hX_mon, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
        add_comm m2 m1],
    mul_assoc, mul_assoc]
  exact Ideal.mul_mem_left _ _ (hN i m1 hm1d)

/-- Power version of saturation: if some power of every variable sends `q` into `satInit A`, then `q ∈ satInit A`. -/
lemma satInit_of_pow_mem {F : Type*} [Field F] {σ : Type*} [Fintype σ] [Nonempty σ]
    (A : Ideal (MvPolynomial σ F)) :
    ∀ (N : ℕ) (q : MvPolynomial σ F) (e : σ → ℕ),
      ∑ i : σ, e i = N →
      (∀ i : σ, MvPolynomial.X i ^ e i * q ∈ satInit A) → q ∈ satInit A := by
  classical
  intro N
  induction N with
  | zero =>
    intro q e hsum hpow
    obtain ⟨i0⟩ := ‹Nonempty σ›
    have he0 : e i0 = 0 := by
      have hle : e i0 ≤ ∑ i : σ, e i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      omega
    have h0 := hpow i0
    rwa [he0, pow_zero, one_mul] at h0
  | succ N ih =>
    intro q e hsum hpow
    by_cases h0 : ∃ i : σ, e i = 0
    · obtain ⟨i0, hi0⟩ := h0
      have h := hpow i0
      rwa [hi0, pow_zero, one_mul] at h
    · push Not at h0
      apply satInit_saturated_of_finite A
      intro j
      let e' : σ → ℕ := fun i => if i = j then e j - 1 else e i
      have hsum' : ∑ i : σ, e' i = N := by
        have hsplit := Finset.add_sum_erase Finset.univ e (Finset.mem_univ j)
        have hsplit' := Finset.add_sum_erase Finset.univ e' (Finset.mem_univ j)
        have herase : ∑ i ∈ Finset.univ.erase j, e' i = ∑ i ∈ Finset.univ.erase j, e i :=
          Finset.sum_congr rfl fun i hi => by simp [e', Finset.ne_of_mem_erase hi]
        have hj' : e' j = e j - 1 := by simp [e']
        have hjpos : 1 ≤ e j := Nat.pos_of_ne_zero (h0 j)
        rw [hj', herase] at hsplit'
        omega
      refine ih (MvPolynomial.X j * q) e' hsum' fun i => ?_
      by_cases hij : i = j
      · subst hij
        simp only [e', ite_true]
        have hjpos : 1 ≤ e i := Nat.pos_of_ne_zero (h0 i)
        have hpow_eq : MvPolynomial.X i ^ (e i - 1) * (MvPolynomial.X i * q) = MvPolynomial.X i ^ e i * q := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hjpos]
        rw [hpow_eq]; exact hpow i
      · simp only [e', ite_eq_right hij]
        rw [mul_left_comm]
        exact Ideal.mul_mem_left _ _ (hpow i)

/-- Noetherian stabilization: for finite `σ`, `satInit A` agrees with `initIdeal A` on all
homogeneous polynomials of sufficiently large degree `d ≥ D1`. -/
lemma exists_satInit_eq_initIdeal {F : Type*} [Field F] {σ : Type*} [Finite σ]
    (A : Ideal (MvPolynomial σ F)) :
    ∃ D1 : ℕ, ∀ d ≥ D1, ∀ q : MvPolynomial σ F, q.IsHomogeneous d →
      (q ∈ satInit A ↔ q ∈ initIdeal A) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (satInit A))
  -- Expand each generator into its homogeneous components.
  let H : Finset (MvPolynomial σ F) :=
    S.biUnion fun g => (Finset.range (g.totalDegree + 1)).image fun i => MvPolynomial.homogeneousComponent i g
  have hH_mem : ∀ h ∈ H, h ∈ satInit A := by
    intro h hh
    obtain ⟨g, hgS, hi⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    exact mem_satInit_homogeneousComponent (hS ▸ Ideal.subset_span hgS) i
  have hH_span : Ideal.span (H : Set (MvPolynomial σ F)) = satInit A := by
    apply le_antisymm (Ideal.span_le.mpr fun h hh => hH_mem h hh)
    rw [← hS, Ideal.span_le]
    intro g hgS
    rw [← MvPolynomial.sum_homogeneousComponent g]
    refine Ideal.sum_mem _ fun i hi => Ideal.subset_span ?_
    exact Finset.mem_biUnion.mpr ⟨g, hgS, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  have hH_hom : ∀ h ∈ H, h.IsHomogeneous h.totalDegree := by
    intro h hh
    obtain ⟨g, _, hi⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    by_cases hz : MvPolynomial.homogeneousComponent i g = 0
    · rw [hz, MvPolynomial.totalDegree_zero]; exact MvPolynomial.isHomogeneous_zero σ F 0
    · have htd := (MvPolynomial.homogeneousComponent_isHomogeneous i g).totalDegree hz
      rw [htd]; exact MvPolynomial.homogeneousComponent_isHomogeneous i g
  have hH_N : ∀ h : H, ∃ N : ℕ, ∀ m : σ →₀ ℕ, m.degree = N → MvPolynomial.monomial m 1 * h.1 ∈ initIdeal A :=
    fun h => hH_mem h.1 h.2
  choose Nh hNh using hH_N
  let D1 : ℕ := H.attach.sup fun h => h.1.totalDegree + Nh h
  refine ⟨D1, fun d hd q hq_hom => ⟨fun hq_sat => ?_, fun hq_in => initIdeal_le_satInit A hq_in⟩⟩
  -- Express `q ∈ Ideal.span H` as a linear combination of `h ∈ H` and take degree-`d` component!
  rw [← hH_span, Submodule.mem_span_finset] at hq_sat
  obtain ⟨c, _, hc_sum⟩ := hq_sat
  have hq_eq : q = ∑ h ∈ H.attach,
      MvPolynomial.homogeneousComponent (d - h.1.totalDegree) (c h.1) * h.1 := by
    have hcomp := congrArg (MvPolynomial.homogeneousComponent d) hc_sum.symm
    rw [homogeneousComponent_eq_self_of_isHomogeneous hq_hom, map_sum, ← Finset.sum_attach H] at hcomp
    rw [hcomp]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hleD : h.1.totalDegree + Nh h ≤ D1 :=
      Finset.le_sup (f := fun x : H => x.1.totalDegree + Nh x) (Finset.mem_attach H h)
    have hhd : h.1.totalDegree ≤ d := by omega
    rw [smul_eq_mul]
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    by_cases hmd : m.degree = d
    · rw [ite_eq_left hmd]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases h2 : xy.2.degree = h.1.totalDegree
      · have h1 : xy.1.degree = d - h.1.totalDegree := by
          have hadd : (xy.1 + xy.2).degree = xy.1.degree + xy.2.degree := map_add Finsupp.degree _ _
          rw [Finset.mem_antidiagonal.mp hxy] at hadd; omega
        rw [ite_eq_left h1]
      · rw [(hH_hom h.1 h.2).coeff_eq_zero h2, mul_zero, mul_zero]
    · rw [ite_eq_right hmd]
      symm
      refine Finset.sum_eq_zero fun xy hxy => ?_
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases h2 : xy.2.degree = h.1.totalDegree
      · have h1 : xy.1.degree ≠ d - h.1.totalDegree := by
          intro h1; apply hmd
          have hadd : (xy.1 + xy.2).degree = xy.1.degree + xy.2.degree := map_add Finsupp.degree _ _
          rw [Finset.mem_antidiagonal.mp hxy] at hadd; omega
        rw [ite_eq_right h1, zero_mul]
      · rw [(hH_hom h.1 h.2).coeff_eq_zero h2, mul_zero]
  rw [hq_eq]
  refine Ideal.sum_mem _ fun h _ => ?_
  have hleD : h.1.totalDegree + Nh h ≤ D1 :=
    Finset.le_sup (f := fun x : H => x.1.totalDegree + Nh x) (Finset.mem_attach H h)
  let r := MvPolynomial.homogeneousComponent (d - h.1.totalDegree) (c h.1)
  change r * h.1 ∈ initIdeal A
  rw [← r.support_sum_monomial_coeff, Finset.sum_mul]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hmd : m.degree = d - h.1.totalDegree := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hm
      ((MvPolynomial.homogeneousComponent_isHomogeneous _ _).coeff_eq_zero hne)
  obtain ⟨m1, m2, hm12, hm1d⟩ := finsupp_split_degree m (Nh h) (by omega)
  rw [show MvPolynomial.monomial m (r.coeff m) * h.1 =
      MvPolynomial.monomial m2 (r.coeff m) * (MvPolynomial.monomial m1 1 * h.1) by
    rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, mul_one, add_comm m2 m1, hm12]]
  exact Ideal.mul_mem_left _ _ (hNh h m1 hm1d)

/-- **Generic Linear Cut Inequality (`hilbert_linear_cut_of_nzd`):**
If `L` is homogeneous of degree `1` and acts as a non-zerodivisor on homogeneous elements of degree `≥ D1`
modulo `initIdeal A`, then for every scalar `a : F` and every `n ≥ D1`:
`affineHilbertFunction A n ≤ affineHilbertFunction A (n - 1) + affineHilbertFunction (A ⊔ ⟨L - C a⟩) n`. -/
lemma affineHilbertFunction_linear_cut_of_nzd {F : Type*} [Field F] {σ : Type*} [Finite σ]
    (A : Ideal (MvPolynomial σ F)) {L : MvPolynomial σ F} (hL : L.IsHomogeneous 1)
    (a : F) {D1 : ℕ}
    (hnzd : ∀ d ≥ D1, ∀ q : MvPolynomial σ F, q.IsHomogeneous d →
      L * q ∈ initIdeal A → q ∈ initIdeal A)
    {n : ℕ} (hn : D1 ≤ n) (hn1 : 1 ≤ n) :
    MvPolynomial.affineHilbertFunction A n ≤
      MvPolynomial.affineHilbertFunction A (n - 1) +
        MvPolynomial.affineHilbertFunction (A ⊔ Ideal.span {L - MvPolynomial.C a}) n := by
  classical
  let H := L - MvPolynomial.C a
  have hH_deg : H.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    by_cases hL0 : L = 0
    · simp [hL0]
    · rw [hL.totalDegree hL0]
  -- Core minimal-degree lemma: `(A ⊔ ⟨H⟩) ∩ R_{≤ n} ⊆ A + H * R_{≤ n - 1}`!
  have hmin_rep : ∀ u : MvPolynomial σ F, u.totalDegree ≤ n → u ∈ A ⊔ Ideal.span {H} →
      ∃ q : MvPolynomial σ F, q.totalDegree ≤ n - 1 ∧ u - H * q ∈ A := by
    intro u hu_deg hu_mem
    have hex : ∃ m : ℕ, ∃ q : MvPolynomial σ F, q.totalDegree = m ∧ u - H * q ∈ A := by
      obtain ⟨f, hfA, hq, hqH, hsum⟩ := Submodule.mem_sup.mp hu_mem
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hqH
      refine ⟨q.totalDegree, q, rfl, ?_⟩
      have : u - H * q = f := by linear_combination -hsum
      rwa [this]
    let m := Nat.find hex
    obtain ⟨q, hq_deg, hq_mem⟩ := Nat.find_spec hex
    by_cases hm_lt : m < n
    · exact ⟨q, by omega, hq_mem⟩
    · exfalso
      have hqm_ge : n ≤ q.totalDegree := by omega
      have hq_ne : q ≠ 0 := by intro h0; subst h0; simp at hqm_ge; omega
      have htopq_ne : topHom q ≠ 0 := topHom_ne_zero hq_ne
      -- Look at the degree `m + 1` component of `f := u - H * q ∈ A`!
      let f := u - H * q
      have hcomp_f : MvPolynomial.homogeneousComponent (m + 1) f = -(L * topHom q) := by
        have hu0 : MvPolynomial.homogeneousComponent (m + 1) u = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero (m + 1) u (by omega)
        have hHq : MvPolynomial.homogeneousComponent (m + 1) (H * q) = L * topHom q := by
          have htop := homogeneousComponent_mul_top (p := H) (q := q) hH_deg (le_of_eq hq_deg)
          rw [add_comm 1 m] at htop
          rw [htop]
          have hH1 : MvPolynomial.homogeneousComponent 1 H = L := by
            rw [show H = L - MvPolynomial.C a from rfl, map_sub,
              homogeneousComponent_eq_self_of_isHomogeneous hL]
            have hC0 : MvPolynomial.homogeneousComponent 1 (MvPolynomial.C a : MvPolynomial σ F) = 0 :=
              MvPolynomial.homogeneousComponent_eq_zero 1 (MvPolynomial.C a) (by simp)
            rw [hC0, sub_zero]
          rw [hH1, topHom, hq_deg]
        rw [show f = u - H * q from rfl, map_sub, hu0, hHq, zero_sub]
      have hLq_in : L * topHom q ∈ initIdeal A := by
        by_cases hLq0 : L * topHom q = 0
        · rw [hLq0]; exact Ideal.zero_mem _
        · have hf_ne : f ≠ 0 := by
            intro h0; apply hLq0
            have := congrArg (MvPolynomial.homogeneousComponent (m + 1)) h0
            rw [hcomp_f, map_zero, neg_eq_zero] at this; exact this
          have hf_le : f.totalDegree ≤ m + 1 := by
            refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by omega) ?_)
            exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
          have hf_ge : m + 1 ≤ f.totalDegree := by
            by_contra hlt
            have h0 := MvPolynomial.homogeneousComponent_eq_zero (m + 1) f (by omega)
            rw [hcomp_f, neg_eq_zero] at h0; exact hLq0 h0
          have hf_eq : f.totalDegree = m + 1 := le_antisymm hf_le hf_ge
          have hneg : -(L * topHom q) ∈ initIdeal A := by
            rw [← hcomp_f, ← hf_eq]
            exact Ideal.subset_span ⟨f, hq_mem, hf_ne, rfl⟩
          simpa using Submodule.neg_mem (initIdeal A) hneg
      have htopq_hom : (topHom q).IsHomogeneous m := by
        dsimp only [m]; rw [← hq_deg]; exact topHom_isHomogeneous q
      have htopq_in : topHom q ∈ initIdeal A :=
        hnzd m (by omega) (topHom q) htopq_hom hLq_in
      obtain ⟨g, hgA, hgd, hg_comp⟩ := exists_mem_of_mem_initIdeal htopq_hom htopq_in
      -- Replace `q` by `q' := q - g` (strictly smaller totalDegree `< m`!)
      let q' := q - g
      have hq'_mem : u - H * q' ∈ A := by
        have : u - H * q' = (u - H * q) + H * g := by simp [q']; ring
        rw [this]; exact Ideal.add_mem A hq_mem (Ideal.mul_mem_left A H hgA)
      have hq'_deg : q'.totalDegree < m := by
        have hm_pos : 0 < m := by omega
        refine totalDegree_lt_of_forall hm_pos fun e he => ?_
        have hc : q'.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        have he_le : e.degree ≤ m := by
          by_cases h1 : e ∈ q.support
          · exact (Finset.le_sup (f := fun u : σ →₀ ℕ => u.sum fun _ k => k) h1).trans (le_of_eq hq_deg)
          · have h2 : e ∈ g.support := by
              rw [MvPolynomial.mem_support_iff]
              intro hg0
              apply hc
              rw [show q' = q - g from rfl, MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp h1, hg0, sub_zero]
            exact (Finset.le_sup (f := fun u : σ →₀ ℕ => u.sum fun _ k => k) h2).trans hgd
        refine lt_of_le_of_ne he_le fun heq => hc ?_
        have h1 := congrArg (fun p : MvPolynomial σ F => p.coeff e) hg_comp
        rw [MvPolynomial.coeff_homogeneousComponent, topHom, hq_deg, MvPolynomial.coeff_homogeneousComponent,
          ite_eq_left heq, ite_eq_left heq] at h1
        rw [show q' = q - g from rfl, MvPolynomial.coeff_sub, h1, sub_self]
      exact Nat.find_min hex hq'_deg ⟨q', rfl, hq'_mem⟩
  -- Build the exact-sequence linear maps `μ` and `π` on `quotientDegreeLE`!
  let Vn := MvPolynomial.quotientDegreeLE A n
  let Vn1 := MvPolynomial.quotientDegreeLE A (n - 1)
  let Wn := MvPolynomial.quotientDegreeLE (A ⊔ Ideal.span {H}) n
  let π : Vn →ₗ[F] Wn :=
    ((Ideal.Quotient.factorₐ F (le_sup_left : A ≤ A ⊔ Ideal.span {H})).toLinearMap.domRestrict Vn).codRestrict Wn
      fun x => by
        obtain ⟨p, hp, hpx⟩ := MvPolynomial.mem_quotientDegreeLE.mp x.2
        rw [LinearMap.domRestrict_apply, ← hpx]
        exact MvPolynomial.mk_mem_quotientDegreeLE hp
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨p, hp, hpy⟩ := MvPolynomial.mem_quotientDegreeLE.mp y.2
    exact ⟨⟨Ideal.Quotient.mk A p, MvPolynomial.mk_mem_quotientDegreeLE hp⟩, Subtype.ext hpy⟩
  let μ : Vn1 →ₗ[F] Vn :=
    ((LinearMap.mulLeft F (Ideal.Quotient.mk A H)).domRestrict Vn1).codRestrict Vn fun x => by
      obtain ⟨p, hp, hpx⟩ := MvPolynomial.mem_quotientDegreeLE.mp x.2
      rw [LinearMap.domRestrict_apply, LinearMap.mulLeft_apply, ← hpx, ← map_mul]
      exact MvPolynomial.mk_mem_quotientDegreeLE ((MvPolynomial.totalDegree_mul _ _).trans (by omega))
  have hker_le : LinearMap.ker π ≤ LinearMap.range μ := by
    intro x hx
    obtain ⟨u, hu_deg, hux⟩ := MvPolynomial.mem_quotientDegreeLE.mp x.2
    have hu_mem : u ∈ A ⊔ Ideal.span {H} := by
      have h0 : π x = 0 := hx
      have h1 : Ideal.Quotient.mk (A ⊔ Ideal.span {H}) u = 0 := by
        have hval := congrArg Subtype.val h0
        change Ideal.Quotient.factor (le_sup_left : A ≤ A ⊔ Ideal.span {H}) x.1 = 0 at hval
        rwa [← hux] at hval
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    obtain ⟨q, hq_deg, hq_mem⟩ := hmin_rep u hu_deg hu_mem
    refine ⟨⟨Ideal.Quotient.mk A q, MvPolynomial.mk_mem_quotientDegreeLE hq_deg⟩, Subtype.ext ?_⟩
    change Ideal.Quotient.mk A H * Ideal.Quotient.mk A q = x.1
    rw [← hux, ← map_mul, Ideal.Quotient.eq]
    simpa using Submodule.neg_mem A hq_mem
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  have hrange_π : Module.finrank F (LinearMap.range π) = Module.finrank F Wn := by
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top]
  have hker_le_dim : Module.finrank F (LinearMap.ker π) ≤ Module.finrank F Vn1 :=
    (Submodule.finrank_mono hker_le).trans (LinearMap.finrank_range_le μ)
  change Module.finrank F Vn ≤ Module.finrank F Vn1 + Module.finrank F Wn
  omega

/-- Consequence for `affineDegree`: under the non-zerodivisor hypothesis of `affineHilbertFunction_linear_cut_of_nzd`,
cutting a proper ideal `A` of dimension `r ≥ 1` by `L - C a` whose cut drops dimension to `≤ r - 1`
yields `affineDegree A ≤ affineDegree (A ⊔ ⟨L - C a⟩)`. -/
lemma affineDegree_le_linear_cut_of_nzd {F : Type*} [Field F] {σ : Type*} [Finite σ]
    {A : Ideal (MvPolynomial σ F)} (hA : A ≠ ⊤)
    {L : MvPolynomial σ F} (hL : L.IsHomogeneous 1) (a : F)
    (hdrop : (MvPolynomial.affineHilbertPolynomial (A ⊔ Ideal.span {L - MvPolynomial.C a})).natDegree ≤
      (MvPolynomial.affineHilbertPolynomial A).natDegree - 1)
    {D1 : ℕ}
    (hnzd : ∀ d ≥ D1, ∀ q : MvPolynomial σ F, q.IsHomogeneous d →
      L * q ∈ initIdeal A → q ∈ initIdeal A)
    (hdim : 1 ≤ (MvPolynomial.affineHilbertPolynomial A).natDegree) :
    (MvPolynomial.affineHilbertPolynomial (A ⊔ Ideal.span {L - MvPolynomial.C a})).natDegree =
      (MvPolynomial.affineHilbertPolynomial A).natDegree - 1 ∧
    MvPolynomial.affineDegree A ≤ MvPolynomial.affineDegree (A ⊔ Ideal.span {L - MvPolynomial.C a}) := by
  let H := L - MvPolynomial.C a
  let J := A ⊔ Ideal.span {H}
  set PA := MvPolynomial.affineHilbertPolynomial A
  set PJ := MvPolynomial.affineHilbertPolynomial J
  set r := PA.natDegree
  obtain ⟨NA, hNA⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial A
  obtain ⟨NJ, hNJ⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial J
  -- For all large `n`, `PA.eval n - PA.eval (n - 1) ≤ PJ.eval n`!
  let N0 := max (max D1 1) (max (NA + 1) NJ)
  have hineq : ∀ n : ℕ, N0 ≤ n → PA.eval (n : ℚ) - PA.eval ((n - 1 : ℕ) : ℚ) ≤ PJ.eval (n : ℚ) := by
    intro n hn
    have h1 := affineHilbertFunction_linear_cut_of_nzd A hL a (D1 := D1) hnzd (n := n) (by omega) (by omega)
    have hPA1 := hNA n (by omega)
    have hPA0 := hNA (n - 1) (by omega)
    have hPJ1 := hNJ n (by omega)
    have hq : (MvPolynomial.affineHilbertFunction A n : ℚ) ≤
        (MvPolynomial.affineHilbertFunction A (n - 1) : ℚ) +
          (MvPolynomial.affineHilbertFunction J n : ℚ) := by exact_mod_cast h1
    linarith
  -- Compute the degree-`(r - 1)` difference polynomial `Q(T) := PA(T) - PA(T - 1)`!
  let Q : Polynomial ℚ := PA - PA.comp (Polynomial.X - 1)
  have hQ_eval : ∀ n : ℕ, 1 ≤ n → Q.eval (n : ℚ) = PA.eval (n : ℚ) - PA.eval ((n - 1 : ℕ) : ℚ) := by
    intro n hn
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one]
    congr 2; rw [Nat.cast_sub hn, Nat.cast_one]
  -- Leading term of `Q`: `Q.natDegree = r - 1` and `Q.leadingCoeff = r * PA.leadingCoeff`!
  have hPA_ne : PA ≠ 0 := MvPolynomial.affineHilbertPolynomial_ne_zero hA
  have hlc_pos : 0 < PA.leadingCoeff := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hA
  have hX1 : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 := by simp
  have hQ_deg_coeff : Q.natDegree = r - 1 ∧ Q.coeff (r - 1) = (r : ℚ) * PA.leadingCoeff := by
    have hpow_diff : ∀ i : ℕ, (Polynomial.X ^ i - (Polynomial.X - 1 : Polynomial ℚ) ^ i).coeff (r - 1) =
        if i = r then (r : ℚ) else if i < r then 0 else (Polynomial.X ^ i - (Polynomial.X - 1 : Polynomial ℚ) ^ i).coeff (r - 1) := by
      intro i
      by_cases hir : i = r
      · subst hir; rw [ite_eq_left rfl]
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right (by omega : r - 1 ≠ r), zero_sub,
          sub_eq_add_neg, add_pow, ← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_single (r - 1)]
        · have hterm : (Polynomial.X : Polynomial ℚ) ^ (r - 1) * (-1 : Polynomial ℚ) ^ (r - (r - 1)) *
              ((r.choose (r - 1) : ℕ) : Polynomial ℚ) =
              Polynomial.C (-(r : ℚ)) * Polynomial.X ^ (r - 1) := by
            rw [show r - (r - 1) = 1 by omega, pow_one,
              Nat.choose_symm_of_eq_add (by omega : r = r - 1 + 1), Nat.choose_one_right,
              ← Polynomial.C_eq_natCast, show (-1 : Polynomial ℚ) = Polynomial.C (-1) by simp]
            rw [mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ (r - 1))]; simp
          rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, neg_neg]
        · intro k _ hkr
          have hterm : (Polynomial.X : Polynomial ℚ) ^ k * (-1 : Polynomial ℚ) ^ (r - k) *
              ((r.choose k : ℕ) : Polynomial ℚ) =
              Polynomial.C (((-1 : ℚ) ^ (r - k)) * (r.choose k : ℚ)) * Polynomial.X ^ k := by
            rw [← Polynomial.C_eq_natCast, show (-1 : Polynomial ℚ) = Polynomial.C (-1) by simp,
              ← map_pow, mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ k)]
          rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hkr)]
        · intro hrn; exact (hrn (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right hir]
        by_cases hlt : i < r
        · rw [ite_eq_left hlt]
          have hdeg_le : (Polynomial.X ^ i - (Polynomial.X - 1 : Polynomial ℚ) ^ i).natDegree < r - 1 ∨ i = r - 1 := by
            by_cases hi1 : i = r - 1
            · exact Or.inr hi1
            · left
              have h1 : (Polynomial.X ^ i : Polynomial ℚ).natDegree ≤ i := Polynomial.natDegree_X_pow_le i
              have h2 : ((Polynomial.X - 1 : Polynomial ℚ) ^ i).natDegree ≤ i := by
                refine (Polynomial.natDegree_pow_le).trans ?_
                rw [hX1, Polynomial.natDegree_X_sub_C, mul_one]
              exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)) (by omega)
          rcases hdeg_le with hlt' | rfl
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt'
          · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
              show ((Polynomial.X - 1 : Polynomial ℚ) ^ (r - 1)).coeff (r - 1) = 1 from by
                have hm : ((Polynomial.X - 1 : Polynomial ℚ) ^ (r - 1)).Monic :=
                  hX1 ▸ (Polynomial.monic_X_sub_C (1 : ℚ)).pow _
                have hd : ((Polynomial.X - 1 : Polynomial ℚ) ^ (r - 1)).natDegree = r - 1 := by
                  rw [hX1, (Polynomial.monic_X_sub_C (1 : ℚ)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
                have hlc : ((Polynomial.X - 1 : Polynomial ℚ) ^ (r - 1)).coeff (r - 1) =
                    ((Polynomial.X - 1 : Polynomial ℚ) ^ (r - 1)).leadingCoeff := by
                  rw [Polynomial.leadingCoeff, hd]
                rw [hlc, hm.leadingCoeff],
              sub_self]
        · rw [ite_eq_right hlt]
    have hQ_sum : Q = ∑ i ∈ Finset.range (r + 1), Polynomial.C (PA.coeff i) * (Polynomial.X ^ i - (Polynomial.X - 1) ^ i) := by
      conv_lhs => rw [show Q = PA - PA.comp (Polynomial.X - 1) from rfl, PA.as_sum_range_C_mul_X_pow]
      rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_sub]
    have hQ_le : Q.natDegree ≤ r - 1 := by
      rw [hQ_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i hi => ?_)
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp
      · have hle : (Polynomial.X ^ i - (Polynomial.X - 1 : Polynomial ℚ) ^ i).natDegree ≤ i := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le i) ?_)
          exact Polynomial.natDegree_pow_le.trans (by rw [hX1, Polynomial.natDegree_X_sub_C, mul_one])
        have hci : (Polynomial.X ^ i - (Polynomial.X - 1 : Polynomial ℚ) ^ i).coeff i = 0 := by
          have hm : ((Polynomial.X - 1 : Polynomial ℚ) ^ i).Monic :=
            hX1 ▸ (Polynomial.monic_X_sub_C (1 : ℚ)).pow i
          have hd : ((Polynomial.X - 1 : Polynomial ℚ) ^ i).natDegree = i := by
            rw [hX1, (Polynomial.monic_X_sub_C (1 : ℚ)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          have hlc : ((Polynomial.X - 1 : Polynomial ℚ) ^ i).coeff i =
              ((Polynomial.X - 1 : Polynomial ℚ) ^ i).leadingCoeff := by
            rw [Polynomial.leadingCoeff, hd]
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, hlc, hm.leadingCoeff, sub_self]
        by_cases heq : (Polynomial.X ^ i - (Polynomial.X - 1 : Polynomial ℚ) ^ i).natDegree = i
        · exfalso
          have hne0 : (Polynomial.X ^ i - (Polynomial.X - 1 : Polynomial ℚ) ^ i) ≠ 0 := by
            intro h0; rw [h0, Polynomial.natDegree_zero] at heq; omega
          have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne0
          rw [Polynomial.leadingCoeff, heq] at hlc; exact hlc hci
        · omega
    have hQ_cr1 : Q.coeff (r - 1) = (r : ℚ) * PA.leadingCoeff := by
      rw [hQ_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single r]
      · rw [Polynomial.coeff_C_mul, hpow_diff r, ite_eq_left rfl, mul_comm]; rfl
      · intro i hi hir
        have hlt : i < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hir
        rw [Polynomial.coeff_C_mul, hpow_diff i, ite_eq_right hir, ite_eq_left hlt, mul_zero]
      · intro hrn; exact (hrn (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim
    have hQ_cr1_pos : 0 < Q.coeff (r - 1) := by
      rw [hQ_cr1]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hlc_pos
    have hQ_deg : Q.natDegree = r - 1 :=
      le_antisymm hQ_le (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hQ_cr1_pos))
    exact ⟨hQ_deg, hQ_cr1⟩
  have hD_nonneg : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ (PJ - Q).eval (n : ℚ) := by
    rw [Filter.eventually_atTop]
    refine ⟨N0, fun n hn => ?_⟩
    rw [Polynomial.eval_sub, hQ_eval n (by omega)]
    linarith [hineq n hn]
  have hD_deg : (PJ - Q).natDegree ≤ r - 1 :=
    (Polynomial.natDegree_sub_le PJ Q).trans (max_le hdrop (le_of_eq hQ_deg_coeff.1))
  have hcoeff_ge : Q.coeff (r - 1) ≤ PJ.coeff (r - 1) := by
    by_contra hlt
    push Not at hlt
    have hneg : (PJ - Q).coeff (r - 1) < 0 := by rw [Polynomial.coeff_sub]; linarith
    have hd_eq : (PJ - Q).natDegree = r - 1 :=
      le_antisymm hD_deg (Polynomial.le_natDegree_of_ne_zero (ne_of_lt hneg))
    have hlc_ge : 0 ≤ (PJ - Q).leadingCoeff :=
      Polynomial.leadingCoeff_nonneg_of_eventually_eval_natCast_nonneg hD_nonneg
    rw [Polynomial.leadingCoeff, hd_eq] at hlc_ge
    linarith
  have hPJ_cr1_pos : 0 < PJ.coeff (r - 1) := by
    have : 0 < Q.coeff (r - 1) := by
      rw [hQ_deg_coeff.2]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hlc_pos
    linarith
  have hPJ_deg : PJ.natDegree = r - 1 :=
    le_antisymm hdrop (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hPJ_cr1_pos))
  refine ⟨hPJ_deg, ?_⟩
  change (r.factorial : ℚ) * PA.leadingCoeff ≤ (PJ.natDegree.factorial : ℚ) * PJ.leadingCoeff
  rw [hPJ_deg, show PJ.leadingCoeff = PJ.coeff (r - 1) by rw [Polynomial.leadingCoeff, hPJ_deg]]
  have hfac : (r.factorial : ℚ) = ((r - 1).factorial : ℚ) * (r : ℚ) := by
    have hr1 : r = (r - 1) + 1 := by omega
    have hr1Q : (r : ℚ) = ((r - 1 : ℕ) : ℚ) + 1 := by exact_mod_cast hr1
    conv_lhs => rw [hr1, Nat.factorial_succ]
    push_cast; rw [hr1Q]; ring
  have hstep : (r.factorial : ℚ) * PA.leadingCoeff = ((r - 1).factorial : ℚ) * Q.coeff (r - 1) := by
    rw [hQ_deg_coeff.2, hfac]; ring
  rw [hstep]
  exact mul_le_mul_of_nonneg_left hcoeff_ge (Nat.cast_nonneg _)

/-- **McCoy's Theorem** for any commutative ring `R`: if `f * q = 0` in `R[X]` with `q ≠ 0`,
then there is a nonzero `r : R` killing every coefficient of `f`. -/
lemma mccoy_zero_divisor {R : Type*} [CommRing R] {f q : Polynomial R}
    (hq : q ≠ 0) (hfq : f * q = 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ i : ℕ, f.coeff i * r = 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ g : Polynomial R, g ≠ 0 ∧ g.natDegree = n ∧ f * g = 0 := ⟨q.natDegree, q, hq, rfl, hfq⟩
  let n0 := Nat.find hex
  obtain ⟨g, hg_ne, hg_deg, hfg⟩ := Nat.find_spec hex
  -- Prove by downward induction from `f.natDegree` down to `0` that `C (f.coeff i) * g = 0`!
  have hkill : ∀ j : ℕ, ∀ i : ℕ, f.natDegree + 1 - j ≤ i → Polynomial.C (f.coeff i) * g = 0 := by
    intro j
    induction j with
    | zero =>
      intro i hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
    | succ j ih =>
      intro i hi
      by_cases hgt : f.natDegree + 1 - j ≤ i
      · exact ih i hgt
      · have hi_eq : i = f.natDegree - j := by omega
        -- Write `f = f_lo + f_hi` where `f_hi` has all terms `> i` (which kill `g`!).
        let g1 : Polynomial R := Polynomial.C (f.coeff i) * g
        have hfg1 : f * g1 = 0 := by
          dsimp only [g1]; rw [← mul_assoc, mul_comm f, mul_assoc, hfg, mul_zero]
        by_contra hg1_ne
        -- Leading coeff of `g1` at degree `n0` is `f.coeff i * g.coeff n0 = (f * g).coeff (i + n0) = 0`!
        have htop0 : (f * g).coeff (i + n0) = f.coeff i * g.coeff n0 := by
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (i, n0)]
          · intro ab hab hne
            have hsum := Finset.mem_antidiagonal.mp hab
            by_cases ha : i < ab.1
            · have hki := ih ab.1 (by omega)
              have hc := congrArg (fun p : Polynomial R => p.coeff ab.2) hki
              simpa [Polynomial.coeff_C_mul] using hc
            · have hb : n0 < ab.2 := by
                by_contra hble
                have haeq : ab.1 = i := by omega
                have hbeq : ab.2 = n0 := by omega
                exact hne (Prod.ext haeq hbeq)
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < ab.2), mul_zero]
          · intro hn; exact (hn (Finset.mem_antidiagonal.mpr rfl)).elim
        have hcg1_n0 : g1.coeff n0 = 0 := by
          rw [show g1 = Polynomial.C (f.coeff i) * g from rfl, Polynomial.coeff_C_mul, ← htop0, hfg,
            Polynomial.coeff_zero]
        have hdeg_lt : g1.natDegree < n0 := by
          have hle : g1.natDegree ≤ n0 := (Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq hg_deg)
          refine lt_of_le_of_ne hle fun heq => ?_
          have hlc := Polynomial.leadingCoeff_ne_zero.mpr hg1_ne
          rw [Polynomial.leadingCoeff, heq] at hlc
          exact hlc hcg1_n0
        exact Nat.find_min hex hdeg_lt ⟨g1, hg1_ne, rfl, hfg1⟩
  refine ⟨g.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hg_ne, fun i => ?_⟩
  have hk := hkill (f.natDegree + 1) i (by omega)
  have hc := congrArg (fun p : Polynomial R => p.coeff g.natDegree) hk
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hc
  exact hc

/-- **First Linear Cut (`L_X`) via McCoy:** For any ideal `A_L ⊆ L[c_0, ..., c_k]`,
letting `A := A_L.map (MvPolynomial.map (algebraMap L BaseField))` and
`L_X := ∑ j, C (X^j) * X j`, there exists `D1` such that `L_X` is a non-zerodivisor on
homogeneous polynomials of degree `≥ D1` modulo `initIdeal A`. -/
lemma mccoy_nzd_LX (k : ℕ) (A_L : Ideal (MvPolynomial (Fin (k + 1)) L)) :
    let ιLB := algebraMap L BaseField
    let A := A_L.map (MvPolynomial.map ιLB)
    let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
    let LX : MvPolynomial (Fin (k + 1)) BaseField :=
      ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
    ∃ D1 : ℕ, ∀ d ≥ D1, ∀ q : MvPolynomial (Fin (k + 1)) BaseField, q.IsHomogeneous d →
      LX * q ∈ initIdeal A → q ∈ initIdeal A := by
  classical
  intro ιLB A xB LX
  obtain ⟨D1, hD1⟩ := exists_satInit_eq_initIdeal A_L
  -- Coordinate extraction along an `L`-basis of `BaseField` (same pattern as `StaticDiff7000`).
  let coord (φ : BaseField →ₗ[L] L) (q : MvPolynomial (Fin (k + 1)) BaseField) :
      MvPolynomial (Fin (k + 1)) L :=
    ∑ u ∈ q.support, MvPolynomial.monomial u (φ (q.coeff u))
  have hcoord_coeff : ∀ φ q u, (coord φ q).coeff u = φ (q.coeff u) := by
    intro φ q u; dsimp only [coord]; rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]; rw [Finset.sum_ite_eq']
    by_cases hu : u ∈ q.support
    · rw [ite_eq_left hu]
    · rw [ite_eq_right hu, MvPolynomial.notMem_support_iff.mp hu, map_zero]
  have hcoord_hom : ∀ φ q d, MvPolynomial.homogeneousComponent d (coord φ q) =
      coord φ (MvPolynomial.homogeneousComponent d q) := by
    intro φ q d; ext u
    rw [MvPolynomial.coeff_homogeneousComponent, hcoord_coeff, hcoord_coeff, MvPolynomial.coeff_homogeneousComponent]
    by_cases h : u.degree = d
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
  let bB := Module.Basis.ofVectorSpace L BaseField
  have hmem_map_iff : ∀ (I : Ideal (MvPolynomial (Fin (k + 1)) L)) (q : MvPolynomial (Fin (k + 1)) BaseField),
      q ∈ I.map (MvPolynomial.map ιLB) ↔ ∀ α, coord ((Finsupp.lapply α).comp bB.repr.toLinearMap) q ∈ I := by
    intro I q
    constructor
    · intro hq α
      let φ : BaseField →ₗ[L] L := (Finsupp.lapply α).comp bB.repr.toLinearMap
      let J : Ideal (MvPolynomial (Fin (k + 1)) BaseField) :=
        { carrier := {p | ∀ ψ : BaseField →ₗ[L] L, coord ψ p ∈ I}
          zero_mem' := fun ψ => by
            have : coord ψ 0 = 0 := by ext u; rw [hcoord_coeff]; simp
            rw [this]; exact Ideal.zero_mem I
          add_mem' := fun {a b} hx hy ψ => by
            have : coord ψ (a + b) = coord ψ a + coord ψ b := by
              ext u; simp [hcoord_coeff]
            rw [this]; exact Ideal.add_mem I (hx ψ) (hy ψ)
          smul_mem' := fun r p hp ψ => by
            change coord ψ (r * p) ∈ I
            have hsum : coord ψ (r * p) =
                ∑ u ∈ r.support, MvPolynomial.monomial u (1 : L) * coord (ψ.comp (LinearMap.mulLeft L (r.coeff u))) p := by
              ext m
              rw [hcoord_coeff, MvPolynomial.coeff_sum]
              have hmul : r * p = ∑ u ∈ r.support, MvPolynomial.monomial u (r.coeff u) * p := by
                rw [← Finset.sum_mul, r.support_sum_monomial_coeff]
              rw [hmul, MvPolynomial.coeff_sum, map_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul', one_mul]
              by_cases hum : u ≤ m
              · rw [ite_eq_left hum, ite_eq_left hum, hcoord_coeff]; rfl
              · rw [ite_eq_right hum, ite_eq_right hum, map_zero]
            rw [hsum]
            exact Ideal.sum_mem I fun u _ => Ideal.mul_mem_left I _ (hp _) }
      have hle : I.map (MvPolynomial.map ιLB) ≤ J := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha ψ
        change coord ψ (MvPolynomial.map ιLB a) ∈ I
        have heq : coord ψ (MvPolynomial.map ιLB a) = MvPolynomial.C (ψ 1) * a := by
          ext u; rw [hcoord_coeff, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
          rw [show ιLB (a.coeff u) = a.coeff u • (1 : BaseField) by rw [Algebra.smul_def, mul_one],
            map_smul, smul_eq_mul, mul_comm]
        rw [heq]; exact Ideal.mul_mem_left I _ ha
      exact hle hq φ
    · intro hall
      -- Reconstruct `q = ∑ α, C (bB α) * map ιLB (coord α q)`.
      let Sα := q.support.biUnion fun u => (bB.repr (q.coeff u)).support
      have hrec : q = ∑ α ∈ Sα, MvPolynomial.C (bB α) *
          MvPolynomial.map ιLB (coord ((Finsupp.lapply α).comp bB.repr.toLinearMap) q) := by
        ext u
        rw [MvPolynomial.coeff_sum]
        have h1 : ∑ α ∈ Sα, (MvPolynomial.C (bB α) *
            MvPolynomial.map ιLB (coord ((Finsupp.lapply α).comp bB.repr.toLinearMap) q)).coeff u =
            ∑ α ∈ Sα, (bB.repr (q.coeff u) α) • bB α := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hcoord_coeff]
          change bB α * ιLB (bB.repr (q.coeff u) α) = _
          rw [Algebra.smul_def, mul_comm]
        rw [h1]
        by_cases hu : u ∈ q.support
        · have hsub : (bB.repr (q.coeff u)).support ⊆ Sα :=
            Finset.subset_biUnion_of_mem (fun v => (bB.repr (q.coeff v)).support) hu
          rw [← Finset.sum_subset hsub (fun α _ hα => by rw [Finsupp.notMem_support_iff.mp hα, zero_smul])]
          have hrep := bB.linearCombination_repr (q.coeff u)
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
          exact hrep.symm
        · rw [MvPolynomial.notMem_support_iff.mp hu, map_zero]; simp
      rw [hrec]
      exact Ideal.sum_mem _ fun α _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hall α))
  -- Show `initIdeal A = (initIdeal A_L).map (MvPolynomial.map ιLB)`!
  have hinit_eq : initIdeal A = (initIdeal A_L).map (MvPolynomial.map ιLB) := by
    apply le_antisymm
    · rw [initIdeal, Ideal.span_le]
      rintro _ ⟨f, hfA, hfne, rfl⟩
      change topHom f ∈ (initIdeal A_L).map (MvPolynomial.map ιLB)
      rw [hmem_map_iff]
      intro α
      let φ : BaseField →ₗ[L] L := (Finsupp.lapply α).comp bB.repr.toLinearMap
      rw [topHom, ← hcoord_hom]
      have hcfA : coord φ f ∈ A_L := (hmem_map_iff A_L f).mp hfA α
      have hdeg_le : (coord φ f).totalDegree ≤ f.totalDegree := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun u hu => ?_)
        exact (MvPolynomial.totalDegree_monomial_le u (φ (f.coeff u))).trans
          (Finset.le_sup (f := fun m : Fin (k + 1) →₀ ℕ => m.sum fun _ e => e) hu)
      by_cases hlt : (coord φ f).totalDegree < f.totalDegree
      · rw [MvPolynomial.homogeneousComponent_eq_zero f.totalDegree (coord φ f) hlt]; exact Ideal.zero_mem _
      · have heq : (coord φ f).totalDegree = f.totalDegree := le_antisymm hdeg_le (not_lt.mp hlt)
        by_cases hcf0 : coord φ f = 0
        · rw [hcf0, map_zero]; exact Ideal.zero_mem _
        · rw [← heq]; exact Ideal.subset_span ⟨coord φ f, hcfA, hcf0, rfl⟩
    · rw [Ideal.map_le_iff_le_comap, initIdeal, Ideal.span_le]
      rintro _ ⟨f, hfA, hfne, rfl⟩
      change MvPolynomial.map ιLB (topHom f) ∈ initIdeal A
      have hdeg_map : (MvPolynomial.map ιLB f).totalDegree = f.totalDegree := by
        apply le_antisymm
        · change (MvPolynomial.map ιLB f).support.sup (fun m : Fin (k + 1) →₀ ℕ => m.sum fun _ e => e) ≤ f.totalDegree
          refine Finset.sup_le fun m hm => Finset.le_sup (f := fun u : Fin (k + 1) →₀ ℕ => u.sum fun _ e => e) ?_
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          rw [MvPolynomial.coeff_map] at hm
          intro h0; exact hm (by rw [h0, map_zero])
        · change f.support.sup (fun m : Fin (k + 1) →₀ ℕ => m.sum fun _ e => e) ≤ (MvPolynomial.map ιLB f).totalDegree
          refine Finset.sup_le fun m hm => ?_
          have hm' : m ∈ (MvPolynomial.map ιLB f).support := by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
            exact (map_ne_zero_iff ιLB (RingHom.injective ιLB)).mpr (MvPolynomial.mem_support_iff.mp hm)
          exact Finset.le_sup (f := fun u : Fin (k + 1) →₀ ℕ => u.sum fun _ e => e) hm'
      have hmap_ne : MvPolynomial.map ιLB f ≠ 0 := by
        intro h0; apply hfne; exact MvPolynomial.map_injective ιLB (RingHom.injective ιLB) (by rwa [map_zero])
      have htop_map : MvPolynomial.map ιLB (topHom f) = topHom (MvPolynomial.map ιLB f) := by
        ext u; rw [MvPolynomial.coeff_map, topHom, topHom, hdeg_map, MvPolynomial.coeff_homogeneousComponent,
          MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_map]
        by_cases h : u.degree = f.totalDegree
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, map_zero]
      rw [htop_map]
      exact Ideal.subset_span ⟨MvPolynomial.map ιLB f, Ideal.mem_map_of_mem _ hfA, hmap_ne, rfl⟩
  -- Now prove the `D1` non-zerodivisor statement for `LX` via McCoy on `(L[c] / satInit A_L)[X]`!
  refine ⟨D1, fun d hd q hq_hom hLq_mem => ?_⟩
  -- Clear `L[X]`-denominators of `q`: write `q = C (1 / denom) * q_poly(X)` with `q_poly : Polynomial (MvPolynomial (Fin (k + 1)) L)`!
  have hclear : ∃ (denom : Polynomial L) (qP : Polynomial (MvPolynomial (Fin (k + 1)) L)),
      denom ≠ 0 ∧
      (∀ i, (qP.coeff i).IsHomogeneous d) ∧
      MvPolynomial.C (algebraMap (Polynomial L) BaseField denom) * q =
        Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) qP := by
    have hcoeff_frac : ∀ u ∈ q.support, ∃ num den : Polynomial L, den ≠ 0 ∧
        algebraMap (Polynomial L) BaseField den * q.coeff u = algebraMap (Polynomial L) BaseField num := by
      intro u _
      obtain ⟨⟨num, den, hden⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) (q.coeff u)
      refine ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, ?_⟩
      rw [← hmk]
      exact IsLocalization.mk'_spec' BaseField num ⟨den, hden⟩
    choose num den hden_ne hden_eq using fun u : q.support => hcoeff_frac u.1 u.2
    let D : Polynomial L := ∏ u ∈ q.support.attach, den u
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden_ne u
    -- For each `u ∈ q.support`, `D * q.coeff u = algebraMap (D / den u * num u)`.
    let coeffP (u : q.support) : Polynomial L := (∏ v ∈ q.support.attach.erase u, den v) * num u
    have hcoeffP_eq : ∀ u : q.support,
        algebraMap (Polynomial L) BaseField D * q.coeff u.1 =
          algebraMap (Polynomial L) BaseField (coeffP u) := by
      intro u
      have hDsplit : D = (∏ v ∈ q.support.attach.erase u, den v) * den u :=
        (Finset.prod_erase_mul _ _ (Finset.mem_attach _ u)).symm
      rw [hDsplit, map_mul, mul_assoc, hden_eq u, ← map_mul]
    let qP : Polynomial (MvPolynomial (Fin (k + 1)) L) :=
      ∑ u ∈ q.support.attach,
        ∑ i ∈ (coeffP u).support, Polynomial.monomial i (MvPolynomial.monomial u.1 ((coeffP u).coeff i))
    refine ⟨D, qP, hD_ne, ?_, ?_⟩
    · intro i
      dsimp only [qP]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ => ?_
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      by_cases hji : j = i
      · subst hji; rw [Polynomial.coeff_monomial_same]
        have hud : u.1.degree = d := by
          by_contra hne
          exact MvPolynomial.mem_support_iff.mp u.2 (hq_hom.coeff_eq_zero hne)
        intro e he
        rw [MvPolynomial.coeff_monomial] at he
        split_ifs at he with h
        · subst h
          show (Finsupp.weight 1) u.1 = d
          rw [show (1 : Fin (k + 1) → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one]
          exact hud
        · exact (he rfl).elim
      · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hji)]
        exact MvPolynomial.isHomogeneous_zero (Fin (k + 1)) L d
    · -- Verify `C (ι D) * q = eval₂ (map ιLB) (C xB) qP`!
      dsimp only [qP]
      rw [← Polynomial.coe_eval₂RingHom, map_sum]
      conv_lhs => rw [← q.support_sum_monomial_coeff, Finset.mul_sum, ← Finset.sum_attach q.support]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sum, MvPolynomial.C_mul_monomial, hcoeffP_eq u]
      have hpoly_eq : algebraMap (Polynomial L) BaseField (coeffP u) =
          ∑ i ∈ (coeffP u).support, ιLB ((coeffP u).coeff i) * xB ^ i := by
        conv_lhs => rw [(coeffP u).as_sum_support_C_mul_X_pow]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow]; rfl
      rw [hpoly_eq, map_sum (MvPolynomial.monomial u.1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, MvPolynomial.map_monomial,
        ← MvPolynomial.C_pow, mul_comm (MvPolynomial.monomial u.1 _), MvPolynomial.C_mul_monomial, mul_comm]
  obtain ⟨denom, qP, hdenom_ne, hqP_hom, hqP_eq⟩ := hclear
  -- Let `R0 := L[c] ⧸ satInit A_L`. In `R0[X]`, `fR0 * qR0 = 0` where `fR0 = ∑ j, mk (X j) * X^j`!
  let mkR0 := Ideal.Quotient.mk (satInit A_L)
  let fR0 : Polynomial (MvPolynomial (Fin (k + 1)) L ⧸ satInit A_L) :=
    ∑ j : Fin (k + 1), Polynomial.monomial (j : ℕ) (mkR0 (MvPolynomial.X j))
  let qR0 : Polynomial (MvPolynomial (Fin (k + 1)) L ⧸ satInit A_L) := qP.map mkR0
  -- Show `fR0 * qR0 = 0` by checking that `LX * (C (ι denom) * q) ∈ (satInit A_L).map (map ιLB)`!
  have hprod_in : LX * (MvPolynomial.C (algebraMap (Polynomial L) BaseField denom) * q) ∈
      (satInit A_L).map (MvPolynomial.map ιLB) := by
    have h1 : LX * (MvPolynomial.C (algebraMap (Polynomial L) BaseField denom) * q) =
        MvPolynomial.C (algebraMap (Polynomial L) BaseField denom) * (LX * q) := by ring
    rw [h1]
    have h2 : LX * q ∈ (initIdeal A_L).map (MvPolynomial.map ιLB) := hinit_eq ▸ hLq_mem
    exact Ideal.mul_mem_left _ _ ((Ideal.map_mono (initIdeal_le_satInit A_L)) h2)
  -- Express `LX * eval₂ (map ιLB) (C xB) qP` as `eval₂ (map ιLB) (C xB) (fL * qP)`!
  let fL : Polynomial (MvPolynomial (Fin (k + 1)) L) :=
    ∑ j : Fin (k + 1), Polynomial.monomial (j : ℕ) (MvPolynomial.X j)
  have hfL_eval : Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) fL = LX := by
    dsimp only [fL, LX]
    rw [← Polynomial.coe_eval₂RingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, MvPolynomial.map_X, MvPolynomial.C_pow, mul_comm]
  have hfq_mem : Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) (fL * qP) ∈
      (satInit A_L).map (MvPolynomial.map ιLB) := by
    rw [Polynomial.eval₂_mul, hfL_eval, ← hqP_eq]; exact hprod_in
  -- Since `1, X, X^2, ...` are `L`-linearly independent in `BaseField`, EVERY `X`-coefficient of `fL * qP` lies in `satInit A_L`!
  have hcoeff_sat : ∀ i : ℕ, (fL * qP).coeff i ∈ satInit A_L := by
    intro i
    -- Use `L`-linear functional `ψ_i : BaseField →ₗ[L] L` extracting the `X^i`-coefficient on `Polynomial L ⊆ BaseField`!
    let ιPL : Polynomial L →ₗ[L] BaseField :=
      { toFun := algebraMap (Polynomial L) BaseField
        map_add' := fun a b => map_add _ a b
        map_smul' := fun c a => by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          rfl }
    have hιPL_inj : Function.Injective ιPL := IsFractionRing.injective (Polynomial L) BaseField
    let ePL : Polynomial L ≃ₗ[L] LinearMap.range ιPL := LinearEquiv.ofInjective ιPL hιPL_inj
    obtain ⟨compPL, hcompPL⟩ := Submodule.exists_isCompl (LinearMap.range ιPL)
    let ψi : BaseField →ₗ[L] L :=
      (Polynomial.lcoeff L i).comp (ePL.symm.toLinearMap.comp ((LinearMap.range ιPL).projectionOnto compPL hcompPL))
    have hψi_pow : ∀ j : ℕ, ψi (xB ^ j) = if j = i then 1 else 0 := by
      intro j
      have hxj : xB ^ j = ιPL (Polynomial.X ^ j) := by simp [ιPL, xB]
      have hmem : xB ^ j ∈ LinearMap.range ιPL := ⟨Polynomial.X ^ j, hxj.symm⟩
      dsimp only [ψi]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hcompPL ⟨_, hmem⟩]
      have heq : ePL.symm ⟨xB ^ j, hmem⟩ = Polynomial.X ^ j :=
        ePL.injective (by rw [ePL.apply_symm_apply]; exact Subtype.ext hxj)
      rw [LinearEquiv.coe_toLinearMap, heq, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      by_cases h : j = i
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    have hcoord_in : coord ψi (Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) (fL * qP)) ∈ satInit A_L := by
      let p := Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) (fL * qP)
      have hp_coord := (hmem_map_iff (satInit A_L) p).mp hfq_mem
      let S := p.support.biUnion fun u => (bB.repr (p.coeff u)).support
      have hlin : coord ψi p = ∑ α ∈ S, MvPolynomial.C (ψi (bB α)) *
          coord ((Finsupp.lapply α).comp bB.repr.toLinearMap) p := by
        ext u
        rw [hcoord_coeff, MvPolynomial.coeff_sum]
        by_cases hu : u ∈ p.support
        · have hsub : (bB.repr (p.coeff u)).support ⊆ S :=
            Finset.subset_biUnion_of_mem (fun v => (bB.repr (p.coeff v)).support) hu
          have hrep := bB.linearCombination_repr (p.coeff u)
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
          conv_lhs => rw [← hrep]
          rw [map_sum, Finset.sum_subset hsub (fun α _ hα => by rw [Finsupp.notMem_support_iff.mp hα, zero_smul, map_zero])]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_smul, smul_eq_mul, MvPolynomial.coeff_C_mul, hcoord_coeff, mul_comm]; rfl
        · rw [MvPolynomial.notMem_support_iff.mp hu, map_zero]
          symm
          refine Finset.sum_eq_zero fun α _ => ?_
          rw [MvPolynomial.coeff_C_mul, hcoord_coeff, MvPolynomial.notMem_support_iff.mp hu, map_zero, mul_zero]
      rw [hlin]
      exact Ideal.sum_mem _ fun α _ => Ideal.mul_mem_left _ _ (hp_coord α)
    have hcoord_eq : coord ψi (Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) (fL * qP)) =
        (fL * qP).coeff i := by
      ext u
      rw [hcoord_coeff, Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum, map_sum]
      by_cases hi : i < (fL * qP).natDegree + 1
      · rw [Finset.sum_eq_single i]
        · rw [← MvPolynomial.C_pow, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
            mul_comm (xB ^ i),
            show ιLB (((fL * qP).coeff i).coeff u) * xB ^ i = (((fL * qP).coeff i).coeff u) • (xB ^ i) by
              rw [Algebra.smul_def],
            map_smul, hψi_pow i, ite_eq_left rfl, smul_eq_mul, mul_one]
        · intro j _ hji
          rw [← MvPolynomial.C_pow, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
            mul_comm (xB ^ j),
            show ιLB (((fL * qP).coeff j).coeff u) * xB ^ j = (((fL * qP).coeff j).coeff u) • (xB ^ j) by
              rw [Algebra.smul_def],
            map_smul, hψi_pow j, ite_eq_right hji, smul_eq_mul, mul_zero]
        · intro hni; exact (hni (Finset.mem_range.mpr hi)).elim
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
        rw [← MvPolynomial.C_pow, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
          mul_comm (xB ^ j),
          show ιLB (((fL * qP).coeff j).coeff u) * xB ^ j = (((fL * qP).coeff j).coeff u) • (xB ^ j) by
            rw [Algebra.smul_def],
          map_smul, hψi_pow j, ite_eq_right hji, smul_eq_mul, mul_zero]
    rwa [hcoord_eq] at hcoord_in
  have hfR0_qR0 : fR0 * qR0 = 0 := by
    have hmap_f : fL.map mkR0 = fR0 := by
      dsimp only [fL, fR0]; rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun j _ => Polynomial.map_monomial mkR0
    rw [← hmap_f, ← Polynomial.map_mul]
    apply AddMonoidAlgebra.ext; ext i
    change ((fL * qP).map mkR0).coeff i = 0
    rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
    exact hcoeff_sat i
  -- By McCoy, `qR0 = 0` (otherwise some nonzero `r ∈ R0` satisfies `mkR0 (X j) * r = 0` for all `j`, contradicting saturation!).
  have hqR0_zero : qR0 = 0 := by
    by_contra hqR0_ne
    obtain ⟨r, hr_ne, hr_kill⟩ := mccoy_zero_divisor hqR0_ne hfR0_qR0
    obtain ⟨r0, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hr0_sat : r0 ∈ satInit A_L := by
      apply satInit_saturated_of_finite A_L
      intro j
      have hj := hr_kill (j : ℕ)
      have hf_coeff : fR0.coeff (j : ℕ) = mkR0 (MvPolynomial.X j) := by
        dsimp only [fR0]; rw [← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_single j]
        · simp [Polynomial.coeff_monomial]
        · intro l _ hlj
          have hne : (l : ℕ) ≠ (j : ℕ) := fun h => hlj (Fin.ext h)
          simp [Polynomial.coeff_monomial, hne]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hf_coeff, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hj
      exact hj
    exact hr_ne (Ideal.Quotient.eq_zero_iff_mem.mpr hr0_sat)
  -- Therefore every `qP.coeff i ∈ satInit A_L`, and since `qP.coeff i` is homogeneous of degree `d ≥ D1`,
  -- `qP.coeff i ∈ initIdeal A_L`, hence `C (ι denom) * q ∈ initIdeal A`, hence `q ∈ initIdeal A`!
  have hqP_init : ∀ i : ℕ, qP.coeff i ∈ initIdeal A_L := by
    intro i
    have hsat : qP.coeff i ∈ satInit A_L := by
      have hc := congrArg (fun p : Polynomial _ => p.coeff i) hqR0_zero
      rw [Polynomial.coeff_zero, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hc
      exact hc
    exact (hD1 d hd (qP.coeff i) (hqP_hom i)).mp hsat
  have hDq_in : MvPolynomial.C (algebraMap (Polynomial L) BaseField denom) * q ∈ initIdeal A := by
    rw [hqP_eq, hinit_eq, Polynomial.eval₂_eq_sum_range]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hqP_init i))
  have hden_ne : algebraMap (Polynomial L) BaseField denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hdenom_ne
  have hq_eq : q = MvPolynomial.C (algebraMap (Polynomial L) BaseField denom)⁻¹ *
      (MvPolynomial.C (algebraMap (Polynomial L) BaseField denom) * q) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hden_ne, map_one, one_mul]
  rw [hq_eq]
  exact Ideal.mul_mem_left _ _ hDq_in

/-- **Second Linear Cut (`L_{t2}`) via Associated Primes + Vandermonde:**
For any ideal `J ⊆ BaseField[c_0, ..., c_k]`, there exist `t2 : BaseField` and `D1 : ℕ`
such that `L_{t2} = ∑ j, C (t2^j) * X j` is a non-zerodivisor on homogeneous polynomials
of degree `≥ D1` modulo `initIdeal J`. -/
lemma exists_t2_nzd_Lt (k : ℕ) (J : Ideal (MvPolynomial (Fin (k + 1)) BaseField)) :
    ∃ (t2 : BaseField) (D1 : ℕ), ∀ d ≥ D1, ∀ q : MvPolynomial (Fin (k + 1)) BaseField, q.IsHomogeneous d →
      (∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j) * q ∈ initIdeal J →
      q ∈ initIdeal J := by
  classical
  obtain ⟨D1, hD1⟩ := exists_satInit_eq_initIdeal J
  let R := MvPolynomial (Fin (k + 1)) BaseField
  let M := R ⧸ satInit J
  have hfin_ass : (associatedPrimes R M).Finite := associatedPrimes.finite R M
  let Ass : Finset (Ideal R) := hfin_ass.toFinset
  let Lt (t : BaseField) : R := ∑ j : Fin (k + 1), MvPolynomial.C (t ^ (j : ℕ)) * MvPolynomial.X j
  -- No associated prime `P ∈ Ass` contains all `X j` (otherwise its witness `x ∈ M` is killed by all `X j`,
  -- contradicting `satInit_saturated_of_finite`)!
  have hnot_all_X : ∀ P ∈ Ass, ∃ j : Fin (k + 1), MvPolynomial.X j ∉ P := by
    intro P hP
    have hPass : P ∈ associatedPrimes R M := hfin_ass.mem_toFinset.mp hP
    obtain ⟨hPprime, x, hx_ann⟩ := hPass
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    by_contra! hall
    have hr_sat : r ∈ satInit J := by
      have hex_pow : ∀ j : Fin (k + 1), ∃ e : ℕ, MvPolynomial.X j ^ e * r ∈ satInit J := by
        intro j
        have hj : MvPolynomial.X j ∈ ((⊥ : Submodule R M).colon {Ideal.Quotient.mk (satInit J) r}).radical :=
          hx_ann ▸ hall j
        obtain ⟨e, he⟩ := hj
        refine ⟨e, ?_⟩
        have h0 : ((MvPolynomial.X j : R) ^ e) • Ideal.Quotient.mk (satInit J) r = 0 := by
          simpa [Submodule.mem_colon_singleton] using he
        change Ideal.Quotient.mk (satInit J) (MvPolynomial.X j ^ e * r) = 0 at h0
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      choose e he using hex_pow
      exact satInit_of_pow_mem J (∑ j : Fin (k + 1), e j) r e rfl he
    have hx0 : Ideal.Quotient.mk (satInit J) r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr_sat
    have htop : P = ⊤ := by
      rw [hx_ann, hx0]
      ext a
      simp only [Submodule.mem_top, iff_true]
      exact ⟨1, by simp [Submodule.mem_colon_singleton]⟩
    exact hPprime.ne_top htop
  -- For each `P ∈ Ass`, at most `k` values of `t : BaseField` satisfy `Lt t ∈ P` (Vandermonde!).
  have hbad_fin : ∀ P ∈ Ass, { t : BaseField | Lt t ∈ P }.Finite := by
    intro P hP
    obtain ⟨j0, hj0⟩ := hnot_all_X P hP
    by_contra hinf
    have hinf_t : Infinite { t : BaseField | Lt t ∈ P } := Set.infinite_coe_iff.mpr hinf
    obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq { t : BaseField | Lt t ∈ P } (k + 1)
    let e := S.equivFinOfCardEq hScard
    let v : Fin (k + 1) → BaseField := fun i => (e.symm i).1.1
    have hv_inj : Function.Injective v := fun i1 i2 h => by
      apply e.symm.injective; exact Subtype.ext (Subtype.ext h)
    let V : Matrix (Fin (k + 1)) (Fin (k + 1)) BaseField := Matrix.vandermonde v
    have hdet_ne : V.det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff).mpr hv_inj
    -- `V *ᵥ X = fun i => Lt (v i)` (entries in `P`), so `V⁻¹ *ᵥ (V *ᵥ X) = X` has every entry in `P`!
    let Vinv := V⁻¹
    have hmul : Vinv * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdet_ne)
    have hj0_mem : MvPolynomial.X j0 ∈ P := by
      have hlin : MvPolynomial.X j0 = ∑ i : Fin (k + 1), MvPolynomial.C (Vinv j0 i) * Lt (v i) := by
        simp_rw [Lt, Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single j0]
        · have h1 : ∑ i : Fin (k + 1), MvPolynomial.C (Vinv j0 i) * (MvPolynomial.C (v i ^ (j0 : ℕ)) * MvPolynomial.X j0) =
              MvPolynomial.C ((Vinv * V) j0 j0) * MvPolynomial.X j0 := by
            rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc, ← map_mul]; rfl
          rw [h1, hmul, Matrix.one_apply_eq, map_one, one_mul]
        · intro l _ hlj0
          have h0 : ∑ i : Fin (k + 1), MvPolynomial.C (Vinv j0 i) * (MvPolynomial.C (v i ^ (l : ℕ)) * MvPolynomial.X l) =
              MvPolynomial.C ((Vinv * V) j0 l) * MvPolynomial.X l := by
            rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc, ← map_mul]; rfl
          rw [h0, hmul, Matrix.one_apply_ne (Ne.symm hlj0), map_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ j0)).elim
      rw [hlin]
      exact Ideal.sum_mem P fun i _ => Ideal.mul_mem_left P _ (e.symm i).1.2
    exact hj0 hj0_mem
  have hbad_union_fin : (⋃ P ∈ Ass, { t : BaseField | Lt t ∈ P }).Finite :=
    Ass.finite_toSet.biUnion fun P hP => hbad_fin P hP
  have hInf_B : Infinite BaseField :=
    Infinite.of_injective (algebraMap L BaseField)
      ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
  obtain ⟨t2, ht2⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff hbad_union_fin)
  have ht2_not : ∀ P ∈ associatedPrimes R M, Lt t2 ∉ P := by
    intro P hP hmem
    exact ht2.2 (Set.mem_biUnion (hfin_ass.mem_toFinset.mpr hP) hmem)
  refine ⟨t2, D1, fun d hd q hq_hom hLq => ?_⟩
  have hsat : q ∈ satInit J := by
    by_contra hq_not
    have hzd : Lt t2 ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      refine ⟨Ideal.Quotient.mk (satInit J) q, mt Ideal.Quotient.eq_zero_iff_mem.mp hq_not, ?_⟩
      change Ideal.Quotient.mk (satInit J) (Lt t2 * q) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (initIdeal_le_satInit J hLq)
    obtain ⟨P, hP, hmem⟩ := Set.mem_iUnion₂.mp hzd
    exact ht2_not P hP hmem
  exact (hD1 d hd q hq_hom).mp hsat

/-! ### 2. 1D and 2D Polynomial-Family Incidence Bounds -/

/-- Any proper ideal of `MvPolynomial σ F` with affine Hilbert polynomial of degree `≤ 1`
has `1 ≤ affineDegree I`. -/
lemma one_le_affineDegree_of_natDegree_le_one {F σ : Type*} [Field F] [Finite σ]
    {I : Ideal (MvPolynomial σ F)} (hI : I ≠ ⊤)
    (hdeg : (MvPolynomial.affineHilbertPolynomial I).natDegree ≤ 1) :
    (1 : ℚ) ≤ MvPolynomial.affineDegree I := by
  set P := MvPolynomial.affineHilbertPolynomial I
  rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hdpos
  · have hfin : Module.Finite F (MvPolynomial σ F ⧸ I) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd0
    rw [MvPolynomial.affineDegree_eq_finrank]
    have : Nontrivial (MvPolynomial σ F ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
    exact_mod_cast Module.finrank_pos (R := F) (M := MvPolynomial σ F ⧸ I)
  · have hd1 : P.natDegree = 1 := by omega
    obtain ⟨N, hN⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial I
    have h1 := hN N le_rfl
    have h2 := hN (N + 1) (Nat.le_succ N)
    -- `P(X) = c1 * X + c0`, so `P(N + 1) - P(N) = c1 = affineDegree I` is a positive integer!
    have hlin : ∀ x : ℚ, P.eval x = P.coeff 0 + P.coeff 1 * x := by
      intro x
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow, hd1]
      rw [Finset.sum_range_succ, Finset.sum_range_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, pow_zero, pow_one,
        Polynomial.eval_one, Polynomial.eval_X, mul_one]
    have hdiff : P.coeff 1 = (MvPolynomial.affineHilbertFunction I (N + 1) : ℚ) -
        (MvPolynomial.affineHilbertFunction I N : ℚ) := by
      have e1 := hlin (N : ℚ); rw [h1] at e1
      have e2 := hlin ((N + 1 : ℕ) : ℚ); rw [h2, Nat.cast_add, Nat.cast_one] at e2
      linarith
    have hpos : 0 < P.coeff 1 := by
      have := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hI
      rwa [Polynomial.leadingCoeff, hd1] at this
    have hnat_lt : MvPolynomial.affineHilbertFunction I N < MvPolynomial.affineHilbertFunction I (N + 1) := by
      have : (MvPolynomial.affineHilbertFunction I N : ℚ) < (MvPolynomial.affineHilbertFunction I (N + 1) : ℚ) := by linarith
      exact_mod_cast this
    have hge1 : (1 : ℚ) ≤ P.coeff 1 := by
      rw [hdiff]
      have : (MvPolynomial.affineHilbertFunction I N + 1 : ℕ) ≤ MvPolynomial.affineHilbertFunction I (N + 1) := hnat_lt
      have : (MvPolynomial.affineHilbertFunction I N : ℚ) + 1 ≤ (MvPolynomial.affineHilbertFunction I (N + 1) : ℚ) := by
        exact_mod_cast this
      linarith
    rw [MvPolynomial.affineDegree, hd1, Nat.factorial_one, Nat.cast_one, one_mul, Polynomial.leadingCoeff, hd1]
    exact hge1

open scoped Classical in
/-- Elementary double-counting incidence bound for polynomial families at `T7000 = 178827`, `k ≤ b7000 + 4527`:
if every nontrivial evaluation fiber `{γ ∈ Γ : (g γ).eval x = a}` has size `≤ B`, then `|Γ| ≤ 1 + 2 * B`. -/
lemma family_incidence_boundS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_hi : k ≤ b7000 + 4527)
    {Γ0 : Finset α} (hsub : Γ0 ⊆ Γ) {B : ℚ} (hB0 : 0 ≤ B)
    (hfiber : ∀ (x a : L), (∃ γ0 ∈ Γ0, (liftPoly (F.scalar γ0)).eval x ≠ a) →
      ((Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval x = a).card : ℚ) ≤ B) :
    (Γ0.card : ℚ) ≤ 1 + 2 * B := by
  by_cases hempty : Γ0 = ∅
  · simp [hempty]; linarith
  obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  let I0 : Finset I := Finset.univ.filter fun i => (F.scalar γ0).eval (node i) = w i
  have hI0_ge : T7000 ≤ I0.card := F.hits γ0 (hsub hγ0)
  let J0 : Finset I := Finset.univ \ I0
  have hJ0_le : J0.card ≤ n7000 - T7000 := by
    have hcard_I : (Finset.univ : Finset I).card = n7000 := by
      rw [Finset.card_univ, ProximityPrize.Benchmark.IRSProfile.card_index]
    rw [Finset.card_sdiff, Finset.inter_univ, hcard_I]; omega
  let Γ1 := Γ0.erase γ0
  have hΓ1_card : Γ1.card + 1 = Γ0.card := Finset.card_erase_add_one hγ0
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    rw [liftPoly, Polynomial.natDegree_map]; exact F.deg_le γ hγ
  have hγ_hits_J0 : ∀ γ ∈ Γ1,
      T7000 - k ≤ (J0.filter fun i => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (w i)).card := by
    intro γ hγ
    have hγ0_ne : γ ≠ γ0 := Finset.ne_of_mem_erase hγ
    have hγ_mem : γ ∈ Γ := hsub (Finset.mem_of_mem_erase hγ)
    let Sγ : Finset I := Finset.univ.filter fun i => (F.scalar γ).eval (node i) = w i
    have hSγ_ge : T7000 ≤ Sγ.card := F.hits γ hγ_mem
    have hdiff_ne : liftPoly (F.scalar γ) - liftPoly (F.scalar γ0) ≠ 0 := by
      intro h0
      have heq : liftPoly (F.scalar γ) = liftPoly (F.scalar γ0) := sub_eq_zero.mp h0
      have hsc : F.scalar γ = F.scalar γ0 :=
        Polynomial.map_injective (algebraMap K L) (RingHom.injective _) heq
      exact hγ0_ne (F.distinct hγ_mem (hsub hγ0) hsc)
    have hinter_le : (Sγ ∩ I0).card ≤ k := by
      have hsub_roots : (Sγ ∩ I0).image nodeL ⊆ (liftPoly (F.scalar γ) - liftPoly (F.scalar γ0)).roots.toFinset := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_inter] at hi
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot, Polynomial.eval_sub,
          nodeL, liftPoly, Polynomial.eval_map_apply, (Finset.mem_filter.mp hi.1).2,
          liftPoly, Polynomial.eval_map_apply, (Finset.mem_filter.mp hi.2).2, sub_self]
      have hnode_inj : Function.Injective nodeL := fun i1 i2 h =>
        ProximityPrize.Benchmark.IRSProfile.domain.injective ((RingHom.injective (algebraMap K L)) h)
      have hc1 := Finset.card_le_card hsub_roots
      rw [Finset.card_image_of_injective _ hnode_inj] at hc1
      have hc2 := (Multiset.toFinset_card_le (liftPoly (F.scalar γ) - liftPoly (F.scalar γ0)).roots).trans
        (Polynomial.card_roots' (liftPoly (F.scalar γ) - liftPoly (F.scalar γ0)))
      have hc3 : (liftPoly (F.scalar γ) - liftPoly (F.scalar γ0)).natDegree ≤ k :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg_le γ hγ_mem) (hdeg_le γ0 (hsub hγ0)))
      omega
    have hsub_J0 : Sγ \ I0 ⊆ J0.filter fun i => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (w i) := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi.2⟩, ?_⟩
      rw [nodeL, liftPoly, Polynomial.eval_map_apply, (Finset.mem_filter.mp hi.1).2]
    have hc_sdiff : Sγ.card - (Sγ ∩ I0).card ≤ (Sγ \ I0).card := by
      have := Finset.card_sdiff_add_card_inter Sγ I0; omega
    exact le_trans (by omega) (hc_sdiff.trans (Finset.card_le_card hsub_J0))
  have hdouble : ((Γ1.card * (T7000 - k) : ℕ) : ℚ) ≤ (J0.card : ℚ) * B := by
    have hsum_nat : Γ1.card * (T7000 - k) ≤
        ∑ i ∈ J0, (Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (w i)).card := by
      calc Γ1.card * (T7000 - k)
          = ∑ _γ ∈ Γ1, (T7000 - k) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ γ ∈ Γ1, (J0.filter fun i => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (w i)).card :=
            Finset.sum_le_sum fun γ hγ => hγ_hits_J0 γ hγ
        _ = ∑ i ∈ J0, (Γ1.filter fun γ => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (w i)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ ≤ ∑ i ∈ J0, (Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (w i)).card :=
            Finset.sum_le_sum fun i _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have hsum_q : ((Γ1.card * (T7000 - k) : ℕ) : ℚ) ≤
        ∑ i ∈ J0, ((Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (w i)).card : ℚ) := by
      exact_mod_cast hsum_nat
    refine hsum_q.trans ?_
    calc ∑ i ∈ J0, ((Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (w i)).card : ℚ)
        ≤ ∑ _i ∈ J0, B := by
          refine Finset.sum_le_sum fun i hi => hfiber (nodeL i) (algebraMap K L (w i)) ?_
          refine ⟨γ0, hγ0, fun heq => ?_⟩
          have hi_not : i ∉ I0 := (Finset.mem_sdiff.mp hi).2
          have hhit : (F.scalar γ0).eval (node i) = w i := by
            apply RingHom.injective (algebraMap K L)
            rw [← Polynomial.eval_map_apply]; exact heq
          exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hhit⟩)
      _ = (J0.card : ℚ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  have hn_val : n7000 = 262144 := rfl
  have hT_val : T7000 = 178827 := rfl
  have hb_val : b7000 = 131071 := rfl
  have hgap : (J0.card : ℚ) ≤ 2 * ((T7000 - k : ℕ) : ℚ) := by
    have : J0.card ≤ 2 * (T7000 - k) := by omega
    exact_mod_cast this
  have hpos : (0 : ℚ) < ((T7000 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T7000 - k by omega)
  have hΓ1_le : (Γ1.card : ℚ) ≤ 2 * B := by
    have h1 : (Γ1.card : ℚ) * ((T7000 - k : ℕ) : ℚ) ≤ 2 * B * ((T7000 - k : ℕ) : ℚ) := by
      have hcast : ((Γ1.card * (T7000 - k) : ℕ) : ℚ) = (Γ1.card : ℚ) * ((T7000 - k : ℕ) : ℚ) := by push_cast; rfl
      rw [← hcast]
      have hJB : (J0.card : ℚ) * B ≤ 2 * B * ((T7000 - k : ℕ) : ℚ) := by
        calc (J0.card : ℚ) * B ≤ (2 * ((T7000 - k : ℕ) : ℚ)) * B := mul_le_mul_of_nonneg_right hgap hB0
          _ = 2 * B * ((T7000 - k : ℕ) : ℚ) := by ring
      exact hdouble.trans hJB
    exact le_of_mul_le_mul_right h1 hpos
  have hΓ0_eq : (Γ0.card : ℚ) = (Γ1.card : ℚ) + 1 := by exact_mod_cast hΓ1_card.symm
  linarith

open scoped Classical in
lemma family_incidence_bound {u del} (M : P1.ModelAt 35561 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hhi : M.overhead ≤ 4527)
    {Γ0 : Finset K} (hsub : Γ0 ⊆ Γ) {B : ℚ} (hB0 : 0 ≤ B)
    (hfiber : ∀ (x a : L), (∃ γ0 ∈ Γ0, (liftPoly (F.scalar γ0)).eval x ≠ a) →
      ((Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval x = a).card : ℚ) ≤ B) :
    (Γ0.card : ℚ) ≤ 1 + 2 * B :=
  family_incidence_boundS (ScalarFam.ofModel M F) (by omega) hsub hB0 hfiber

def coeffPointS {α : Type*} {k0 : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k0 w Γ) (k : ℕ) (γ : α) : Fin (k + 1) → BaseField :=
  fun j => algebraMap L BaseField ((liftPoly (F.scalar γ)).coeff (j : ℕ))

lemma eval_fixedCoefficientEvaluation_coeffPointS {α : Type*} {k0 : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k0 w Γ) (γ : α) {k : ℕ} (hdeg : (liftPoly (F.scalar γ)).natDegree ≤ k)
    (x a : L) :
    MvPolynomial.eval (coeffPointS F k γ)
      (MvPolynomial.fixedCoefficientEvaluation (k + 1) (algebraMap L BaseField x) (algebraMap L BaseField a)) =
      algebraMap L BaseField ((liftPoly (F.scalar γ)).eval x - a) := by
  unfold MvPolynomial.fixedCoefficientEvaluation coeffPointS
  rw [map_sub, map_sum, MvPolynomial.eval_C, map_sub]
  congr 1
  have hev := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (x := x)
  rw [hev, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_mul, map_pow, mul_comm]

def coeffPoint {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (k : ℕ) (γ : K) : Fin (k + 1) → BaseField :=
  fun j => algebraMap L BaseField ((liftPoly (F.scalar γ)).coeff (j : ℕ))

lemma eval_fixedCoefficientEvaluation_coeffPoint {u del} (M : P1.ModelAt 35561 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (γ : K) {k : ℕ} (hdeg : (liftPoly (F.scalar γ)).natDegree ≤ k)
    (x a : L) :
    MvPolynomial.eval (coeffPoint M F k γ)
      (MvPolynomial.fixedCoefficientEvaluation (k + 1) (algebraMap L BaseField x) (algebraMap L BaseField a)) =
      algebraMap L BaseField ((liftPoly (F.scalar γ)).eval x - a) :=
  eval_fixedCoefficientEvaluation_coeffPointS (ScalarFam.ofModel M F) γ hdeg x a

lemma curve_family_countS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_hi : k ≤ b7000 + 4527)
    {A : Ideal (MvPolynomial (Fin (k + 1)) BaseField)}
    (hA : A.IsPrime) (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree ≤ 1)
    {Γ0 : Finset α} (hsub : Γ0 ⊆ Γ)
    (honA : ∀ γ ∈ Γ0, coeffPointS F k γ ∈ MvPolynomial.zeroLocus BaseField A) :
    (Γ0.card : ℚ) ≤ 3 * MvPolynomial.affineDegree A := by
  classical
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    rw [liftPoly, Polynomial.natDegree_map]; exact F.deg_le γ hγ
  have hinj : Set.InjOn (coeffPointS F k) (Γ : Set α) := by
    intro γ1 h1 γ2 h2 heq
    have hpoly : liftPoly (F.scalar γ1) = liftPoly (F.scalar γ2) := by
      apply AddMonoidAlgebra.ext; ext j
      by_cases hj : j ≤ k
      · have hc := congrFun heq ⟨j, Nat.lt_succ_of_le hj⟩
        exact RingHom.injective (algebraMap L BaseField) hc
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_le γ1 h1) (not_le.mp hj)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_le γ2 h2) (not_le.mp hj))]
    have hsc : F.scalar γ1 = F.scalar γ2 :=
      Polynomial.map_injective (algebraMap K L) (RingHom.injective _) hpoly
    exact F.distinct h1 h2 hsc
  rcases Nat.eq_zero_or_pos (MvPolynomial.affineHilbertPolynomial A).natDegree with hd0 | hdpos
  · obtain ⟨hfin, hcard⟩ := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree (K := BaseField) A hd0
    have hsub_z : (Γ0.image (coeffPointS F k) : Set _) ⊆ MvPolynomial.zeroLocus BaseField A := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨γ, hγ, rfl⟩ := hx
      exact honA γ hγ
    have hc := Set.ncard_le_ncard hsub_z hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn (hinj.mono hsub)] at hc
    have hq : (Γ0.card : ℚ) ≤ MvPolynomial.affineDegree A := (Nat.cast_le.mpr hc).trans hcard
    have hnonneg := MvPolynomial.affineDegree_nonneg A
    linarith
  · have hd1 : (MvPolynomial.affineHilbertPolynomial A).natDegree = 1 := by omega
    have h1_le : (1 : ℚ) ≤ MvPolynomial.affineDegree A :=
      one_le_affineDegree_of_natDegree_le_one hA.ne_top hdim
    have hinc := family_incidence_boundS F hk_hi hsub (MvPolynomial.affineDegree_nonneg A) fun x a ⟨γ0, hγ0, hne⟩ => by
      let cut := MvPolynomial.fixedCoefficientEvaluation (k + 1) (algebraMap L BaseField x) (algebraMap L BaseField a)
      have hcut_not : cut ∉ A := fun hmem => by
        have h0 := honA γ0 hγ0 cut hmem
        change MvPolynomial.eval (coeffPointS F k γ0) cut = 0 at h0
        rw [eval_fixedCoefficientEvaluation_coeffPointS F γ0 (hdeg_le γ0 (hsub hγ0)) x a] at h0
        exact hne (sub_eq_zero.mp ((map_eq_zero_iff _ (RingHom.injective (algebraMap L BaseField))).mp h0))
      let J := A ⊔ Ideal.span {cut}
      have hcut_deg : cut.totalDegree ≤ 1 := MvPolynomial.totalDegree_fixedCoefficientEvaluation_le _ _ _
      obtain ⟨hJ1, hJ2⟩ :=
        MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hA hcut_not hcut_deg
      change (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ (MvPolynomial.affineHilbertPolynomial A).natDegree - 1 at hJ1
      have hJ0 : (MvPolynomial.affineHilbertPolynomial J).natDegree = 0 := by omega
      have hJdeg : MvPolynomial.affineDegree J ≤ MvPolynomial.affineDegree A := by
        rw [MvPolynomial.affineDegree, MvPolynomial.affineDegree, hJ0, hd1, Nat.factorial_zero,
          Nat.factorial_one, Nat.cast_one, one_mul, one_mul, Polynomial.leadingCoeff, Polynomial.leadingCoeff,
          hJ0, hd1]
        rw [hd1, Polynomial.leadingCoeff, hd1] at hJ2
        simpa [J, cut] using hJ2
      obtain ⟨hfin, hcard⟩ := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree (K := BaseField) J hJ0
      let H := Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval x = a
      have hsub_z : (H.image (coeffPointS F k) : Set _) ⊆ MvPolynomial.zeroLocus BaseField J := by
        intro pt hpt
        rw [Finset.mem_coe, Finset.mem_image] at hpt
        obtain ⟨γ, hγ, rfl⟩ := hpt
        obtain ⟨hγ0', hev⟩ := Finset.mem_filter.mp hγ
        rw [MvPolynomial.mem_zeroLocus_sup_span_singleton_iff]
        refine ⟨honA γ hγ0', ?_⟩
        change MvPolynomial.eval (coeffPointS F k γ) cut = 0
        rw [eval_fixedCoefficientEvaluation_coeffPointS F γ (hdeg_le γ (hsub hγ0')) x a, hev, sub_self, map_zero]
      have hc := Set.ncard_le_ncard hsub_z hfin
      rw [Set.ncard_coe_finset, Finset.card_image_of_injOn (hinj.mono ((Finset.filter_subset _ _).trans hsub))] at hc
      exact (Nat.cast_le.mpr hc).trans (hcard.trans hJdeg)
    linarith

lemma curve_family_count {u del} (M : P1.ModelAt 35561 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hhi : M.overhead ≤ 4527)
    {A : Ideal (MvPolynomial (Fin (b7000 + M.overhead.toNat + 1)) BaseField)}
    (hA : A.IsPrime) (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree ≤ 1)
    {Γ0 : Finset K} (hsub : Γ0 ⊆ Γ)
    (honA : ∀ γ ∈ Γ0, coeffPoint M F (b7000 + M.overhead.toNat) γ ∈ MvPolynomial.zeroLocus BaseField A) :
    (Γ0.card : ℚ) ≤ 3 * MvPolynomial.affineDegree A :=
  curve_family_countS (ScalarFam.ofModel M F) (by omega) hA hdim hsub honA

lemma surface_family_countS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_hi : k ≤ b7000 + 4527)
    {A : Ideal (MvPolynomial (Fin (k + 1)) BaseField)}
    (hA : A.IsPrime) (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 2)
    {Γ0 : Finset α} (hsub : Γ0 ⊆ Γ)
    (honA : ∀ γ ∈ Γ0, coeffPointS F k γ ∈ MvPolynomial.zeroLocus BaseField A) :
    (Γ0.card : ℚ) ≤ 1 + 6 * MvPolynomial.affineDegree A := by
  classical
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    rw [liftPoly, Polynomial.natDegree_map]; exact F.deg_le γ hγ
  have hinc := family_incidence_boundS F hk_hi hsub (by linarith [MvPolynomial.affineDegree_nonneg A])
    (B := 3 * MvPolynomial.affineDegree A) fun x a ⟨γ0, hγ0, hne⟩ => by
    let cut := MvPolynomial.fixedCoefficientEvaluation (k + 1) (algebraMap L BaseField x) (algebraMap L BaseField a)
    have hcut_not : cut ∉ A := fun hmem => by
      have h0 := honA γ0 hγ0 cut hmem
      change MvPolynomial.eval (coeffPointS F k γ0) cut = 0 at h0
      rw [eval_fixedCoefficientEvaluation_coeffPointS F γ0 (hdeg_le γ0 (hsub hγ0)) x a] at h0
      exact hne (sub_eq_zero.mp ((map_eq_zero_iff _ (RingHom.injective (algebraMap L BaseField))).mp h0))
    let J := A ⊔ Ideal.span {cut}
    have hcut_deg : cut.totalDegree ≤ 1 := MvPolynomial.totalDegree_fixedCoefficientEvaluation_le _ _ _
    let H := Γ0.filter fun γ => (liftPoly (F.scalar γ)).eval x = a
    let Ts := J.minimalPrimesFinset
    have hcov : H ⊆ Ts.biUnion fun B => H.filter fun γ => coeffPointS F k γ ∈ MvPolynomial.zeroLocus BaseField B := by
      intro γ hγ
      obtain ⟨hγ0', hev⟩ := Finset.mem_filter.mp hγ
      have hzero : coeffPointS F k γ ∈ MvPolynomial.zeroLocus BaseField J := by
        rw [MvPolynomial.mem_zeroLocus_sup_span_singleton_iff]
        refine ⟨honA γ hγ0', ?_⟩
        change MvPolynomial.eval (coeffPointS F k γ) cut = 0
        rw [eval_fixedCoefficientEvaluation_coeffPointS F γ (hdeg_le γ (hsub hγ0')) x a, hev, sub_self, map_zero]
      obtain ⟨B, hB, hxB⟩ := MvPolynomial.exists_retainedMinimalPrime_of_mem_zeroLocus J 1 _ hzero (by simp)
      exact Finset.mem_biUnion.mpr ⟨B, Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hB).1,
        Finset.mem_filter.mpr ⟨hγ, hxB⟩⟩
    have hcard_le : (H.card : ℚ) ≤
        ∑ B ∈ Ts, ((H.filter fun γ => coeffPointS F k γ ∈ MvPolynomial.zeroLocus BaseField B).card : ℚ) := by
      have hnat := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    refine hcard_le.trans ?_
    calc ∑ B ∈ Ts, ((H.filter fun γ => coeffPointS F k γ ∈ MvPolynomial.zeroLocus BaseField B).card : ℚ)
        ≤ ∑ B ∈ Ts, 3 * MvPolynomial.affineDegree B := by
          refine Finset.sum_le_sum fun B hB => ?_
          have hBm : J.IsMinimalPrime B := Ideal.mem_minimalPrimesFinset.mp hB
          have hdB := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hcut_not hBm
          exact curve_family_countS F hk_hi hBm.isPrime (by omega)
            ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
            fun γ hγ => (Finset.mem_filter.mp hγ).2
      _ = 3 * ∑ B ∈ Ts, MvPolynomial.affineDegree B := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * MvPolynomial.affineDegree A := by
          have hsum := MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le hcut_not hcut_deg
          simpa using mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℚ) ≤ 3)
  linarith

lemma surface_family_count {u del} (M : P1.ModelAt 35561 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hhi : M.overhead ≤ 4527)
    {A : Ideal (MvPolynomial (Fin (b7000 + M.overhead.toNat + 1)) BaseField)}
    (hA : A.IsPrime) (hdim : (MvPolynomial.affineHilbertPolynomial A).natDegree = 2)
    {Γ0 : Finset K} (hsub : Γ0 ⊆ Γ)
    (honA : ∀ γ ∈ Γ0, coeffPoint M F (b7000 + M.overhead.toNat) γ ∈ MvPolynomial.zeroLocus BaseField A) :
    (Γ0.card : ℚ) ≤ 1 + 6 * MvPolynomial.affineDegree A :=
  surface_family_countS (ScalarFam.ofModel M F) (by omega) hA hdim hsub honA

/-! ### 3. Differential-Invariant Trajectories, Char-`p` Transcendence, and Static Positive-`E` Surface Bound -/

/-- Embedding `L[Y, Z, E, X] →+* Poly4` (`0 ↦ Y, 1 ↦ Z, 2 ↦ E, 3 ↦ C xB`). -/
def embedL4 : MvPolynomial (Fin 4) L →+* Poly4 :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L BaseField))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
      MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)]

lemma isZFree_embedL4 (R0 : MvPolynomial (Fin 4) L) : IsZFree (embedL4 R0) := by
  induction R0 using MvPolynomial.induction_on with
  | C c => simpa [embedL4] using isZFree_C (algebraMap L BaseField c)
  | add p q hp hq => rw [map_add]; exact isZFree_add hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine isZFree_mul hp ?_
    fin_cases i
    · intro m hm; rw [embedL4, MvPolynomial.eval₂Hom_X'] at hm
      change m ∈ (MvPolynomial.X 0 : Poly4).support at hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    · intro m hm; rw [embedL4, MvPolynomial.eval₂Hom_X'] at hm
      change m ∈ (MvPolynomial.X 1 : Poly4).support at hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    · intro m hm; rw [embedL4, MvPolynomial.eval₂Hom_X'] at hm
      change m ∈ (MvPolynomial.X 2 : Poly4).support at hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    · rw [embedL4, MvPolynomial.eval₂Hom_X']; exact isZFree_C _

/-- Weighted `X`-degree `< M` at degree cap `k` for a `z`-free polynomial `R ∈ Poly4`. -/
def TrueWeightLT (R : Poly4) (k M : ℕ) : Prop :=
  ∃ (R0 : MvPolynomial (Fin 4) L) (c : BaseField),
    c ≠ 0 ∧ R = MvPolynomial.C c * embedL4 R0 ∧
    ∀ m ∈ R0.support, m 3 + k * m 0 + (k - 1) * m 1 + (k - 2) * m 2 < M

/-- Cleared Taylor evaluation cut at base-field parameter `t : BaseField` and target `a : BaseField`. -/
def taylorCutB (h : ℕ) (R : Poly4) (k : ℕ) (t a : BaseField) : Poly4 :=
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let dx : BaseField := t - xB
  (∑ r ∈ Finset.range (k + 1),
      MvPolynomial.C (dx ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv h R k r) -
    MvPolynomial.C a * sepH h R ^ (2 * (k - h) - 1)

lemma isZFree_taylorCutB (h : ℕ) {R : Poly4} (hRZ : IsZFree R) (k : ℕ) (t a : BaseField) :
    IsZFree (taylorCutB h R k t a) := by
  unfold taylorCutB
  refine isZFree_sub ?_ (isZFree_mul (isZFree_C _) (isZFree_pow (isZFree_sepH h hRZ) _))
  intro m hm
  have hmem : ∀ s : Finset ℕ, ∀ f : ℕ → Poly4, (∀ r ∈ s, IsZFree (f r)) → IsZFree (∑ r ∈ s, f r) := by
    intro s f hf; classical
    induction s using Finset.induction_on with
    | empty => simpa using isZFree_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isZFree_add (hf a (Finset.mem_insert_self a s)) (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))
  exact hmem _ _ (fun r _ => isZFree_mul (isZFree_C _) (isZFree_clearedDeriv h hRZ k r)) m hm

lemma hasCap4_taylorCutB {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hR : HasCap4 R (P, 0)) (k : ℕ) (hk : 3 ≤ k) (t a : BaseField) :
    HasCap4 (taylorCutB h R k t a) (scaleClass4 (2 * k) (P, 0)) := by
  unfold taylorCutB
  refine hasCap4_sub ?_ ?_
  · refine hasCap4_sum _ _ fun r hr => ?_
    exact hasCap4_C_mul _ (hasCap4_clearedDeriv hCh h hh hact hR k r hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
  · have hsep : HasCap4 (sepH h R) (P, 0) := by
      rcases P with ⟨d, t0, u0, w0⟩
      rcases hh with rfl | rfl
      · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (hasCap4_sepH_1 hR)
      · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hR)
    have hp := hasCap4_pow hsep (2 * (k - h) - 1)
    have hle : leClass4 (scaleClass4 (2 * (k - h) - 1) (P, 0)) (scaleClass4 (2 * k) (P, 0)) := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      all_goals simp only [scaleClass4, scaleCap4]
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · simp
    exact hasCap4_C_mul _ (hasCap4_mono hle hp)

/-- For any 0-dimensional ideal `I` of `Poly4`, `mixedDeg4 cs I ∅` equals `finrank BaseField (Poly4 ⧸ I)`. -/
lemma mixedDeg4_empty_eq_finrank {cs : Fin 4 → Class4} (hc : CoversCoords4 cs)
    {I : Ideal Poly4} (hdim : DimLE4 I 0) :
    mixedDeg4 cs I ∅ = (Module.finrank BaseField (Poly4 ⧸ I) : ℚ) := by
  unfold mixedDeg4 mixedDegree
  simp only [Finset.image_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    tsub_self, pow_zero, one_mul, div_one]
  let t := positiveDiagonal (∅ : Finset (Fin 5))
  have ht : ∀ i, 0 < t i := fun i => by simp [t, positiveDiagonal]
  let A := diagonalExponents (family4 cs) t
  let f := MvPolynomial.monomialMap GeoField A
  have hf : Function.Surjective f := Low48BentCycle.diagonal_surjective (zero_mem_family4 cs) (coords_family4 hc) ht
  by_cases hI : I = ⊤
  · subst hI
    have hext : ext5 (⊤ : Ideal Poly4) = ⊤ := by
      rw [ext5, Ideal.map_top, top_sup_eq]
    have hcomap : (ext5 (⊤ : Ideal Poly4)).comap f = ⊤ := by rw [hext, Ideal.comap_top]
    have hsub : Subsingleton (Poly4 ⧸ (⊤ : Ideal Poly4)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [hcomap, MvPolynomial.affineHilbertPolynomial_top, Polynomial.coeff_zero, Module.finrank_zero_of_subsingleton,
      Nat.cast_zero]
  · have hdeg5 : (MvPolynomial.affineHilbertPolynomial (ext5 I)).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((dimLE4_iff_hilbert_le hI 0).mp hdim)
    have hdeg0 : (MvPolynomial.affineHilbertPolynomial I).natDegree = 0 := by
      rwa [← affineHilbertPolynomial_ext5_direct_eq I]
    have hfinI : Module.Finite BaseField (Poly4 ⧸ I) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hdeg0
    have hfin5 : Module.Finite GeoField (GeoJets5 ⧸ ext5 I) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hdeg5
    have hker_eq : RingHom.ker ((Ideal.Quotient.mkₐ GeoField (ext5 I)).comp f) = (ext5 I).comap f := by
      ext x; simp [Ideal.Quotient.eq_zero_iff_mem]
    let eqv : (MvPolynomial A GeoField ⧸ (ext5 I).comap f) ≃ₐ[GeoField] (GeoJets5 ⧸ ext5 I) :=
      (Ideal.quotientEquivAlgOfEq GeoField hker_eq.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := (Ideal.Quotient.mkₐ GeoField (ext5 I)).comp f)
          ((Ideal.Quotient.mk_surjective).comp hf))
    have hfinA : Module.Finite GeoField (MvPolynomial A GeoField ⧸ (ext5 I).comap f) :=
      Module.Finite.of_surjective eqv.symm.toLinearMap eqv.symm.surjective
    have h1 : (MvPolynomial.affineHilbertPolynomial ((ext5 I).comap f)).coeff 0 =
        (Module.finrank GeoField (GeoJets5 ⧸ ext5 I) : ℚ) := by
      rw [MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero,
        eqv.toLinearEquiv.finrank_eq]
    have h2 : (MvPolynomial.affineHilbertPolynomial (ext5 I)).coeff 0 =
        (Module.finrank GeoField (GeoJets5 ⧸ ext5 I) : ℚ) := by
      rw [MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero]
    have h3 : (MvPolynomial.affineHilbertPolynomial I).coeff 0 =
        (Module.finrank BaseField (Poly4 ⧸ I) : ℚ) := by
      rw [MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero]
    rw [h1, ← h2, affineHilbertPolynomial_ext5_direct_eq I, h3]

/-- Additive colon step for `mixedDeg4` over `Poly4` (reusing public `Bezout4Cap7014` & `Fast054` lemmas). -/
lemma mixed_step4_poly4 {cs : Fin 4 → Class4} (hc : CoversCoords4 cs)
    {S : Finset (Fin 4)} {J Q : Ideal Poly4} (hJ : DimLE4 J S.card) {a : Poly4}
    (ha : ∀ x : Poly4, x * a ∈ J ↔ x ∈ Q) :
    mixedDeg4 cs J S = mixedDeg4 cs (J ⊔ Ideal.span {a}) S + mixedDeg4 cs Q S := by
  classical
  have hcard : (S.image Fin.castSucc).card = S.card :=
    Finset.card_image_of_injective _ (Fin.castSucc_injective 4)
  have hcolon := ext5_colon ha
  have hdiag (U : Finset (Fin 5)) :
      let f := MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) (positiveDiagonal U))
      (MvPolynomial.affineHilbertPolynomial ((ext5 J).comap f)).coeff S.card =
        (MvPolynomial.affineHilbertPolynomial ((sectionIdeal (ext5 J) (toGeo5 a)).comap f)).coeff S.card +
          (MvPolynomial.affineHilbertPolynomial ((ext5 Q).comap f)).coeff S.card := by
    let t := positiveDiagonal U
    have ht : ∀ i, 0 < t i := fun i => by rw [positiveDiagonal_apply]; split <;> decide
    let f := MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) t)
    have hf : Function.Surjective f :=
      Low48BentCycle.diagonal_surjective (zero_mem_family4 cs) (coords_family4 hc) ht
    obtain ⟨A, hA⟩ := hf (toGeo5 a)
    change (MvPolynomial.affineHilbertPolynomial ((ext5 J).comap f)).coeff S.card =
      (MvPolynomial.affineHilbertPolynomial ((sectionIdeal (ext5 J) (toGeo5 a)).comap f)).coeff S.card +
        (MvPolynomial.affineHilbertPolynomial ((ext5 Q).comap f)).coeff S.card
    have hsection : (sectionIdeal (ext5 J) (toGeo5 a)).comap f = (ext5 J).comap f ⊔ Ideal.span {A} := by
      have hk : (ext5 J).comap f ⊔ Ideal.span {A} =
          ((ext5 J).comap f ⊔ Ideal.span {A}) ⊔ Ideal.comap f ⊥ :=
        (sup_eq_left.mpr ((Ideal.comap_mono bot_le).trans le_sup_left)).symm
      calc
        (sectionIdeal (ext5 J) (toGeo5 a)).comap f =
            (((ext5 J).comap f ⊔ Ideal.span {A}).map f).comap f := by
          rw [Ideal.map_sup, Ideal.map_comap_of_surjective f hf, Ideal.map_span,
            Set.image_singleton, hA, sectionIdeal]
        _ = (ext5 J).comap f ⊔ Ideal.span {A} :=
          (Ideal.comap_map_of_surjective f hf _).trans hk.symm
    have hAann (x : MvPolynomial (diagonalExponents (family4 cs) t) GeoField) :
        x * A ∈ (ext5 J).comap f ↔ x ∈ (ext5 Q).comap f := by
      simp only [Ideal.mem_comap, map_mul, hA, hcolon]
    have hd := Low48BentCycle.diagonal_degree_le (family4 cs) (ext5 J) t hJ
    have hlow := K1_13_7_6_1.hilbertCoeff_step
      (J := (ext5 J).comap f) (K := (ext5 J).comap f ⊔ Ideal.span {A})
      le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self A)) hAann hd
    rw [hsection]
    exact le_antisymm (K1_13_6_2_4_2_1.proof _ _ A hAann _ hd) hlow
  unfold mixedDeg4 mixedDegree
  rw [ext5_sup_span, hcard, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [hdiag U, mul_add]

/-- Saturation of `I` by `a`: `{ f | ∃ n, a^n * f ∈ I }`. -/
def satBy (I : Ideal Poly4) (a : Poly4) : Ideal Poly4 where
  carrier := { f | ∃ n : ℕ, a ^ n * f ∈ I }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨nx, hx⟩ ⟨ny, hy⟩
    refine ⟨nx + ny, ?_⟩
    rw [mul_add, pow_add]
    exact Ideal.add_mem I (by rw [mul_comm (a ^ nx), mul_assoc]; exact Ideal.mul_mem_left I _ hx)
      (by rw [mul_assoc]; exact Ideal.mul_mem_left I _ hy)
  smul_mem' := by
    rintro r x ⟨n, hx⟩
    exact ⟨n, by change a ^ n * (r * x) ∈ I; rw [mul_left_comm]; exact Ideal.mul_mem_left I _ hx⟩

lemma le_satBy (I : Ideal Poly4) (a : Poly4) : I ≤ satBy I a :=
  fun f hf => ⟨0, by simpa using hf⟩

lemma exists_satBy_eq_colon (I : Ideal Poly4) (a : Poly4) :
    ∃ N : ℕ, ∀ x : Poly4, x * a ^ N ∈ I ↔ x ∈ satBy I a := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (satBy I a)
  have hmem : ∀ s : S, ∃ n : ℕ, a ^ n * s.1 ∈ I := fun s => by
    have : s.1 ∈ satBy I a := by rw [← hS]; exact Ideal.subset_span s.2
    exact this
  choose ns hns using hmem
  let N := S.attach.sup ns
  refine ⟨N, fun x => ⟨fun hx => ⟨N, by rwa [mul_comm]⟩, fun hx => ?_⟩⟩
  rw [← hS, Submodule.mem_span_finset] at hx
  obtain ⟨c, _, rfl⟩ := hx
  rw [Finset.sum_mul]
  refine Ideal.sum_mem I fun s hs => ?_
  have hle : ns ⟨s, hs⟩ ≤ N := Finset.le_sup (Finset.mem_attach S ⟨s, hs⟩)
  have hpow : a ^ N = a ^ (N - ns ⟨s, hs⟩) * a ^ (ns ⟨s, hs⟩) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [smul_eq_mul, hpow, show c s * s * (a ^ (N - ns ⟨s, hs⟩) * a ^ ns ⟨s, hs⟩) =
      (c s * a ^ (N - ns ⟨s, hs⟩)) * (a ^ ns ⟨s, hs⟩ * s) by ring]
  exact Ideal.mul_mem_left I _ (hns ⟨s, hs⟩)

lemma mixedDeg4_satBy_le {cs : Fin 4 → Class4} (hc : CoversCoords4 cs)
    {S : Finset (Fin 4)} {I : Ideal Poly4} (hI : DimLE4 I S.card) (a : Poly4) :
    mixedDeg4 cs (satBy I a) S ≤ mixedDeg4 cs I S := by
  obtain ⟨N, hN⟩ := exists_satBy_eq_colon I a
  have hstep := mixed_step4_poly4 hc hI hN
  have hnonneg : 0 ≤ mixedDeg4 cs (I ⊔ Ideal.span {a ^ N}) S :=
    mixedDeg4_nonneg cs _ S (dimLE4_of_le le_sup_left hI)
  linarith

lemma not_mem_associatedPrimes_satBy (I : Ideal Poly4) (a : Poly4)
    {P : Ideal Poly4} (hP : P ∈ associatedPrimes Poly4 (Poly4 ⧸ satBy I a)) : a ∉ P := by
  obtain ⟨hPprime, x, hx_ann⟩ := hP
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  intro haP
  have ha_mem : a ∈ ((⊥ : Submodule Poly4 (Poly4 ⧸ satBy I a)).colon {Ideal.Quotient.mk (satBy I a) f}).radical :=
    hx_ann ▸ haP
  obtain ⟨e, he⟩ := ha_mem
  have h0 : (a ^ e) • Ideal.Quotient.mk (satBy I a) f = 0 := by simpa [Submodule.mem_colon_singleton] using he
  change Ideal.Quotient.mk (satBy I a) (a ^ e * f) = 0 at h0
  obtain ⟨n, hn⟩ := Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hf_sat : f ∈ satBy I a := ⟨n + e, by rw [pow_add, mul_assoc]; exact hn⟩
  have hx0 : Ideal.Quotient.mk (satBy I a) f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf_sat
  have htop : P = ⊤ := by
    rw [hx_ann, hx0]
    ext u
    simp only [Submodule.mem_top, iff_true]
    exact ⟨1, by simp [Submodule.mem_colon_singleton]⟩
  exact hPprime.ne_top htop

lemma I4_static_U (P : Cap4) (m : ℕ) :
    I4 (P, 0) (P, 0) (scaleClass4 m (P, 0)) UClass4 = (m : ℤ) * J4 P := by
  rcases P with ⟨d, t, u, w⟩
  simp only [I4, scaleClass4, scaleCap4, UClass4, M4, M4Z, J4, J4Z, cap4Z]
  push_cast
  ring

/-- The static surface ideal `S_R = ⟨R, z⟩ ⊆ Poly4`. -/
def staticSurfaceIdeal (R : Poly4) : Ideal Poly4 :=
  Ideal.span {R, MvPolynomial.X 3}

lemma staticSurfaceIdeal_isPrime_and_dim {R : Poly4} (hRirr : Irreducible R) (hRZ : IsZFree R) :
    (staticSurfaceIdeal R).IsPrime ∧
    (MvPolynomial.affineHilbertPolynomial (staticSurfaceIdeal R)).natDegree = 2 ∧
    DimLE4 (staticSurfaceIdeal R) 2 ∧ OfDim4 (staticSurfaceIdeal R) 2 := by
  -- Evaluate `z = X 3 ↦ 0` into `MvPolynomial (Fin 3) BaseField`.
  let ev3 : Poly4 →ₐ[BaseField] MvPolynomial (Fin 3) BaseField :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
  let emb3 : MvPolynomial (Fin 3) BaseField →ₐ[BaseField] Poly4 :=
    MvPolynomial.rename ![0, 1, 2]
  have hev_emb : ∀ q : MvPolynomial (Fin 3) BaseField, ev3 (emb3 q) = q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ev3, emb3]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]; congr 1
      fin_cases i <;> simp [ev3, emb3]
  have hev_surj : Function.Surjective ev3 := fun q => ⟨emb3 q, hev_emb q⟩
  have hker_ev3 : RingHom.ker ev3.toRingHom = Ideal.span {MvPolynomial.X 3} := by
    apply le_antisymm
    · intro f hf
      have hdiv : ∀ p : Poly4, p - emb3 (ev3 p) ∈ Ideal.span {MvPolynomial.X 3} := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c => simp [ev3, emb3]
        | add a b ha hb =>
          rw [map_add, map_add, show a + b - (emb3 (ev3 a) + emb3 (ev3 b)) =
            (a - emb3 (ev3 a)) + (b - emb3 (ev3 b)) by ring]
          exact Ideal.add_mem _ ha hb
        | mul_X a i ha =>
          rw [map_mul, map_mul]
          have hi : MvPolynomial.X i - emb3 (ev3 (MvPolynomial.X i)) ∈ Ideal.span {MvPolynomial.X 3} := by
            fin_cases i
            · simp [ev3, emb3]
            · simp [ev3, emb3]
            · simp [ev3, emb3]
            · simp [ev3, emb3]
          rw [show a * MvPolynomial.X i - emb3 (ev3 a) * emb3 (ev3 (MvPolynomial.X i)) =
            (a - emb3 (ev3 a)) * MvPolynomial.X i + emb3 (ev3 a) * (MvPolynomial.X i - emb3 (ev3 (MvPolynomial.X i))) by ring]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hi)
      have h1 := hdiv f
      have hf0 : ev3 f = 0 := RingHom.mem_ker.mp hf
      rw [hf0, map_zero, sub_zero] at h1
      exact h1
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; simp [ev3]
  have hemb_zfree : ∀ f : Poly4, IsZFree f → emb3 (ev3 f) = f := by
    intro f hf
    conv_rhs => rw [← f.support_sum_monomial_coeff]
    conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm3 : m 3 = 0 := hf m hm
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, AlgHom.commutes,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_four, hm3, pow_zero, mul_one]
    simp [ev3, emb3]
  let R3 : MvPolynomial (Fin 3) BaseField := ev3 R
  have hR3_emb : emb3 R3 = R := hemb_zfree R hRZ
  have hR3_irr : Irreducible R3 := by
    refine ⟨fun hu => hRirr.not_isUnit (hR3_emb ▸ hu.map emb3.toRingHom), fun a b hab => ?_⟩
    have hprod : R = emb3 a * emb3 b := by rw [← hR3_emb, hab, map_mul]
    rcases hRirr.isUnit_or_isUnit hprod with ha | hb
    · left; exact (hev_emb a ▸ ha.map ev3.toRingHom)
    · right; exact (hev_emb b ▸ hb.map ev3.toRingHom)
  have hR3_prime : (Ideal.span {R3} : Ideal (MvPolynomial (Fin 3) BaseField)).IsPrime :=
    (Ideal.span_singleton_prime hR3_irr.ne_zero).mpr hR3_irr.prime
  have hSR_comap : staticSurfaceIdeal R = Ideal.comap ev3.toRingHom (Ideal.span {R3}) := by
    apply le_antisymm
    · rw [staticSurfaceIdeal, Ideal.span_le]
      rintro f (rfl | rfl)
      · exact Ideal.mem_span_singleton_self R3
      · show ev3 (MvPolynomial.X 3) ∈ Ideal.span {R3}; simp [ev3]
    · intro f hf
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hf
      have hsub : f - emb3 (ev3 f) ∈ Ideal.span {MvPolynomial.X 3} := by
        have hker : ev3 (f - emb3 (ev3 f)) = 0 := by rw [map_sub, hev_emb, sub_self]
        exact hker_ev3 ▸ RingHom.mem_ker.mpr hker
      change ev3 f = R3 * q at hq
      have hmul : emb3 (ev3 f) = R * emb3 q := by rw [hq, map_mul, hR3_emb]
      have h1 : emb3 (ev3 f) ∈ staticSurfaceIdeal R := by
        rw [hmul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
      have h2 : f - emb3 (ev3 f) ∈ staticSurfaceIdeal R :=
        (Ideal.span_mono (by intro x hx; exact Set.mem_insert_of_mem _ hx)) hsub
      have : f = (f - emb3 (ev3 f)) + emb3 (ev3 f) := by ring
      rw [this]; exact Ideal.add_mem _ h2 h1
  have hSR_prime : (staticSurfaceIdeal R).IsPrime := by
    rw [hSR_comap]; exact Ideal.comap_isPrime ev3.toRingHom (Ideal.span {R3})
  -- Compute dimension: `Poly4 ⧸ ⟨X 3⟩ ≃ₐ BaseField[Fin 3]` (`dim 3`), cut by `R ∉ ⟨X 3⟩` -> `dim 2`.
  have hX3_prime : (Ideal.span {MvPolynomial.X 3} : Ideal Poly4).IsPrime := by
    rw [← hker_ev3]; exact Ideal.comap_isPrime ev3.toRingHom ⊥
  have hR_not_X3 : R ∉ (Ideal.span {MvPolynomial.X 3} : Ideal Poly4) := fun h => by
    have h0 : ev3 R = 0 := RingHom.mem_ker.mp (hker_ev3.symm ▸ h)
    exact hR3_irr.ne_zero h0
  have hX3_dim : (MvPolynomial.affineHilbertPolynomial (Ideal.span {MvPolynomial.X 3} : Ideal Poly4)).natDegree = 3 := by
    have hbot : (MvPolynomial.affineHilbertPolynomial (⊥ : Ideal Poly4)).natDegree = 4 := by
      rw [MvPolynomial.natDegree_affineHilbertPolynomial_bot]; simp
    have hmin : ((⊥ : Ideal Poly4) ⊔ Ideal.span {MvPolynomial.X 3}).IsMinimalPrime (Ideal.span {MvPolynomial.X 3}) := by
      rw [bot_sup_eq]; exact ⟨⟨hX3_prime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
    have hcut := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one
      (P := (⊥ : Ideal Poly4)) (f := MvPolynomial.X 3) (by simp) hmin
    omega
  have hSR_eq_sup : staticSurfaceIdeal R = Ideal.span {MvPolynomial.X 3} ⊔ Ideal.span {R} := by
    rw [staticSurfaceIdeal, ← Ideal.span_union, Set.singleton_union, Set.pair_comm]
  have hSR_min : (Ideal.span {MvPolynomial.X 3} ⊔ Ideal.span {R}).IsMinimalPrime (staticSurfaceIdeal R) := by
    rw [← hSR_eq_sup]; exact ⟨⟨hSR_prime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
  have hSR_dim : (MvPolynomial.affineHilbertPolynomial (staticSurfaceIdeal R)).natDegree = 2 := by
    have hcut := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one
      (P := Ideal.span {MvPolynomial.X 3}) hR_not_X3 hSR_min
    omega
  have hdimLE : DimLE4 (staticSurfaceIdeal R) 2 :=
    (dimLE4_iff_hilbert_le hSR_prime.ne_top 2).mpr
      (by rw [natDegree_affineHilbertPolynomial_ext5_eq]; exact le_of_eq hSR_dim)
  refine ⟨hSR_prime, hSR_dim, hdimLE, ?_⟩
  unfold OfDim4 OfDim
  have h5 : (MvPolynomial.affineHilbertPolynomial (ext5 (staticSurfaceIdeal R))).natDegree = 2 := by
    rwa [natDegree_affineHilbertPolynomial_ext5_eq]
  have hne5 : ext5 (staticSurfaceIdeal R) ≠ ⊤ := by
    intro htop
    have := congrArg (fun I => (MvPolynomial.affineHilbertPolynomial I).natDegree) htop
    rw [h5, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero] at this
    exact (by decide : (2 : ℕ) ≠ 0) this
  apply le_antisymm hdimLE
  have : Nontrivial (GeoJets5 ⧸ ext5 (staticSurfaceIdeal R)) := Ideal.Quotient.nontrivial_iff.mpr hne5
  obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg GeoField (GeoJets5 ⧸ ext5 (staticSurfaceIdeal R))
  have hs_eq : s = 2 := by
    have hdeg_s := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hg_fin hg_inj
    rw [Nat.card_fin] at hdeg_s
    omega
  subst hs_eq
  let _ : Algebra (MvPolynomial (Fin 2) GeoField) (GeoJets5 ⧸ ext5 (staticSurfaceIdeal R)) := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin 2) GeoField) (GeoJets5 ⧸ ext5 (staticSurfaceIdeal R)) := hg_fin
  have : Algebra.IsIntegral (MvPolynomial (Fin 2) GeoField) (GeoJets5 ⧸ ext5 (staticSurfaceIdeal R)) :=
    Algebra.IsIntegral.of_finite _ _
  let P0 : Ideal (MvPolynomial (Fin 2) GeoField) := ⊥
  let ev1 : MvPolynomial (Fin 2) GeoField →+* MvPolynomial (Fin 1) GeoField :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 0]
  let P1 : Ideal (MvPolynomial (Fin 2) GeoField) := RingHom.ker ev1
  let P2 : Ideal (MvPolynomial (Fin 2) GeoField) := RingHom.ker (MvPolynomial.eval (fun _ : Fin 2 => (0 : GeoField)))
  have hP0_p : P0.IsPrime := Ideal.isPrime_bot
  have hP1_p : P1.IsPrime := RingHom.ker_isPrime ev1
  have hP2_p : P2.IsPrime := RingHom.ker_isPrime _
  have h01 : P0 < P1 := lt_of_le_of_ne bot_le fun h => by
    have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) GeoField) ∈ P0 :=
      h.symm ▸ RingHom.mem_ker.mpr (by simp [ev1])
    exact MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp hmem)
  have h12 : P1 < P2 := by
    have hev_comp : ∀ f : MvPolynomial (Fin 2) GeoField,
        MvPolynomial.eval (fun _ : Fin 2 => (0 : GeoField)) f =
          MvPolynomial.eval (fun _ : Fin 1 => (0 : GeoField)) (ev1 f) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c => simp [ev1]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha]; congr 1; fin_cases i <;> simp [ev1]
    refine lt_of_le_of_ne (fun f hf => ?_) fun h => ?_
    · rw [RingHom.mem_ker, hev_comp, RingHom.mem_ker.mp hf, map_zero]
    · have hmem : (MvPolynomial.X 1 : MvPolynomial (Fin 2) GeoField) ∈ P1 :=
        h ▸ RingHom.mem_ker.mpr (by simp)
      have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 1) GeoField) = 0 := by
        simpa [ev1] using RingHom.mem_ker.mp hmem
      exact MvPolynomial.X_ne_zero 0 h0
  have hbot_comap : (⊥ : Ideal (GeoJets5 ⧸ ext5 (staticSurfaceIdeal R))).under (MvPolynomial (Fin 2) GeoField) ≤ P0 := by
    rw [Ideal.under_def, Ideal.comap_bot_of_injective (algebraMap (MvPolynomial (Fin 2) GeoField) _) hg_inj]
  obtain ⟨Q0, _, hQ0_p, hQ0_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := MvPolynomial (Fin 2) GeoField)
      (S := GeoJets5 ⧸ ext5 (staticSurfaceIdeal R)) P0 ⊥ hbot_comap
  obtain ⟨Q1, hQ01, hQ1_p, hQ1_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (R := MvPolynomial (Fin 2) GeoField)
      (S := GeoJets5 ⧸ ext5 (staticSurfaceIdeal R)) P1 Q0 (by rw [hQ0_over]; exact h01.le)
  obtain ⟨Q2, hQ12, hQ2_p, hQ2_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (R := MvPolynomial (Fin 2) GeoField)
      (S := GeoJets5 ⧸ ext5 (staticSurfaceIdeal R)) P2 Q1 (by rw [hQ1_over]; exact h12.le)
  let q0 : PrimeSpectrum (GeoJets5 ⧸ ext5 (staticSurfaceIdeal R)) := ⟨Q0, hQ0_p⟩
  let q1 : PrimeSpectrum (GeoJets5 ⧸ ext5 (staticSurfaceIdeal R)) := ⟨Q1, hQ1_p⟩
  let q2 : PrimeSpectrum (GeoJets5 ⧸ ext5 (staticSurfaceIdeal R)) := ⟨Q2, hQ2_p⟩
  have hq01 : q0 < q1 := lt_of_le_of_ne hQ01 fun h => h01.ne (by
    rw [← hQ0_over, ← hQ1_over]; exact congrArg (fun x : PrimeSpectrum _ => x.asIdeal.under _) h)
  have hq12 : q1 < q2 := lt_of_le_of_ne hQ12 fun h => h12.ne (by
    rw [← hQ1_over, ← hQ2_over]; exact congrArg (fun x : PrimeSpectrum _ => x.asIdeal.under _) h)
  let ch : LTSeries (PrimeSpectrum (GeoJets5 ⧸ ext5 (staticSurfaceIdeal R))) :=
    { length := 2
      toFun := ![q0, q1, q2]
      step := fun i => by fin_cases i <;> [exact hq01; exact hq12] }
  exact le_iSup (fun c : LTSeries (PrimeSpectrum (GeoJets5 ⧸ ext5 (staticSurfaceIdeal R))) => ((c.length : ℕ∞) : WithBot ℕ∞)) ch

lemma mixedDeg4_staticSurfaceIdeal_le {cs : Fin 4 → Class4} (hc_ch : ∀ i, Chamber4 (cs i).1)
    {R : Poly4} (hRirr : Irreducible R) (hRZ : IsZFree R) (hR0 : HasCap4 R (cs 0))
    (hU3 : HasCap4 (MvPolynomial.X 3) (cs 3)) :
    mixedDeg4 cs (staticSurfaceIdeal R) {1, 2} ≤ I4 (cs 0) (cs 1) (cs 2) (cs 3) := by
  have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)) := by
    intro a b hab
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    dsimp only at hab
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hab
    have h0 : MvPolynomial.X 3 * (p - q) = 0 := by simpa [mul_sub] using hab
    have hpq : p - q = 0 := (mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero 3)
    exact Ideal.Quotient.eq.mpr (by simp [hpq])
  have hX3_prime : (Ideal.span {MvPolynomial.X 3} : Ideal Poly4).IsPrime := by
    let ev3 : Poly4 →ₐ[BaseField] MvPolynomial (Fin 3) BaseField :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
    have hker : RingHom.ker ev3.toRingHom = Ideal.span {MvPolynomial.X 3} := by
      apply le_antisymm
      · intro f hf
        have hdiv : ∀ p : Poly4, p - MvPolynomial.rename ![0, 1, 2] (ev3 p) ∈ Ideal.span {MvPolynomial.X 3} := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C c => simp [ev3]
          | add a b ha hb =>
            rw [map_add, map_add, show a + b - (MvPolynomial.rename ![0, 1, 2] (ev3 a) +
              MvPolynomial.rename ![0, 1, 2] (ev3 b)) =
              (a - MvPolynomial.rename ![0, 1, 2] (ev3 a)) + (b - MvPolynomial.rename ![0, 1, 2] (ev3 b)) by ring]
            exact Ideal.add_mem _ ha hb
          | mul_X a i ha =>
            rw [map_mul, map_mul]
            have hi : MvPolynomial.X i - MvPolynomial.rename ![0, 1, 2] (ev3 (MvPolynomial.X i)) ∈ Ideal.span {MvPolynomial.X 3} := by
              fin_cases i <;> simp [ev3]
            rw [show a * MvPolynomial.X i - MvPolynomial.rename ![0, 1, 2] (ev3 a) *
              MvPolynomial.rename ![0, 1, 2] (ev3 (MvPolynomial.X i)) =
              (a - MvPolynomial.rename ![0, 1, 2] (ev3 a)) * MvPolynomial.X i +
              MvPolynomial.rename ![0, 1, 2] (ev3 a) *
              (MvPolynomial.X i - MvPolynomial.rename ![0, 1, 2] (ev3 (MvPolynomial.X i))) by ring]
            exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hi)
        have h1 := hdiv f
        have hf0 : ev3 f = 0 := RingHom.mem_ker.mp hf
        rwa [hf0, map_zero, sub_zero] at h1
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; simp [ev3]
    rw [← hker]; exact Ideal.comap_isPrime ev3.toRingHom ⊥
  have hR_not_X3 : R ∉ (Ideal.span {MvPolynomial.X 3} : Ideal Poly4) := fun h => by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h
    have hne : q ≠ 0 := fun h0 => hRirr.ne_zero (by rw [hq, h0, mul_zero])
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
    have hmul : Finsupp.single (3 : Fin 4) 1 + m ∈ R.support := by
      have hX_mon : (MvPolynomial.X (3 : Fin 4) : Poly4) = MvPolynomial.monomial (Finsupp.single 3 1) 1 := rfl
      rw [hq, hX_mon, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul', one_mul]
      have hle : Finsupp.single (3 : Fin 4) 1 ≤ Finsupp.single 3 1 + m := le_self_add
      rw [ite_eq_left hle, add_tsub_cancel_left]
      exact MvPolynomial.mem_support_iff.mp hm
    have h0 := hRZ _ hmul
    simp at h0
  have hR_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {MvPolynomial.X 3}) R) := by
    have : IsDomain (Poly4 ⧸ (Ideal.span {MvPolynomial.X 3} : Ideal Poly4)) :=
      Ideal.Quotient.isDomain (Ideal.span {MvPolynomial.X 3})
    intro a b hab
    exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_not_X3) hab
  have hdim3 : DimLE4 (Ideal.span {MvPolynomial.X 3}) 3 := by
    have := dimLE4_after_section hX3_reg dimLE4_bot
    rwa [bot_sup_eq] at this
  have hcut1 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3}) {1, 2} 0 (by decide)
    (by simpa using hdim3) R hR0 hR_reg
  have hcut2 := properCut4_poly4 cs ⊥ {0, 1, 2} 3 (by decide)
    (by simpa using dimLE4_bot) (MvPolynomial.X 3) hU3 hX3_reg
  have hSR_eq : Ideal.span {MvPolynomial.X 3} ⊔ Ideal.span {R} = staticSurfaceIdeal R := by
    rw [staticSurfaceIdeal, ← Ideal.span_union, Set.singleton_union, Set.pair_comm]
  rw [hSR_eq] at hcut1
  rw [bot_sup_eq] at hcut2
  have hset1 : insert (0 : Fin 4) ({1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have hset2 : insert (3 : Fin 4) ({0, 1, 2} : Finset (Fin 4)) = Finset.univ := by decide
  rw [hset1] at hcut1
  rw [hset2] at hcut2
  exact (hcut1.trans hcut2).trans (le_of_eq (mixedDeg4_bot_eq_I4 cs hc_ch))

lemma flowH_X3 (R : Poly4) : flowH 2 R (MvPolynomial.X 3) = 0 := by
  unfold flowH Dh D2 sepH
  simp [pderivX_X]

lemma flowH_preserves_staticSurfaceIdeal (R : Poly4) :
    ∀ f ∈ staticSurfaceIdeal R, flowH 2 R f ∈ staticSurfaceIdeal R := by
  intro f hf
  rw [staticSurfaceIdeal, Ideal.mem_span_pair] at hf
  obtain ⟨a, b, rfl⟩ := hf
  rw [flowH_add, flowH_mul, flowH_mul, flowH_self, flowH_X3, mul_zero, mul_zero, zero_add, zero_add]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- Polymorphic length-1 local saturation lemma (avoids `OreLocalization` diamonds on `Poly4`). -/
private lemma exists_mul_mem_of_length_eq_one {R : Type*} [CommRing R]
    {J C : Ideal R} [hC : C.IsPrime]
    (hlen : Module.length (Localization.AtPrime C)
      (Localization.AtPrime C ⧸ J.map (algebraMap R (Localization.AtPrime C))) = 1)
    {f : R} (hfC : f ∈ C) :
    ∃ s : R, s ∉ C ∧ s * f ∈ J := by
  let JA : Ideal (Localization.AtPrime C) := J.map (algebraMap R (Localization.AtPrime C))
  have hsimple : IsSimpleModule (Localization.AtPrime C) (Localization.AtPrime C ⧸ JA) :=
    Module.length_eq_one_iff.mp hlen
  have hJA_max : JA.IsMaximal := by
    rw [Ideal.isMaximal_def]
    exact isSimpleModule_iff_isCoatom.mp hsimple
  have hJA_eq : JA = IsLocalRing.maximalIdeal (Localization.AtPrime C) := IsLocalRing.eq_maximalIdeal hJA_max
  have hC_map : C.map (algebraMap R (Localization.AtPrime C)) = JA :=
    (Localization.AtPrime.map_eq_maximalIdeal (I := C)).trans hJA_eq.symm
  have hf_JA : algebraMap R (Localization.AtPrime C) f ∈ JA := hC_map ▸ Ideal.mem_map_of_mem _ hfC
  obtain ⟨⟨⟨j, hxJ⟩, s⟩, heq⟩ := (IsLocalization.mem_map_algebraMap_iff C.primeCompl (Localization.AtPrime C)).mp hf_JA
  have hEq : algebraMap R (Localization.AtPrime C) (f * s.1) = algebraMap R (Localization.AtPrime C) j := by
    rw [map_mul]; exact heq
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists C.primeCompl (Localization.AtPrime C)).mp hEq
  refine ⟨t.1 * s.1, fun hmem => (hC.mem_or_mem hmem).elim t.2 s.2, ?_⟩
  have : (t.1 * s.1) * f = t.1 * j := by linear_combination ht
  rw [this]; exact Ideal.mul_mem_left J t.1 hxJ

/-- If `C` is a minimal prime of `S_R ⊔ ⟨B_{k-1}⟩` with `LengthAt4 = 1`, `S ∉ C`, and `B_k ∈ C`,
then the flow derivation `flowH 2 R` preserves `C`. -/
lemma flowH_preserves_of_length_one {R : Poly4} {k : ℕ} (hk : 3 ≤ k)
    {C : Ideal Poly4} (hC : C.IsPrime)
    (hJ_le : staticSurfaceIdeal R ⊔ Ideal.span {numH 2 R (k - 1)} ≤ C)
    (hlen : LengthAt4 (staticSurfaceIdeal R ⊔ Ideal.span {numH 2 R (k - 1)}) C hC = 1)
    (hS : sepH 2 R ∉ C) (hBk : numH 2 R k ∈ C) :
    ∀ f ∈ C, flowH 2 R f ∈ C := by
  let J := staticSurfaceIdeal R ⊔ Ideal.span {numH 2 R (k - 1)}
  have hflow_Bk1 : flowH 2 R (numH 2 R (k - 1)) ∈ C := by
    have hk_eq : k = (k - 2) + 2 := by omega
    have hBk' : numH 2 R ((k - 2) + 2) ∈ C := hk_eq ▸ hBk
    rw [numH] at hBk'
    have hk1_eq : (k - 2) + 1 = k - 1 := by omega
    rw [hk1_eq] at hBk'
    have hBk1_in : numH 2 R (k - 1) ∈ C := hJ_le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hterm2 : MvPolynomial.C ((2 * (k - 1) - 1 : ℕ) : BaseField) * numH 2 R (k - 1) *
        flowH 2 R (sepH 2 R) ∈ C :=
      Ideal.mul_mem_right _ C (Ideal.mul_mem_left C _ hBk1_in)
    have hterm1 : sepH 2 R * flowH 2 R (numH 2 R (k - 1)) ∈ C := by
      have : sepH 2 R * flowH 2 R (numH 2 R (k - 1)) =
          (sepH 2 R * flowH 2 R (numH 2 R (k - 1)) -
            MvPolynomial.C ((2 * (k - 1) - 1 : ℕ) : BaseField) * numH 2 R (k - 1) * flowH 2 R (sepH 2 R)) +
          MvPolynomial.C ((2 * (k - 1) - 1 : ℕ) : BaseField) * numH 2 R (k - 1) * flowH 2 R (sepH 2 R) := by ring
      rw [this]; exact Ideal.add_mem C hBk' hterm2
    exact (hC.mem_or_mem hterm1).resolve_left hS
  intro f hfC
  obtain ⟨s, hs_not, hsf_J⟩ := @exists_mul_mem_of_length_eq_one Poly4 _ J C hC hlen f hfC
  have hsf_flow : flowH 2 R (s * f) ∈ C := by
    obtain ⟨u, huSR, v, hvB, huv⟩ := Submodule.mem_sup.mp hsf_J
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hvB
    rw [← huv, flowH_add, flowH_mul]
    refine Ideal.add_mem C (hJ_le (Ideal.mem_sup_left (flowH_preserves_staticSurfaceIdeal R u huSR))) ?_
    exact Ideal.add_mem C
      (Ideal.mul_mem_right _ C (hJ_le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
      (Ideal.mul_mem_left C _ hflow_Bk1)
  rw [flowH_mul] at hsf_flow
  have hsf1 : s * flowH 2 R f ∈ C := by
    have h2 : f * flowH 2 R s ∈ C := Ideal.mul_mem_right _ C hfC
    have : s * flowH 2 R f = (s * flowH 2 R f + f * flowH 2 R s) - f * flowH 2 R s := by ring
    rw [this]; exact Ideal.sub_mem C hsf_flow h2
  exact (hC.mem_or_mem hsf1).resolve_left hs_not

/-! ### 3C. Polymorphic Derivation Extension, Polynomial Evaluation Over `E_sub[T]`, and Char-`p` Transcendence -/

/-- Polymorphic extension of an additive Leibniz derivation `δR : R → FractionRing R` to `FractionRing R`. -/
private def derivFrac {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (_hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x : FractionRing R) : FractionRing R :=
  Localization.liftOn x
    (fun (a : R) (b : nonZeroDivisors R) =>
      (algebraMap R (FractionRing R) b.1 * δR a - algebraMap R (FractionRing R) a * δR b.1) *
        (algebraMap R (FractionRing R) b.1 * algebraMap R (FractionRing R) b.1)⁻¹)
    (fun {a1 a2 b1 b2} heq => by
      rw [Localization.r_iff_exists] at heq
      obtain ⟨c, hc⟩ := heq
      have hne_c : c.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
      have hcross : b2.1 * a1 = b1.1 * a2 := mul_left_cancel₀ hne_c (by linear_combination hc)
      have hb1 : algebraMap R (FractionRing R) b1.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
      have hb2 : algebraMap R (FractionRing R) b2.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
      have hder := congrArg δR hcross
      rw [hmul, hmul] at hder
      have hcrossF : algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) a1 =
          algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) a2 := by
        rw [← map_mul, ← map_mul, hcross]
      have hden1 : algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1 ≠ 0 := mul_ne_zero hb1 hb1
      have hden2 : algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1 ≠ 0 := mul_ne_zero hb2 hb2
      apply mul_right_cancel₀ hden1
      apply mul_right_cancel₀ hden2
      have h1 : (algebraMap R (FractionRing R) b1.1 * δR a1 - algebraMap R (FractionRing R) a1 * δR b1.1) *
          (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1)⁻¹ *
          (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1) =
          algebraMap R (FractionRing R) b1.1 * δR a1 - algebraMap R (FractionRing R) a1 * δR b1.1 :=
        inv_mul_cancel_right₀ hden1 _
      have h2 : (algebraMap R (FractionRing R) b2.1 * δR a2 - algebraMap R (FractionRing R) a2 * δR b2.1) *
          (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1)⁻¹ *
          (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1) =
          algebraMap R (FractionRing R) b2.1 * δR a2 - algebraMap R (FractionRing R) a2 * δR b2.1 :=
        inv_mul_cancel_right₀ hden2 _
      calc (algebraMap R (FractionRing R) b1.1 * δR a1 - algebraMap R (FractionRing R) a1 * δR b1.1) *
              (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1)⁻¹ *
              (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1) *
              (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1)
          = (algebraMap R (FractionRing R) b1.1 * δR a1 - algebraMap R (FractionRing R) a1 * δR b1.1) *
              (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1) := by rw [h1]
        _ = (algebraMap R (FractionRing R) b2.1 * δR a2 - algebraMap R (FractionRing R) a2 * δR b2.1) *
              (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1) := by
            linear_combination
              algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b2.1 * hder +
              (-δR b2.1 * algebraMap R (FractionRing R) b1.1 - δR b1.1 * algebraMap R (FractionRing R) b2.1) * hcrossF
        _ = (algebraMap R (FractionRing R) b2.1 * δR a2 - algebraMap R (FractionRing R) a2 * δR b2.1) *
              (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1)⁻¹ *
              (algebraMap R (FractionRing R) b1.1 * algebraMap R (FractionRing R) b1.1) *
              (algebraMap R (FractionRing R) b2.1 * algebraMap R (FractionRing R) b2.1) := by
            rw [mul_right_comm _ (algebraMap R (FractionRing R) b1.1 * _), h2])

private lemma derivFrac_mk {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (a : R) (b : nonZeroDivisors R) :
    derivFrac δR hadd hmul (Localization.mk a b) =
      (algebraMap R (FractionRing R) b.1 * δR a - algebraMap R (FractionRing R) a * δR b.1) *
        (algebraMap R (FractionRing R) b.1 * algebraMap R (FractionRing R) b.1)⁻¹ :=
  rfl

private lemma derivFrac_one_R {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) :
    δR 1 = 0 := by
  have h := hmul 1 1
  simp only [mul_one, map_one, one_mul] at h
  have : δR 1 + 0 = δR 1 + δR 1 := by rw [add_zero]; exact h
  exact (add_left_cancel this).symm

private lemma derivFrac_algebraMap {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (a : R) :
    derivFrac δR hadd hmul (algebraMap R (FractionRing R) a) = δR a := by
  change derivFrac δR hadd hmul (Localization.mk a 1) = δR a
  rw [derivFrac_mk, Submonoid.coe_one, map_one, derivFrac_one_R δR hmul]
  simp

private lemma derivFrac_add {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x y : FractionRing R) :
    derivFrac δR hadd hmul (x + y) = derivFrac δR hadd hmul x + derivFrac δR hadd hmul y := by
  refine Localization.induction_on₂ x y fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_
  rw [Localization.add_mk, derivFrac_mk, derivFrac_mk, derivFrac_mk]
  dsimp only
  have hb1 : algebraMap R (FractionRing R) b1.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
  have hb2 : algebraMap R (FractionRing R) b2.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
  simp only [Submonoid.coe_mul, map_mul, map_add]
  rw [hadd, hmul, hmul, hmul]
  field_simp [hb1, hb2]
  ring

private lemma derivFrac_mul {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x y : FractionRing R) :
    derivFrac δR hadd hmul (x * y) = x * derivFrac δR hadd hmul y + y * derivFrac δR hadd hmul x := by
  refine Localization.induction_on₂ x y fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_
  rw [Localization.mk_mul, derivFrac_mk, derivFrac_mk, derivFrac_mk]
  dsimp only
  have hb1 : algebraMap R (FractionRing R) b1.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b1.2)
  have hb2 : algebraMap R (FractionRing R) b2.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b2.2)
  have hmk1 : Localization.mk a1 b1 = algebraMap R (FractionRing R) a1 * (algebraMap R (FractionRing R) b1.1)⁻¹ := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
    congr 1; apply mul_left_cancel₀ hb1
    rw [mul_inv_cancel₀ hb1, ← map_one (algebraMap R (FractionRing R))]
    exact IsLocalization.mk'_spec' (FractionRing R) (1 : R) b1
  have hmk2 : Localization.mk a2 b2 = algebraMap R (FractionRing R) a2 * (algebraMap R (FractionRing R) b2.1)⁻¹ := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
    congr 1; apply mul_left_cancel₀ hb2
    rw [mul_inv_cancel₀ hb2, ← map_one (algebraMap R (FractionRing R))]
    exact IsLocalization.mk'_spec' (FractionRing R) (1 : R) b2
  rw [hmk1, hmk2]
  simp only [Submonoid.coe_mul, map_mul]
  rw [hmul, hmul]
  field_simp [hb1, hb2]
  ring

private lemma derivFrac_zero {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) :
    derivFrac δR hadd hmul 0 = 0 := by
  have h := derivFrac_add δR hadd hmul 0 0
  rw [add_zero] at h
  have : derivFrac δR hadd hmul 0 + 0 = derivFrac δR hadd hmul 0 + derivFrac δR hadd hmul 0 := by
    rw [add_zero]; exact h
  exact (add_left_cancel this).symm

private lemma derivFrac_neg {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x : FractionRing R) :
    derivFrac δR hadd hmul (-x) = -derivFrac δR hadd hmul x := by
  have h := derivFrac_add δR hadd hmul x (-x)
  rw [add_neg_cancel, derivFrac_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma derivFrac_sub {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x y : FractionRing R) :
    derivFrac δR hadd hmul (x - y) = derivFrac δR hadd hmul x - derivFrac δR hadd hmul y := by
  rw [sub_eq_add_neg, derivFrac_add, derivFrac_neg, ← sub_eq_add_neg]

private lemma derivFrac_sum {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    {ι : Type*} (s : Finset ι) (f : ι → FractionRing R) :
    derivFrac δR hadd hmul (∑ i ∈ s, f i) = ∑ i ∈ s, derivFrac δR hadd hmul (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using derivFrac_zero δR hadd hmul
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, derivFrac_add, ih]

private lemma derivFrac_pow {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (x : FractionRing R) : ∀ n : ℕ,
    derivFrac δR hadd hmul (x ^ n) = (n : FractionRing R) * x ^ (n - 1) * derivFrac δR hadd hmul x
  | 0 => by
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul, ← map_one (algebraMap R (FractionRing R)),
      derivFrac_algebraMap, derivFrac_one_R δR hmul]
  | n + 1 => by
    rw [pow_succ, derivFrac_mul, derivFrac_pow δR hadd hmul x n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ x m]; ring

private def derivFracConstSubfield {R : Type*} [CommRing R] [IsDomain R]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a) :
    Subfield (FractionRing R) where
  carrier := { x | derivFrac δR hadd hmul x = 0 }
  zero_mem' := derivFrac_zero δR hadd hmul
  one_mem' := by
    change derivFrac δR hadd hmul 1 = 0
    rw [← map_one (algebraMap R (FractionRing R)), derivFrac_algebraMap, derivFrac_one_R δR hmul]
  add_mem' := fun hx hy => by change derivFrac δR hadd hmul (_ + _) = 0; rw [derivFrac_add, hx, hy, add_zero]
  neg_mem' := fun hx => by change derivFrac δR hadd hmul (-_) = 0; rw [derivFrac_neg, hx, neg_zero]
  mul_mem' := fun hx hy => by change derivFrac δR hadd hmul (_ * _) = 0; rw [derivFrac_mul, hx, hy]; ring
  inv_mem' := fun {x} hx => by
    change derivFrac δR hadd hmul x⁻¹ = 0
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, derivFrac_zero]
    · have h1 := derivFrac_mul δR hadd hmul x x⁻¹
      rw [mul_inv_cancel₀ hx0, ← map_one (algebraMap R (FractionRing R)), derivFrac_algebraMap,
        derivFrac_one_R δR hmul, hx, mul_zero, add_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hx0

/-- Evaluating a univariate polynomial over any subfield of constants of a derivation `δ` at `x` with `δ(x) = 1`. -/
private lemma derivFrac_eval_constPoly {R E : Type*} [CommRing R] [IsDomain R]
    [Field E] [Algebra E (FractionRing R)]
    (δR : R → FractionRing R)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = algebraMap R (FractionRing R) a * δR b + algebraMap R (FractionRing R) b * δR a)
    (hE : ∀ c : E, derivFrac δR hadd hmul (algebraMap E (FractionRing R) c) = 0)
    (x : FractionRing R) (hx : derivFrac δR hadd hmul x = 1) (p : Polynomial E) :
    derivFrac δR hadd hmul (Polynomial.aeval x p) = Polynomial.aeval x p.derivative := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Polynomial.derivative_add, map_add, derivFrac_add, ha, hb]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      derivFrac_mul, derivFrac_pow, hx, mul_one, hE c, mul_zero, add_zero]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, map_mul, map_natCast]
      ring

/-- Transcendence degree of `FractionRing (MvPolynomial (Fin m) BaseField ⧸ P)` over `BaseField`
equals `(affineHilbertPolynomial P).natDegree`. -/
private lemma trdeg_fractionRing_quotient {F : Type} [Field F] {m : ℕ} {P : Ideal (MvPolynomial (Fin m) F)}
    (hP : P.IsPrime) :
    Algebra.trdeg F (FractionRing (MvPolynomial (Fin m) F ⧸ P)) =
      ((MvPolynomial.affineHilbertPolynomial P).natDegree : Cardinal) := by
  let Q := MvPolynomial (Fin m) F ⧸ P
  have : IsDomain Q := Ideal.Quotient.isDomain P
  obtain ⟨d, ψ, hψ_inj, hψ_fin⟩ := exists_finite_inj_algHom_of_fg F Q
  have hd : (MvPolynomial.affineHilbertPolynomial P).natDegree = d := by
    have h1 := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective ψ hψ_fin hψ_inj
    simpa [Nat.card_fin] using h1
  let ιQ : Q →+* FractionRing Q := algebraMap Q (FractionRing Q)
  let t : Fin d → FractionRing Q := fun i => ιQ (ψ (MvPolynomial.X i))
  have ht_ind : AlgebraicIndependent F t := by
    rw [algebraicIndependent_iff_injective_aeval]
    have heq : (MvPolynomial.aeval t).toRingHom = ιQ.comp ψ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ιQ, Algebra.algebraMap_eq_smul_one]
      · intro i; simp [t]
    change Function.Injective (MvPolynomial.aeval t).toRingHom
    rw [heq]
    exact (IsFractionRing.injective Q (FractionRing Q)).comp hψ_inj
  have hQ_int : ∀ q : Q,
      IsAlgebraic (Algebra.adjoin F (Set.range t)) (ιQ q) := by
    intro q
    let _ : Algebra (MvPolynomial (Fin d) F) Q := ψ.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin d) F) Q := hψ_fin
    obtain ⟨p, hp_mon, hp_ev⟩ :=
      (Algebra.IsIntegral.of_finite (MvPolynomial (Fin d) F) Q).isIntegral q
    let toAdj : MvPolynomial (Fin d) F →ₐ[F] Algebra.adjoin F (Set.range t) :=
      MvPolynomial.aeval (fun i : Fin d => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin F (Set.range t)))
    refine ⟨p.map toAdj.toRingHom, (hp_mon.map toAdj.toRingHom).ne_zero, ?_⟩
    have hcomp : ∀ r : MvPolynomial (Fin d) F,
        ((toAdj r : Algebra.adjoin F (Set.range t)) : FractionRing Q) = ιQ (ψ r) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simp [toAdj, ιQ, Algebra.algebraMap_eq_smul_one]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, Subalgebra.coe_mul, ha, map_mul, map_mul]
        congr 1; simp [toAdj, t]
    have hev : ∀ p0 : Polynomial (MvPolynomial (Fin d) F),
        Polynomial.aeval (ιQ q) (p0.map toAdj.toRingHom) = ιQ (Polynomial.aeval q p0) := by
      intro p0
      induction p0 using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.map_add, map_add, map_add, ha, hb, map_add]
      | monomial n c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
        congr 1; exact hcomp c
    have hp_ev' : Polynomial.aeval q p = 0 := hp_ev
    rw [hev p, hp_ev', map_zero]
  have hKQ_alg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range t)) (FractionRing Q) := by
    refine ⟨fun x => ?_⟩
    refine Localization.induction_on x fun ⟨a, b⟩ => ?_
    have hb_ne : ιQ b.1 ≠ 0 :=
      (map_ne_zero_iff ιQ (IsFractionRing.injective Q (FractionRing Q))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
    have hmk : Localization.mk a b = ιQ a * (ιQ b.1)⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
      congr 1; apply mul_left_cancel₀ hb_ne
      rw [mul_inv_cancel₀ hb_ne, ← map_one ιQ]
      exact IsLocalization.mk'_spec' (FractionRing Q) (1 : Q) b
    rw [hmk]
    have ha := hQ_int a
    have hb := hQ_int b.1
    have hbinv : IsAlgebraic (Algebra.adjoin F (Set.range t)) (ιQ b.1)⁻¹ := by
      obtain ⟨p, hp_ne, hp_ev⟩ := hb
      refine ⟨p.reverse, mt Polynomial.reverse_eq_zero.mp hp_ne, ?_⟩
      haveI : Invertible (ιQ b.1) := invertibleOfNonzero hb_ne
      have hrev := Polynomial.eval₂_reverse_eq_zero_iff
        (algebraMap (Algebra.adjoin F (Set.range t)) (FractionRing Q)) (ιQ b.1) p
      rw [invOf_eq_inv] at hrev
      rw [Polynomial.aeval_def] at hp_ev ⊢
      exact hrev.mpr hp_ev
    exact ha.mul hbinv
  have htb : IsTranscendenceBasis F t :=
    ht_ind.isTranscendenceBasis_iff_isAlgebraic.mpr hKQ_alg
  have hcard := htb.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_id] at hcard
  rw [hd, ← hcard]

/-- `trdeg F (FractionRing (Polynomial F)) = 1` for any field `F`. -/
private lemma trdeg_fractionRing_polynomial.{u} (F : Type u) [Field F] :
    Algebra.trdeg F (FractionRing (Polynomial F)) = 1 := by
  have halg : Algebra.IsAlgebraic (Polynomial F) (FractionRing (Polynomial F)) := by
    refine ⟨fun x => ?_⟩
    refine Localization.induction_on x fun ⟨a, b⟩ => ?_
    refine ⟨Polynomial.C b.1 * Polynomial.X - Polynomial.C a, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial (Polynomial F) => p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, one_ne_zero, ite_false, sub_zero, Polynomial.coeff_zero] at hc
      exact mem_nonZeroDivisors_iff_ne_zero.mp b.2 hc
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
        Localization.mk_eq_mk', IsLocalization.mk'_spec', sub_self]
  have htb := (IsTranscendenceBasis.polynomial PUnit.{u + 1} F).algebraMap_comp (A := FractionRing (Polynomial F))
  have hc := htb.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_punit, Nat.cast_one, Cardinal.lift_one, Cardinal.lift_id] at hc
  exact hc.symm

private lemma trdeg_fractionRing_poly_tower.{u} {L E : Type u} [Field L] [Field E] [Algebra L E] :
    Algebra.trdeg L (FractionRing (Polynomial E)) = Algebra.trdeg L E + 1 := by
  have : FaithfulSMul L E :=
    ⟨fun {a b} hab => (algebraMap L E).injective (by simpa [Algebra.smul_def] using hab (1 : E))⟩
  have : FaithfulSMul E (FractionRing (Polynomial E)) :=
    ⟨fun {a b} hab => (algebraMap E (FractionRing (Polynomial E))).injective
      (by simpa [Algebra.smul_def] using hab (1 : FractionRing (Polynomial E)))⟩
  have h1 := trdeg_add_eq (A := FractionRing (Polynomial E)) L E
  rw [trdeg_fractionRing_polynomial E] at h1
  exact h1.symm

private lemma ker_aeval_baseField_eq_map {σ K0 : Type*} [Field K0]
    [Algebra BaseField K0] [Algebra L K0] [IsScalarTower L BaseField K0]
    (c : σ → K0) (Esub : IntermediateField L K0) (hcE : ∀ j, c j ∈ Esub)
    (hxK_trans : ¬ IsAlgebraic Esub
      (algebraMap BaseField K0 (algebraMap (Polynomial L) BaseField Polynomial.X))) :
    RingHom.ker (MvPolynomial.aeval (R := BaseField) c).toRingHom =
      (RingHom.ker (MvPolynomial.aeval (R := L) c).toRingHom).map
        (MvPolynomial.map (algebraMap L BaseField)) := by
  classical
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let xK : K0 := algebraMap BaseField K0 xB
  let ψL : MvPolynomial σ L →+* K0 := (MvPolynomial.aeval c).toRingHom
  let A_L : Ideal (MvPolynomial σ L) := RingHom.ker ψL
  let ιLB : L →+* BaseField := algebraMap L BaseField
  let A : Ideal (MvPolynomial σ BaseField) := A_L.map (MvPolynomial.map ιLB)
  let ψB : MvPolynomial σ BaseField →ₐ[BaseField] K0 := MvPolynomial.aeval c
  let cE : σ → Esub := fun j => ⟨c j, hcE j⟩
  apply le_antisymm
  · intro f hf
    have hcoeff_frac : ∀ u ∈ f.support, ∃ num den : Polynomial L, den ≠ 0 ∧
        algebraMap (Polynomial L) BaseField den * f.coeff u = algebraMap (Polynomial L) BaseField num := by
      intro u _
      obtain ⟨⟨num, den, hden⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) (f.coeff u)
      refine ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, ?_⟩
      rw [← hmk]; exact IsLocalization.mk'_spec' BaseField num ⟨den, hden⟩
    choose num den hden_ne hden_eq using fun u : f.support => hcoeff_frac u.1 u.2
    let D : Polynomial L := ∏ u ∈ f.support.attach, den u
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden_ne u
    let coeffP (u : f.support) : Polynomial L := (∏ v ∈ f.support.attach.erase u, den v) * num u
    have hcoeffP_eq : ∀ u : f.support,
        algebraMap (Polynomial L) BaseField D * f.coeff u.1 = algebraMap (Polynomial L) BaseField (coeffP u) := fun u => by
      have hDsplit : D = (∏ v ∈ f.support.attach.erase u, den v) * den u :=
        (Finset.prod_erase_mul _ _ (Finset.mem_attach _ u)).symm
      rw [hDsplit, map_mul, mul_assoc, hden_eq u, ← map_mul]
    let fP : Polynomial (MvPolynomial σ L) :=
      ∑ u ∈ f.support.attach,
        ∑ i ∈ (coeffP u).support, Polynomial.monomial i (MvPolynomial.monomial u.1 ((coeffP u).coeff i))
    have hfP_eq : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f =
        Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) fP := by
      dsimp only [fP]
      rw [← Polynomial.coe_eval₂RingHom, map_sum]
      conv_lhs => rw [← f.support_sum_monomial_coeff, Finset.mul_sum, ← Finset.sum_attach f.support]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sum, MvPolynomial.C_mul_monomial, hcoeffP_eq u]
      have hpoly_eq : algebraMap (Polynomial L) BaseField (coeffP u) =
          ∑ i ∈ (coeffP u).support, ιLB ((coeffP u).coeff i) * xB ^ i := by
        conv_lhs => rw [(coeffP u).as_sum_support_C_mul_X_pow]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; rfl
      rw [hpoly_eq, map_sum (MvPolynomial.monomial u.1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, MvPolynomial.map_monomial,
        ← MvPolynomial.C_pow, mul_comm (MvPolynomial.monomial u.1 _), MvPolynomial.C_mul_monomial, mul_comm]
    let ψE : MvPolynomial σ L →+* Esub := (MvPolynomial.aeval cE).toRingHom
    let pE : Polynomial Esub := fP.map ψE
    have hpE_xK : Polynomial.aeval xK pE = 0 := by
      have hev : ∀ q : Polynomial (MvPolynomial σ L),
          Polynomial.aeval xK (q.map ψE) =
            ψB (Polynomial.eval₂ (MvPolynomial.map ιLB) (MvPolynomial.C xB) q) := by
        intro q
        induction q using Polynomial.induction_on' with
        | add a b ha hb => rw [Polynomial.map_add, map_add, Polynomial.eval₂_add, map_add, ha, hb]
        | monomial n g =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]
          have h1 : algebraMap Esub K0 (ψE g) = ψB (MvPolynomial.map ιLB g) := by
            induction g using MvPolynomial.induction_on with
            | C a =>
              change algebraMap Esub K0 (MvPolynomial.aeval cE (MvPolynomial.C a)) =
                MvPolynomial.aeval c (MvPolynomial.map ιLB (MvPolynomial.C a))
              rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C,
                ← IsScalarTower.algebraMap_apply L Esub K0, IsScalarTower.algebraMap_apply L BaseField K0]
            | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
            | mul_X a j ha =>
              rw [map_mul, map_mul, map_mul, map_mul, ha]
              congr 1; simp [ψE, ψB, cE]
          have h2 : ψB (MvPolynomial.C xB) = xK := MvPolynomial.aeval_C c xB
          rw [h1, h2]
      have hf0 : ψB f = 0 := RingHom.mem_ker.mp hf
      rw [hev fP, ← hfP_eq, map_mul, hf0, mul_zero]
    have hpE_zero : pE = 0 := by
      by_contra hne
      exact hxK_trans ⟨pE, hne, hpE_xK⟩
    have hψE_val : ∀ g : MvPolynomial σ L, (ψE g : K0) = ψL g := fun g => by
      induction g using MvPolynomial.induction_on with
      | C a => simp [ψE, ψL]
      | add a b ha hb => rw [map_add, IntermediateField.coe_add, ha, hb, map_add]
      | mul_X a j ha => rw [map_mul, IntermediateField.coe_mul, ha, map_mul]; congr 1; simp [ψE, ψL, cE]
    have hfP_AL : ∀ i : ℕ, fP.coeff i ∈ A_L := fun i => by
      have hc := congrArg (fun p : Polynomial Esub => p.coeff i) hpE_zero
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
      have hval := congrArg Subtype.val hc
      rw [hψE_val] at hval
      exact RingHom.mem_ker.mpr hval
    have hDf_A : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f ∈ A := by
      rw [hfP_eq, Polynomial.eval₂_eq_sum_range]
      refine Ideal.sum_mem A fun i _ => Ideal.mul_mem_right _ A (Ideal.mem_map_of_mem _ (hfP_AL i))
    have hDB_ne : algebraMap (Polynomial L) BaseField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hD_ne
    have hf_eq : f = MvPolynomial.C (algebraMap (Polynomial L) BaseField D)⁻¹ *
        (MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * f) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hDB_ne, map_one, one_mul]
    rw [hf_eq]; exact Ideal.mul_mem_left A _ hDf_A
  · rw [Ideal.map_le_iff_le_comap]
    have heq : ∀ g : MvPolynomial σ L, ψB (MvPolynomial.map ιLB g) = ψL g := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        change MvPolynomial.aeval c (MvPolynomial.map ιLB (MvPolynomial.C a)) = MvPolynomial.aeval c (MvPolynomial.C a)
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply L BaseField K0]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha]; congr 1; simp [ψB, ψL]
    intro g hg
    change ψB (MvPolynomial.map ιLB g) = 0
    rw [heq g]; exact RingHom.mem_ker.mp hg

private lemma trdeg_contradiction_of_surj.{u} {L B σ E : Type u}
    [Field L] [Field B] [Field E] [Algebra L B] [Algebra L E]
    (Pτ : Ideal (MvPolynomial σ B)) [Pτ.IsPrime]
    (evτ : MvPolynomial σ B →+* FractionRing (Polynomial E))
    (hPτ_mem : ∀ x ∈ Pτ, evτ x = 0)
    (hPτ_ker : ∀ x, evτ x = 0 → x ∈ Pτ)
    (hsurj : Function.Surjective (fracLiftQuot Pτ evτ hPτ_mem hPτ_ker))
    (hcomm : ∀ a : L, evτ (MvPolynomial.C (algebraMap L B a)) =
      algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.C (algebraMap L E a)))
    {r : ℕ}
    (hB : Algebra.trdeg L B = 1)
    (hE : Algebra.trdeg L E = ((1 + r : ℕ) : Cardinal))
    (hPτ : Algebra.trdeg B (FractionRing (MvPolynomial σ B ⧸ Pτ)) ≤ (r : Cardinal)) :
    False := by
  letI : IsDomain (MvPolynomial σ B ⧸ Pτ) := Ideal.Quotient.isDomain Pτ
  let Kτ := FractionRing (MvPolynomial σ B ⧸ Pτ)
  let KT := FractionRing (Polynomial E)
  have hKT : Algebra.trdeg L KT = ((2 + r : ℕ) : Cardinal) := by
    rw [trdeg_fractionRing_poly_tower (L := L) (E := E), hE]
    push_cast; ring
  have heq : Algebra.trdeg L Kτ = Algebra.trdeg L KT :=
    trdeg_eq_of_fracLiftQuot Pτ evτ hPτ_mem hPτ_ker hsurj fun a => by
      rw [fracPoly_algebraMap_apply a, hcomm a]
  have hKτ : Algebra.trdeg L Kτ ≤ ((1 + r : ℕ) : Cardinal) := by
    have : FaithfulSMul L B :=
      ⟨fun {a b} hab => (algebraMap L B).injective (by simpa [Algebra.smul_def] using hab (1 : B))⟩
    have : FaithfulSMul B Kτ :=
      ⟨fun {a b} hab => (algebraMap B Kτ).injective (by simpa [Algebra.smul_def] using hab (1 : Kτ))⟩
    have h1 := trdeg_add_eq (A := Kτ) L B
    rw [hB] at h1
    rw [← h1]
    calc (1 : Cardinal) + Algebra.trdeg B Kτ
        ≤ 1 + (r : Cardinal) := add_le_add le_rfl hPτ
      _ = ((1 + r : ℕ) : Cardinal) := by push_cast; rfl
  rw [hKT] at heq
  rw [heq] at hKτ
  have hnat : 2 + r ≤ 1 + r := Nat.cast_le.mp hKτ
  omega

private lemma p7000_prime : Nat.Prime p7000 :=
  (CharP.char_is_prime_or_zero K p7000).resolve_right (by decide)

private lemma clearedDeriv_zero (R : Poly4) (k : ℕ) :
    clearedDeriv 2 R k 0 = sepH 2 R ^ (2 * (k - 2) - 1) * MvPolynomial.X 0 := by
  unfold clearedDeriv; simp

private lemma clearedDeriv_one (R : Poly4) (k : ℕ) :
    clearedDeriv 2 R k 1 = sepH 2 R ^ (2 * (k - 2) - 1) * MvPolynomial.X 1 := by
  unfold clearedDeriv; simp

private lemma clearedDeriv_two (R : Poly4) (k : ℕ) :
    clearedDeriv 2 R k 2 = sepH 2 R ^ (2 * (k - 2) - 1) * (2 * MvPolynomial.X 2) := by
  unfold clearedDeriv; simp

private lemma clearedDeriv_add_three (R : Poly4) (k r : ℕ) :
    clearedDeriv 2 R k (r + 3) =
      sepH 2 R ^ (2 * (k - 2) - 1 - (2 * (r + 1) - 1)) * numH 2 R (r + 1) := by
  unfold clearedDeriv
  simp only [show r + 3 ≠ 0 by omega, show r + 3 ≠ 1 by omega, show r + 3 ≠ 2 by omega,
    false_and, ite_false, show r + 3 - 2 = r + 1 by omega]

/-- Polynomial-ring derivative evaluation of `numH 2 R j` and `clearedDeriv 2 R k j` over any field `E`
extending `L` (`CharP E p7000`). -/
private lemma evalT_clearedDeriv_and_numH {E : Type*} [Field E] [Algebra L E]
    {R : Poly4} (hRZ : IsZFree R) {k : ℕ} (hk : 3 ≤ k)
    (U : Polynomial E) :
    let KT := FractionRing (Polynomial E)
    let ιT := algebraMap (Polynomial E) KT
    let embBT : BaseField →+* KT :=
      IsFractionRing.lift (g := ιT.comp (Polynomial.mapRingHom (algebraMap L E)))
        ((IsFractionRing.injective (Polynomial E) KT).comp
          (Polynomial.map_injective _ (RingHom.injective (algebraMap L E))))
    let ptT : Fin 4 → KT := ![ιT U, ιT U.derivative, ιT (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative), 0]
    let evτ : Poly4 →+* KT := MvPolynomial.eval₂Hom embBT ptT
    evτ R = 0 →
    (∀ j : ℕ, 1 ≤ j →
      evτ (numH 2 R j) = evτ (sepH 2 R) ^ (2 * j - 1) * ιT (Polynomial.derivative^[j + 2] U)) ∧
    (∀ r : ℕ, r ≤ k →
      evτ (clearedDeriv 2 R k r) = evτ (sepH 2 R) ^ (2 * (k - 2) - 1) * ιT (Polynomial.derivative^[r] U)) := by
  intro KT ιT embBT ptT evτ hR0
  have h2E : (2 : E) ≠ 0 := by
    have h2L : (2 : L) ≠ 0 := by
      have h2K : (2 : K) ≠ 0 := by decide
      rw [show (2 : L) = algebraMap K L 2 by rw [map_ofNat]]
      exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr h2K
    rw [show (2 : E) = algebraMap L E 2 by rw [map_ofNat]]
    exact (map_ne_zero_iff (algebraMap L E) (RingHom.injective _)).mpr h2L
  have h2KT_eq : (2 : KT) = ιT (Polynomial.C (2 : E)) := by rw [map_ofNat, map_ofNat]
  have h2KT : (2 : KT) ≠ 0 := by
    rw [h2KT_eq]
    exact (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial E) KT)).mpr
      (Polynomial.C_ne_zero.mpr h2E)
  have h2inv_KT : ιT (Polynomial.C (2 : E)⁻¹) = (2 : KT)⁻¹ := by
    apply mul_left_cancel₀ h2KT
    rw [mul_inv_cancel₀ h2KT, h2KT_eq, ← map_mul, ← map_mul, mul_inv_cancel₀ h2E, map_one, map_one]
  let δR : Polynomial E → KT := fun p => ιT p.derivative
  have hδR_add : ∀ a b, δR (a + b) = δR a + δR b := fun a b => by simp [δR]
  have hδR_mul : ∀ a b, δR (a * b) = ιT a * δR b + ιT b * δR a := fun a b => by
    simp only [δR, Polynomial.derivative_mul, map_add, map_mul]; ring
  let dT : KT → KT := derivFrac δR hδR_add hδR_mul
  have hdT_add : ∀ x y : KT, dT (x + y) = dT x + dT y := derivFrac_add δR hδR_add hδR_mul
  have hdT_mul : ∀ x y : KT, dT (x * y) = x * dT y + y * dT x := derivFrac_mul δR hδR_add hδR_mul
  have hdT_zero : dT 0 = 0 := derivFrac_zero δR hδR_add hδR_mul
  have hdT_pow : ∀ (x : KT) (n : ℕ), dT (x ^ n) = (n : KT) * x ^ (n - 1) * dT x := derivFrac_pow δR hδR_add hδR_mul
  have hdT_ι : ∀ p : Polynomial E, dT (ιT p) = ιT p.derivative :=
    fun p => derivFrac_algebraMap δR hδR_add hδR_mul p
  have hdT_emb : ∀ c : BaseField, dT (embBT c) = embBT (dX c) := by
    intro c
    refine Localization.induction_on c fun ⟨a, b⟩ => ?_
    have hb0 : b.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hbB : algebraMap (Polynomial L) BaseField b.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hb0
    have hmk : Localization.mk a b = algebraMap (Polynomial L) BaseField a * (algebraMap (Polynomial L) BaseField b.1)⁻¹ := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
      congr 1; apply mul_left_cancel₀ hbB
      rw [mul_inv_cancel₀ hbB, ← map_one (algebraMap (Polynomial L) BaseField)]
      exact IsLocalization.mk'_spec' BaseField (1 : Polynomial L) b
    have hemb_alg : ∀ p : Polynomial L, embBT (algebraMap (Polynomial L) BaseField p) =
        ιT (p.map (algebraMap L E)) := fun p => IsFractionRing.lift_algebraMap _ p
    have hdT_inv : ∀ x : KT, x ≠ 0 → dT x⁻¹ = - (x * x)⁻¹ * dT x := by
      intro x hx
      have h1 := hdT_mul x x⁻¹
      rw [mul_inv_cancel₀ hx, ← map_one ιT, hdT_ι, Polynomial.derivative_one, map_zero] at h1
      apply mul_left_cancel₀ (mul_ne_zero hx hx)
      calc (x * x) * dT x⁻¹ = x * (x * dT x⁻¹) := by ring
        _ = x * (- (x⁻¹ * dT x)) := by congr 1; linear_combination -h1
        _ = - ((x * x⁻¹) * dT x) := by ring
        _ = - dT x := by rw [mul_inv_cancel₀ hx, one_mul]
        _ = (x * x) * (-(x * x)⁻¹ * dT x) := by
          rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hx hx), one_mul]
    rw [dX_mk, hmk, map_mul, map_inv₀, hdT_mul, hemb_alg, hemb_alg]
    have hneT : ιT (b.1.map (algebraMap L E)) ≠ 0 :=
      (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial E) KT)).mpr
        ((Polynomial.map_ne_zero_iff (RingHom.injective (algebraMap L E))).mpr hb0)
    rw [hdT_inv _ hneT, hdT_ι, hdT_ι, Polynomial.derivative_map, Polynomial.derivative_map,
      map_div₀, map_sub, map_mul, map_mul, map_pow, hemb_alg, hemb_alg, hemb_alg, hemb_alg]
    field_simp [hneT]
    ring
  have hdT_ev : ∀ f : Poly4, IsZFree f →
      dT (evτ f) = evτ (D2 f) + evτ (sepH 2 f) * ιT (Polynomial.derivative^[3] U) := by
    intro f hfZ
    have hgen : ∀ g : Poly4, dT (evτ g) = evτ (pderivX g) +
        ∑ i : Fin 4, evτ (MvPolynomial.pderiv i g) * dT (ptT i) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c =>
        simp only [evτ, MvPolynomial.eval₂Hom_C, pderivX_C, MvPolynomial.pderiv_C, map_zero,
          zero_mul, Finset.sum_const_zero, add_zero]
        exact hdT_emb c
      | add a b ha hb =>
        rw [map_add, hdT_add, ha, hb, pderivX_add, map_add]
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
        ring
      | mul_X a i ha =>
        rw [map_mul, hdT_mul, ha, pderivX_mul, pderivX_X, mul_zero, add_zero, map_mul]
        simp_rw [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply,
          map_add, map_mul, add_mul, Finset.sum_add_distrib]
        have hxi : ∑ j : Fin 4, evτ a * evτ (if i = j then (1 : Poly4) else 0) * dT (ptT j) =
            evτ a * dT (ptT i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hxi]
        have hsum_mul : ∑ j : Fin 4, evτ (MvPolynomial.X i) * evτ (MvPolynomial.pderiv j a) * dT (ptT j) =
            evτ (MvPolynomial.X i) * ∑ j : Fin 4, evτ (MvPolynomial.pderiv j a) * dT (ptT j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_mul, show evτ (MvPolynomial.X i) = ptT i from MvPolynomial.eval₂Hom_X' _ _ i]
        ring
    rw [hgen f, Fin.sum_univ_four]
    have hp3 : MvPolynomial.pderiv 3 f = 0 := by
      ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hmem : m + Finsupp.single 3 1 ∈ f.support
      · have := hfZ _ hmem; simp at this
      · rw [MvPolynomial.notMem_support_iff.mp hmem]; simp
    have hd0 : dT (ptT 0) = ptT 1 := by simp [ptT, hdT_ι]
    have hd1 : dT (ptT 1) = 2 * ptT 2 := by
      simp only [ptT, Matrix.cons_val_one, Matrix.cons_val, hdT_ι]
      rw [map_mul, h2inv_KT]
      field_simp [h2KT]
    have hd2 : dT (ptT 2) = (2 : KT)⁻¹ * ιT (Polynomial.derivative^[3] U) := by
      change dT (ιT (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative)) = _
      rw [hdT_ι, Polynomial.derivative_C_mul, map_mul, h2inv_KT]; rfl
    rw [hp3, map_zero, zero_mul, add_zero, hd0, hd1, hd2]
    have hX1 : ptT 1 = evτ (MvPolynomial.X 1) := (MvPolynomial.eval₂Hom_X' _ _ 1).symm
    have hX2 : ptT 2 = evτ (MvPolynomial.X 2) := (MvPolynomial.eval₂Hom_X' _ _ 2).symm
    have h2inv : embBT (2 : BaseField)⁻¹ = (2 : KT)⁻¹ := by rw [map_inv₀, map_ofNat]
    simp only [D2, sepH, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, map_add, map_mul, map_ofNat,
      evτ, MvPolynomial.eval₂Hom_C, h2inv]
    rw [hX1, hX2]; ring
  have hflow_ev : ∀ f : Poly4, IsZFree f → evτ (flowH 2 R f) = evτ (sepH 2 R) * dT (evτ f) := by
    intro f hfZ
    have hRder := hdT_ev R hRZ
    rw [hR0, hdT_zero] at hRder
    have hB1 : evτ (B1H 2 R) = evτ (sepH 2 R) * ιT (Polynomial.derivative^[3] U) := by
      rw [B1H, Dh, ite_eq_right (by decide), map_neg]
      linear_combination hRder
    rw [flowH, Dh, ite_eq_right (by decide), map_add, map_mul, map_mul, hB1, hdT_ev f hfZ]
    ring
  have hnum : ∀ j : ℕ, 1 ≤ j →
      evτ (numH 2 R j) = evτ (sepH 2 R) ^ (2 * j - 1) * ιT (Polynomial.derivative^[j + 2] U) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero =>
        simp only [Nat.zero_add, Nat.mul_one, show 2 - 1 = 1 by decide, pow_one, numH]
        have hRder := hdT_ev R hRZ
        rw [hR0, hdT_zero] at hRder
        rw [B1H, Dh, ite_eq_right (by decide), map_neg]
        linear_combination hRder
      | succ j =>
        have hprev := ih (Nat.succ_pos j)
        rw [numH, map_sub, map_mul, map_mul, map_mul,
          hflow_ev _ (isZFree_numH 2 hRZ (j + 1)), hflow_ev _ (isZFree_sepH 2 hRZ), hprev,
          hdT_mul, hdT_pow, hdT_ι]
        have hembN : evτ (MvPolynomial.C ((2 * (j + 1) - 1 : ℕ) : BaseField)) = ((2 * (j + 1) - 1 : ℕ) : KT) := by
          dsimp only [evτ]; rw [MvPolynomial.eval₂Hom_C, map_natCast]
        rw [hembN]
        have hiter : (Polynomial.derivative^[j + 1 + 2] U).derivative =
            Polynomial.derivative^[j + 1 + 1 + 2] U := by
          change (Polynomial.derivative^[j + 3] U).derivative = Polynomial.derivative^[j + 4] U
          exact (Function.iterate_succ_apply' Polynomial.derivative (j + 3) U).symm
        let m := 2 * (j + 1) - 2
        have hm1 : 2 * (j + 1) - 1 = m + 1 := by omega
        have hm2 : 2 * (j + 1 + 1) - 1 = m + 3 := by omega
        rw [hiter, hm1, hm2, Nat.add_sub_cancel]
        ring
  refine ⟨hnum, fun r hr => ?_⟩
  have hS2 : ∀ m n : ℕ, m ≤ n → evτ (sepH 2 R) ^ (n - m) * evτ (sepH 2 R) ^ m = evτ (sepH 2 R) ^ n := fun m n hmn => by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  match r with
  | 0 =>
    rw [clearedDeriv_zero, map_mul, map_pow]
    simp only [Function.iterate_zero, id_eq, evτ, MvPolynomial.eval₂Hom_X', ptT, Matrix.cons_val_zero]
  | 1 =>
    rw [clearedDeriv_one, map_mul, map_pow]
    simp only [Function.iterate_one, evτ, MvPolynomial.eval₂Hom_X', ptT, Matrix.cons_val_one, Matrix.cons_val_zero]
  | 2 =>
    rw [clearedDeriv_two, map_mul, map_mul, map_ofNat, map_pow,
      show evτ (MvPolynomial.X 2) = ptT 2 from MvPolynomial.eval₂Hom_X' _ _ 2]
    change evτ (sepH 2 R) ^ (2 * (k - 2) - 1) * (2 * ιT (Polynomial.C (2 : E)⁻¹ * U.derivative.derivative)) =
      evτ (sepH 2 R) ^ (2 * (k - 2) - 1) * ιT U.derivative.derivative
    rw [map_mul, h2inv_KT]
    field_simp [h2KT]
  | r + 3 =>
    have hj_pos : 1 ≤ r + 1 := Nat.succ_pos r
    have hj_le : 2 * (r + 1) - 1 ≤ 2 * (k - 2) - 1 := by omega
    rw [clearedDeriv_add_three, map_mul, map_pow, hnum (r + 1) hj_pos, ← mul_assoc, hS2 _ _ hj_le]

/-- Polynomial Taylor identity over any field `F` with `CharP F p7000`: for `k < p7000`, `x0 : F`,
and any jet values `y : ℕ → F`, defining `c j = (j!)⁻¹ * ∑_{m=0}^{k-j} ((-x0)^m / m!) * y(j + m)`
gives `∑_{j=0}^k C (c j) * X^j = ∑_{r=0}^k C (y r / r!) * (X - C x0)^r` in `F[X]`. -/
private lemma poly_taylor_from_jets {F : Type*} [Field F] [CharP F p7000]
    {k : ℕ} (hk : k < p7000) (x0 : F) (y : ℕ → F) :
    let c : ℕ → F := fun j =>
      ((j.factorial : ℕ) : F)⁻¹ *
        ∑ m ∈ Finset.range (k + 1 - j), (-x0) ^ m * ((m.factorial : ℕ) : F)⁻¹ * y (j + m)
    ∑ j ∈ Finset.range (k + 1), Polynomial.C (c j) * Polynomial.X ^ j =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C (y r * ((r.factorial : ℕ) : F)⁻¹) * (Polynomial.X - Polynomial.C x0) ^ r := by
  intro c
  have hfac_ne : ∀ n ≤ k, ((n.factorial : ℕ) : F) ≠ 0 := fun n hn => by
    have hlt : n < p7000 := lt_of_le_of_lt hn hk
    intro h0
    have hdvd : p7000 ∣ n.factorial := (CharP.cast_eq_zero_iff F p7000 n.factorial).mp h0
    have hle : p7000 ≤ n := p7000_prime.dvd_factorial.mp hdvd
    omega
  apply AddMonoidAlgebra.ext; ext j
  change (∑ i ∈ Finset.range (k + 1), Polynomial.C (c i) * Polynomial.X ^ i).coeff j =
    (∑ r ∈ Finset.range (k + 1),
      Polynomial.C (y r * ((r.factorial : ℕ) : F)⁻¹) * (Polynomial.X - Polynomial.C x0) ^ r).coeff j
  rw [← Polynomial.lcoeff_apply, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  by_cases hj : j ≤ k
  · rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_X_pow_self, mul_one]
      have hpow_coeff : ∀ r : ℕ, ((Polynomial.X - Polynomial.C x0) ^ r).coeff j =
          if j ≤ r then ((r.choose j : ℕ) : F) * (-x0) ^ (r - j) else 0 := by
        intro r
        rw [sub_eq_add_neg, add_pow, ← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply]
        by_cases hjr : j ≤ r
        · rw [ite_eq_left hjr, Finset.sum_eq_single j]
          · rw [show Polynomial.X ^ j * (-Polynomial.C x0) ^ (r - j) * ((r.choose j : ℕ) : Polynomial F) =
                Polynomial.C (((r.choose j : ℕ) : F) * (-x0) ^ (r - j)) * Polynomial.X ^ j by
                simp only [← map_neg, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring,
              Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
          · intro i _ hij
            rw [show Polynomial.X ^ i * (-Polynomial.C x0) ^ (r - i) * ((r.choose i : ℕ) : Polynomial F) =
                Polynomial.C (((r.choose i : ℕ) : F) * (-x0) ^ (r - i)) * Polynomial.X ^ i by
                simp only [← map_neg, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring,
              Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hij)]
          · intro hni; exact (hni (Finset.mem_range.mpr (by omega))).elim
        · rw [ite_eq_right hjr]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [show Polynomial.X ^ i * (-Polynomial.C x0) ^ (r - i) * ((r.choose i : ℕ) : Polynomial F) =
              Polynomial.C (((r.choose i : ℕ) : F) * (-x0) ^ (r - i)) * Polynomial.X ^ i by
              simp only [← map_neg, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring,
            Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      simp_rw [hpow_coeff]
      dsimp only [c]
      rw [Finset.mul_sum]
      -- Reindex `r = j + m` (`m ∈ range (k + 1 - j)`).
      rw [show ∑ r ∈ Finset.range (k + 1),
          y r * ((r.factorial : ℕ) : F)⁻¹ * (if j ≤ r then ((r.choose j : ℕ) : F) * (-x0) ^ (r - j) else 0) =
          ∑ r ∈ (Finset.range (k + 1)).filter (fun r => j ≤ r),
            y r * ((r.factorial : ℕ) : F)⁻¹ * (((r.choose j : ℕ) : F) * (-x0) ^ (r - j)) by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring]
      refine Finset.sum_nbij (fun m => j + m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro m1 _ m2 _ h; dsimp only at h; omega
      · intro r hr; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
        exact ⟨r - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), show j + (r - j) = r by omega⟩
      · intro m hm
        have hmk : j + m ≤ k := by rw [Finset.mem_range] at hm; omega
        have hch : (((j + m).choose j : ℕ) : F) * ((j.factorial : ℕ) : F) * ((m.factorial : ℕ) : F) =
            (((j + m).factorial : ℕ) : F) := by
          have hnat : (j + m).choose j * j.factorial * m.factorial = (j + m).factorial := by
            have := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + m by omega)
            simpa [Nat.add_sub_cancel_left] using this
          have hc := congrArg (Nat.cast : ℕ → F) hnat
          simpa only [Nat.cast_mul] using hc
        have hfj := hfac_ne j hj
        have hfm := hfac_ne m (by omega)
        have hfjm := hfac_ne (j + m) hmk
        rw [Nat.add_sub_cancel_left]
        have hratio : (((j + m).factorial : ℕ) : F)⁻¹ * (((j + m).choose j : ℕ) : F) =
            ((j.factorial : ℕ) : F)⁻¹ * ((m.factorial : ℕ) : F)⁻¹ := by
          field_simp [hfj, hfm, hfjm]
          linear_combination hch
        calc ((j.factorial : ℕ) : F)⁻¹ * ((-x0) ^ m * ((m.factorial : ℕ) : F)⁻¹ * y (j + m))
            = y (j + m) * (((j.factorial : ℕ) : F)⁻¹ * ((m.factorial : ℕ) : F)⁻¹) * (-x0) ^ m := by ring
          _ = y (j + m) * ((((j + m).factorial : ℕ) : F)⁻¹ * (((j + m).choose j : ℕ) : F)) * (-x0) ^ m := by
                rw [hratio]
          _ = y (j + m) * (((j + m).factorial : ℕ) : F)⁻¹ * ((((j + m).choose j : ℕ) : F) * (-x0) ^ m) := by ring
    · intro i _ hij; rw [Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hij), mul_zero]
    · intro hnj; exact (hnj (Finset.mem_range.mpr (by omega))).elim
  · rw [Finset.sum_eq_zero (fun i hi => by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero])]
    symm
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hdeg : ((Polynomial.X - Polynomial.C x0) ^ r).natDegree ≤ r :=
      Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- Reverse Taylor identity: for any polynomial `p : Polynomial F` (`CharP F p7000`, `p.natDegree ≤ k < p7000`),
evaluating `((j!)⁻¹) * ∑_{m=0}^{k-j} ((-T)^m / m!) * p^{(j+m)}(T)` in `F[T]` recovers `C (p.coeff j)`. -/
private lemma poly_taylor_recover_coeff {F : Type*} [Field F] [CharP F p7000]
    {k : ℕ} (hk : k < p7000) (p : Polynomial F) (hdeg : p.natDegree ≤ k) (j : ℕ) (hj : j ≤ k) :
    Polynomial.C ((j.factorial : ℕ) : F)⁻¹ *
      ∑ m ∈ Finset.range (k + 1 - j),
        (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ * (Polynomial.derivative^[j + m] p) =
      Polynomial.C (p.coeff j) := by
  have hfac_ne : ∀ n ≤ k, ((n.factorial : ℕ) : F) ≠ 0 := fun n hn => by
    have hlt : n < p7000 := lt_of_le_of_lt hn hk
    intro h0
    have hdvd : p7000 ∣ n.factorial := (CharP.cast_eq_zero_iff F p7000 n.factorial).mp h0
    have hle : p7000 ≤ n := p7000_prime.dvd_factorial.mp hdvd
    omega
  -- Prove term-by-term for each monomial `C a * X^d` (`d ≤ k`) and sum over `d ∈ range (k + 1)`!
  have hmon : ∀ (d : ℕ) (a : F), d ≤ k →
      Polynomial.C ((j.factorial : ℕ) : F)⁻¹ *
        ∑ m ∈ Finset.range (k + 1 - j),
          (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
            (Polynomial.derivative^[j + m] (Polynomial.C a * Polynomial.X ^ d)) =
        Polynomial.C (if d = j then a else 0) := by
    intro d a hd
    have hder : ∀ r : ℕ, Polynomial.derivative^[r] (Polynomial.C a * Polynomial.X ^ d) =
        if r ≤ d then Polynomial.C (a * ((d.choose r : ℕ) : F) * ((r.factorial : ℕ) : F)) * Polynomial.X ^ (d - r)
        else 0 := by
      intro r
      have hhd := congrFun (Polynomial.factorial_smul_hasseDeriv (R := F) r) (Polynomial.C a * Polynomial.X ^ d)
      rw [← hhd, LinearMap.smul_apply, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.hasseDeriv_monomial, nsmul_eq_mul]
      by_cases hrd : r ≤ d
      · rw [ite_eq_left hrd, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_eq_natCast]
        simp only [map_mul]; ring
      · rw [ite_eq_right hrd, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    simp_rw [hder]
    by_cases hdj : d < j
    · rw [ite_eq_right (by omega : d ≠ j), map_zero]
      have h0 : ∑ m ∈ Finset.range (k + 1 - j),
          (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
            (if j + m ≤ d then Polynomial.C (a * ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F)) *
              Polynomial.X ^ (d - (j + m)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [ite_eq_right (by omega), mul_zero]
      rw [h0, mul_zero]
    · by_cases hdeq : d = j
      · subst hdeq
        rw [ite_eq_left rfl, Finset.sum_eq_single 0]
        · simp only [Nat.add_zero, le_refl, ite_true, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
            inv_one, map_one, Nat.choose_self, Nat.sub_self, mul_one]
          rw [← map_mul, mul_comm, mul_assoc, mul_inv_cancel₀ (hfac_ne d hd), mul_one]
        · intro m _ hm0; rw [ite_eq_right (by omega), mul_zero]
        · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      · have hjlt : j < d := by omega
        rw [ite_eq_right hdeq, map_zero]
        -- For `j < d`, the sum over `m ∈ range (d - j + 1)` is `C (a * d! / (d-j)!) * X^{d-j} * (1 - 1)^{d-j} = 0`!
        have hsub : ∑ m ∈ Finset.range (k + 1 - j),
            (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
              (if j + m ≤ d then Polynomial.C (a * ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F)) *
                Polynomial.X ^ (d - (j + m)) else 0) =
            ∑ m ∈ Finset.range (d - j + 1),
              Polynomial.C (a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ *
                (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m) * Polynomial.X ^ (d - j) := by
          rw [← Finset.sum_subset (Finset.range_mono (show d - j + 1 ≤ k + 1 - j by omega))]
          · refine Finset.sum_congr rfl fun m hm => ?_
            have hmd : m ≤ d - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [ite_eq_left (by omega)]
            have hpowX : (-Polynomial.X : Polynomial F) ^ m * Polynomial.X ^ (d - (j + m)) =
                Polynomial.C ((-1 : F) ^ m) * Polynomial.X ^ (d - j) := by
              rw [show (-Polynomial.X : Polynomial F) = Polynomial.C (-1 : F) * Polynomial.X by simp,
                mul_pow, ← map_pow, mul_assoc, ← pow_add, show m + (d - (j + m)) = d - j by omega]
            have hfac_id : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                ((m.factorial : ℕ) : F)⁻¹ =
                ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ * (((d - j).choose m : ℕ) : F) := by
              have h1 : (d.choose (j + m) * (j + m).factorial * (d - (j + m)).factorial : ℕ) = d.factorial :=
                Nat.choose_mul_factorial_mul_factorial (by omega)
              have h2 : ((d - j).choose m * m.factorial * (d - j - m).factorial : ℕ) = (d - j).factorial :=
                Nat.choose_mul_factorial_mul_factorial (by omega)
              have h1F : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                  (((d - (j + m)).factorial : ℕ) : F) = ((d.factorial : ℕ) : F) := by
                have hc := congrArg (Nat.cast : ℕ → F) h1
                simpa only [Nat.cast_mul] using hc
              have h2F : (((d - j).choose m : ℕ) : F) * ((m.factorial : ℕ) : F) *
                  (((d - (j + m)).factorial : ℕ) : F) = (((d - j).factorial : ℕ) : F) := by
                rw [show d - (j + m) = d - j - m by omega]
                have hc := congrArg (Nat.cast : ℕ → F) h2
                simpa only [Nat.cast_mul] using hc
              have hfm := hfac_ne m (by omega)
              have hfdj := hfac_ne (d - j) (by omega)
              have hfdjm := hfac_ne (d - (j + m)) (by omega)
              have hnum : ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                  (((d - j).factorial : ℕ) : F) =
                  ((d.factorial : ℕ) : F) * (((d - j).choose m : ℕ) : F) * ((m.factorial : ℕ) : F) :=
                mul_right_cancel₀ hfdjm (by
                  linear_combination (((d - j).factorial : ℕ) : F) * h1F - ((d.factorial : ℕ) : F) * h2F)
              field_simp [hfm, hfdj]
              linear_combination hnum
            calc (-Polynomial.X : Polynomial F) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
                    (Polynomial.C (a * ((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F)) *
                      Polynomial.X ^ (d - (j + m)))
                = Polynomial.C (a * (((d.choose (j + m) : ℕ) : F) * (((j + m).factorial : ℕ) : F) *
                    ((m.factorial : ℕ) : F)⁻¹)) * ((-Polynomial.X) ^ m * Polynomial.X ^ (d - (j + m))) := by
                      simp only [map_mul]; ring
              _ = Polynomial.C (a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ *
                    (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m) * Polynomial.X ^ (d - j) := by
                      rw [hfac_id, hpowX]; simp only [map_mul]; ring
          · intro m _ hm; rw [Finset.mem_range] at hm; rw [ite_eq_right (by omega), mul_zero]
        rw [hsub, ← Finset.sum_mul, ← map_sum]
        have hbin0 : ∑ m ∈ Finset.range (d - j + 1),
            a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ *
              (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m = 0 := by
          have hfact : ∑ m ∈ Finset.range (d - j + 1),
              a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹ *
                (((d - j).choose m : ℕ) : F) * (-1 : F) ^ m =
              (a * ((d.factorial : ℕ) : F) * (((d - j).factorial : ℕ) : F)⁻¹) *
                ∑ m ∈ Finset.range (d - j + 1), (-1 : F) ^ m * (1 : F) ^ (d - j - m) * (((d - j).choose m : ℕ) : F) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [one_pow, mul_one]; ring
          rw [hfact, ← add_pow, show (-1 : F) + 1 = 0 by ring, zero_pow (by omega), mul_zero]
        rw [hbin0, map_zero, zero_mul, mul_zero]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := p) (Nat.lt_succ_of_le hdeg)]
  have hlin : ∀ r : ℕ, Polynomial.derivative^[r] (∑ d ∈ Finset.range (k + 1), Polynomial.C (p.coeff d) * Polynomial.X ^ d) =
      ∑ d ∈ Finset.range (k + 1), Polynomial.derivative^[r] (Polynomial.C (p.coeff d) * Polynomial.X ^ d) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ih, map_sum]; simp_rw [← Function.iterate_succ_apply']
  simp_rw [hlin, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hsum_eq : ∑ d ∈ Finset.range (k + 1),
      Polynomial.C ((j.factorial : ℕ) : F)⁻¹ *
        ∑ m ∈ Finset.range (k + 1 - j),
          (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : F)⁻¹ *
            Polynomial.derivative^[j + m] (Polynomial.C (p.coeff d) * Polynomial.X ^ d) =
      ∑ d ∈ Finset.range (k + 1), Polynomial.C (if d = j then p.coeff d else 0) :=
    Finset.sum_congr rfl fun d hd => hmon d (p.coeff d) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
  rw [Finset.mul_sum, hsum_eq, Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro d _ hdj; rw [ite_eq_right hdj, map_zero]
  · intro hnj; exact (hnj (Finset.mem_range.mpr (by omega))).elim

/-- Cleared Taylor coefficient numerator `c_j_num ∈ Poly4` representing `S^{2(k-2)-1} * c_j`. -/
def coeffNum (R : Poly4) (k j : ℕ) : Poly4 :=
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  MvPolynomial.C ((j.factorial : ℕ) : BaseField)⁻¹ *
    ∑ m ∈ Finset.range (k + 1 - j),
      MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv 2 R k (j + m)

/-- Universal jet-map `φP : Poly4 →ₐ[BaseField] BaseField[c_0, ..., c_k]` sending
`Y ↦ ∑ c_j X^j`, `Z ↦ ∑ j c_j X^{j-1}`, `E ↦ ∑ (j(j-1)/2) c_j X^{j-2}`, `z ↦ 0`. -/
def jetCoeffAlgHom (k : ℕ) : Poly4 →ₐ[BaseField] MvPolynomial (Fin (k + 1)) BaseField :=
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  MvPolynomial.aeval
    ![∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j,
      ∑ j : Fin (k + 1), MvPolynomial.C ((j : BaseField) * xB ^ ((j : ℕ) - 1)) * MvPolynomial.X j,
      ∑ j : Fin (k + 1), MvPolynomial.C ((2 : BaseField)⁻¹ * (j : BaseField) * (((j : ℕ) - 1 : ℕ) : BaseField) *
        xB ^ ((j : ℕ) - 2)) * MvPolynomial.X j,
      0]

set_option maxHeartbeats 8000000 in
/-- **Unified Differential-Invariant Trajectory Theorem (`invariant_trajectory_char_p`):**
For any `flowH 2 R`-invariant prime `I0` of dimension `r ∈ {1, 2}` containing `S_R` and `B_{k-1}`
with `S = sepH 2 R ∉ I0` and `TrueWeightLT R k p7000`, produces the prime coefficient ideal
`A = A_L.map (map ιLB) ⊆ BaseField[c_0, ..., c_k]` of dimension `r` with `φP(S) ∉ A`,
containing all regular witness coefficient points, and admitting a surjective `BaseField`-algebra
map from `(Poly4 ⧸ I_cut)[1/S]` onto `BaseField[c] ⧸ A_cut` whenever `φP(S)` is a unit mod `A_cut`. -/
theorem invariant_trajectory_char_pS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_lo : b7000 ≤ k) (hk_hi : k ≤ b7000 + 4527)
    {R : Poly4} (hRirr : Irreducible R) (hRZ : IsZFree R)
    (hwt : TrueWeightLT R k p7000)
    {I0 : Ideal Poly4} (hI0_prime : I0.IsPrime)
    (hSR_le : staticSurfaceIdeal R ≤ I0)
    (hS_not : sepH 2 R ∉ I0)
    (hBk1 : numH 2 R (k - 1) ∈ I0)
    (hflow : ∀ f ∈ I0, flowH 2 R f ∈ I0)
    {r : ℕ} (hr12 : r = 1 ∨ r = 2)
    (hI0_dim : (MvPolynomial.affineHilbertPolynomial I0).natDegree = r)
    (hcase1 : r = 1 → numH 2 R (k - 1) ∉ staticSurfaceIdeal R) :
    let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
    let LX : MvPolynomial (Fin (k + 1)) BaseField :=
      ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
    ∃ (A_L : Ideal (MvPolynomial (Fin (k + 1)) L)),
      let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
      A.IsPrime ∧
      (MvPolynomial.affineHilbertPolynomial A).natDegree = r ∧
      jetCoeffAlgHom k (sepH 2 R) ∉ A ∧
      (∀ γ ∈ Γ, I0 ≤ pointKer4 (staticJetPointS F γ) →
        MvPolynomial.eval (staticJetPointS F γ) (sepH 2 R) ≠ 0 →
        coeffPointS F k γ ∈ MvPolynomial.zeroLocus BaseField A) ∧
      (∀ a1 : BaseField,
        IsUnit (Ideal.Quotient.mk (A ⊔ Ideal.span {LX - MvPolynomial.C a1}) (jetCoeffAlgHom k (sepH 2 R))) →
        Module.Finite BaseField (Poly4 ⧸ (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1})) →
        Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A ⊔ Ideal.span {LX - MvPolynomial.C a1})) ≤
          Module.finrank BaseField (Poly4 ⧸ (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}))) ∧
      (∀ (a1 t2 a2 : BaseField) (I1 : Ideal Poly4),
        let Lt2 : MvPolynomial (Fin (k + 1)) BaseField :=
          ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
        let A2 := A ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2}
        let I2 := I1 ⊔ Ideal.span {taylorCutB 2 R k t2 a2}
        I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1} ≤ I1 →
        I1 ≤ satBy (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}) (sepH 2 R) →
        IsUnit (Ideal.Quotient.mk A2 (jetCoeffAlgHom k (sepH 2 R))) →
        Module.Finite BaseField (Poly4 ⧸ I2) →
        Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) ≤
          Module.finrank BaseField (Poly4 ⧸ I2)) := by
  classical
  have hk3 : 3 ≤ k := by dsimp only [b7000] at hk_lo; omega
  have hkp : k < p7000 := by dsimp only [b7000, p7000] at hk_hi ⊢; omega
  let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
  let LX : MvPolynomial (Fin (k + 1)) BaseField :=
    ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
  let Q0 := Poly4 ⧸ I0
  have : IsDomain Q0 := Ideal.Quotient.isDomain I0
  let K0 := FractionRing Q0
  let mk0 : Poly4 →+* K0 := mkQuotAlgHom I0
  have hmk0_eq : ∀ f : Poly4, mk0 f = algebraMap Q0 K0 (Ideal.Quotient.mk I0 f) := fun f => mkQuotAlgHom_apply I0 f
  have hmk0_zero : ∀ f : Poly4, mk0 f = 0 ↔ f ∈ I0 := fun f => by
    rw [hmk0_eq, map_eq_zero_iff _ (IsFractionRing.injective Q0 K0), Ideal.Quotient.eq_zero_iff_mem]
  have hcharB : CharP BaseField p7000 := by
    have hK : CharP K p7000 := by unfold p7000; infer_instance
    have hL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
    have hLP : CharP (Polynomial L) p7000 := inferInstance
    exact charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) BaseField) p7000
  have hcharK0 : CharP K0 p7000 := charP_of_injective_algebraMap (algebraMap BaseField K0).injective p7000
  have hS0 : mk0 (sepH 2 R) ≠ 0 := mt (hmk0_zero _).mp hS_not
  -- Step 1: Construct the flow derivation `δ : K0 → K0` with `δ(xK) = 1`, `δ(L) = 0`, `δ(y_j) = y_{j+1}`, `δ(y_k) = 0`.
  let δ0 : Poly4 → K0 := fun f => mk0 (flowH 2 R f) * (mk0 (sepH 2 R))⁻¹
  have hδ0_zero_I0 : ∀ f ∈ I0, δ0 f = 0 := fun f hf => by
    dsimp only [δ0]; rw [(hmk0_zero _).mpr (hflow f hf), zero_mul]
  let δQ : Q0 → K0 := fun q =>
    Quotient.liftOn' q δ0 fun a b hab => by
      have hsub : b - a ∈ I0 := by
        rw [Submodule.quotientRel_def] at hab
        have := Submodule.neg_mem I0 hab
        simpa using this
      have h1 : δ0 (b - a) = 0 := hδ0_zero_I0 (b - a) hsub
      have hsub_eq : δ0 (b - a) = δ0 b - δ0 a := by
        dsimp only [δ0]
        rw [sub_eq_add_neg, flowH_add, show flowH 2 R (-a) = -flowH 2 R a by
          have := flowH_add 2 R a (-a); rw [add_neg_cancel, show flowH 2 R 0 = 0 by simp [flowH, Dh, D2, sepH, pderivX_zero]] at this
          exact eq_neg_of_add_eq_zero_right this.symm, map_add, map_neg]
        ring
      rw [hsub_eq, sub_eq_zero] at h1
      exact h1.symm
  have hδQ_mk : ∀ f : Poly4, δQ (Ideal.Quotient.mk I0 f) = δ0 f := fun _ => rfl
  have hδQ_add : ∀ a b : Q0, δQ (a + b) = δQ a + δQ b := fun a b => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, hδQ_mk, hδQ_mk, hδQ_mk]; dsimp only [δ0]
    rw [flowH_add, map_add, add_mul]
  have hδQ_mul : ∀ a b : Q0, δQ (a * b) = algebraMap Q0 K0 a * δQ b + algebraMap Q0 K0 b * δQ a := fun a b => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, hδQ_mk, hδQ_mk, hδQ_mk, ← hmk0_eq, ← hmk0_eq]; dsimp only [δ0]
    rw [flowH_mul, map_add, map_mul, map_mul]; ring
  let δ : K0 → K0 := derivFrac δQ hδQ_add hδQ_mul
  have hδ_add : ∀ x y : K0, δ (x + y) = δ x + δ y := derivFrac_add δQ hδQ_add hδQ_mul
  have hδ_mul : ∀ x y : K0, δ (x * y) = x * δ y + y * δ x := derivFrac_mul δQ hδQ_add hδQ_mul
  have hδ_zero : δ 0 = 0 := derivFrac_zero δQ hδQ_add hδQ_mul
  have hδ_neg : ∀ x : K0, δ (-x) = -δ x := derivFrac_neg δQ hδQ_add hδQ_mul
  have hδ_pow : ∀ (x : K0) (n : ℕ), δ (x ^ n) = (n : K0) * x ^ (n - 1) * δ x := derivFrac_pow δQ hδQ_add hδQ_mul
  have hδ_sum : ∀ (s : Finset ℕ) (f : ℕ → K0), δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) :=
    fun s f => derivFrac_sum δQ hδQ_add hδQ_mul s f
  have hδ_mk0 : ∀ f : Poly4, δ (mk0 f) = mk0 (flowH 2 R f) * (mk0 (sepH 2 R))⁻¹ := fun f => by
    rw [hmk0_eq]; exact (derivFrac_algebraMap δQ hδQ_add hδQ_mul _).trans (hδQ_mk f)
  let xK : K0 := mk0 (MvPolynomial.C xB)
  have hδ_C : ∀ c : BaseField, δ (mk0 (MvPolynomial.C c)) = mk0 (MvPolynomial.C (dX c)) := fun c => by
    rw [hδ_mk0, flowH_C, map_mul, mul_comm (mk0 (sepH 2 R)), mul_assoc, mul_inv_cancel₀ hS0, mul_one]
  have hδ_xK : δ xK = 1 := by
    rw [hδ_C, show dX xB = 1 by rw [show xB = algebraMap (Polynomial L) BaseField Polynomial.X from rfl,
      dX_algebraMap, Polynomial.derivative_X, map_one], map_one, map_one]
  have hδ_L : ∀ c : L, δ (algebraMap L K0 c) = 0 := fun c => by
    have h1 : algebraMap L K0 c = mk0 (MvPolynomial.C (algebraMap L BaseField c)) := by
      rw [hmk0_eq]; rfl
    rw [h1, hδ_C, show algebraMap L BaseField c = algebraMap (Polynomial L) BaseField (Polynomial.C c) from rfl,
      dX_C, map_zero, map_zero]
  -- Define jet values `y j = mk0 (clearedDeriv 2 R k j) / S^{2(k-2)-1}` (`0 ≤ j ≤ k`).
  let sPow : K0 := mk0 (sepH 2 R) ^ (2 * (k - 2) - 1)
  have hsPow_ne : sPow ≠ 0 := pow_ne_zero _ hS0
  let y : ℕ → K0 := fun j => mk0 (clearedDeriv 2 R k j) * sPow⁻¹
  have hy0 : y 0 = mk0 (MvPolynomial.X 0) := by
    dsimp only [y, sPow]; rw [clearedDeriv_zero, map_mul, map_pow, mul_comm, ← mul_assoc, inv_mul_cancel₀ hsPow_ne, one_mul]
  have hy1 : y 1 = mk0 (MvPolynomial.X 1) := by
    dsimp only [y, sPow]; rw [clearedDeriv_one, map_mul, map_pow, mul_comm, ← mul_assoc, inv_mul_cancel₀ hsPow_ne, one_mul]
  have hy2 : y 2 = 2 * mk0 (MvPolynomial.X 2) := by
    dsimp only [y, sPow]
    rw [clearedDeriv_two, map_mul, map_mul, map_ofNat, map_pow]
    field_simp [hsPow_ne]
  have hδ_y : ∀ j : ℕ, j < k → δ (y j) = y (j + 1) := by
    intro j hj
    match j with
    | 0 =>
      rw [hy0, hy1, hδ_mk0]
      have hf : flowH 2 R (MvPolynomial.X 0) = sepH 2 R * MvPolynomial.X 1 := by
        unfold flowH Dh D2 sepH; simp [pderivX_X]
      rw [hf, map_mul, mul_comm (mk0 (sepH 2 R)), mul_assoc, mul_inv_cancel₀ hS0, mul_one]
    | 1 =>
      rw [hy1, hy2, hδ_mk0]
      have hf : flowH 2 R (MvPolynomial.X 1) = sepH 2 R * (2 * MvPolynomial.X 2) := by
        unfold flowH Dh D2 sepH; simp [pderivX_X]
      rw [hf, map_mul, map_mul, map_ofNat, mul_comm (mk0 (sepH 2 R)), mul_assoc, mul_inv_cancel₀ hS0, mul_one]
    | 2 =>
      rw [hy2, hδ_mul, show δ 2 = 0 by
        have : (2 : K0) = algebraMap L K0 2 := by rw [map_ofNat]
        rw [this]; exact hδ_L 2, mul_zero, add_zero, hδ_mk0]
      have hf : flowH 2 R (MvPolynomial.X 2) = MvPolynomial.C (2 : BaseField)⁻¹ * numH 2 R 1 := by
        unfold flowH Dh D2 sepH numH; simp [pderivX_X, mul_comm]
      rw [hf, map_mul]
      have h2K0 : (2 : K0) ≠ 0 := by
        have h2B : (2 : BaseField) ≠ 0 := two_ne_zero_baseField
        have : (2 : K0) = mk0 (MvPolynomial.C 2) := by rw [map_ofNat, map_ofNat]
        rw [this]; exact mt (hmk0_zero _).mp (fun h => hI0_prime.ne_top (Ideal.eq_top_of_isUnit_mem I0 h
          ((isUnit_iff_ne_zero.mpr h2B).map MvPolynomial.C)))
      have hC2inv : mk0 (MvPolynomial.C (2 : BaseField)⁻¹) = (2 : K0)⁻¹ := by
        apply mul_left_cancel₀ h2K0
        rw [mul_inv_cancel₀ h2K0, show (2 : K0) = mk0 (MvPolynomial.C 2) by rw [map_ofNat, map_ofNat],
          ← map_mul, ← map_mul, mul_inv_cancel₀ two_ne_zero_baseField, map_one, map_one]
      rw [hC2inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2K0, one_mul]
      dsimp only [y, sPow]
      rw [show (2 + 1 : ℕ) = 0 + 3 from rfl, clearedDeriv_add_three, map_mul, map_pow]
      let m := 2 * (k - 2) - 2
      have hm : 2 * (k - 2) - 1 = m + 1 := by omega
      rw [hm, show 2 * (0 + 1) - 1 = 1 by decide, Nat.add_sub_cancel]
      field_simp [hS0]
      ring
    | j + 3 =>
      have hj1 : 2 * (j + 1) - 1 ≤ 2 * (k - 2) - 1 := by omega
      have hj2 : 2 * (j + 2) - 1 ≤ 2 * (k - 2) - 1 := by omega
      have hy_eq : ∀ m : ℕ, 1 ≤ m → 2 * m - 1 ≤ 2 * (k - 2) - 1 →
          y (m + 2) = mk0 (numH 2 R m) * (mk0 (sepH 2 R) ^ (2 * m - 1))⁻¹ := by
        intro m hm1 hml
        have hm' : m + 2 = (m - 1) + 3 := by omega
        rw [hm']; dsimp only [y, sPow]
        rw [clearedDeriv_add_three, show m - 1 + 1 = m by omega, map_mul, map_pow]
        have hsp : mk0 (sepH 2 R) ^ (2 * (k - 2) - 1) =
            mk0 (sepH 2 R) ^ (2 * (k - 2) - 1 - (2 * m - 1)) * mk0 (sepH 2 R) ^ (2 * m - 1) := by
          rw [← pow_add, Nat.sub_add_cancel hml]
        rw [hsp]; field_simp [hS0]
      rw [show j + 3 = (j + 1) + 2 by omega, show (j + 1) + 2 + 1 = (j + 2) + 2 by omega,
        hy_eq (j + 1) (by omega) hj1, hy_eq (j + 2) (by omega) hj2]
      have hδ_inv : ∀ x : K0, x ≠ 0 → δ x⁻¹ = -(x * x)⁻¹ * δ x := fun x hx => by
        have h1 := hδ_mul x x⁻¹
        rw [mul_inv_cancel₀ hx, show δ 1 = 0 by simpa using hδ_L 1] at h1
        apply mul_left_cancel₀ (mul_ne_zero hx hx)
        calc (x * x) * δ x⁻¹ = x * (x * δ x⁻¹) := by ring
          _ = x * (-(x⁻¹ * δ x)) := by congr 1; linear_combination -h1
          _ = -((x * x⁻¹) * δ x) := by ring
          _ = -δ x := by rw [mul_inv_cancel₀ hx, one_mul]
          _ = (x * x) * (-(x * x)⁻¹ * δ x) := by
            rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hx hx), one_mul]
      rw [hδ_mul, hδ_inv _ (pow_ne_zero _ hS0), hδ_pow, hδ_mk0, hδ_mk0, numH,
        map_sub, map_mul, map_mul, map_mul, show mk0 (MvPolynomial.C ((2 * (j + 1) - 1 : ℕ) : BaseField)) =
          ((2 * (j + 1) - 1 : ℕ) : K0) by rw [map_natCast, map_natCast]]
      let m := 2 * (j + 1) - 2
      have hm1 : 2 * (j + 1) - 1 = m + 1 := by omega
      have hm2 : 2 * (j + 2) - 1 = m + 3 := by omega
      rw [hm1, hm2, Nat.add_sub_cancel]
      field_simp [hS0]
      ring
  have hδ_yk : δ (y k) = 0 := by
    have hyk : y k = mk0 (numH 2 R (k - 2)) * (mk0 (sepH 2 R) ^ (2 * (k - 2) - 1))⁻¹ := by
      have hk_eq : k = (k - 3) + 3 := by omega
      conv_lhs => rw [hk_eq]
      dsimp only [y, sPow]
      rw [clearedDeriv_add_three, show k - 3 + 1 = k - 2 by omega, Nat.sub_self, pow_zero, one_mul]
    rw [hyk]
    have hδ_inv : ∀ x : K0, x ≠ 0 → δ x⁻¹ = -(x * x)⁻¹ * δ x := fun x hx => by
      have h1 := hδ_mul x x⁻¹
      rw [mul_inv_cancel₀ hx, show δ 1 = 0 by simpa using hδ_L 1] at h1
      apply mul_left_cancel₀ (mul_ne_zero hx hx)
      calc (x * x) * δ x⁻¹ = x * (x * δ x⁻¹) := by ring
        _ = x * (-(x⁻¹ * δ x)) := by congr 1; linear_combination -h1
        _ = -((x * x⁻¹) * δ x) := by ring
        _ = -δ x := by rw [mul_inv_cancel₀ hx, one_mul]
        _ = (x * x) * (-(x * x)⁻¹ * δ x) := by
          rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hx hx), one_mul]
    rw [hδ_mul, hδ_inv _ (pow_ne_zero _ hS0), hδ_pow, hδ_mk0, hδ_mk0]
    have hnum_zero : mk0 (numH 2 R (k - 1)) = 0 := (hmk0_zero _).mpr hBk1
    have hnum_eq : numH 2 R (k - 1) =
        sepH 2 R * flowH 2 R (numH 2 R (k - 2)) -
          MvPolynomial.C ((2 * (k - 2) - 1 : ℕ) : BaseField) * numH 2 R (k - 2) * flowH 2 R (sepH 2 R) := by
      have hk_eq : k - 1 = (k - 3) + 2 := by omega
      conv_lhs => rw [hk_eq, numH]
      rw [show k - 3 + 1 = k - 2 by omega]
    rw [hnum_eq, map_sub, map_mul, map_mul, map_mul,
      show mk0 (MvPolynomial.C ((2 * (k - 2) - 1 : ℕ) : BaseField)) = ((2 * (k - 2) - 1 : ℕ) : K0) by
        rw [map_natCast, map_natCast]] at hnum_zero
    let m := 2 * (k - 2) - 2
    have hm1 : 2 * (k - 2) - 1 = m + 1 := by omega
    rw [hm1, Nat.add_sub_cancel]
    rw [hm1] at hnum_zero
    field_simp [hS0]
    linear_combination mk0 (sepH 2 R) ^ m * hnum_zero
  -- Step 2: Define `c : Fin (k + 1) → K0` with `δ (c j) = 0`, and `E_sub := IntermediateField.adjoin L (range c)`.
  let cNat : ℕ → K0 := fun j =>
    ((j.factorial : ℕ) : K0)⁻¹ *
      ∑ m ∈ Finset.range (k + 1 - j), (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j + m)
  let c : Fin (k + 1) → K0 := fun j => cNat j.1
  have hfacK0 : ∀ n ≤ k, ((n.factorial : ℕ) : K0) ≠ 0 := fun n hn => by
    intro h0
    have hdvd : p7000 ∣ n.factorial := (CharP.cast_eq_zero_iff K0 p7000 n.factorial).mp h0
    have hle : p7000 ≤ n := p7000_prime.dvd_factorial.mp hdvd
    omega
  have hδ_c : ∀ j : Fin (k + 1), δ (c j) = 0 := by
    intro j
    dsimp only [c, cNat]
    have hδ_fac : δ ((j.1.factorial : ℕ) : K0)⁻¹ = 0 := by
      have hconst : ((j.1.factorial : ℕ) : K0)⁻¹ = algebraMap L K0 ((j.1.factorial : ℕ) : L)⁻¹ := by simp
      rw [hconst]; exact hδ_L _
    rw [hδ_mul, hδ_fac, mul_zero, add_zero, hδ_sum]
    have hterm : ∀ m ∈ Finset.range (k + 1 - j.1),
        δ ((-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m)) =
          (if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m))) +
          (if j.1 + m < k then (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1) else 0) := by
      intro m hm
      have hmk : j.1 + m ≤ k := by rw [Finset.mem_range] at hm; omega
      have hδ_mf : δ ((m.factorial : ℕ) : K0)⁻¹ = 0 := by
        have : ((m.factorial : ℕ) : K0)⁻¹ = algebraMap L K0 ((m.factorial : ℕ) : L)⁻¹ := by simp
        rw [this]; exact hδ_L _
      rw [hδ_mul ((-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹) (y (j.1 + m)),
        hδ_mul ((-xK) ^ m) ((m.factorial : ℕ) : K0)⁻¹, hδ_mf, mul_zero, zero_add, hδ_pow, hδ_neg, hδ_xK]
      have h1 : (m : K0) * (-xK) ^ (m - 1) * (-1) * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m) =
          if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m)) := by
        cases m with
        | zero => simp
        | succ m =>
          rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, mul_inv]
          have hm1 : ((m + 1 : ℕ) : K0) ≠ 0 := by
            intro h0
            have hdvd := (CharP.cast_eq_zero_iff K0 p7000 (m + 1)).mp h0
            have := Nat.le_of_dvd (Nat.succ_pos m) hdvd; omega
          field_simp [hm1]
      have h2 : (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * δ (y (j.1 + m)) =
          if j.1 + m < k then (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1) else 0 := by
        by_cases hlt : j.1 + m < k
        · rw [ite_eq_left hlt, hδ_y (j.1 + m) hlt]
        · have heq : j.1 + m = k := by omega
          rw [ite_eq_right hlt, heq, hδ_yk, mul_zero]
      rw [add_comm]
      congr 1
      rw [← h1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    let f : ℕ → K0 := fun m => (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1)
    have hS1 : ∑ m ∈ Finset.range (k + 1 - j.1),
        (if m = 0 then 0 else -((-xK) ^ (m - 1) * (((m - 1).factorial : ℕ) : K0)⁻¹ * y (j.1 + m))) =
        - ∑ m ∈ Finset.range (k - j.1), f m := by
      have hr : k + 1 - j.1 = (k - j.1) + 1 := by omega
      rw [hr, Finset.sum_range_succ', ite_eq_left rfl, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]
      dsimp only [f]; rw [show j.1 + (m + 1) = j.1 + m + 1 by omega]
    have hS2 : ∑ m ∈ Finset.range (k + 1 - j.1),
        (if j.1 + m < k then (-xK) ^ m * ((m.factorial : ℕ) : K0)⁻¹ * y (j.1 + m + 1) else 0) =
        ∑ m ∈ Finset.range (k - j.1), f m := by
      have hr : k + 1 - j.1 = (k - j.1) + 1 := by omega
      rw [hr, Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmlt : j.1 + m < k := by rw [Finset.mem_range] at hm; omega
      rw [ite_eq_left hmlt]
    rw [hS1, hS2, neg_add_cancel, mul_zero]
  let Esub : IntermediateField L K0 := IntermediateField.adjoin L (Set.range c)
  have hEsub_const : ∀ z : Esub, derivFrac δQ hδQ_add hδQ_mul (algebraMap Esub K0 z) = 0 := by
    let constIF : IntermediateField L K0 :=
      { derivFracConstSubfield δQ hδQ_add hδQ_mul with
        algebraMap_mem' := fun a => hδ_L a }
    have hle : Esub ≤ constIF := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact hδ_c j
    exact fun z => hle z.2
  -- Polynomial `U_E ∈ Esub[T]` with coefficients `c j`, satisfying `U_E(xK) = Y`, `U_E'(xK) = Z`, `2⁻¹ U_E''(xK) = E`!
  let cE : Fin (k + 1) → Esub := fun j => ⟨c j, IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  let UE : Polynomial Esub := ∑ j : Fin (k + 1), Polynomial.C (cE j) * Polynomial.X ^ (j : ℕ)
  have hUE_deg : UE.natDegree ≤ k := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le (j : ℕ))).trans
      (Nat.lt_succ_iff.mp j.2)
  have hUE_map : UE.map (algebraMap Esub K0) =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C (y r * ((r.factorial : ℕ) : K0)⁻¹) * (Polynomial.X - Polynomial.C xK) ^ r := by
    have h1 : UE.map (algebraMap Esub K0) =
        ∑ j ∈ Finset.range (k + 1), Polynomial.C (cNat j) * Polynomial.X ^ j := by
      dsimp only [UE]
      rw [Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by simp [cE, c]
    rw [h1]
    exact poly_taylor_from_jets hkp xK y
  have hUE_eval_xK : Polynomial.aeval xK UE = mk0 (MvPolynomial.X 0) := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hUE_map, ← Polynomial.coe_evalRingHom, map_sum,
      Finset.sum_eq_single 0]
    · simp [hy0]
    · intro i _ hi0
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow hi0, mul_zero]
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  have hUE_der_xK : Polynomial.aeval xK UE.derivative = mk0 (MvPolynomial.X 1) := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hUE_map,
      map_sum, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 1]
    · simp [hy1]
    · intro i _ hi1
      simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.succ_sub_one, zero_pow (by omega), mul_zero, mul_zero]
    · intro h1; exact (h1 (Finset.mem_range.mpr (by omega))).elim
  have hUE_der2_xK : Polynomial.aeval xK (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) =
      mk0 (MvPolynomial.X 2) := by
    have h2K0 : (2 : K0) ≠ 0 := by
      have h2L : (2 : L) ≠ 0 := by
        have h2K : (2 : K) ≠ 0 := by decide
        rw [show (2 : L) = algebraMap K L 2 by rw [map_ofNat]]
        exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr h2K
      rw [show (2 : K0) = algebraMap L K0 2 by rw [map_ofNat]]
      exact (map_ne_zero_iff (algebraMap L K0) (RingHom.injective _)).mpr h2L
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, ← Polynomial.derivative_map, hUE_map, map_sum, map_sum,
      Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 2]
    · rw [Polynomial.coe_evalRingHom, Nat.factorial_two, Nat.cast_ofNat, hy2,
        Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        show (2 : ℕ) - 1 = 1 by decide, pow_one, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, map_inv₀, map_ofNat]
      field_simp [h2K0]; push_cast; ring
    · intro i _ hi2
      match i with
      | 0 => simp
      | 1 => simp
      | 2 => exact (hi2 rfl).elim
      | i + 3 =>
        rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, show i + 3 - 1 - 1 = i + 1 by omega,
          zero_pow (Nat.succ_ne_zero i)]
        ring
    · intro h2; exact (h2 (Finset.mem_range.mpr (by omega))).elim
  -- Step 3: Prove `xK` is TRANSCENDENTAL over `Esub` via `TrueWeightLT R k p7000` + `trdeg_add_eq`!
  have hxK_trans : Transcendental Esub xK := by
    intro halg
    let m : Polynomial Esub := minpoly Esub xK
    have hm_mon : m.Monic := minpoly.monic halg.isIntegral
    have hm_ev : Polynomial.aeval xK m = 0 := minpoly.aeval Esub xK
    have hm_pos : 0 < m.natDegree := minpoly.natDegree_pos halg.isIntegral
    have hm_der0 : m.derivative = 0 := by
      have hev : Polynomial.aeval xK m.derivative = 0 := by
        rw [← derivFrac_eval_constPoly δQ hδQ_add hδQ_mul hEsub_const xK hδ_xK m, hm_ev, derivFrac_zero]
      by_contra hne
      have hdvd : m ∣ m.derivative := minpoly.dvd Esub xK hev
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      have hlt : m.derivative.natDegree < m.natDegree := Polynomial.natDegree_derivative_lt (by omega)
      omega
    have hcharE : CharP Esub p7000 := charP_of_injective_algebraMap (algebraMap L Esub).injective p7000
    have hm_ge_p : p7000 ≤ m.natDegree := by
      have hc := congrArg (fun q : Polynomial Esub => q.coeff (m.natDegree - 1)) hm_der0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hm_pos,
        show m.coeff m.natDegree = 1 from hm_mon.leadingCoeff, one_mul,
        ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos] at hc
      have hdvd : p7000 ∣ m.natDegree := (CharP.cast_eq_zero_iff Esub p7000 m.natDegree).mp hc
      exact Nat.le_of_dvd hm_pos hdvd
    -- Build `Φ(T) = R0(U_E, U_E', 2⁻¹ U_E'', T) ∈ Esub[T]` with `Φ.natDegree < p7000 ≤ m.natDegree` and `aeval xK Φ = 0`!
    obtain ⟨R0, cR, hcR_ne, hR_eq, hR0_wt⟩ := hwt
    let evalPolyE : MvPolynomial (Fin 4) L →+* Polynomial Esub :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap L Esub))
        ![UE, UE.derivative, Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative, Polynomial.X]
    let Φ : Polynomial Esub := evalPolyE R0
    have hΦ_deg : Φ.natDegree < p7000 := by
      dsimp only [Φ]
      rw [← R0.support_sum_monomial_coeff, map_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      change R0.support.sup (fun x => (evalPolyE (MvPolynomial.monomial x (R0.coeff x))).natDegree) < p7000
      rw [Finset.sup_lt_iff (show 0 < p7000 by decide)]
      intro u hu
      have hu_wt := hR0_wt u hu
      dsimp only [evalPolyE]
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_four]
      simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hd0 : (UE ^ u 0).natDegree ≤ k * u 0 :=
        Polynomial.natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hUE_deg)
      have hd1 : (UE.derivative ^ u 1).natDegree ≤ (k - 1) * u 1 :=
        Polynomial.natDegree_pow_le.trans (by
          have : UE.derivative.natDegree ≤ k - 1 := (Polynomial.natDegree_derivative_le UE).trans (by omega)
          rw [mul_comm]; exact Nat.mul_le_mul_right _ this)
      have hd2 : ((Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2).natDegree ≤ (k - 2) * u 2 :=
        Polynomial.natDegree_pow_le.trans (by
          have hdd : (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative).natDegree ≤ k - 2 :=
            (Polynomial.natDegree_C_mul_le _ _).trans
              ((Polynomial.natDegree_derivative_le UE.derivative).trans
                (Nat.sub_le_sub_right ((Polynomial.natDegree_derivative_le UE).trans (Nat.sub_le_sub_right hUE_deg 1)) 1))
          rw [mul_comm]; exact Nat.mul_le_mul_right _ hdd)
      have hd3 : (Polynomial.X ^ u 3 : Polynomial Esub).natDegree ≤ u 3 := Polynomial.natDegree_X_pow_le (u 3)
      calc (Polynomial.C (algebraMap L Esub (R0.coeff u)) *
              (UE ^ u 0 * UE.derivative ^ u 1 * (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2 *
                Polynomial.X ^ u 3)).natDegree
          ≤ (UE ^ u 0 * UE.derivative ^ u 1 * (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2 *
              Polynomial.X ^ u 3).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ (UE ^ u 0 * UE.derivative ^ u 1 * (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2).natDegree +
              (Polynomial.X ^ u 3 : Polynomial Esub).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (UE ^ u 0 * UE.derivative ^ u 1).natDegree +
              ((Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2).natDegree +
              (Polynomial.X ^ u 3 : Polynomial Esub).natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ (UE ^ u 0).natDegree + (UE.derivative ^ u 1).natDegree +
              ((Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative) ^ u 2).natDegree +
              (Polynomial.X ^ u 3 : Polynomial Esub).natDegree :=
              Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
        _ < p7000 := by omega
    have hev_evalPolyE : ∀ q : MvPolynomial (Fin 4) L, Polynomial.aeval xK (evalPolyE q) = mk0 (embedL4 q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        dsimp only [evalPolyE]
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.aeval_C, embedL4,
          MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hmk0_eq]; rfl
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
        fin_cases i
        · simpa [evalPolyE, embedL4] using hUE_eval_xK
        · simpa [evalPolyE, embedL4] using hUE_der_xK
        · simpa [evalPolyE, embedL4] using hUE_der2_xK
        · simp [evalPolyE, embedL4, xK, xB]
    have hΦ_xK : Polynomial.aeval xK Φ = 0 := by
      rw [hev_evalPolyE R0]
      have hR0_K0 : mk0 R = 0 := (hmk0_zero R).mpr (hSR_le (Ideal.subset_span (Set.mem_insert _ _)))
      rw [hR_eq, map_mul] at hR0_K0
      have hcR_K0 : mk0 (MvPolynomial.C cR) ≠ 0 := mt (hmk0_zero _).mp fun h =>
        hI0_prime.ne_top (Ideal.eq_top_of_isUnit_mem I0 h ((isUnit_iff_ne_zero.mpr hcR_ne).map MvPolynomial.C))
      exact (mul_eq_zero.mp hR0_K0).resolve_left hcR_K0
    have hΦ_zero : Φ = 0 := by
      by_contra hne
      have hdvd : m ∣ Φ := minpoly.dvd Esub xK hΦ_xK
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      omega
    -- Construct `evτ : Poly4 →+* KT = Frac(Esub[T])` with kernel `Pτ`!
    let KT := FractionRing (Polynomial Esub)
    let ιT := algebraMap (Polynomial Esub) KT
    let embBT : BaseField →+* KT :=
      IsFractionRing.lift (g := ιT.comp (Polynomial.mapRingHom (algebraMap L Esub)))
        ((IsFractionRing.injective (Polynomial Esub) KT).comp
          (Polynomial.map_injective _ (RingHom.injective (algebraMap L Esub))))
    have hembBT_poly : ∀ p : Polynomial L,
        embBT (algebraMap (Polynomial L) BaseField p) = ιT (p.map (algebraMap L Esub)) := fun p => by
      have h1 := IsFractionRing.lift_algebraMap (K := BaseField)
        (g := ιT.comp (Polynomial.mapRingHom (algebraMap L Esub)))
        ((IsFractionRing.injective (Polynomial Esub) KT).comp
          (Polynomial.map_injective _ (RingHom.injective (algebraMap L Esub)))) p
      rw [h1, RingHom.comp_apply, Polynomial.coe_mapRingHom]
    let ptT : Fin 4 → KT := ![ιT UE, ιT UE.derivative, ιT (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative), 0]
    let evτ : Poly4 →+* KT := MvPolynomial.eval₂Hom embBT ptT
    have hevτ_embedL4 : ∀ q : MvPolynomial (Fin 4) L, evτ (embedL4 q) = ιT (evalPolyE q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        dsimp only [evτ, evalPolyE]
        rw [embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        change embBT (algebraMap (Polynomial L) BaseField (Polynomial.C a)) = ιT (Polynomial.C (algebraMap L Esub a))
        rw [hembBT_poly, Polynomial.map_C]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
        fin_cases i
        · simp [embedL4, evτ, ptT, evalPolyE]
        · simp [embedL4, evτ, ptT, evalPolyE]
        · simp [embedL4, evτ, ptT, evalPolyE]
        · change evτ (embedL4 (MvPolynomial.X 3)) = ιT (evalPolyE (MvPolynomial.X 3))
          have h3a : embedL4 (MvPolynomial.X 3) = MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X) := by
            simp [embedL4]
          have h3b : evalPolyE (MvPolynomial.X 3) = Polynomial.X := by
            simp [evalPolyE]
          rw [h3a, h3b]
          dsimp only [evτ]; rw [MvPolynomial.eval₂Hom_C, hembBT_poly, Polynomial.map_X]
    have hevτ_R : evτ R = 0 := by
      rw [hR_eq, map_mul, hevτ_embedL4, show evalPolyE R0 = Φ from rfl, hΦ_zero, map_zero, mul_zero]
    have hevτ_S_ne : evτ (sepH 2 R) ≠ 0 := by
      intro h0
      have hpderiv_emb : ∀ q : MvPolynomial (Fin 4) L,
          MvPolynomial.pderiv 2 (embedL4 q) = embedL4 (MvPolynomial.pderiv 2 q) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a => simp [embedL4]
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | mul_X a i ha =>
          rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            map_add, map_mul, map_mul, ha]
          congr 1
          fin_cases i <;> simp [embedL4, MvPolynomial.pderiv_X]
      have hsep_eq : sepH 2 R = MvPolynomial.C ((2 : BaseField)⁻¹ * cR) * embedL4 (MvPolynomial.pderiv 2 R0) := by
        rw [hR_eq, sepH, ite_eq_right (by decide), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          MvPolynomial.pderiv_C, mul_zero, add_zero, hpderiv_emb R0, map_mul]; ring
      rw [hsep_eq, map_mul, MvPolynomial.eval₂Hom_C, hevτ_embedL4] at h0
      have hc2 : embBT ((2 : BaseField)⁻¹ * cR) ≠ 0 :=
        (map_ne_zero_iff embBT (RingHom.injective embBT)).mpr (mul_ne_zero (inv_ne_zero two_ne_zero_baseField) hcR_ne)
      have hΨ0 : evalPolyE (MvPolynomial.pderiv 2 R0) = 0 :=
        (map_eq_zero_iff ιT (IsFractionRing.injective (Polynomial Esub) KT)).mp
          ((mul_eq_zero.mp h0).resolve_left hc2)
      have hmk0_S : mk0 (sepH 2 R) = 0 := by
        rw [hsep_eq, map_mul, ← hev_evalPolyE, hΨ0, map_zero, mul_zero]
      exact hS0 hmk0_S
    obtain ⟨hevτ_num, hevτ_cl⟩ := evalT_clearedDeriv_and_numH hRZ hk3 UE hevτ_R
    let Pτ : Ideal Poly4 := RingHom.ker evτ
    have hPτ_prime : Pτ.IsPrime := RingHom.ker_isPrime evτ
    have hSR_le_Pτ : staticSurfaceIdeal R ≤ Pτ := by
      rw [staticSurfaceIdeal, Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact RingHom.mem_ker.mpr hevτ_R
      · exact RingHom.mem_ker.mpr (by simp [evτ, ptT])
    have hBk1_Pτ : numH 2 R (k - 1) ∈ Pτ := by
      rw [RingHom.mem_ker, hevτ_num (k - 1) (by omega), show k - 1 + 2 = k + 1 by omega,
        Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hUE_deg (Nat.lt_succ_self k)), map_zero, mul_zero]
    have hPτ_dim_le : (MvPolynomial.affineHilbertPolynomial Pτ).natDegree ≤ r := by
      have hSR_dim := (staticSurfaceIdeal_isPrime_and_dim hRirr hRZ).2.1
      rcases hr12 with rfl | rfl
      · have hnot := hcase1 rfl
        have hle : staticSurfaceIdeal R ⊔ Ideal.span {numH 2 R (k - 1)} ≤ Pτ :=
          sup_le hSR_le_Pτ ((Ideal.span_singleton_le_iff_mem _).mpr hBk1_Pτ)
        have hdrop := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
          (staticSurfaceIdeal_isPrime_and_dim hRirr hRZ).1 hnot (b := (numH 2 R (k - 1)).totalDegree) le_rfl).1
        exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hle).trans (by omega)
      · exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hSR_le_Pτ).trans (by omega)
    -- Show `K_τ := Frac(Poly4 ⧸ Pτ)` embeds surjectively onto `KT` as `L`-algebras!
    let Qτ := Poly4 ⧸ Pτ
    have : IsDomain Qτ := Ideal.Quotient.isDomain Pτ
    let Kτ := FractionRing Qτ
    have hPτ_mem : ∀ x, x ∈ Pτ → evτ x = 0 := fun _ hf => RingHom.mem_ker.mp hf
    have hPτ_ker : ∀ x, evτ x = 0 → x ∈ Pτ := fun _ hf => RingHom.mem_ker.mpr hf
    let evτK : Kτ →+* KT := fracLiftQuot Pτ evτ hPτ_mem hPτ_ker
    have hevτK_mk : ∀ f : Poly4, evτK (algebraMap Qτ Kτ (Ideal.Quotient.mk Pτ f)) = evτ f :=
      fun f => fracLiftQuot_mk Pτ evτ hPτ_mem hPτ_ker f
    have hevτK_inj : Function.Injective evτK := RingHom.injective evτK
    have hL_ev : ∀ a : L, evτ (MvPolynomial.C (algebraMap L BaseField a)) =
        ιT (Polynomial.C (algebraMap L Esub a)) := fun a => by
      dsimp only [evτ]; rw [MvPolynomial.eval₂Hom_C,
        IsScalarTower.algebraMap_apply L (Polynomial L) BaseField, Polynomial.algebraMap_eq,
        hembBT_poly, Polynomial.map_C]
    have hevτK_surj : Function.Surjective evτK := by
      let Rng : Subfield KT := evτK.fieldRange
      have hmk_mem : ∀ f : Poly4, evτ f ∈ Rng := fun f =>
        RingHom.mem_fieldRange.mpr ⟨algebraMap Qτ Kτ (Ideal.Quotient.mk Pτ f), hevτK_mk f⟩
      have hT_mem : ιT Polynomial.X ∈ Rng := by
        have h1 : evτ (MvPolynomial.C xB) = ιT Polynomial.X := by
          dsimp only [evτ, xB]; rw [MvPolynomial.eval₂Hom_C, hembBT_poly, Polynomial.map_X]
        rw [← h1]; exact hmk_mem _
      have hL_mem : ∀ a : L, ιT (Polynomial.C (algebraMap L Esub a)) ∈ Rng := fun a => by
        rw [← hL_ev a]; exact hmk_mem _
      have hc_mem : ∀ j : Fin (k + 1), ιT (Polynomial.C (cE j)) ∈ Rng := fun j => by
        let num := coeffNum R k j.1
        let den := sepH 2 R ^ (2 * (k - 2) - 1)
        have hden_ev : evτ den = evτ (sepH 2 R) ^ (2 * (k - 2) - 1) := map_pow _ _ _
        have hden_ev_ne : evτ den ≠ 0 := hden_ev ▸ pow_ne_zero _ hevτ_S_ne
        have hnum_ev : evτ num = evτ den * ιT (Polynomial.C (UE.coeff j.1)) := by
          dsimp only [num, coeffNum]
          rw [map_mul, map_sum, hden_ev]
          have hfac_emb : ∀ n : ℕ, evτ (MvPolynomial.C ((n.factorial : ℕ) : BaseField)⁻¹) =
              ιT (Polynomial.C ((n.factorial : ℕ) : Esub)⁻¹) := fun n => by
            dsimp only [evτ]
            rw [MvPolynomial.eval₂Hom_C, map_inv₀, map_natCast,
              show ιT (Polynomial.C ((n.factorial : ℕ) : Esub)⁻¹) =
                (ιT.comp Polynomial.C) ((n.factorial : ℕ) : Esub)⁻¹ from rfl,
              map_inv₀, map_natCast]
          have hx_emb : evτ (MvPolynomial.C (-xB)) = ιT (-Polynomial.X) := by
            dsimp only [evτ, xB]
            rw [MvPolynomial.eval₂Hom_C, map_neg, hembBT_poly, Polynomial.map_X, map_neg]
          rw [hfac_emb j.1]
          have hsum : ∑ m ∈ Finset.range (k + 1 - j.1),
              evτ (MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv 2 R k (j.1 + m)) =
              evτ (sepH 2 R) ^ (2 * (k - 2) - 1) *
                ιT (∑ m ∈ Finset.range (k + 1 - j.1),
                  (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : Esub)⁻¹ *
                    Polynomial.derivative^[j.1 + m] UE) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmk : j.1 + m ≤ k := by rw [Finset.mem_range] at hm; omega
            have hcl_m : evτ (clearedDeriv 2 R k (j.1 + m)) =
                evτ (sepH 2 R) ^ (2 * (k - 2) - 1) * ιT (Polynomial.derivative^[j.1 + m] UE) :=
              hevτ_cl (j.1 + m) hmk
            rw [map_mul, MvPolynomial.C_mul, MvPolynomial.C_pow, map_mul, map_pow, hx_emb,
              hfac_emb m, hcl_m]
            simp only [map_mul, map_pow]; ring
          rw [hsum, mul_left_comm, ← map_mul,
            poly_taylor_recover_coeff hkp UE hUE_deg j.1 (Nat.lt_succ_iff.mp j.2)]
        have hUE_coeff : UE.coeff j.1 = cE j := by
          dsimp only [UE]; rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
          rw [Finset.sum_eq_single j]
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
          · intro l _ hlj; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hlj (Fin.ext h.symm))]
          · intro h; exact (h (Finset.mem_univ j)).elim
        have heq_c : evτ num * (evτ den)⁻¹ = ιT (Polynomial.C (cE j)) := by
          rw [hnum_ev, hUE_coeff, mul_comm, ← mul_assoc, inv_mul_cancel₀ hden_ev_ne, one_mul]
        rw [← heq_c]; exact Rng.mul_mem (hmk_mem num) (Rng.inv_mem (hmk_mem den))
      -- Since `Rng` contains `ιT (C e)` for all `e ∈ L ∪ range c`, it contains `ιT (C e)` for all `e ∈ Esub`!
      let ιC : Esub →+* KT := ιT.comp Polynomial.C
      have hEsub_all : ∀ e : Esub, ιC e ∈ Rng := fun e =>
        adjoin_ringHom_mem_subfield (Set.range c) ιC Rng hL_mem
          (by rintro _ ⟨j, rfl⟩; exact hc_mem j) e
      have hpoly_mem : ∀ p : Polynomial Esub, ιT p ∈ Rng := fun p => by
        induction p using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add]; exact Rng.add_mem ha hb
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          exact Rng.mul_mem (hEsub_all a) (Rng.pow_mem hT_mem n)
      intro z
      refine Localization.induction_on z fun ⟨a, b⟩ => ?_
      have hb_ne : ιT b.1 ≠ 0 :=
        (map_ne_zero_iff ιT (IsFractionRing.injective (Polynomial Esub) KT)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
      have hmk : Localization.mk a b = ιT a * (ιT b.1)⁻¹ := by
        rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
        congr 1; apply mul_left_cancel₀ hb_ne
        rw [mul_inv_cancel₀ hb_ne, ← map_one ιT]
        exact IsLocalization.mk'_spec' KT (1 : Polynomial Esub) b
      rw [hmk]
      exact Rng.mul_mem (hpoly_mem a) (Rng.inv_mem (hpoly_mem b.1))
    -- Transcendence degree contradiction: `r + 2 = trdeg L KT = trdeg L Kτ ≤ r + 1`!
    have hK0_eq : Algebra.trdeg L K0 = ((1 + r : ℕ) : Cardinal) := by
      have h1 := trdeg_add_eq (A := K0) L BaseField
      have h2 := trdeg_fractionRing_polynomial L
      have h3 := trdeg_fractionRing_quotient hI0_prime
      rw [h2, h3, hI0_dim] at h1
      rw [← h1]; push_cast; rfl
    have hK0_alg_Esub : Algebra.IsAlgebraic Esub K0 := by
      have hL_mk0 : ∀ a : L,
          mk0 (MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C a))) =
            algebraMap Esub K0 (algebraMap L Esub a) := fun a => by
        rw [← IsScalarTower.algebraMap_apply L Esub K0, hmk0_eq,
          fracQuot_algebraMap_apply I0 a, IsScalarTower.algebraMap_apply L BaseField Poly4,
          MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply L (Polynomial L) BaseField,
          Polynomial.algebraMap_eq]
      have h0_alg : IsAlgebraic Esub (mk0 (MvPolynomial.X 0)) := by
        rw [← hUE_eval_xK]; exact isAlgebraic_aeval halg UE
      have h1_alg : IsAlgebraic Esub (mk0 (MvPolynomial.X 1)) := by
        rw [← hUE_der_xK]; exact isAlgebraic_aeval halg UE.derivative
      have h2_alg : IsAlgebraic Esub (mk0 (MvPolynomial.X 2)) := by
        rw [← hUE_der2_xK]; exact isAlgebraic_aeval halg (Polynomial.C (2 : Esub)⁻¹ * UE.derivative.derivative)
      have h3_alg : IsAlgebraic Esub (mk0 (MvPolynomial.X 3)) := by
        have hX3 : mk0 (MvPolynomial.X 3) = 0 :=
          (hmk0_zero _).mpr (hSR_le (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        rw [hX3]; exact isAlgebraic_zero
      exact isAlgebraic_fractionRing_quot I0 fun f => by
        rw [← hmk0_eq]
        exact isAlgebraic_poly4_of_gens Esub mk0 hL_mk0 halg h0_alg h1_alg h2_alg h3_alg f
    have hEsub_trdeg : Algebra.trdeg L Esub = ((1 + r : ℕ) : Cardinal) := by
      rw [trdeg_intermediate_of_isAlgebraic Esub hK0_alg_Esub, hK0_eq]
    have hPτ_trdeg : Algebra.trdeg BaseField (FractionRing (Poly4 ⧸ Pτ)) ≤ (r : Cardinal) := by
      rw [trdeg_fractionRing_quotient hPτ_prime]
      exact Nat.cast_le.mpr hPτ_dim_le
    exact trdeg_contradiction_of_surj Pτ evτ hPτ_mem hPτ_ker hevτK_surj hL_ev
      (trdeg_fractionRing_polynomial L) hEsub_trdeg hPτ_trdeg
  -- Step 4: Define `A_L = ker (aeval c : L[c] →+* K0)` and `A = A_L.map (map ιLB) = ker (eval₂Hom ιBK0 c)`.
  let ψL : MvPolynomial (Fin (k + 1)) L →+* K0 := MvPolynomial.aeval c |>.toRingHom
  let A_L : Ideal (MvPolynomial (Fin (k + 1)) L) := RingHom.ker ψL
  let ιLB : L →+* BaseField := algebraMap L BaseField
  let A : Ideal (MvPolynomial (Fin (k + 1)) BaseField) := A_L.map (MvPolynomial.map ιLB)
  let ιBK0 : BaseField →+* K0 := algebraMap BaseField K0
  let ψB : MvPolynomial (Fin (k + 1)) BaseField →ₐ[BaseField] K0 := MvPolynomial.aeval c
  -- Because `xK` is transcendental over `Esub`, `ker ψB = A`!
  have hker_ψB : RingHom.ker ψB.toRingHom = A :=
    ker_aeval_baseField_eq_map c Esub (fun j => (cE j).2) hxK_trans
  have hA_prime : A.IsPrime := hker_ψB ▸ RingHom.ker_isPrime ψB.toRingHom
  -- Step 5: Compute `dim A = r` via `K_A ≃ₐ[BaseField] K0` (`ψB ∘ φP = mk0`)!
  let φP := jetCoeffAlgHom k
  have hψB_φP : ∀ f : Poly4, ψB (φP f) = mk0 f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C b => simp [ψB, φP, jetCoeffAlgHom, hmk0_eq]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha]; congr 1
      fin_cases i
      · change ψB (φP (MvPolynomial.X 0)) = mk0 (MvPolynomial.X 0)
        simp only [ψB, φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_sum, map_mul,
          MvPolynomial.aeval_C]
        rw [← hUE_eval_xK, Polynomial.aeval_def, ← Polynomial.eval_map,
          show UE.map (algebraMap Esub K0) = ∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) by
            dsimp only [UE]; rw [Polynomial.map_sum]; refine Finset.sum_congr rfl fun j _ => by simp [cE, c],
          ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          show algebraMap BaseField K0 (xB ^ (j : ℕ)) = xK ^ (j : ℕ) by rw [map_pow]; rfl,
          mul_comm]
      · change ψB (φP (MvPolynomial.X 1)) = mk0 (MvPolynomial.X 1)
        simp only [ψB, φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_sum, map_mul,
          MvPolynomial.aeval_C]
        rw [← hUE_der_xK, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map,
          show UE.map (algebraMap Esub K0) = ∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) by
            dsimp only [UE]; rw [Polynomial.map_sum]; refine Finset.sum_congr rfl fun j _ => by simp [cE, c],
          map_sum, ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          map_natCast, map_pow]
        change (j : K0) * xK ^ ((j : ℕ) - 1) * c j = c j * ((j : K0) * xK ^ ((j : ℕ) - 1))
        ring
      · change ψB (φP (MvPolynomial.X 2)) = mk0 (MvPolynomial.X 2)
        simp only [ψB, φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val, map_sum, map_mul,
          MvPolynomial.aeval_C]
        rw [← hUE_der2_xK, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_C,
          ← Polynomial.derivative_map, ← Polynomial.derivative_map,
          show UE.map (algebraMap Esub K0) = ∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) by
            dsimp only [UE]; rw [Polynomial.map_sum]; refine Finset.sum_congr rfl fun j _ => by simp [cE, c],
          map_sum, map_sum, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
          Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, map_inv₀, map_ofNat, map_natCast,
          map_natCast, map_pow, map_inv₀, map_ofNat, show ((j : ℕ) - 1 - 1) = (j : ℕ) - 2 by omega,
          show algebraMap BaseField K0 (algebraMap (Polynomial L) BaseField Polynomial.X) = xK from rfl]
        ring
      · change ψB (φP (MvPolynomial.X 3)) = mk0 (MvPolynomial.X 3)
        simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val, map_zero]
        exact ((hmk0_zero _).mpr (hSR_le (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))).symm
  have hS_not_A : φP (sepH 2 R) ∉ A := fun h => hS0 (by rw [← hψB_φP]; exact RingHom.mem_ker.mp (hker_ψB.symm ▸ h))
  -- Build `BaseField`-algebra equivalence `Frac(BaseField[c] ⧸ A) ≃ₐ[BaseField] K0` -> `dim A = r`!
  have hA_dim : (MvPolynomial.affineHilbertPolynomial A).natDegree = r := by
    let QA := MvPolynomial (Fin (k + 1)) BaseField ⧸ A
    have : IsDomain QA := Ideal.Quotient.isDomain A
    let KA := FractionRing QA
    have hA_mem : ∀ x, x ∈ A → ψB.toRingHom x = 0 := fun _ hf => RingHom.mem_ker.mp (hker_ψB.symm ▸ hf)
    have hA_ker : ∀ x, ψB.toRingHom x = 0 → x ∈ A := fun _ hf => hker_ψB ▸ RingHom.mem_ker.mpr hf
    let ψK : KA →+* K0 := fracLiftQuot A ψB.toRingHom hA_mem hA_ker
    have hψK_mk : ∀ f : MvPolynomial (Fin (k + 1)) BaseField, ψK (algebraMap QA KA (Ideal.Quotient.mk A f)) = ψB f :=
      fun f => fracLiftQuot_mk A ψB.toRingHom hA_mem hA_ker f
    have hψK_surj : Function.Surjective ψK := by
      let Rng : Subfield K0 := ψK.fieldRange
      have hmk_mem : ∀ f : Poly4, mk0 f ∈ Rng := fun f =>
        ⟨algebraMap QA KA (Ideal.Quotient.mk A (φP f)), by
          rw [hψK_mk]
          exact hψB_φP f⟩
      exact subfield_eq_top_of_fracQuot_mk I0 Rng fun r => by rw [← hmk0_eq]; exact hmk_mem r
    have htr : Algebra.trdeg BaseField (FractionRing (MvPolynomial (Fin (k + 1)) BaseField ⧸ A)) =
        Algebra.trdeg BaseField K0 :=
      trdeg_eq_of_fracLiftQuot A ψB.toRingHom hA_mem hA_ker hψK_surj fun b => by
        change ψB (MvPolynomial.C b) = algebraMap BaseField K0 b
        exact MvPolynomial.aeval_C c b
    rw [trdeg_fractionRing_quotient hA_prime, trdeg_fractionRing_quotient hI0_prime, hI0_dim] at htr
    exact Nat.cast_injective htr
  -- Key identities modulo `A` (all checked in ONE line via `hker_ψB` + `hψB_φP`!):
  have hcoeffNum_modA : ∀ j : Fin (k + 1),
      φP (coeffNum R k j.1) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * MvPolynomial.X j ∈ A := by
    intro j
    rw [← hker_ψB, RingHom.mem_ker]
    change ψB (φP (coeffNum R k j.1) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * MvPolynomial.X j) = 0
    rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP,
      show ψB (MvPolynomial.X j) = c j from MvPolynomial.aeval_X c j, sub_eq_zero]
    dsimp only [coeffNum, c, cNat, y, sPow]
    rw [map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
    have hC_eq : ∀ b : BaseField, mk0 (MvPolynomial.C b) = algebraMap BaseField K0 b := fun _ => rfl
    rw [hC_eq, show algebraMap BaseField K0 ((j.1.factorial : ℕ) : BaseField)⁻¹ = ((j.1.factorial : ℕ) : K0)⁻¹ by simp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hC_eq, map_mul, map_pow, map_neg, show algebraMap BaseField K0 xB = xK from rfl,
      show algebraMap BaseField K0 ((m.factorial : ℕ) : BaseField)⁻¹ = ((m.factorial : ℕ) : K0)⁻¹ by simp]
    field_simp [hsPow_ne]
  have htaylor_modA : ∀ (t2 a2 : BaseField),
      let Lt2 : MvPolynomial (Fin (k + 1)) BaseField :=
        ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
      φP (taylorCutB 2 R k t2 a2) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2) ∈ A := by
    intro t2 a2 Lt2
    rw [← hker_ψB, RingHom.mem_ker]
    change ψB (φP (taylorCutB 2 R k t2 a2) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2)) = 0
    rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP, sub_eq_zero]
    have ht2_eval : ψB Lt2 = Polynomial.eval (algebraMap BaseField K0 t2) (UE.map (algebraMap Esub K0)) := by
      dsimp only [Lt2, UE]
      rw [map_sum, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coe_evalRingHom, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one,
        map_pow, mul_comm]
      rfl
    rw [map_sub, MvPolynomial.aeval_C, ht2_eval, hUE_map, ← Polynomial.coe_evalRingHom, map_sum]
    dsimp only [taylorCutB]
    rw [map_sub, map_sum, map_mul, map_pow, show mk0 (MvPolynomial.C a2) = algebraMap BaseField K0 a2 from rfl,
      mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.coe_evalRingHom, map_mul,
        show mk0 (MvPolynomial.C ((t2 - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹)) =
          (algebraMap BaseField K0 t2 - xK) ^ r * ((r.factorial : ℕ) : K0)⁻¹ by
            change algebraMap BaseField K0 _ = _
            rw [map_mul, map_pow, map_sub, map_inv₀, map_natCast, show algebraMap BaseField K0 xB = xK from rfl],
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      dsimp only [y, sPow]
      field_simp [hsPow_ne]
    · ring
  -- Step 6: Package all 6 conclusions!
  refine ⟨A_L, hA_prime, hA_dim, hS_not_A, ?_, ?_, ?_⟩
  · -- (a) Every regular witness on `I0` has `coeffPointS F k γ ∈ zeroLocus BaseField A`.
    intro γ hγ honI0 hSne
    let g := liftPoly (F.scalar γ)
    have hg_deg : g.natDegree ≤ k := by
      dsimp only [g, liftPoly]; rw [Polynomial.natDegree_map]; exact F.deg_le γ hγ
    have hpt_eq : staticJetPointS F γ = polyJetPoint g := rfl
    have hR0_g : MvPolynomial.eval (polyJetPoint g) R = 0 :=
      RingHom.mem_ker.mp (honI0 (hSR_le (Ideal.subset_span (Set.mem_insert _ _))))
    have hS_g : MvPolynomial.eval (polyJetPoint g) (sepH 2 R) ≠ 0 := hSne
    let evQ : Q0 →+* BaseField :=
      Ideal.Quotient.lift I0 (MvPolynomial.eval (polyJetPoint g)) (fun _ hf => RingHom.mem_ker.mp (honI0 hf))
    have hev_φP : ∀ f : Poly4, MvPolynomial.eval (coeffPointS F k γ) (φP f) = MvPolynomial.eval (polyJetPoint g) f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C b => simp [φP, jetCoeffAlgHom]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, ha]; congr 1
        let ιPB := algebraMap (Polynomial L) BaseField
        fin_cases i
        · change MvPolynomial.eval (coeffPointS F k γ) (φP (MvPolynomial.X 0)) =
            MvPolynomial.eval (polyJetPoint g) (MvPolynomial.X 0)
          simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_sum, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X, coeffPointS, polyJetPoint]
          conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := g) (Nat.lt_succ_of_le hg_deg),
            map_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_pow, mul_comm]; rfl
        · change MvPolynomial.eval (coeffPointS F k γ) (φP (MvPolynomial.X 1)) =
            MvPolynomial.eval (polyJetPoint g) (MvPolynomial.X 1)
          simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_sum,
            map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, coeffPointS, polyJetPoint]
          conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := g) (Nat.lt_succ_of_le hg_deg),
            map_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, map_mul, map_mul, Polynomial.C_eq_natCast,
            map_natCast, map_pow]
          change (j : BaseField) * xB ^ ((j : ℕ) - 1) * ιPB (Polynomial.C (g.coeff j.1)) =
            ιPB (Polynomial.C (g.coeff j.1)) * ((j : BaseField) * xB ^ ((j : ℕ) - 1))
          ring
        · change MvPolynomial.eval (coeffPointS F k γ) (φP (MvPolynomial.X 2)) =
            MvPolynomial.eval (polyJetPoint g) (MvPolynomial.X 2)
          simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val, map_sum, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X, coeffPointS, polyJetPoint]
          have h2g : algebraMap (Polynomial L) BaseField (hasse2 g) =
              (2 : BaseField)⁻¹ * algebraMap (Polynomial L) BaseField (g.derivative.derivative) := by
            have h := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 g)
            rw [map_mul, map_ofNat] at h
            field_simp [two_ne_zero_baseField]; linear_combination h
          rw [h2g]
          conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := g) (Nat.lt_succ_of_le hg_deg),
            map_sum, map_sum, map_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
            Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X_pow, map_mul, map_mul, map_mul, Polynomial.C_eq_natCast,
            Polynomial.C_eq_natCast, map_natCast, map_natCast, map_pow,
            show (j : ℕ) - 1 - 1 = (j : ℕ) - 2 by omega,
            show algebraMap (Polynomial L) BaseField (Polynomial.C (g.coeff j.1)) =
              algebraMap L BaseField ((liftPoly (F.scalar γ)).coeff j.1) from rfl]
          ring
        · change MvPolynomial.eval (coeffPointS F k γ) (φP (MvPolynomial.X 3)) =
            MvPolynomial.eval (polyJetPoint g) (MvPolynomial.X 3)
          simp [φP, jetCoeffAlgHom, polyJetPoint]
    have hev_cnum : ∀ j : Fin (k + 1),
        MvPolynomial.eval (polyJetPoint g) (coeffNum R k j.1) =
          MvPolynomial.eval (polyJetPoint g) (sepH 2 R) ^ (2 * (k - 2) - 1) * coeffPointS F k γ j := by
      intro j
      dsimp only [coeffNum, coeffPointS]
      rw [map_mul, map_sum, MvPolynomial.eval_C]
      have hsum : ∑ m ∈ Finset.range (k + 1 - j.1),
          MvPolynomial.eval (polyJetPoint g)
            (MvPolynomial.C ((-xB) ^ m * ((m.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv 2 R k (j.1 + m)) =
          MvPolynomial.eval (polyJetPoint g) (sepH 2 R) ^ (2 * (k - 2) - 1) *
            algebraMap (Polynomial L) BaseField
              (∑ m ∈ Finset.range (k + 1 - j.1),
                (-Polynomial.X) ^ m * Polynomial.C ((m.factorial : ℕ) : L)⁻¹ * Polynomial.derivative^[j.1 + m] g) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmk : j.1 + m ≤ k := by rw [Finset.mem_range] at hm; omega
        rw [map_mul, MvPolynomial.eval_C,
          eval_clearedDeriv 2 (Or.inr rfl) hRZ (fun h => by omega) k (j.1 + m) (by omega) hmk g hR0_g,
          map_mul, map_mul, map_pow, map_neg, show algebraMap (Polynomial L) BaseField Polynomial.X = xB from rfl,
          show algebraMap (Polynomial L) BaseField (Polynomial.C ((m.factorial : ℕ) : L)⁻¹) =
            ((m.factorial : ℕ) : BaseField)⁻¹ by
              change algebraMap L BaseField ((m.factorial : ℕ) : L)⁻¹ = _
              rw [map_inv₀, map_natCast]]
        ring
      rw [hsum, mul_left_comm, show ((j.1.factorial : ℕ) : BaseField)⁻¹ =
          algebraMap (Polynomial L) BaseField (Polynomial.C ((j.1.factorial : ℕ) : L)⁻¹) by
            change _ = algebraMap L BaseField ((j.1.factorial : ℕ) : L)⁻¹
            rw [map_inv₀, map_natCast],
        ← map_mul, poly_taylor_recover_coeff hkp g hg_deg j.1 (Nat.lt_succ_iff.mp j.2)]
      rfl
    intro p hpA
    rw [MvPolynomial.aeval_def]
    let S_pow : Poly4 := sepH 2 R ^ (2 * (k - 2) - 1)
    let num : Fin (k + 1) → Poly4 := fun j => coeffNum R k j.1
    have hnum_K0 : ∀ j : Fin (k + 1), mk0 (num j) = mk0 S_pow * c j := fun j => by
      have hmem := hcoeffNum_modA j
      rw [← hker_ψB, RingHom.mem_ker] at hmem
      change ψB (φP (coeffNum R k j.1) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * MvPolynomial.X j) = 0 at hmem
      rw [map_sub, map_mul, map_pow, hψB_φP, hψB_φP,
        show ψB (MvPolynomial.X j) = c j from MvPolynomial.aeval_X c j, sub_eq_zero] at hmem
      dsimp only [num, S_pow]; rw [map_pow]; exact hmem
    have hnum_ev : ∀ j : Fin (k + 1),
        MvPolynomial.eval (polyJetPoint g) (num j) =
          MvPolynomial.eval (polyJetPoint g) S_pow * coeffPointS F k γ j := fun j => by
      dsimp only [num, S_pow]; rw [map_pow]; exact hev_cnum j
    have hcd_K0 : mk0 (clearDenom S_pow num p) = 0 := by
      rw [map_clearDenom (F := BaseField) mk0 (fun _ => rfl) S_pow num c hnum_K0 p]
      have hp0 : MvPolynomial.eval₂ (algebraMap BaseField K0) c p = 0 := by
        change ψB p = 0; exact RingHom.mem_ker.mp (hker_ψB.symm ▸ hpA)
      rw [hp0, mul_zero]
    have hcd_I0 : clearDenom S_pow num p ∈ I0 := (hmk0_zero _).mp hcd_K0
    have hcd_ev0 : MvPolynomial.eval (polyJetPoint g) (clearDenom S_pow num p) = 0 :=
      RingHom.mem_ker.mp (honI0 hcd_I0)
    rw [map_clearDenom (F := BaseField) (MvPolynomial.eval (polyJetPoint g)) (fun b => MvPolynomial.eval_C b)
      S_pow num (coeffPointS F k γ) hnum_ev p] at hcd_ev0
    have hSp_ne : MvPolynomial.eval (polyJetPoint g) S_pow ^ p.totalDegree ≠ 0 := by
      dsimp only [S_pow]; rw [map_pow]; exact pow_ne_zero _ (pow_ne_zero _ hS_g)
    exact (mul_eq_zero.mp hcd_ev0).resolve_left hSp_ne
  · -- (b) Case 1c single-cut finrank bound via surjective `IsLocalization.Away.lift` + `finrank_localization_le`!
    intro a1 huS hfinI1
    let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
    let I1 := I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
    let B1 := MvPolynomial (Fin (k + 1)) BaseField ⧸ A1
    let π : Poly4 →ₐ[BaseField] B1 := (Ideal.Quotient.mkₐ BaseField A1).comp φP
    have hI1_ker : ∀ f ∈ I1, π f = 0 := by
      intro f hf
      obtain ⟨u, huI0, v, hvX, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvX
      rw [map_add, map_mul]
      have hu0 : π u = 0 := by
        change Ideal.Quotient.mk A1 (φP u) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        refine Ideal.mem_sup_left (by
          rw [← hker_ψB, RingHom.mem_ker]
          change ψB (φP u) = 0
          rw [hψB_φP, (hmk0_zero _).mpr huI0])
      have hX0 : π (MvPolynomial.X 0 - MvPolynomial.C a1) = 0 := by
        change Ideal.Quotient.mk A1 (φP (MvPolynomial.X 0 - MvPolynomial.C a1)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have h1 : φP (MvPolynomial.X 0) = LX := by
          simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, LX, xB]
        have h2 : φP (MvPolynomial.C a1) = MvPolynomial.C a1 := by simp [φP, jetCoeffAlgHom]
        rw [h1, h2]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      rw [hu0, hX0, zero_mul, add_zero]
    exact finrank_quot_le_of_away_gen I1 A1 φP (fun r hr => hI1_ker r hr) (sepH 2 R) (2 * (k - 2) - 1) huS
      (fun j => coeffNum R k j.1) (fun j => Ideal.mem_sup_left (hcoeffNum_modA j))
  · -- (c) Case 2 double-cut finrank bound via surjective `IsLocalization.Away.liftAlgHom` + `localization_away_surjective`!
    intro a1 t2 a2 I1 Lt2 A2 I2 hI0_le hI1_sat huS hfinI2
    let B2 := MvPolynomial (Fin (k + 1)) BaseField ⧸ A2
    let π : Poly4 →ₐ[BaseField] B2 := (Ideal.Quotient.mkₐ BaseField A2).comp φP
    have hI01_ker : ∀ f ∈ I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}, π f = 0 := by
      intro f hf
      obtain ⟨u, huI0, v, hvX, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvX
      rw [map_add, map_mul]
      have hu0 : π u = 0 := by
        change Ideal.Quotient.mk A2 (φP u) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        refine Ideal.mem_sup_left (by
          change φP u ∈ A
          rw [← hker_ψB, RingHom.mem_ker]
          change ψB (φP u) = 0
          rw [hψB_φP, (hmk0_zero _).mpr huI0])
      have hX0 : π (MvPolynomial.X 0 - MvPolynomial.C a1) = 0 := by
        change Ideal.Quotient.mk A2 (φP (MvPolynomial.X 0 - MvPolynomial.C a1)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have h1 : φP (MvPolynomial.X 0) = LX := by
          simp only [φP, jetCoeffAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, LX, xB]
        have h2 : φP (MvPolynomial.C a1) = MvPolynomial.C a1 := by simp [φP, jetCoeffAlgHom]
        rw [h1, h2]
        exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))
      rw [hu0, hX0, zero_mul, add_zero]
    have hI2_ker : ∀ f ∈ I2, π f = 0 := by
      intro f hf
      obtain ⟨u, huI1, v, hvT, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvT
      rw [map_add, map_mul]
      have hu0 : π u = 0 := by
        obtain ⟨n, hn⟩ := hI1_sat huI1
        have hpow0 := hI01_ker _ hn
        rw [map_mul, map_pow] at hpow0
        have hu_pow : IsUnit (π (sepH 2 R) ^ n) := huS.pow n
        exact hu_pow.mul_left_cancel (hpow0.trans (mul_zero _).symm)
      have hT0 : π (taylorCutB 2 R k t2 a2) = 0 := by
        change Ideal.Quotient.mk A2 (φP (taylorCutB 2 R k t2 a2)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have hdiff : φP (taylorCutB 2 R k t2 a2) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2) ∈ A2 :=
          Ideal.mem_sup_left (htaylor_modA t2 a2)
        have hlt2 : φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2) ∈ A2 :=
          Ideal.mul_mem_left A2 _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        have : φP (taylorCutB 2 R k t2 a2) =
            (φP (taylorCutB 2 R k t2 a2) - φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2)) +
            φP (sepH 2 R) ^ (2 * (k - 2) - 1) * (Lt2 - MvPolynomial.C a2) := by ring
        rw [this]; exact Ideal.add_mem A2 hdiff hlt2
      rw [hu0, hT0, zero_mul, add_zero]
    exact finrank_quot_le_of_away_gen I2 A2 φP (fun r hr => hI2_ker r hr) (sepH 2 R) (2 * (k - 2) - 1) huS
      (fun j => coeffNum R k j.1) (fun j => Ideal.mem_sup_left (hcoeffNum_modA j))

/-! ### 3D. Helper for Dropping Dimension by Avoiding Minimal Primes, and Irreducible Static Surface Bound -/

/-- If `I : Ideal (MvPolynomial σ F)` has `natDegree (affineHilbertPolynomial I) ≤ r` (`1 ≤ r`) and `H`
avoids every minimal prime `P` of `I`, then `natDegree (affineHilbertPolynomial (I ⊔ ⟨H⟩)) ≤ r - 1`. -/
private lemma natDegree_cut_le_pred_of_not_mem_minimalPrimes {F σ : Type*} [Field F] [Finite σ]
    {I : Ideal (MvPolynomial σ F)} {r : ℕ} (hr : 1 ≤ r)
    (hI : (MvPolynomial.affineHilbertPolynomial I).natDegree ≤ r)
    {H : MvPolynomial σ F} (hH : ∀ P ∈ I.minimalPrimes, H ∉ P) :
    (MvPolynomial.affineHilbertPolynomial (I ⊔ Ideal.span {H})).natDegree ≤ r - 1 := by
  classical
  let J := I ⊔ Ideal.span {H}
  by_cases hJ : J = ⊤
  · change (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ r - 1
    rw [hJ, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero]; exact Nat.zero_le _
  let S := J.minimalPrimesFinset
  -- Every minimal prime `Q` of `J` has `natDegree (affineHilbertPolynomial Q) ≤ r - 1`.
  have hQ_deg : ∀ Q ∈ S, (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ r - 1 := fun Q hQ => by
    have hQm : J.IsMinimalPrime Q := Ideal.mem_minimalPrimesFinset.mp hQ
    have : Q.IsPrime := hQm.1.1
    obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le (show I ≤ Q from le_sup_left.trans hQm.1.2)
    have hPH_le : P ⊔ Ideal.span {H} ≤ Q :=
      sup_le hPQ ((Ideal.span_singleton_le_iff_mem _).mpr (hQm.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self H))))
    have hP_deg : (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ r :=
      (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hPmin.1.2).trans hI
    have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hPmin.1.1 (hH P hPmin) (b := H.totalDegree) le_rfl).1
    exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hPH_le).trans (by omega)
  -- Express `J.radical = ⨅ Q ∈ S, Q` and bound `affineHilbertFunction J.radical N ≤ ∑ Q ∈ S, affineHilbertFunction Q N`.
  have hrad_eq : J.radical = ⨅ Q ∈ S, Q := by
    apply le_antisymm
    · refine le_iInf₂ fun Q hQ => ?_
      have hQm := Ideal.mem_minimalPrimesFinset.mp hQ
      exact hQm.1.1.radical_le_iff.mpr hQm.1.2
    · rw [Ideal.radical_eq_sInf]
      refine le_sInf fun Q hQ => ?_
      have : Q.IsPrime := hQ.2
      obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le hQ.1
      exact (iInf₂_le P (Ideal.mem_minimalPrimesFinset.mpr hPmin)).trans hPQ
  have hfunc_le : ∀ N : ℕ, MvPolynomial.affineHilbertFunction J.radical N ≤
      ∑ Q ∈ S, MvPolynomial.affineHilbertFunction Q N := fun N => by
    let φ : MvPolynomial.quotientDegreeLE J.radical N →ₗ[F] (Q : S) → MvPolynomial.quotientDegreeLE Q.1 N :=
      { toFun := fun x Q =>
          ⟨Ideal.Quotient.factor (hrad_eq ▸ iInf₂_le Q.1 Q.2) x.1, by
            obtain ⟨p, hp, hpx⟩ := x.2
            exact ⟨p, hp, by rw [← hpx]; rfl⟩⟩
        map_add' := fun x y => by ext Q; exact map_add _ _ _
        map_smul' := fun c x => by
          ext Q
          change Ideal.Quotient.factor _ (c • x.1) = c • Ideal.Quotient.factor _ x.1
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl }
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      obtain ⟨px, hpx⟩ := Ideal.Quotient.mk_surjective x.1
      obtain ⟨py, hpy⟩ := Ideal.Quotient.mk_surjective y.1
      rw [← hpx, ← hpy, Ideal.Quotient.eq, hrad_eq, Ideal.mem_iInf]
      intro Q
      rw [Ideal.mem_iInf]
      intro hQ
      have hQeq := congrArg (fun f : (Q : S) → MvPolynomial.quotientDegreeLE Q.1 N => (f ⟨Q, hQ⟩).1) hxy
      change Ideal.Quotient.factor _ x.1 = Ideal.Quotient.factor _ y.1 at hQeq
      rw [← hpx, ← hpy] at hQeq
      exact Ideal.Quotient.eq.mp hQeq
    haveI : ∀ Q : S, Module.Free F (MvPolynomial.quotientDegreeLE Q.1 N) :=
      fun _ => Module.Free.of_divisionRing _ _
    have hfin := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [Module.finrank_pi_fintype] at hfin
    exact hfin.trans_eq (Finset.sum_coe_sort S (fun Q => Module.finrank F (MvPolynomial.quotientDegreeLE Q N)))
  -- Compare Hilbert polynomials for large `N`: `P_rad(N) ≤ (∑ Q ∈ S, P_Q)(N)` forces `natDegree P_rad ≤ r - 1`!
  rw [← MvPolynomial.natDegree_affineHilbertPolynomial_radical J]
  have hrad_ne_top : J.radical ≠ ⊤ := fun htop => hJ (Ideal.radical_eq_top.mp htop)
  let PR := MvPolynomial.affineHilbertPolynomial J.radical
  let PS := ∑ Q ∈ S, MvPolynomial.affineHilbertPolynomial Q
  have hPS_deg : PS.natDegree ≤ r - 1 :=
    (Polynomial.natDegree_sum_le S _).trans (Finset.sup_le fun Q hQ => hQ_deg Q hQ)
  have hev_PR := MvPolynomial.eventually_eval_affineHilbertPolynomial J.radical
  have hev_PS : ∀ᶠ N : ℕ in Filter.atTop,
      PS.eval (N : ℚ) = ∑ Q ∈ S, (MvPolynomial.affineHilbertFunction Q N : ℚ) := by
    have hall : ∀ᶠ N : ℕ in Filter.atTop, ∀ Q ∈ S,
        (MvPolynomial.affineHilbertPolynomial Q).eval (N : ℚ) = (MvPolynomial.affineHilbertFunction Q N : ℚ) :=
      Filter.eventually_all_finset S |>.mpr fun Q _ => MvPolynomial.eventually_eval_affineHilbertPolynomial Q
    filter_upwards [hall] with N hN
    dsimp only [PS]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun Q hQ => hN Q hQ
  have hev_le : ∀ᶠ N : ℕ in Filter.atTop, PR.eval (N : ℚ) ≤ PS.eval (N : ℚ) := by
    filter_upwards [hev_PR, hev_PS] with N hPR hPS
    rw [hPR, hPS]
    exact_mod_cast hfunc_le N
  by_contra hgt
  push Not at hgt
  change r - 1 < PR.natDegree at hgt
  have hlt_deg : PS.degree < PR.degree := Polynomial.degree_lt_degree (by omega)
  have hdiff_lc : (PR - PS).leadingCoeff = PR.leadingCoeff := Polynomial.leadingCoeff_sub_of_degree_lt hlt_deg
  have hdiff_pos : 0 < (PR - PS).leadingCoeff := hdiff_lc ▸ MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hrad_ne_top
  have hdiff_natDeg : (PR - PS).natDegree = PR.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)
  have htend : Filter.Tendsto (fun N : ℕ => (PR - PS).eval (N : ℚ)) Filter.atTop Filter.atTop :=
    (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := PR - PS) (by
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.leadingCoeff_zero] at hdiff_pos; linarith),
        hdiff_natDeg]; exact_mod_cast (show 1 ≤ PR.natDegree by omega)) hdiff_pos.le).comp
      (Filter.tendsto_atTop_atTop.mpr fun q : ℚ => ⟨Nat.ceil q, fun n hn => (Nat.le_ceil q).trans (by exact_mod_cast hn)⟩)
  have hev_pos : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℚ) < (PR - PS).eval (N : ℚ) :=
    htend.eventually (Filter.eventually_gt_atTop 0)
  obtain ⟨N, hNle, hNpos⟩ := (hev_le.and hev_pos).exists
  rw [Polynomial.eval_sub] at hNpos
  linarith

/-- Over any infinite field `F`, given a finite set of proper ideals `Ps` and an affine family `f a = L - C a * s`
where `s ∉ P` for every `P ∈ Ps`, the set of bad scalars `{ a | ∃ P ∈ Ps, L - C a * s ∈ P }` is finite
(at most one scalar per prime `P ∈ Ps`). -/
private lemma exists_scalar_avoiding_primes {F σ : Type*} [Field F] [Infinite F]
    (Ps : Finset (Ideal (MvPolynomial σ F))) (hPs : ∀ P ∈ Ps, P.IsPrime)
    (L s : MvPolynomial σ F) (hs : ∀ P ∈ Ps, s ∉ P) :
    ∃ bad : Finset F, ∀ a : F, a ∉ bad → ∀ P ∈ Ps, L - MvPolynomial.C a * s ∉ P := by
  classical
  have huniq : ∀ P ∈ Ps, ∀ a1 a2 : F, L - MvPolynomial.C a1 * s ∈ P → L - MvPolynomial.C a2 * s ∈ P → a1 = a2 := by
    intro P hP a1 a2 h1 h2
    have hdiff : MvPolynomial.C (a2 - a1) * s ∈ P := by
      have : MvPolynomial.C (a2 - a1) * s = (L - MvPolynomial.C a1 * s) - (L - MvPolynomial.C a2 * s) := by
        rw [map_sub]; ring
      rw [this]; exact Ideal.sub_mem P h1 h2
    rcases (hPs P hP).mem_or_mem hdiff with hC | hsP
    · by_contra hne
      have hu : IsUnit (MvPolynomial.C (a2 - a1) : MvPolynomial σ F) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map MvPolynomial.C
      exact (hPs P hP).ne_top (Ideal.eq_top_of_isUnit_mem P hC hu)
    · exact (hs P hP hsP).elim
  let pick (P : Ideal (MvPolynomial σ F)) : Finset F :=
    if h : ∃ a : F, L - MvPolynomial.C a * s ∈ P then {Classical.choose h} else ∅
  refine ⟨Ps.biUnion pick, fun a ha P hP hmem => ha ?_⟩
  refine Finset.mem_biUnion.mpr ⟨P, hP, ?_⟩
  have hex : ∃ b : F, L - MvPolynomial.C b * s ∈ P := ⟨a, hmem⟩
  dsimp only [pick]
  rw [dite_eq_left hex, Finset.mem_singleton]
  exact huniq P hP a (Classical.choose hex) hmem (Classical.choose_spec hex)

/-- **Irreducible Static Positive-`E` Surface Bound (`static_surface_irred_count`):**
For every irreducible `z`-free polynomial `R ∈ Poly4` of 4-cap `(P, 0)` with `Chamber4 P`,
`1 ≤ P.2.2.1`, `P.1 < p7000`, `1 ≤ R.degreeOf 2`, and `TrueWeightLT R k p7000`, the number of
retained shifts `γ ∈ Γ_R` satisfying `eval (staticJetPoint M F γ) R = 0` is at most
`csConst k * J4 P` (`csConst k = (k + 1) * Cstat k`). -/
theorem invariant_trajectory_char_p {u del} (M : P1.ModelAt 35561 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hhi : M.overhead ≤ 4527)
    {R : Poly4} (hRirr : Irreducible R) (hRZ : IsZFree R)
    (hwt : TrueWeightLT R (b7000 + M.overhead.toNat) p7000)
    {I0 : Ideal Poly4} (hI0_prime : I0.IsPrime)
    (hSR_le : staticSurfaceIdeal R ≤ I0)
    (hS_not : sepH 2 R ∉ I0)
    (hBk1 : numH 2 R (b7000 + M.overhead.toNat - 1) ∈ I0)
    (hflow : ∀ f ∈ I0, flowH 2 R f ∈ I0)
    {r : ℕ} (hr12 : r = 1 ∨ r = 2)
    (hI0_dim : (MvPolynomial.affineHilbertPolynomial I0).natDegree = r)
    (hcase1 : r = 1 → numH 2 R (b7000 + M.overhead.toNat - 1) ∉ staticSurfaceIdeal R) :
    let k := b7000 + M.overhead.toNat
    let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
    let LX : MvPolynomial (Fin (k + 1)) BaseField :=
      ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
    ∃ (A_L : Ideal (MvPolynomial (Fin (k + 1)) L)),
      let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
      A.IsPrime ∧
      (MvPolynomial.affineHilbertPolynomial A).natDegree = r ∧
      jetCoeffAlgHom k (sepH 2 R) ∉ A ∧
      (∀ γ ∈ Γ, I0 ≤ pointKer4 (staticJetPoint M F γ) →
        MvPolynomial.eval (staticJetPoint M F γ) (sepH 2 R) ≠ 0 →
        coeffPoint M F k γ ∈ MvPolynomial.zeroLocus BaseField A) ∧
      (∀ a1 : BaseField,
        IsUnit (Ideal.Quotient.mk (A ⊔ Ideal.span {LX - MvPolynomial.C a1}) (jetCoeffAlgHom k (sepH 2 R))) →
        Module.Finite BaseField (Poly4 ⧸ (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1})) →
        Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A ⊔ Ideal.span {LX - MvPolynomial.C a1})) ≤
          Module.finrank BaseField (Poly4 ⧸ (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}))) ∧
      (∀ (a1 t2 a2 : BaseField) (I1 : Ideal Poly4),
        let Lt2 : MvPolynomial (Fin (k + 1)) BaseField :=
          ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
        let A2 := A ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2}
        let I2 := I1 ⊔ Ideal.span {taylorCutB 2 R k t2 a2}
        I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1} ≤ I1 →
        I1 ≤ satBy (I0 ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}) (sepH 2 R) →
        IsUnit (Ideal.Quotient.mk A2 (jetCoeffAlgHom k (sepH 2 R))) →
        Module.Finite BaseField (Poly4 ⧸ I2) →
        Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) ≤
          Module.finrank BaseField (Poly4 ⧸ I2)) :=
  invariant_trajectory_char_pS (ScalarFam.ofModel M F) (Nat.le_add_right _ _) (by omega)
    hRirr hRZ hwt hI0_prime hSR_le hS_not hBk1 hflow hr12 hI0_dim hcase1

theorem static_surface_irred_count {u del} (M : P1.ModelAt 35561 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4527)
    {P : Cap4} (hCh : Chamber4 P) (hu1 : 1 ≤ P.2.2.1) (hPlt : P.1 < p7000)
    {R : Poly4} (hRirr : Irreducible R) (hRcap : HasCap4 R (P, 0))
    (hRE : 1 ≤ R.degreeOf 2) (hwt : TrueWeightLT R (b7000 + M.overhead.toNat) p7000)
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ (csConst (b7000 + M.overhead.toNat) : ℚ) * (J4 P : ℚ) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hk3 : 3 ≤ k := by dsimp only [k, b7000]; omega
  have hkp : k < p7000 := by dsimp only [k, b7000, p7000]; omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hd1 : 1 ≤ P.1 := by rcases P with ⟨d, t, u, w⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have ht1 : 1 ≤ P.2.1 := by rcases P with ⟨d, t, u, w⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have hw2 : 2 ≤ P.2.2.2 := by rcases P with ⟨d, t, u, w⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have hw1 : 1 ≤ P.2.2.2 := by omega
  have hJ4_pos : (1 : ℚ) ≤ (J4 P : ℚ) := by
    have hle : leCap4 ray3 P := ⟨hd1, ht1, hu1, hw2⟩
    have hmono := J4_mono chamber4_ray3 hCh hle
    have hray3 : J4 ray3 = 1 := by decide
    rw [hray3] at hmono
    exact_mod_cast hmono
  have h4k_le : (4 * k : ℚ) ≤ (Cstat k : ℚ) := by
    have : 4 * k ≤ Cstat k := le_max_left _ _
    exact_mod_cast this
  have hCstat_nonneg : (0 : ℚ) ≤ (Cstat k : ℚ) := Nat.cast_nonneg _
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  obtain ⟨hSR_prime, hSR_dim, hSR_dimLE, hSR_ofDim⟩ := staticSurfaceIdeal_isPrime_and_dim hRirr hRZ
  let SR := staticSurfaceIdeal R
  let S := sepH 2 R
  have hS_cap : HasCap4 S (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hRcap)
  -- Show `S ∉ SR` (since `0 < R.degreeOf 2 < p7000`, `S` is nonzero `z`-free of strictly smaller `E`-degree than `R`!).
  have hS_not_SR : S ∉ SR := by
    have hRdeg2_lt : R.degreeOf 2 < p7000 := by
      have hle : R.degreeOf 2 ≤ P.2.2.1 := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro m hm; exact (hRcap m hm).2.1
      have : P.2.2.1 ≤ P.1 := by rcases P with ⟨d, t, u, w⟩; unfold Chamber4 at hCh; dsimp only at *; omega
      omega
    have hcharB : CharP BaseField p7000 := by
      have hK : CharP K p7000 := by unfold p7000; infer_instance
      have hL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
      have hLP : CharP (Polynomial L) p7000 := inferInstance
      exact charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) BaseField) p7000
    have hp2_ne : MvPolynomial.pderiv 2 R ≠ 0 := by
      have hne_s : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hRirr.ne_zero
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun m : Fin 4 →₀ ℕ => m 2)
      have hm2 : m 2 = R.degreeOf 2 := by rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm
      intro h0
      have hc := congrArg (fun p : Poly4 => p.coeff (m - Finsupp.single 2 1)) h0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
      have hsub : m - Finsupp.single 2 1 + Finsupp.single 2 1 = m := by
        ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : (2 : Fin 4) = j
        · subst hj; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right hj]; omega
      rw [hsub] at hc
      have hm2_cast : ((m 2 : ℕ) : BaseField) ≠ 0 := by
        intro hz
        have hdvd := (CharP.cast_eq_zero_iff BaseField p7000 (m 2)).mp hz
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hne_m : R.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hmul0 : R.coeff m * (((m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2 + 1 : ℕ) : BaseField) = 0 := by
        simpa using hc
      have hstep : (m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2 + 1 = m 2 := by simp; omega
      rw [hstep] at hmul0
      exact (mul_eq_zero.mp hmul0).elim hne_m hm2_cast
    have hS_ne : S ≠ 0 := by
      dsimp only [S, sepH]; rw [ite_eq_right (by decide)]
      intro h0
      have := congrArg (MvPolynomial.C (2 : BaseField) * ·) h0
      rw [mul_zero, ← mul_assoc, ← map_mul, mul_inv_cancel₀ two_ne_zero_baseField, map_one, one_mul] at this
      exact hp2_ne this
    have hS_deg2 : S.degreeOf 2 < R.degreeOf 2 := by
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff (show (0 : ℕ) < R.degreeOf 2 by omega)]
      intro m hm
      dsimp only [S, sepH] at hm; rw [ite_eq_right (by decide)] at hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv] at hm
      have hmem : m + Finsupp.single 2 1 ∈ R.support := MvPolynomial.mem_support_iff.mpr fun h0 => hm (by simp [h0])
      have hle : (m + Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2 ≤ R.degreeOf 2 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hmem
      simp at hle; omega
    intro hS_in
    -- Evaluate `X 3 ↦ 0`: since `S` and `R` are `z`-free, `S ∈ ⟨R, X 3⟩` implies `R ∣ S`!
    let ev3 : Poly4 →ₐ[BaseField] Poly4 := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
    have hev3_zf : ∀ f : Poly4, IsZFree f → ev3 f = f := fun f hf => by
      conv_rhs => rw [← f.support_sum_monomial_coeff]
      conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm3 : m 3 = 0 := hf m hm
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_four, hm3, pow_zero, mul_one]; simp [ev3]
    dsimp only [SR] at hS_in
    rw [staticSurfaceIdeal, Ideal.mem_span_pair] at hS_in
    obtain ⟨a, b, hab⟩ := hS_in
    have hdiv := congrArg ev3 hab
    rw [hev3_zf S (isZFree_sepH 2 hRZ), map_add, map_mul, map_mul, hev3_zf R hRZ,
      show ev3 (MvPolynomial.X 3) = 0 by simp [ev3], mul_zero, add_zero] at hdiv
    have ha_ne : ev3 a ≠ 0 := fun h0 => hS_ne (by rw [← hdiv, h0, zero_mul])
    have hmul := MvPolynomial.degreeOf_mul_eq (n := (2 : Fin 4)) ha_ne hRirr.ne_zero
    rw [hdiv] at hmul; omega
  -- Helper: every `γ ∈ Γ_R` lies on `SR`.
  have honSR : ∀ γ ∈ Γ_R, SR ≤ pointKer4 (staticJetPoint M F γ) := fun γ hγ => by
    dsimp only [SR]
    rw [staticSurfaceIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact RingHom.mem_ker.mpr (honR γ hγ)
    · exact RingHom.mem_ker.mpr (by simp [staticJetPoint, polyJetPoint])
  -- Partition `Γ_R = Γ_sep ∪ Γ_reg` by `eval S = 0` vs `eval S ≠ 0`.
  let Γ_sep := Γ_R.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) S = 0
  let Γ_reg := Γ_R.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) S ≠ 0
  have hpart : Γ_R.card = Γ_sep.card + Γ_reg.card := by
    have := Finset.card_filter_add_card_filter_not (s := Γ_R)
      (p := fun γ => MvPolynomial.eval (staticJetPoint M F γ) S = 0)
    exact this.symm
  -- Step 1: Separant locus `|Γ_sep| ≤ Cstat k * J4 P` via `static_curve_count_of_mem` + `divisorBound4_poly4`!
  have hsep_bound : (Γ_sep.card : ℚ) ≤ (Cstat k : ℚ) * (J4 P : ℚ) := by
    let Jsep := SR ⊔ Ideal.span {S}
    let Ts := Jsep.minimalPrimesFinset
    have hcov : Γ_sep ⊆ Ts.biUnion fun C => Γ_sep.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ) := by
      intro γ hγ
      obtain ⟨hγR, hγS⟩ := Finset.mem_filter.mp hγ
      have hle : Jsep ≤ pointKer4 (staticJetPoint M F γ) :=
        sup_le (honSR γ hγR) ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hγS))
      have : (pointKer4 (staticJetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
      obtain ⟨C, hCmin, hCle⟩ := Ideal.exists_minimalPrimes_le hle
      exact Finset.mem_biUnion.mpr ⟨C, Ideal.mem_minimalPrimesFinset.mpr hCmin, Finset.mem_filter.mpr ⟨hγ, hCle⟩⟩
    have hcard_le : (Γ_sep.card : ℚ) ≤
        ∑ C ∈ Ts, ((Γ_sep.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    let cs : Fin 4 → Class4 := ![(P, 0), (P, 0), (P, 0), UClass4]
    have hcs_ch : ∀ i, Chamber4 (cs i).1 := fun i => by fin_cases i <;> [exact hCh; exact hCh; exact hCh; exact chamber4_U]
    have hcs_cov : CoversCoords4 cs := by
      refine ⟨⟨0, hd1⟩, ⟨0, ht1, hw1, hd1⟩, ⟨0, hu1, ht1, hw1, hd1⟩, ⟨3, by simp [cs, UClass4]⟩⟩
    have hdiv := divisorBound4_poly4 hcs_cov SR {1} 2 hSR_prime (by decide) (by simpa using hSR_dimLE)
      S (by simpa [cs] using hS_cap) hS_not_SR Ts id (fun _ => 1) (Set.injOn_id _)
      (fun C hC => ⟨Ideal.mem_minimalPrimesFinset.mp hC, one_le_lengthAt4 (Ideal.mem_minimalPrimesFinset.mp hC)⟩)
    have hsurf := mixedDeg4_staticSurfaceIdeal_le hcs_ch hRirr hRZ (by simpa [cs] using hRcap)
      (by simpa [cs] using hasCap4_X_3)
    have hI4 : (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) = (J4 P : ℚ) := by
      have h1 := I4_static_U P 1
      simp only [scaleClass4, scaleCap4, one_mul, Nat.cast_one, Int.cast_one] at h1
      change (I4 (P, 0) (P, 0) (P, 0) UClass4 : ℚ) = (J4 P : ℚ)
      exact_mod_cast h1
    have hsum_deg : ∑ C ∈ Ts, curveDeg4 C (P, 0) ≤ (J4 P : ℚ) := by
      have h1 : ∑ C ∈ Ts, ((1 : ℕ) : ℚ) * mixedDeg4 cs C {1} = ∑ C ∈ Ts, curveDeg4 C (P, 0) := by
        refine Finset.sum_congr rfl fun C hC => ?_
        have hCm := Ideal.mem_minimalPrimesFinset.mp hC
        have hdimC : DimLE4 C 1 := by
          have hcut := natDegree_ext5_principalCut hSR_prime hS_not_SR hCm
          rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
          exact (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega)
        rw [Nat.cast_one, one_mul, mixedDeg4_curve_eq_curveDeg4_at hdimC hcs_ch (i := 1) (by
          simp only [cs, Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false, leClass4, leCap4,
            addClass4, addCap4, unitClass4, unitCap4, UClass4, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩)]; rfl
      simp only [id_eq] at hdiv
      rw [h1] at hdiv
      have hset : insert (2 : Fin 4) ({1} : Finset (Fin 4)) = {1, 2} := by decide
      rw [hset] at hdiv
      exact hdiv.trans (hsurf.trans (le_of_eq hI4))
    refine hcard_le.trans ?_
    calc ∑ C ∈ Ts, ((Γ_sep.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)).card : ℚ)
        ≤ ∑ C ∈ Ts, (Cstat k : ℚ) * curveDeg4 C (P, 0) := by
          refine Finset.sum_le_sum fun C hC => ?_
          have hCm := Ideal.mem_minimalPrimesFinset.mp hC
          have hcut := natDegree_ext5_principalCut hSR_prime hS_not_SR hCm
          rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
          have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega)
          have hnd0 : ¬ DimLE4 C 0 := fun h0 => by
            have := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 0).mp h0; omega
          let Γ_C := Γ_sep.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)
          by_cases hemp : Γ_C = ∅
          · change (Γ_C.card : ℚ) ≤ _
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            exact mul_nonneg hCstat_nonneg (mixedDeg4_nonneg _ C {0} (by simpa using hdimC))
          · obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            have hdeg1 : 1 ≤ curveDeg4 C (P, 0) := by
              have hJ0 : 1 ≤ curveDeg4 C J0Class4 :=
                one_le_curveDeg4_J0_of_vertical hCm.isPrime hdimC hnd0 (Finset.mem_filter.mp hγ0).2 (by
                  have hX3 : MvPolynomial.X 3 ∈ C :=
                    hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
                  simpa [staticJetPoint, polyJetPoint] using hX3)
              exact hJ0.trans (curveDeg4_mono hdimC chamber4_J0 hCh (leClass4_mk hd1 ht1 hu1 hw2 le_rfl))
            exact static_curve_count_of_mem M F hlo hhi hCm.isPrime hdimC hCh hPlt hdeg1 hRirr.ne_zero
              hRcap (hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))))
              ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
              (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      _ = (Cstat k : ℚ) * ∑ C ∈ Ts, curveDeg4 C (P, 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ (Cstat k : ℚ) * (J4 P : ℚ) := mul_le_mul_of_nonneg_left hsum_deg hCstat_nonneg
  -- Step 2: Regular locus `Γ_reg`! Split on whether `B_{k-1} = numH 2 R (k - 1) ∈ SR`!
  let Bk1 := numH 2 R (k - 1)
  let Bk := numH 2 R k
  have hBk1_cap : HasCap4 Bk1 (scaleClass4 (2 * (k - 1)) (P, 0)) := by
    rcases P with ⟨d, t, u, w⟩
    dsimp only at hd1 ht1 hu1 hw1
    have h2sub : 2 * (k - 1) - 1 + 1 = 2 * (k - 1) := by omega
    exact hasCap4_mono
      (leClass4_mk (by dsimp [scaleClass4, scaleCap4]; nlinarith)
        (by dsimp [scaleClass4, scaleCap4]; nlinarith)
        (by dsimp [scaleClass4, scaleCap4]; nlinarith)
        (by dsimp [scaleClass4, scaleCap4]; nlinarith) le_rfl)
      (hasCap4_numH_2 hd1 ht1 hu1 hw1 hRcap (k - 1) (by omega))
  have hBk_cap : HasCap4 Bk (scaleClass4 (2 * k) (P, 0)) := by
    rcases P with ⟨d, t, u, w⟩
    dsimp only at hd1 ht1 hu1 hw1
    have h2sub : 2 * k - 1 + 1 = 2 * k := by omega
    exact hasCap4_mono
      (leClass4_mk (by dsimp [scaleClass4, scaleCap4]; nlinarith)
        (by dsimp [scaleClass4, scaleCap4]; nlinarith)
        (by dsimp [scaleClass4, scaleCap4]; nlinarith)
        (by dsimp [scaleClass4, scaleCap4]; nlinarith) le_rfl)
      (hasCap4_numH_2 hd1 ht1 hu1 hw1 hRcap k (by omega))
  have honBk1 : ∀ γ ∈ Γ_reg, MvPolynomial.eval (staticJetPoint M F γ) Bk1 = 0 := fun γ hγ => by
    have hγR := (Finset.mem_filter.mp hγ).1
    have hg_deg := hdeg_le γ (hsub hγR)
    rw [show staticJetPoint M F γ = polyJetPoint (liftPoly (F.scalar γ)) from rfl,
      eval_numH_eq 2 (Or.inr rfl) hRZ (fun h => by omega) _ (honR γ hγR) (k - 1) (by omega),
      show 2 + (k - 1) = k + 1 by omega,
      Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hg_deg (Nat.lt_succ_self k)), map_zero, mul_zero]
  have honBk : ∀ γ ∈ Γ_reg, MvPolynomial.eval (staticJetPoint M F γ) Bk = 0 := fun γ hγ => by
    have hγR := (Finset.mem_filter.mp hγ).1
    have hg_deg := hdeg_le γ (hsub hγR)
    rw [show staticJetPoint M F γ = polyJetPoint (liftPoly (F.scalar γ)) from rfl,
      eval_numH_eq 2 (Or.inr rfl) hRZ (fun h => by omega) _ (honR γ hγR) k (by omega),
      Polynomial.iterate_derivative_eq_zero (by omega), map_zero, mul_zero]
  have hreg_bound : (Γ_reg.card : ℚ) ≤ (k : ℚ) * (Cstat k : ℚ) * (J4 P : ℚ) := by
    by_cases hBk1_in : Bk1 ∈ SR
    · -- **CASE 2 (`B_{k-1} ∈ SR`):** Unified `r = 2` trajectory + two generic linear cuts + `surface_family_count`!
      obtain ⟨A_L, hA_prime, hA_dim, hS_not_A, honA, _, hfin_cut2⟩ :=
        invariant_trajectory_char_p M F hhi hRirr hRZ hwt hSR_prime le_rfl hS_not_SR hBk1_in
          (flowH_preserves_staticSurfaceIdeal R) (Or.inr rfl) hSR_dim (fun h => by omega)
      let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
      let LX : MvPolynomial (Fin (k + 1)) BaseField :=
        ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
      let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
      have hLX_hom : LX.IsHomogeneous 1 := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
        simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (xB ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
      have hInf_B : Infinite BaseField :=
        Infinite.of_injective (algebraMap L BaseField)
          ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
      -- First cut `a1 : BaseField` avoiding minimal primes of `A ⊔ ⟨φP S⟩` and `SR ⊔ ⟨S⟩`!
      have hX0_not_SR : ∀ a1 : BaseField, MvPolynomial.X 0 - MvPolynomial.C a1 ∉ SR := by
        intro a1 hmem
        let ev3 : Poly4 →ₐ[BaseField] Poly4 := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
        have hev3_zf : ∀ f : Poly4, IsZFree f → ev3 f = f := fun f hf => by
          conv_rhs => rw [← f.support_sum_monomial_coeff]
          conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm3 : m 3 = 0 := hf m hm
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_four, hm3, pow_zero, mul_one]; simp [ev3]
        dsimp only [SR] at hmem
        rw [staticSurfaceIdeal, Ideal.mem_span_pair] at hmem
        obtain ⟨a, b, hab⟩ := hmem
        have hdiv := congrArg ev3 hab
        have hX0_zf : IsZFree (MvPolynomial.X 0 - MvPolynomial.C a1) :=
          isZFree_sub (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp) (isZFree_C _)
        rw [hev3_zf _ hX0_zf, map_add, map_mul, map_mul, hev3_zf R hRZ,
          show ev3 (MvPolynomial.X 3) = 0 by simp [ev3], mul_zero, add_zero] at hdiv
        have hX0_ne : (MvPolynomial.X 0 - MvPolynomial.C a1 : Poly4) ≠ 0 := fun h0 => by
          have hc := congrArg (fun p : Poly4 => p.coeff (Finsupp.single 0 1)) h0
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', MvPolynomial.coeff_C, ite_eq_left rfl,
            ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), sub_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          exact one_ne_zero hc
        have ha_ne : ev3 a ≠ 0 := fun h0 => hX0_ne (by rw [← hdiv, h0, zero_mul])
        have hmul := MvPolynomial.degreeOf_mul_eq (n := (2 : Fin 4)) ha_ne hRirr.ne_zero
        have hdeg0 : (MvPolynomial.X 0 - MvPolynomial.C a1 : Poly4).degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
          by_contra hm2
          have hm_neX : m ≠ Finsupp.single 0 1 := fun h => hm2 (by rw [h]; simp)
          have hm_ne0 : m ≠ 0 := fun h => hm2 (by rw [h]; simp)
          exact MvPolynomial.mem_support_iff.mp hm (by
            rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', MvPolynomial.coeff_C,
              ite_eq_right (Ne.symm hm_neX), ite_eq_right (Ne.symm hm_ne0), sub_self])
        rw [hdiv, hdeg0] at hmul; omega
      -- Put `A` itself together with minimal primes of `A ⊔ ⟨φP S⟩` into `PsA1`.
      let PsA1 : Finset (Ideal (MvPolynomial (Fin (k + 1)) BaseField)) :=
        insert A (A ⊔ Ideal.span {jetCoeffAlgHom k S}).minimalPrimesFinset
      obtain ⟨badA1, hbadA1⟩ := exists_scalar_avoiding_primes PsA1
        (fun Q hQ => by
          rcases Finset.mem_insert.mp hQ with rfl | hQm
          · exact hA_prime
          · exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime)
        LX 1 (fun Q hQ h1 => (by
          rcases Finset.mem_insert.mp hQ with rfl | hQm
          · exact hA_prime.ne_top (Ideal.eq_top_of_isUnit_mem A h1 isUnit_one)
          · exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)))
      obtain ⟨a1, ha1⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff badA1.finite_toSet)
      have ha1_not : a1 ∉ badA1 := ha1.2
      have hLX_nA : LX - MvPolynomial.C a1 ∉ A := by
        simpa [mul_one] using hbadA1 a1 ha1_not A (Finset.mem_insert_self _ _)
      have hLX_nAS : ∀ Q ∈ (A ⊔ Ideal.span {jetCoeffAlgHom k S}).minimalPrimes, LX - MvPolynomial.C a1 ∉ Q :=
        fun Q hQ => by simpa [mul_one] using hbadA1 a1 ha1_not Q (Finset.mem_insert_of_mem (Ideal.mem_minimalPrimesFinset.mpr hQ))
      -- First cut on `A`: `A1 = A ⊔ ⟨LX - C a1⟩` has `dim = 1` and `affineDegree A ≤ affineDegree A1`!
      obtain ⟨D1_LX, hnzd_LX⟩ := mccoy_nzd_LX k A_L
      let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
      have hA1_drop : (MvPolynomial.affineHilbertPolynomial A1).natDegree ≤ 1 := by
        have hdeg1 : (LX - MvPolynomial.C a1).totalDegree ≤ 1 := by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
          exact hLX_hom.totalDegree_le
        have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
          hA_prime hLX_nA hdeg1).1
        rw [show (MvPolynomial.affineHilbertPolynomial A).natDegree = 2 from hA_dim] at hcut
        dsimp only [A1]; omega
      obtain ⟨hA1_dim, hA_le_A1⟩ := affineDegree_le_linear_cut_of_nzd hA_prime.ne_top hLX_hom a1
        (by rw [hA_dim]; exact hA1_drop) hnzd_LX (by rw [hA_dim]; omega)
      rw [hA_dim] at hA1_dim
      have hA1_dim1 : (MvPolynomial.affineHilbertPolynomial A1).natDegree = 1 := hA1_dim
      -- `A1 ⊔ ⟨φP S⟩` is 0-dimensional, hence `Module.Finite BaseField`!
      have hA1S_dim0 : (MvPolynomial.affineHilbertPolynomial (A1 ⊔ Ideal.span {jetCoeffAlgHom k S})).natDegree = 0 := by
        have hAS_le1 : (MvPolynomial.affineHilbertPolynomial (A ⊔ Ideal.span {jetCoeffAlgHom k S})).natDegree ≤ 1 := by
          have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
            hA_prime hS_not_A (b := (jetCoeffAlgHom k S).totalDegree) le_rfl).1
          dsimp only [A, S, k] at hcut hA_dim ⊢; omega
        have heq_sup : A1 ⊔ Ideal.span {jetCoeffAlgHom k S} =
            (A ⊔ Ideal.span {jetCoeffAlgHom k S}) ⊔ Ideal.span {LX - MvPolynomial.C a1} := by
          dsimp only [A1]; rw [sup_assoc, sup_comm (Ideal.span {LX - MvPolynomial.C a1}), ← sup_assoc]
        rw [heq_sup]
        exact Nat.eq_zero_of_le_zero (natDegree_cut_le_pred_of_not_mem_minimalPrimes (r := 1) le_rfl hAS_le1 hLX_nAS)
      have hfin_A1S : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A1 ⊔ Ideal.span {jetCoeffAlgHom k S})) :=
        MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA1S_dim0
      -- Second cut (`t2, a2`): pick `t2` by `exists_t2_nzd_Lt k A1` and `a2` by `exists_scalar_making_unit`!
      obtain ⟨t2, D1_Lt2, hnzd_Lt2⟩ := exists_t2_nzd_Lt k A1
      let Lt2 : MvPolynomial (Fin (k + 1)) BaseField :=
        ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
      have hLt2_hom : Lt2.IsHomogeneous 1 := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
        simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (t2 ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
      -- Saturate `SR ⊔ ⟨X 0 - C a1⟩` by `S`: `I1 = satBy (SR ⊔ ⟨X 0 - C a1⟩) S`!
      let I01 := SR ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
      let I1 := satBy I01 S
      have hAss_fin : (associatedPrimes Poly4 (Poly4 ⧸ I1)).Finite := associatedPrimes.finite Poly4 (Poly4 ⧸ I1)
      let AssI1 : Finset (Ideal Poly4) := hAss_fin.toFinset
      obtain ⟨badA2_A, hbadA2_A⟩ := exists_scalar_avoiding_primes A1.minimalPrimesFinset
        (fun Q hQ => (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime) Lt2 1
        (fun Q hQ h1 => (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one))
      let T0 := ∑ r ∈ Finset.range (k + 1),
        MvPolynomial.C ((t2 - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv 2 R k r
      obtain ⟨badA2_I, hbadA2_I⟩ := exists_scalar_avoiding_primes AssI1
        (fun Q hQ => (hAss_fin.mem_toFinset.mp hQ).1) T0 (S ^ (2 * (k - 2) - 1))
        (fun Q hQ hpow =>
          not_mem_associatedPrimes_satBy I01 S (hAss_fin.mem_toFinset.mp hQ)
            ((hAss_fin.mem_toFinset.mp hQ).1.mem_of_pow_mem _ hpow))
      obtain ⟨a2, ha2_not, huS_A2⟩ := exists_scalar_making_unit A1 (jetCoeffAlgHom k S) Lt2 hfin_A1S (badA2_A ∪ badA2_I)
      have ha2_A : a2 ∉ badA2_A := fun h => ha2_not (Finset.mem_union_left _ h)
      have ha2_I : a2 ∉ badA2_I := fun h => ha2_not (Finset.mem_union_right _ h)
      -- Second cut drops `A1` (`dim 1`) to `A2` (`dim 0`), with `affineDegree A1 ≤ affineDegree A2 = finrank`!
      let A2 := A1 ⊔ Ideal.span {Lt2 - MvPolynomial.C a2}
      have hA2_eq : A2 = A ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2} := by
        dsimp only [A2, A1]; rw [sup_assoc, ← Ideal.span_union, Set.union_singleton, Set.pair_comm]
      have hA2_dim0 : (MvPolynomial.affineHilbertPolynomial A2).natDegree = 0 :=
        Nat.eq_zero_of_le_zero (natDegree_cut_le_pred_of_not_mem_minimalPrimes (r := 1) le_rfl (le_of_eq hA1_dim1)
          (fun Q hQ => by simpa [mul_one] using hbadA2_A a2 ha2_A Q (Ideal.mem_minimalPrimesFinset.mpr hQ)))
      have hA1_ne_top : A1 ≠ ⊤ := fun htop => by
        rw [htop, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero] at hA1_dim1; omega
      have hA1_le_A2 : MvPolynomial.affineDegree A1 ≤ MvPolynomial.affineDegree A2 :=
        (affineDegree_le_linear_cut_of_nzd hA1_ne_top hLt2_hom a2
          (by rw [hA1_dim1, hA2_dim0]) hnzd_Lt2 (by rw [hA1_dim1])).2
      have : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) :=
        MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA2_dim0
      have hA2_deg_eq : MvPolynomial.affineDegree A2 =
          (Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) : ℚ) :=
        MvPolynomial.affineDegree_eq_finrank A2
      -- On `Poly4`, `taylorCutB 2 R k t2 a2` is `IsLeftRegular` mod `I1`, so `I2 = I1 ⊔ ⟨taylorCutB⟩` has `finrank ≤ 2 * k * J3 P`!
      have htay_reg : IsLeftRegular (Ideal.Quotient.mk I1 (taylorCutB 2 R k t2 a2)) := by
        intro u v huv
        dsimp only at huv
        have hsub0 : Ideal.Quotient.mk I1 (taylorCutB 2 R k t2 a2) * (u - v) = 0 := by rw [mul_sub, huv, sub_self]
        by_contra hne
        have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
        have hzd : taylorCutB 2 R k t2 a2 ∈ ⋃ Q ∈ associatedPrimes Poly4 (Poly4 ⧸ I1), (Q : Set Poly4) := by
          rw [biUnion_associatedPrimes_eq_zero_divisors]
          exact ⟨u - v, hsub_ne, hsub0⟩
        obtain ⟨Q, hQ, hmem⟩ := Set.mem_iUnion₂.mp hzd
        exact hbadA2_I a2 ha2_I Q (hAss_fin.mem_toFinset.mpr hQ) hmem
      have hX0_reg : IsLeftRegular (Ideal.Quotient.mk SR (MvPolynomial.X 0 - MvPolynomial.C a1)) := by
        have : IsDomain (Poly4 ⧸ SR) := Ideal.Quotient.isDomain SR
        intro a b hab
        exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp (hX0_not_SR a1)) hab
      have hdim_I01 : DimLE4 I01 1 := dimLE4_after_section hX0_reg hSR_dimLE
      have hdim_I1 : DimLE4 I1 1 := dimLE4_of_le (le_satBy I01 S) hdim_I01
      let I2 := I1 ⊔ Ideal.span {taylorCutB 2 R k t2 a2}
      have hdim_I2 : DimLE4 I2 0 := dimLE4_after_section htay_reg hdim_I1
      have hfin_I2 : Module.Finite BaseField (Poly4 ⧸ I2) := by
        by_cases htop : I2 = ⊤
        · rw [htop]; have : Subsingleton (Poly4 ⧸ (⊤ : Ideal Poly4)) := Ideal.Quotient.subsingleton_iff.mpr rfl
          infer_instance
        · have h0 := (dimLE4_iff_hilbert_le htop 0).mp hdim_I2
          rw [natDegree_affineHilbertPolynomial_ext5_eq] at h0
          exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero h0)
      let cs2 : Fin 4 → Class4 := ![(P, 0), (P, 0), scaleClass4 (2 * k) (P, 0), UClass4]
      have hcs2_ch : ∀ i, Chamber4 (cs2 i).1 := fun i => by
        fin_cases i
        · exact hCh
        · exact hCh
        · exact chamber4_scale hCh (2 * k)
        · exact chamber4_U
      have hcs2_cov : CoversCoords4 cs2 := ⟨⟨0, hd1⟩, ⟨0, ht1, hw1, hd1⟩, ⟨0, hu1, ht1, hw1, hd1⟩, ⟨3, by simp [cs2, UClass4]⟩⟩
      have hX0_cap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C a1) (P, 0) :=
        hasCap4_sub (hasCap4_mono (leClass4_mk hd1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
      have htay_cap : HasCap4 (taylorCutB 2 R k t2 a2) (scaleClass4 (2 * k) (P, 0)) :=
        hasCap4_taylorCutB hCh 2 (Or.inr rfl) ⟨fun h => by omega, fun _ => hu1⟩ hRcap k hk3 t2 a2
      have hI2_deg : (Module.finrank BaseField (Poly4 ⧸ I2) : ℚ) ≤ (2 * k : ℚ) * (J4 P : ℚ) := by
        rw [← mixedDeg4_empty_eq_finrank hcs2_cov hdim_I2]
        have hcut2 := properCut4_poly4 cs2 I1 ∅ 2 (by decide) (by simpa using hdim_I1)
          (taylorCutB 2 R k t2 a2) (by simpa [cs2] using htay_cap) htay_reg
        have hsat := mixedDeg4_satBy_le hcs2_cov (S := {2}) (by simpa using hdim_I01) S
        have hcut1 := properCut4_poly4 cs2 SR {2} 1 (by decide) (by simpa using hSR_dimLE)
          (MvPolynomial.X 0 - MvPolynomial.C a1) (by simpa [cs2] using hX0_cap) hX0_reg
        have hsurf := mixedDeg4_staticSurfaceIdeal_le hcs2_ch hRirr hRZ (by simpa [cs2] using hRcap)
          (by simpa [cs2] using hasCap4_X_3)
        have hI4_eq : (I4 (cs2 0) (cs2 1) (cs2 2) (cs2 3) : ℚ) = (2 * k : ℚ) * (J4 P : ℚ) := by
          have h1 := I4_static_U P (2 * k)
          change (I4 (P, 0) (P, 0) (scaleClass4 (2 * k) (P, 0)) UClass4 : ℚ) = (2 * k : ℚ) * (J4 P : ℚ)
          exact_mod_cast h1
        have hset1 : insert (1 : Fin 4) ({2} : Finset (Fin 4)) = {1, 2} := by decide
        rw [hset1] at hcut1
        exact hcut2.trans (hsat.trans (hcut1.trans (hsurf.trans (le_of_eq hI4_eq))))
      have hfin_cmp : Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) ≤
          Module.finrank BaseField (Poly4 ⧸ I2) := by
        have h := hfin_cut2 a1 t2 a2 I1 (le_satBy I01 S) le_rfl (hA2_eq ▸ huS_A2) hfin_I2
        rwa [← hA2_eq] at h
      have hA_deg_le : MvPolynomial.affineDegree A ≤ (2 * k : ℚ) * (J4 P : ℚ) := by
        calc MvPolynomial.affineDegree A
            ≤ MvPolynomial.affineDegree A1 := hA_le_A1
          _ ≤ MvPolynomial.affineDegree A2 := hA1_le_A2
          _ = (Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) : ℚ) := hA2_deg_eq
          _ ≤ (Module.finrank BaseField (Poly4 ⧸ I2) : ℚ) := by exact_mod_cast hfin_cmp
          _ ≤ (2 * k : ℚ) * (J4 P : ℚ) := hI2_deg
      have hcnt := surface_family_count M F hhi hA_prime hA_dim
        ((Finset.filter_subset _ _).trans hsub)
        (fun γ hγ => honA γ (hsub (Finset.mem_filter.mp hγ).1) (honSR γ (Finset.mem_filter.mp hγ).1)
          (Finset.mem_filter.mp hγ).2)
      -- `1 + 6 * (2 * k * J4 P) = 1 + 12 * k * J4 P ≤ 4 * Cstat k * J4 P ≤ k * Cstat k * J4 P`!
      have hk4 : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show 4 ≤ k by dsimp only [k, b7000]; omega)
      nlinarith
    · -- **CASE 1 (`B_{k-1} ∉ SR`):** Decompose `SR ⊔ ⟨B_{k-1}⟩` into 1D minimal primes `C_i`!
      let Jb := SR ⊔ Ideal.span {Bk1}
      let Tb := Jb.minimalPrimesFinset
      have hcov : Γ_reg ⊆ Tb.biUnion fun C => Γ_reg.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ) := by
        intro γ hγ
        have hγR := (Finset.mem_filter.mp hγ).1
        have hle : Jb ≤ pointKer4 (staticJetPoint M F γ) :=
          sup_le (honSR γ hγR) ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (honBk1 γ hγ)))
        have : (pointKer4 (staticJetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
        obtain ⟨C, hCmin, hCle⟩ := Ideal.exists_minimalPrimes_le hle
        exact Finset.mem_biUnion.mpr ⟨C, Ideal.mem_minimalPrimesFinset.mpr hCmin, Finset.mem_filter.mpr ⟨hγ, hCle⟩⟩
      have hcard_le : (Γ_reg.card : ℚ) ≤
          ∑ C ∈ Tb, ((Γ_reg.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)).card : ℚ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      let wC (C : Ideal Poly4) : ℕ :=
        if h : Jb.IsMinimalPrime C then if (2 : ℕ∞) ≤ LengthAt4 Jb C h.isPrime then 2 else 1 else 1
      let cs1 : Fin 4 → Class4 := ![(P, 0), (P, 0), scaleClass4 (2 * (k - 1)) (P, 0), UClass4]
      have hcs1_ch : ∀ i, Chamber4 (cs1 i).1 := fun i => by
        fin_cases i
        · exact hCh
        · exact hCh
        · exact chamber4_scale hCh (2 * (k - 1))
        · exact chamber4_U
      have hcs1_cov : CoversCoords4 cs1 := ⟨⟨0, hd1⟩, ⟨0, ht1, hw1, hd1⟩, ⟨0, hu1, ht1, hw1, hd1⟩, ⟨3, by simp [cs1, UClass4]⟩⟩
      have hdiv := divisorBound4_poly4 hcs1_cov SR {1} 2 hSR_prime (by decide) (by simpa using hSR_dimLE)
        Bk1 (by simpa [cs1] using hBk1_cap) hBk1_in Tb id wC (Set.injOn_id _)
        (fun C hC => by
          have hCm : Jb.IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp hC
          refine ⟨hCm, ?_⟩
          dsimp only [wC]; rw [dite_eq_left hCm]
          split_ifs with h2
          · exact h2
          · exact one_le_lengthAt4 hCm)
      have hsurf := mixedDeg4_staticSurfaceIdeal_le hcs1_ch hRirr hRZ (by simpa [cs1] using hRcap)
        (by simpa [cs1] using hasCap4_X_3)
      have hI4_eq : (I4 (cs1 0) (cs1 1) (cs1 2) (cs1 3) : ℚ) = ((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ) := by
        have h1 := I4_static_U P (2 * (k - 1))
        change (I4 (P, 0) (P, 0) (scaleClass4 (2 * (k - 1)) (P, 0)) UClass4 : ℚ) = ((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ)
        exact_mod_cast h1
      have hsum_w : ∑ C ∈ Tb, (wC C : ℚ) * curveDeg4 C (P, 0) ≤ ((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ) := by
        have h1 : ∑ C ∈ Tb, (wC C : ℚ) * mixedDeg4 cs1 C {1} = ∑ C ∈ Tb, (wC C : ℚ) * curveDeg4 C (P, 0) := by
          refine Finset.sum_congr rfl fun C hC => ?_
          have hCm := Ideal.mem_minimalPrimesFinset.mp hC
          have hcut := natDegree_ext5_principalCut hSR_prime hBk1_in hCm
          rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
          have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega)
          rw [mixedDeg4_curve_eq_curveDeg4_at hdimC hcs1_ch (i := 1) (by
            simp only [cs1, Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false, leClass4, leCap4,
              addClass4, addCap4, unitClass4, unitCap4, UClass4, scaleClass4, scaleCap4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩)]; rfl
        simp only [id_eq] at hdiv
        rw [h1] at hdiv
        have hset : insert (2 : Fin 4) ({1} : Finset (Fin 4)) = {1, 2} := by decide
        rw [hset] at hdiv
        exact hdiv.trans (hsurf.trans (le_of_eq hI4_eq))
      refine hcard_le.trans ?_
      calc ∑ C ∈ Tb, ((Γ_reg.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)).card : ℚ)
          ≤ ∑ C ∈ Tb, ((Cstat k : ℚ) / 2) * ((wC C : ℚ) * curveDeg4 C (P, 0)) := by
            refine Finset.sum_le_sum fun C hC => ?_
            have hCm : Jb.IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp hC
            have hcut := natDegree_ext5_principalCut hSR_prime hBk1_in hCm
            rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
            have hC_dim1 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
              rw [natDegree_affineHilbertPolynomial_ext5_eq C] at hcut; omega
            have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by rw [natDegree_affineHilbertPolynomial_ext5_eq]; omega)
            have hnd0 : ¬ DimLE4 C 0 := fun h0 => by
              have := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 0).mp h0
              rw [natDegree_affineHilbertPolynomial_ext5_eq] at this; omega
            let Γ_C := Γ_reg.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)
            by_cases hemp : Γ_C = ∅
            · change (Γ_C.card : ℚ) ≤ _
              rw [hemp, Finset.card_empty, Nat.cast_zero]
              exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mixedDeg4_nonneg _ C {0} (by simpa using hdimC)))
            · obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
              have hS_nC : S ∉ C := fun hSC =>
                (Finset.mem_filter.mp (Finset.mem_filter.mp hγ0).1).2
                  (RingHom.mem_ker.mp ((Finset.mem_filter.mp hγ0).2 hSC))
              have hdeg1 : 1 ≤ curveDeg4 C (P, 0) := by
                have hJ0 : 1 ≤ curveDeg4 C J0Class4 :=
                  one_le_curveDeg4_J0_of_vertical hCm.isPrime hdimC hnd0 (Finset.mem_filter.mp hγ0).2 (by
                    have hX3 : MvPolynomial.X 3 ∈ C :=
                      hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
                    simpa [staticJetPoint, polyJetPoint] using hX3)
                exact hJ0.trans (curveDeg4_mono hdimC chamber4_J0 hCh (leClass4_mk hd1 ht1 hu1 hw2 le_rfl))
              by_cases hlen2 : (2 : ℕ∞) ≤ LengthAt4 Jb C hCm.isPrime
              · -- Subcase 1a (`ℓ_i ≥ 2`): `wC C = 2`, bound by `Cstat k * curveDeg C (P, 0)`!
                have hw2 : (wC C : ℚ) = 2 := by dsimp only [wC]; rw [dite_eq_left hCm, ite_eq_left hlen2]; norm_num
                rw [hw2]
                have hcnt := static_curve_count_of_mem M F hlo hhi hCm.isPrime hdimC hCh hPlt hdeg1 hRirr.ne_zero
                  hRcap (hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))))
                  (fun γ (hγ : γ ∈ Γ_C) => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
                  (fun γ (hγ : γ ∈ Γ_C) => (Finset.mem_filter.mp hγ).2)
                linarith
              · -- Subcase 1b/1c (`ℓ_i = 1`): `wC C = 1`!
                have hlen1 : LengthAt4 Jb C hCm.isPrime = 1 := by
                  have hge1 := one_le_lengthAt4 hCm
                  cases hL : LengthAt4 Jb C hCm.isPrime with
                  | top => rw [hL] at hlen2; exact (hlen2 le_top).elim
                  | coe n =>
                    rw [hL] at hlen2 hge1
                    have hn1 : 1 ≤ n := by exact_mod_cast hge1
                    have hn2 : ¬ (2 ≤ n) := fun h => hlen2 (by exact_mod_cast h)
                    have : n = 1 := by omega
                    subst this; rfl
                have hw1 : (wC C : ℚ) = 1 := by dsimp only [wC]; rw [dite_eq_left hCm, ite_eq_right hlen2]; norm_num
                rw [hw1, one_mul]
                by_cases hBk_in : Bk ∈ C
                · -- Subcase 1c (`ℓ_i = 1, B_k ∈ C`): either `Y` constant (`≤ 1`) or `flowH`-invariant (`≤ 3 * deg`)!
                  by_cases hconstY : ∃ c0 : BaseField, MvPolynomial.X 0 - MvPolynomial.C c0 ∈ C
                  · obtain ⟨c0, hc0⟩ := hconstY
                    have hcnt := static_curve_count_constY M F hc0 (staticJetPoint M F) (fun _ _ => rfl)
                      (fun γ (hγ : γ ∈ Γ_C) => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
                      (fun γ (hγ : γ ∈ Γ_C) => (Finset.mem_filter.mp hγ).2)
                    have hq : (Γ_C.card : ℚ) ≤ 1 := by exact_mod_cast hcnt
                    have hC2 : (2 : ℚ) ≤ (Cstat k : ℚ) := by
                      have h1 : 4 * k ≤ Cstat k := le_max_left _ _
                      have h2 : 2 ≤ Cstat k := by dsimp only [k, b7000] at h1 ⊢; omega
                      exact_mod_cast h2
                    nlinarith
                  · push Not at hconstY
                    have hflowC := flowH_preserves_of_length_one hk3 hCm.isPrime hCm.1.2 hlen1 hS_nC hBk_in
                    obtain ⟨A_L, hA_prime, hA_dim, hS_not_A, honA, hfin_cut1, _⟩ :=
                      invariant_trajectory_char_p M F hhi hRirr hRZ hwt hCm.isPrime
                        (le_sup_left.trans hCm.1.2) hS_nC
                        (hCm.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
                        hflowC (Or.inl rfl) hC_dim1 (fun _ => hBk1_in)
                    let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
                    let LX : MvPolynomial (Fin (k + 1)) BaseField :=
                      ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
                    let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
                    have hLX_hom : LX.IsHomogeneous 1 := by
                      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
                      simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (xB ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
                    have hInf_B : Infinite BaseField :=
                      Infinite.of_injective (algebraMap L BaseField)
                        ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
                    -- `A ⊔ ⟨φP S⟩` is 0-dim (`dim A = 1`, `φP S ∉ A`) -> pick `a1` making `φP S` unit mod `A ⊔ ⟨LX - C a1⟩`!
                    have hAS_dim0 : (MvPolynomial.affineHilbertPolynomial (A ⊔ Ideal.span {jetCoeffAlgHom k S})).natDegree = 0 := by
                      have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
                        hA_prime hS_not_A (b := (jetCoeffAlgHom k S).totalDegree) le_rfl).1
                      rw [show (MvPolynomial.affineHilbertPolynomial A).natDegree = 1 from hA_dim] at hcut
                      dsimp only [A, S, k] at hcut ⊢; omega
                    have hfin_AS : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A ⊔ Ideal.span {jetCoeffAlgHom k S})) :=
                      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hAS_dim0
                    obtain ⟨bad1, hbad1⟩ := exists_scalar_avoiding_primes ({A} : Finset _)
                      (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact hA_prime) LX 1
                      (fun Q hQ h1 => by rcases Finset.mem_singleton.mp hQ with rfl; exact hA_prime.ne_top (Ideal.eq_top_of_isUnit_mem A h1 isUnit_one))
                    obtain ⟨a1, ha1_not, huS_A1⟩ := exists_scalar_making_unit A (jetCoeffAlgHom k S) LX hfin_AS bad1
                    have hLX_nA : LX - MvPolynomial.C a1 ∉ A := by
                      simpa [mul_one] using hbad1 a1 ha1_not A (Finset.mem_singleton_self _)
                    obtain ⟨D1_LX, hnzd_LX⟩ := mccoy_nzd_LX k A_L
                    let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
                    have hA1_dim0 : (MvPolynomial.affineHilbertPolynomial A1).natDegree = 0 := by
                      have hdeg1 : (LX - MvPolynomial.C a1).totalDegree ≤ 1 :=
                        (MvPolynomial.totalDegree_sub _ _).trans (max_le hLX_hom.totalDegree_le (by simp))
                      have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
                        hA_prime hLX_nA hdeg1).1
                      rw [show (MvPolynomial.affineHilbertPolynomial A).natDegree = 1 from hA_dim] at hcut
                      dsimp only [A1, A]; omega
                    have hA_le_A1 : MvPolynomial.affineDegree A ≤ MvPolynomial.affineDegree A1 :=
                      (affineDegree_le_linear_cut_of_nzd hA_prime.ne_top hLX_hom a1
                        (by rw [hA_dim, hA1_dim0]) hnzd_LX (by rw [hA_dim])).2
                    have : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A1) :=
                      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA1_dim0
                    let I1 := C ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
                    have hX0_reg : IsLeftRegular (Ideal.Quotient.mk C (MvPolynomial.X 0 - MvPolynomial.C a1)) := by
                      haveI := hCm.isPrime
                      have : IsDomain (Poly4 ⧸ C) := Ideal.Quotient.isDomain C
                      intro a b hab
                      exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp (hconstY a1)) hab
                    have hdim_I1 : DimLE4 I1 0 := dimLE4_after_section hX0_reg hdimC
                    have hfin_I1 : Module.Finite BaseField (Poly4 ⧸ I1) := by
                      by_cases htop : I1 = ⊤
                      · rw [htop]; have : Subsingleton (Poly4 ⧸ (⊤ : Ideal Poly4)) := Ideal.Quotient.subsingleton_iff.mpr rfl
                        infer_instance
                      · have h0 := (dimLE4_iff_hilbert_le htop 0).mp hdim_I1
                        rw [natDegree_affineHilbertPolynomial_ext5_eq] at h0
                        exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero h0)
                    let cs0 : Fin 4 → Class4 := ![(P, 0), unitClass4, unitClass4, unitClass4]
                    have hcs0_cov : CoversCoords4 cs0 := coversCoords4_of_unit (i := 1) (by simp [cs0, leClass4, leCap4, unitClass4, unitCap4])
                    have hX0_cap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C a1) (P, 0) :=
                      hasCap4_sub (hasCap4_mono (leClass4_mk hd1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
                    have hI1_deg : (Module.finrank BaseField (Poly4 ⧸ I1) : ℚ) ≤ curveDeg4 C (P, 0) := by
                      rw [← mixedDeg4_empty_eq_finrank hcs0_cov hdim_I1]
                      have hcut1 := properCut4_poly4 cs0 C ∅ 0 (by decide) (by simpa using hdimC)
                        (MvPolynomial.X 0 - MvPolynomial.C a1) (by simpa [cs0] using hX0_cap) hX0_reg
                      simpa [cs0, curveDeg4] using hcut1
                    have hA_deg_le : MvPolynomial.affineDegree A ≤ curveDeg4 C (P, 0) := by
                      calc MvPolynomial.affineDegree A
                          ≤ MvPolynomial.affineDegree A1 := hA_le_A1
                        _ = (Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A1) : ℚ) :=
                            MvPolynomial.affineDegree_eq_finrank A1
                        _ ≤ (Module.finrank BaseField (Poly4 ⧸ I1) : ℚ) := by
                            exact_mod_cast hfin_cut1 a1 huS_A1 hfin_I1
                        _ ≤ curveDeg4 C (P, 0) := hI1_deg
                    have hcnt := curve_family_count M F hhi hA_prime (le_of_eq hA_dim)
                      (fun γ (hγ : γ ∈ Γ_C) => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
                      (fun γ (hγ : γ ∈ Γ_C) => honA γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
                        (Finset.mem_filter.mp hγ).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
                    have h3 : (3 : ℚ) ≤ (Cstat k : ℚ) / 2 := by
                      have hk4 : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show 4 ≤ k by dsimp only [k, b7000]; omega)
                      linarith
                    have hdeg_nn : 0 ≤ curveDeg4 C (P, 0) := mixedDeg4_nonneg _ C {0} (by simpa using hdimC)
                    nlinarith
                · -- Subcase 1b (`ℓ_i = 1, B_k ∉ C`): `curve_proper_cut_count` gives `2 * k * curveDeg4 C (P, 0)`!
                  have hCh2k : Chamber4 (scaleClass4 (2 * k) (P, 0)).1 := chamber4_scale hCh (2 * k)
                  have hcnt := curve_proper_cut_count M F hCm.isPrime hdimC hCh2k hBk_cap hBk_in
                    (staticJetPoint M F) (staticJetPoint_injOn M F)
                    (fun γ (hγ : γ ∈ Γ_C) => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
                    (fun γ (hγ : γ ∈ Γ_C) => (Finset.mem_filter.mp hγ).2)
                    (fun γ (hγ : γ ∈ Γ_C) => honBk γ (Finset.mem_filter.mp hγ).1)
                  rw [curveDeg4_scale hdimC hCh] at hcnt
                  have h2k : (2 * k : ℚ) ≤ (Cstat k : ℚ) / 2 := by linarith
                  have hdeg_nn : 0 ≤ curveDeg4 C (P, 0) := mixedDeg4_nonneg _ C {0} (by simpa using hdimC)
                  calc (Γ_C.card : ℚ) ≤ ((2 * k : ℕ) : ℚ) * curveDeg4 C (P, 0) := hcnt
                    _ = (2 * k : ℚ) * curveDeg4 C (P, 0) := by push_cast; rfl
                    _ ≤ ((Cstat k : ℚ) / 2) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right h2k hdeg_nn
        _ = ((Cstat k : ℚ) / 2) * ∑ C ∈ Tb, (wC C : ℚ) * curveDeg4 C (P, 0) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((Cstat k : ℚ) / 2) * (((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ)) := mul_le_mul_of_nonneg_left hsum_w (by positivity)
        _ ≤ (k : ℚ) * (Cstat k : ℚ) * (J4 P : ℚ) := by
            have hle : ((2 * (k - 1) : ℕ) : ℚ) ≤ (2 * k : ℚ) := by
              have : 2 * (k - 1) ≤ 2 * k := by omega
              exact_mod_cast this
            have hJ4_nn : (0 : ℚ) ≤ (J4 P : ℚ) := by linarith
            nlinarith
  have hpartQ : (Γ_R.card : ℚ) = (Γ_sep.card : ℚ) + (Γ_reg.card : ℚ) := by exact_mod_cast hpart
  have hcs_eq : (csConst k : ℚ) = ((k : ℚ) + 1) * (Cstat k : ℚ) := by
    unfold csConst; push_cast; ring
  rw [hcs_eq]
  nlinarith

/-! ### 4. Exact 4-Cap Additivity, Product Static Surface Bound, and `Source2` Weight Transfer -/

/-- Exact 4-cap `(d, t, u, w)` of a `z`-free polynomial `f ∈ Poly4`. -/
def exactCap4 (f : Poly4) : Cap4 :=
  (f.support.sup fun m => m 0 + m 1 + m 2,
   f.support.sup fun m => m 1 + m 2,
   f.support.sup fun m => m 2,
   f.support.sup fun m => m 1 + 2 * m 2)

lemma chamber4_exactCap4 (f : Poly4) : Chamber4 (exactCap4 f) := by
  unfold Chamber4 exactCap4; dsimp only
  refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, max_le (Finset.sup_le fun m hm => ?_) ?_,
    Finset.sup_le fun m hm => ?_⟩
  · exact (show m 2 ≤ m 1 + m 2 by omega).trans
      (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + s 2) hm)
  · exact (show m 1 + m 2 ≤ m 0 + m 1 + m 2 by omega).trans
      (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 0 + s 1 + s 2) hm)
  · exact (show m 1 + m 2 ≤ m 1 + 2 * m 2 by omega).trans
      (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + 2 * s 2) hm)
  · rcases f.support.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun s : Fin 4 →₀ ℕ => s 2)
      rw [← Finset.sup'_eq_sup hne, hmax]
      exact (show 2 * m 2 ≤ m 1 + 2 * m 2 by omega).trans
        (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + 2 * s 2) hm)
  · calc m 1 + 2 * m 2 = (m 1 + m 2) + m 2 := by omega
      _ ≤ (f.support.sup fun s => s 1 + s 2) + (f.support.sup fun s => s 2) :=
          Nat.add_le_add (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + s 2) hm)
            (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm)

lemma hasCap4_exactCap4 {f : Poly4} (hfZ : IsZFree f) : HasCap4 f (exactCap4 f, 0) := by
  intro m hm
  refine ⟨le_of_eq (hfZ m hm), ?_, ?_, ?_, ?_⟩
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + 2 * s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 0 + s 1 + s 2) hm

lemma leCap4_exactCap4_of_hasCap4 {P : Cap4} {f : Poly4} (hf : HasCap4 f (P, 0)) :
    leCap4 (exactCap4 f) P :=
  ⟨Finset.sup_le fun m hm => (hf m hm).2.2.2.2,
   Finset.sup_le fun m hm => (hf m hm).2.2.1,
   Finset.sup_le fun m hm => (hf m hm).2.1,
   Finset.sup_le fun m hm => (hf m hm).2.2.2.1⟩

/-- Additivity of any linear monomial weight `φ` under multiplication in `MvPolynomial σ F` over a field `F`. -/
lemma sup_weight_mul_field {F σ : Type*} [Field F] (φ : (σ →₀ ℕ) → ℕ)
    (hφ : ∀ a b, φ (a + b) = φ a + φ b) {f g : MvPolynomial σ F} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).support.sup φ = f.support.sup φ + g.support.sup φ := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
    rw [hφ]
    exact Nat.add_le_add (Finset.le_sup (f := φ) ha) (Finset.le_sup (f := φ) hb)
  · let Mf := f.support.sup φ
    let Mg := g.support.sup φ
    let fTop : MvPolynomial σ F := ∑ a ∈ f.support.filter (fun a => φ a = Mf), MvPolynomial.monomial a (f.coeff a)
    let gTop : MvPolynomial σ F := ∑ b ∈ g.support.filter (fun b => φ b = Mg), MvPolynomial.monomial b (g.coeff b)
    have hfTop_c : ∀ a, fTop.coeff a = if φ a = Mf then f.coeff a else 0 := fun a => by
      dsimp only [fTop]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      by_cases h1 : φ a = Mf
      · rw [ite_eq_left h1]
        by_cases ha : a ∈ f.support
        · rw [ite_eq_left ⟨ha, h1⟩]
        · rw [ite_eq_right (fun h => ha h.1), MvPolynomial.notMem_support_iff.mp ha]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    have hgTop_c : ∀ b, gTop.coeff b = if φ b = Mg then g.coeff b else 0 := fun b => by
      dsimp only [gTop]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      by_cases h1 : φ b = Mg
      · rw [ite_eq_left h1]
        by_cases hb : b ∈ g.support
        · rw [ite_eq_left ⟨hb, h1⟩]
        · rw [ite_eq_right (fun h => hb h.1), MvPolynomial.notMem_support_iff.mp hb]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    have hfTop_ne : fTop ≠ 0 := by
      obtain ⟨a0, ha0, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hf) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff a0) h0
      rw [hfTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (by dsimp only [Mf]; rw [← Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hf)]; exact hmax.symm)] at hc
      exact MvPolynomial.mem_support_iff.mp ha0 hc
    have hgTop_ne : gTop ≠ 0 := by
      obtain ⟨b0, hb0, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hg) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff b0) h0
      rw [hgTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (by dsimp only [Mg]; rw [← Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hg)]; exact hmax.symm)] at hc
      exact MvPolynomial.mem_support_iff.mp hb0 hc
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hfTop_ne hgTop_ne)
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul fTop gTop hm)
    have hfa1 : φ a1 = Mf := by
      by_contra hne; have := MvPolynomial.mem_support_iff.mp ha1; rw [hfTop_c, ite_eq_right hne] at this; exact this rfl
    have hgb1 : φ b1 = Mg := by
      by_contra hne; have := MvPolynomial.mem_support_iff.mp hb1; rw [hgTop_c, ite_eq_right hne] at this; exact this rfl
    have hcoeff_eq : (f * g).coeff (a1 + b1) = (fTop * gTop).coeff (a1 + b1) := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [hfTop_c, hgTop_c]
      by_cases ha : xy.1 ∈ f.support
      · by_cases hb : xy.2 ∈ g.support
        · have hleA : φ xy.1 ≤ Mf := Finset.le_sup (f := φ) ha
          have hleB : φ xy.2 ≤ Mg := Finset.le_sup (f := φ) hb
          have hsum : φ xy.1 + φ xy.2 = Mf + Mg := by
            rw [← hφ, Finset.mem_antidiagonal.mp hxy, hφ, hfa1, hgb1]
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · rw [MvPolynomial.notMem_support_iff.mp hb]; split_ifs <;> simp
      · rw [MvPolynomial.notMem_support_iff.mp ha]; split_ifs <;> simp
    have hm_fg : a1 + b1 ∈ (f * g).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_eq]; exact MvPolynomial.mem_support_iff.mp hm
    calc Mf + Mg = φ (a1 + b1) := by rw [hφ, hfa1, hgb1]
      _ ≤ (f * g).support.sup φ := Finset.le_sup (f := φ) hm_fg

lemma exactCap4_mul {f g : Poly4} (hf : f ≠ 0) (hg : g ≠ 0) :
    exactCap4 (f * g) = addCap4 (exactCap4 f) (exactCap4 g) := by
  unfold exactCap4 addCap4
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m 0 + m 1 + m 2)
      (fun a b => by simp; omega) hf hg
  · exact sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m 1 + m 2)
      (fun a b => by simp; omega) hf hg
  · exact sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m 2)
      (fun a b => by simp) hf hg
  · exact sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m 1 + 2 * m 2)
      (fun a b => by simp; omega) hf hg

/-- Every `z`-free divisor of a polynomial satisfying `TrueWeightLT _ k M` also satisfies `TrueWeightLT _ k M`. -/
lemma trueWeightLT_of_dvd {f g : Poly4} (hfZ : IsZFree f) (hgZ : IsZFree g)
    (hf : f ≠ 0) (hg : g ≠ 0) {k M : ℕ} (hwt : TrueWeightLT (f * g) k M) :
    TrueWeightLT f k M ∧ TrueWeightLT g k M := by
  classical
  -- Helper: clear `L[X]`-denominators of any nonzero `z`-free `p ∈ Poly4` into `p0 ∈ L[Y, Z, E, X]`.
  have hclear : ∀ p : Poly4, IsZFree p → p ≠ 0 →
      ∃ (p0 : MvPolynomial (Fin 4) L) (den : Polynomial L),
        den ≠ 0 ∧ p0 ≠ 0 ∧ MvPolynomial.C (algebraMap (Polynomial L) BaseField den) * p = embedL4 p0 := by
    intro p hpZ hpne
    have hcf : ∀ u ∈ p.support, ∃ num den : Polynomial L, den ≠ 0 ∧
        algebraMap (Polynomial L) BaseField den * p.coeff u = algebraMap (Polynomial L) BaseField num := fun u _ => by
      obtain ⟨⟨num, den, hden⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) (p.coeff u)
      refine ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, ?_⟩
      rw [← hmk]
      exact IsLocalization.mk'_spec' BaseField num ⟨den, hden⟩
    choose num den hden_ne hden_eq using fun u : p.support => hcf u.1 u.2
    let D : Polynomial L := ∏ u ∈ p.support.attach, den u
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden_ne u
    let coeffP (u : p.support) : Polynomial L := (∏ v ∈ p.support.attach.erase u, den v) * num u
    have hcoeffP_eq : ∀ u : p.support,
        algebraMap (Polynomial L) BaseField D * p.coeff u.1 = algebraMap (Polynomial L) BaseField (coeffP u) := fun u => by
      have hDsplit : D = (∏ v ∈ p.support.attach.erase u, den v) * den u :=
        (Finset.prod_erase_mul _ _ (Finset.mem_attach _ u)).symm
      rw [hDsplit, map_mul, mul_assoc, hden_eq u, ← map_mul]
    let p0 : MvPolynomial (Fin 4) L :=
      ∑ u ∈ p.support.attach,
        ∑ i ∈ (coeffP u).support,
          MvPolynomial.monomial (Finsupp.single 0 (u.1 0) + Finsupp.single 1 (u.1 1) +
            Finsupp.single 2 (u.1 2) + Finsupp.single 3 i) ((coeffP u).coeff i)
    have hpeq : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) * p = embedL4 p0 := by
      dsimp only [p0]
      rw [map_sum]
      conv_lhs => rw [← p.support_sum_monomial_coeff, Finset.mul_sum, ← Finset.sum_attach p.support]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sum, MvPolynomial.C_mul_monomial, hcoeffP_eq u]
      have hu3 : u.1 3 = 0 := hpZ u.1 u.2
      have hpoly_eq : algebraMap (Polynomial L) BaseField (coeffP u) =
          ∑ i ∈ (coeffP u).support, algebraMap L BaseField ((coeffP u).coeff i) *
            (algebraMap (Polynomial L) BaseField Polynomial.X) ^ i := by
        conv_lhs => rw [(coeffP u).as_sum_support_C_mul_X_pow]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; rfl
      rw [hpoly_eq, map_sum (MvPolynomial.monomial u.1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
      dsimp only [embedL4]
      rw [map_mul (MvPolynomial.eval₂Hom _ _), MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_four, Fin.prod_univ_four,
        map_mul (MvPolynomial.eval₂Hom _ _), map_mul (MvPolynomial.eval₂Hom _ _), map_mul (MvPolynomial.eval₂Hom _ _),
        map_pow (MvPolynomial.eval₂Hom _ _), map_pow (MvPolynomial.eval₂Hom _ _),
        map_pow (MvPolynomial.eval₂Hom _ _), map_pow (MvPolynomial.eval₂Hom _ _),
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finsupp.add_apply,
        Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, hu3, pow_zero, mul_one,
        MvPolynomial.C_mul, MvPolynomial.C_pow]
      ring
    have hp0_ne : p0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hpeq
      have hD_B : MvPolynomial.C (algebraMap (Polynomial L) BaseField D) ≠ (0 : Poly4) := by
        intro hz
        have := congrArg (fun q : Poly4 => q.coeff 0) hz
        simp only [MvPolynomial.coeff_zero_C, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
        exact hD_ne ((map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp this)
      exact (mul_eq_zero.mp hpeq).elim hD_B hpne
    exact ⟨p0, D, hD_ne, hp0_ne, hpeq⟩
  obtain ⟨R0, cR, hcR_ne, hR_eq, hR0_wt⟩ := hwt
  obtain ⟨f0, df, hdf_ne, hf0_ne, hf0_eq⟩ := hclear f hfZ hf
  obtain ⟨g0, dg, hdg_ne, hg0_ne, hg0_eq⟩ := hclear g hgZ hg
  -- Write `cR = numR / denR` in `BaseField = Frac(L[X])` -> get polynomial identity in `L[Y, Z, E, X]`:
  -- `X_poly(denR * df * dg) * R0 = X_poly(numR) * (f0 * g0)`!
  obtain ⟨⟨numR, denR, hdenR⟩, hmkR⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) cR
  have hdenR_ne : denR ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdenR
  have hnumR_ne : numR ≠ 0 := fun h0 => hcR_ne (by dsimp only at hmkR; rw [← hmkR, h0, IsLocalization.mk'_zero])
  have hcR_spec : algebraMap (Polynomial L) BaseField denR * cR = algebraMap (Polynomial L) BaseField numR := by
    rw [← hmkR]; exact IsLocalization.mk'_spec' BaseField numR ⟨denR, hdenR⟩
  -- Embed `Polynomial L →+* MvPolynomial (Fin 4) L` via `X ↦ X 3`!
  let embX : Polynomial L →+* MvPolynomial (Fin 4) L :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 3)
  have hembX_comp : ∀ s : Polynomial L, embedL4 (embX s) = MvPolynomial.C (algebraMap (Polynomial L) BaseField s) := by
    intro s
    induction s using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
      simp [embX, embedL4]; rfl
  have hemb_inj : Function.Injective embedL4 := by
    intro p1 p2 h
    suffices h0 : ∀ p : MvPolynomial (Fin 4) L, embedL4 p = 0 → p = 0 by
      exact sub_eq_zero.mp (h0 (p1 - p2) (by rw [map_sub, h, sub_self]))
    intro p hp
    ext u
    have h0_c : (embedL4 p).coeff (Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) + Finsupp.single 2 (u 2)) = 0 := by
      rw [hp]; simp
    -- Write `(embedL4 p).coeff m` as `algebraMap (Polynomial L) BaseField (∑ i, C (p.coeff (m + single 3 i)) * X^i)`!
    let m3 : Fin 4 →₀ ℕ := Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) + Finsupp.single 2 (u 2)
    let q : Polynomial L := ∑ w ∈ p.support.filter (fun w => w 0 = u 0 ∧ w 1 = u 1 ∧ w 2 = u 2),
      Polynomial.monomial (w 3) (p.coeff w)
    have hcoeff_eq : (embedL4 p).coeff m3 = algebraMap (Polynomial L) BaseField q := by
      conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum]
      rw [map_sum]
      rw [← Finset.sum_subset (Finset.filter_subset (fun w : Fin 4 →₀ ℕ => w 0 = u 0 ∧ w 1 = u 1 ∧ w 2 = u 2) p.support)]
      · refine Finset.sum_congr rfl fun w hw => ?_
        obtain ⟨_, hw0, hw1, hw2⟩ := Finset.mem_filter.mp hw
        have hmon : embedL4 (MvPolynomial.monomial w (p.coeff w)) =
            MvPolynomial.monomial m3 (algebraMap (Polynomial L) BaseField (Polynomial.monomial (w 3) (p.coeff w))) := by
          rw [MvPolynomial.monomial_eq, map_mul, embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
            MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
            MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, m3, Finsupp.add_apply,
            Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, pow_zero, mul_one,
            hw0, hw1, hw2, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, MvPolynomial.C_mul, MvPolynomial.C_pow]
          rw [show algebraMap (Polynomial L) BaseField (Polynomial.C (p.coeff w)) = algebraMap L BaseField (p.coeff w) from rfl]
          ring
        rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro w hw hnf
        have hnot : ¬ (w 0 = u 0 ∧ w 1 = u 1 ∧ w 2 = u 2) := fun h => hnf (Finset.mem_filter.mpr ⟨hw, h⟩)
        let mw : Fin 4 →₀ ℕ := Finsupp.single 0 (w 0) + Finsupp.single 1 (w 1) + Finsupp.single 2 (w 2)
        have hmon : embedL4 (MvPolynomial.monomial w (p.coeff w)) =
            MvPolynomial.monomial mw (algebraMap (Polynomial L) BaseField (Polynomial.monomial (w 3) (p.coeff w))) := by
          rw [MvPolynomial.monomial_eq, map_mul, embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
            MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
            MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mw, Finsupp.add_apply,
            Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, pow_zero, mul_one,
            ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, MvPolynomial.C_mul, MvPolynomial.C_pow]
          rw [show algebraMap (Polynomial L) BaseField (Polynomial.C (p.coeff w)) = algebraMap L BaseField (p.coeff w) from rfl]
          ring
        have hne : mw ≠ m3 := fun h => hnot ⟨by simpa [mw, m3] using congrArg (fun s : Fin 4 →₀ ℕ => s 0) h,
          by simpa [mw, m3] using congrArg (fun s : Fin 4 →₀ ℕ => s 1) h,
          by simpa [mw, m3] using congrArg (fun s : Fin 4 →₀ ℕ => s 2) h⟩
        rw [hmon, MvPolynomial.coeff_monomial, ite_eq_right hne]
    rw [hcoeff_eq] at h0_c
    have hq0 : q = 0 := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp h0_c
    have hc := congrArg (fun s : Polynomial L => s.coeff (u 3)) hq0
    rw [Polynomial.coeff_zero] at hc
    dsimp only [q] at hc
    rw [← Polynomial.lcoeff_apply, map_sum] at hc; simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply] at hc
    by_cases hu : u ∈ p.support
    · rw [Finset.sum_eq_single u] at hc
      · rw [ite_eq_left rfl] at hc; exact hc
      · intro w hw hwu
        obtain ⟨_, hw0, hw1, hw2⟩ := Finset.mem_filter.mp hw
        refine ite_eq_right fun h3 => hwu ?_
        ext j; fin_cases j <;> assumption
      · intro hnu; exact (hnu (Finset.mem_filter.mpr ⟨hu, rfl, rfl, rfl⟩)).elim
    · exact MvPolynomial.notMem_support_iff.mp hu
  have hembX_prime : ∀ q : Polynomial L, Irreducible q → Prime (embX q) := by
    intro q hq
    let mkq := Ideal.Quotient.mk (Ideal.span {q})
    have : (Ideal.span {q} : Ideal (Polynomial L)).IsPrime :=
      (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
    have : IsDomain (Polynomial L ⧸ Ideal.span {q}) := Ideal.Quotient.isDomain _
    let φq : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 3) (Polynomial L ⧸ Ideal.span {q}) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (mkq.comp Polynomial.C))
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.C (mkq Polynomial.X)]
    have hker_φq : RingHom.ker φq = Ideal.span {embX q} := by
      apply le_antisymm
      · intro p hp
        -- Write `p = ∑ m3, embX (c m3) * X0^{m3 0} X1^{m3 1} X2^{m3 2}`!
        have hdecomp : ∀ m : Fin 4 →₀ ℕ,
            MvPolynomial.monomial m (p.coeff m) =
              embX (Polynomial.monomial (m 3) (p.coeff m)) *
                MvPolynomial.monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2)) 1 := by
          intro m
          rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_four, Fin.prod_univ_four]
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero,
            zero_add, pow_zero, mul_one, map_one, one_mul, embX, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_monomial]
          ring
        let S3 : Finset (Fin 3 →₀ ℕ) :=
          p.support.image fun m => Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2)
        let polyAt (u : Fin 3 →₀ ℕ) : Polynomial L :=
          ∑ m ∈ p.support.filter (fun m => m 0 = u 0 ∧ m 1 = u 1 ∧ m 2 = u 2),
            Polynomial.monomial (m 3) (p.coeff m)
        have hp_sum : p = ∑ u ∈ S3, embX (polyAt u) *
            MvPolynomial.monomial (Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) + Finsupp.single 2 (u 2)) 1 := by
          conv_lhs => rw [← p.support_sum_monomial_coeff]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin 4 →₀ ℕ =>
            Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2))
            (t := S3) (fun m hm => Finset.mem_image.mpr ⟨m, hm, rfl⟩)]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [polyAt]
          rw [map_sum, Finset.sum_mul]
          have hfilt : p.support.filter (fun m : Fin 4 →₀ ℕ =>
              Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) = u) =
              p.support.filter (fun m : Fin 4 →₀ ℕ => m 0 = u 0 ∧ m 1 = u 1 ∧ m 2 = u 2) := by
            ext m; simp only [Finset.mem_filter]; constructor
            · rintro ⟨hm, rfl⟩; refine ⟨hm, ?_, ?_, ?_⟩ <;> simp
            · rintro ⟨hm, h0, h1, h2⟩; refine ⟨hm, ?_⟩
              ext j; fin_cases j <;> simp [h0, h1, h2]
          rw [hfilt]
          refine Finset.sum_congr rfl fun m hm => ?_
          obtain ⟨_, h0, h1, h2⟩ := Finset.mem_filter.mp hm
          rw [hdecomp m, h0, h1, h2]
        have hφq_embX : ∀ s : Polynomial L, φq (embX s) = MvPolynomial.C (mkq s) := fun s => by
          induction s using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
          | monomial n a =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
              map_mul, map_pow]
            simp [embX, φq]
        have hφq_mon : ∀ u : Fin 3 →₀ ℕ,
            φq (MvPolynomial.monomial (Finsupp.single (0 : Fin 4) (u 0) + Finsupp.single 1 (u 1) + Finsupp.single 2 (u 2)) 1) =
              MvPolynomial.monomial u 1 := fun u => by
          rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_four, Fin.prod_univ_three]
          simp [φq]
        have hdiv_all : ∀ u ∈ S3, q ∣ polyAt u := fun u hu => by
          have h0 := congrArg (fun r : MvPolynomial (Fin 3) _ => r.coeff u) (RingHom.mem_ker.mp hp)
          rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
          conv_lhs at h0 => rw [hp_sum]
          rw [map_sum, MvPolynomial.coeff_sum] at h0
          have hterm : ∀ v ∈ S3, (φq (embX (polyAt v) *
              MvPolynomial.monomial (Finsupp.single 0 (v 0) + Finsupp.single 1 (v 1) + Finsupp.single 2 (v 2)) 1)).coeff u =
              if v = u then mkq (polyAt v) else 0 := fun v _ => by
            rw [map_mul, hφq_embX, hφq_mon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single u (fun v _ hvu => ite_eq_right hvu)
            (fun hnu => (hnu hu).elim), ite_eq_left rfl] at h0
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
        rw [hp_sum]
        refine Ideal.sum_mem _ fun u hu => ?_
        obtain ⟨s, hs⟩ := hdiv_all u hu
        rw [hs, map_mul, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        have hφq_embX : ∀ s : Polynomial L, φq (embX s) = MvPolynomial.C (mkq s) := fun s => by
          induction s using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
          | monomial n a =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
              map_mul, map_pow]
            simp [embX, φq]
        rw [hφq_embX q, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self q), map_zero]
    have hprime_ideal : (Ideal.span {embX q}).IsPrime := by
      rw [← hker_φq]; exact RingHom.ker_isPrime φq
    have hne : embX q ≠ 0 := fun h0 => by
      have h1 := congrArg embedL4 h0
      rw [hembX_comp, map_zero] at h1
      have hc := congrArg (fun p : Poly4 => p.coeff 0) h1
      simp only [MvPolynomial.coeff_zero_C, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact hq.ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp hc)
    exact (Ideal.span_singleton_prime hne).mp hprime_ideal
  -- Primitivize any nonzero `p ∈ MvPolynomial (Fin 4) L` by strong induction on `p.degreeOf 3`!
  have hprim : ∀ p : MvPolynomial (Fin 4) L, p ≠ 0 →
      ∃ (c : Polynomial L) (p1 : MvPolynomial (Fin 4) L),
        c ≠ 0 ∧ p1 ≠ 0 ∧ p = embX c * p1 ∧ ∀ q : Polynomial L, Irreducible q → ¬ (embX q ∣ p1) := by
    intro p
    induction hn : p.degreeOf 3 using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      intro hp
      by_cases hex : ∃ q : Polynomial L, Irreducible q ∧ embX q ∣ p
      · obtain ⟨q, hq_irr, p', hp'⟩ := hex
        have hp'_ne : p' ≠ 0 := fun h0 => hp (by rw [hp', h0, mul_zero])
        have hq_deg : 1 ≤ (embX q).degreeOf 3 := by
          have hq1 : 1 ≤ q.natDegree := by
            by_contra hlt
            have h0 : q.natDegree = 0 := by omega
            have hC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
            have hc0 : q.coeff 0 ≠ 0 := fun h => hq_irr.ne_zero (by rw [hC, h, map_zero])
            exact hq_irr.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
          have hmem : Finsupp.single (3 : Fin 4) q.natDegree ∈ (embX q).support := by
            rw [MvPolynomial.mem_support_iff]
            have hc : (embX q).coeff (Finsupp.single (3 : Fin 4) q.natDegree) = q.leadingCoeff := by
              rw [Polynomial.leadingCoeff]
              have hq_sum : embX q = embX (∑ i ∈ q.support, Polynomial.C (q.coeff i) * Polynomial.X ^ i) :=
                congrArg embX q.as_sum_support_C_mul_X_pow
              rw [hq_sum, map_sum, MvPolynomial.coeff_sum]
              have hterm : ∀ i ∈ q.support,
                  (embX (Polynomial.C (q.coeff i) * Polynomial.X ^ i)).coeff (Finsupp.single (3 : Fin 4) q.natDegree) =
                  if i = q.natDegree then q.coeff i else 0 := fun i _ => by
                dsimp only [embX]
                rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
                  MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
                by_cases h : i = q.natDegree
                · rw [h, ite_eq_left rfl, ite_eq_left rfl]
                · rw [ite_eq_right (fun heq => h (by simpa using congrArg (fun s : Fin 4 →₀ ℕ => s 3) heq)),
                    ite_eq_right h]
              rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single q.natDegree (fun _ _ h => ite_eq_right h)
                (fun h => (h (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq_irr.ne_zero))).elim),
                ite_eq_left rfl]
            rw [hc]; exact Polynomial.leadingCoeff_ne_zero.mpr hq_irr.ne_zero
          have hle : q.natDegree ≤ (embX q).degreeOf 3 := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact le_trans (by simp) (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hmem)
          omega
        have hembq_ne : embX q ≠ 0 := (hembX_prime q hq_irr).ne_zero
        have hmul_deg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hembq_ne hp'_ne
        rw [← hp', hn] at hmul_deg
        obtain ⟨c, p1, hc, hp1, hp'_eq, hprim1⟩ := ih (p'.degreeOf 3) (by omega) p' rfl hp'_ne
        refine ⟨q * c, p1, mul_ne_zero hq_irr.ne_zero hc, hp1, by rw [hp', hp'_eq, map_mul, mul_assoc], hprim1⟩
      · push Not at hex
        exact ⟨1, p, one_ne_zero, hp, by simp, hex⟩
  obtain ⟨cf, f1, hcf_ne, hf1_ne, hf0_prim, hf1_prim⟩ := hprim f0 hf0_ne
  obtain ⟨cg, g1, hcg_ne, hg1_ne, hg0_prim, hg1_prim⟩ := hprim g0 hg0_ne
  -- Identity: `embX (numR * cf * cg) * (f1 * g1) = embX (denR * df * dg) * R0`!
  -- Wait: `f = C (1 / df) * embedL4 f0 = C (cf / df) * embedL4 f1`, `g = C (cg / dg) * embedL4 g1`,
  -- `f * g = C cR * embedL4 R0 = C (numR / denR) * embedL4 R0`, so:
  -- `C (denR * cf * cg) * embedL4 (f1 * g1) = C (numR * df * dg) * embedL4 R0`!!
  have hpoly_eq : embX (denR * cf * cg) * (f1 * g1) = embX (numR * df * dg) * R0 := by
    apply hemb_inj
    rw [map_mul embedL4, map_mul embedL4, map_mul embedL4, hembX_comp, hembX_comp]
    have hf1_eq : MvPolynomial.C (algebraMap (Polynomial L) BaseField cf) * embedL4 f1 =
        MvPolynomial.C (algebraMap (Polynomial L) BaseField df) * f := by
      rw [← hembX_comp, ← map_mul, ← hf0_prim, hf0_eq]
    have hg1_eq : MvPolynomial.C (algebraMap (Polynomial L) BaseField cg) * embedL4 g1 =
        MvPolynomial.C (algebraMap (Polynomial L) BaseField dg) * g := by
      rw [← hembX_comp, ← map_mul, ← hg0_prim, hg0_eq]
    have hmul_fg : MvPolynomial.C (algebraMap (Polynomial L) BaseField (cf * cg)) * (embedL4 f1 * embedL4 g1) =
        MvPolynomial.C (algebraMap (Polynomial L) BaseField (df * dg)) * (f * g) := by
      calc MvPolynomial.C (algebraMap (Polynomial L) BaseField (cf * cg)) * (embedL4 f1 * embedL4 g1)
          = (MvPolynomial.C (algebraMap (Polynomial L) BaseField cf) * embedL4 f1) *
              (MvPolynomial.C (algebraMap (Polynomial L) BaseField cg) * embedL4 g1) := by rw [map_mul, map_mul]; ring
        _ = (MvPolynomial.C (algebraMap (Polynomial L) BaseField df) * f) *
              (MvPolynomial.C (algebraMap (Polynomial L) BaseField dg) * g) := by rw [hf1_eq, hg1_eq]
        _ = MvPolynomial.C (algebraMap (Polynomial L) BaseField (df * dg)) * (f * g) := by rw [map_mul, map_mul]; ring
    calc MvPolynomial.C (algebraMap (Polynomial L) BaseField (denR * cf * cg)) * (embedL4 f1 * embedL4 g1)
        = MvPolynomial.C (algebraMap (Polynomial L) BaseField denR) *
            (MvPolynomial.C (algebraMap (Polynomial L) BaseField (cf * cg)) * (embedL4 f1 * embedL4 g1)) := by
            rw [mul_assoc denR, map_mul, map_mul, mul_assoc]
      _ = MvPolynomial.C (algebraMap (Polynomial L) BaseField denR) *
            (MvPolynomial.C (algebraMap (Polynomial L) BaseField (df * dg)) * (MvPolynomial.C cR * embedL4 R0)) := by
            rw [hmul_fg, hR_eq]
      _ = MvPolynomial.C (algebraMap (Polynomial L) BaseField (denR) * cR *
            algebraMap (Polynomial L) BaseField (df * dg)) * embedL4 R0 := by
            simp only [map_mul]; ring
      _ = MvPolynomial.C (algebraMap (Polynomial L) BaseField (numR * df * dg)) * embedL4 R0 := by
            rw [hcR_spec, ← map_mul, mul_assoc numR]
  -- Left inverse `evX : MvPolynomial (Fin 4) L →+* Polynomial L` of `embX`:
  let evX : MvPolynomial (Fin 4) L →+* Polynomial L :=
    MvPolynomial.eval₂Hom Polynomial.C ![0, 0, 0, Polynomial.X]
  have hevX_embX : ∀ s : Polynomial L, evX (embX s) = s := fun s => by
    induction s using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      simp [embX, evX]
  have hembX_inj : Function.Injective embX := Function.LeftInverse.injective hevX_embX
  -- Since no irreducible `embX q` divides `f1` or `g1`, `embX a * (f1 * g1) = embX b * R0` forces `b ∣ a`!
  have hdvd_poly : ∀ (b a : Polynomial L), b ≠ 0 → embX a * (f1 * g1) = embX b * R0 → b ∣ a := by
    intro b
    induction hb_deg : b.natDegree using Nat.strong_induction_on generalizing b with
    | ind n ih =>
      intro a hb_ne heq
      by_cases hb_u : IsUnit b
      · exact hb_u.dvd
      · obtain ⟨q, hq_irr, qb, hqb⟩ := WfDvdMonoid.exists_irreducible_factor hb_u hb_ne
        have hq_pr := hembX_prime q hq_irr
        have hq_dvd_lhs : embX q ∣ embX a * (f1 * g1) := by
          rw [heq, hqb, map_mul, mul_assoc]; exact dvd_mul_right _ _
        have hq_dvd_embA : embX q ∣ embX a := by
          rcases hq_pr.dvd_or_dvd hq_dvd_lhs with h1 | h2
          · exact h1
          · rcases hq_pr.dvd_or_dvd h2 with h3 | h4
            · exact (hf1_prim q hq_irr h3).elim
            · exact (hg1_prim q hq_irr h4).elim
        obtain ⟨r, hr⟩ := hq_dvd_embA
        have hq_dvd_a : q ∣ a := ⟨evX r, by
          have := congrArg evX hr; rwa [hevX_embX, map_mul, hevX_embX] at this⟩
        obtain ⟨qa, hqa⟩ := hq_dvd_a
        have hqb_ne : qb ≠ 0 := fun h0 => hb_ne (by rw [hqb, h0, mul_zero])
        have hq_deg : 1 ≤ q.natDegree := by
          by_contra hlt
          have h0 : q.natDegree = 0 := by omega
          have hC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
          have hc0 : q.coeff 0 ≠ 0 := fun h => hq_irr.ne_zero (by rw [hC, h, map_zero])
          exact hq_irr.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
        have hdeg_lt : qb.natDegree < n := by
          have hmul := Polynomial.natDegree_mul hq_irr.ne_zero hqb_ne
          rw [← hqb, hb_deg] at hmul; omega
        have heq' : embX qa * (f1 * g1) = embX qb * R0 := by
          apply mul_left_cancel₀ hq_pr.ne_zero
          rw [← mul_assoc (embX q), ← map_mul embX, ← hqa, ← mul_assoc (embX q), ← map_mul embX, ← hqb, heq]
        obtain ⟨s, hs⟩ := ih qb.natDegree hdeg_lt qb rfl qa hqb_ne heq'
        exact ⟨s, by rw [hqa, hqb, hs]; ring⟩
  have hb_ne : numR * df * dg ≠ 0 := mul_ne_zero (mul_ne_zero hnumR_ne hdf_ne) hdg_ne
  obtain ⟨s, hs⟩ := hdvd_poly (numR * df * dg) (denR * cf * cg) hb_ne hpoly_eq
  have hs_ne : s ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero hdenR_ne hcf_ne) hcg_ne (by rw [hs, h0, mul_zero])
  have hR0_fac : R0 = embX s * (f1 * g1) := by
    have hemb_b_ne : embX (numR * df * dg) ≠ 0 := fun h0 => hb_ne (hembX_inj (by rwa [map_zero]))
    apply mul_left_cancel₀ hemb_b_ne
    rw [← hpoly_eq, hs, map_mul, mul_assoc]
  -- Apply `sup_weight_mul_field` over `L` with `φ(m) = m 3 + k * m 0 + (k - 1) * m 1 + (k - 2) * m 2`!
  let φ : (Fin 4 →₀ ℕ) → ℕ := fun m => m 3 + k * m 0 + (k - 1) * m 1 + (k - 2) * m 2
  have hφ_add : ∀ a b : Fin 4 →₀ ℕ, φ (a + b) = φ a + φ b := fun a b => by
    dsimp only [φ]; simp only [Finsupp.add_apply]; ring
  have hemb_s_ne : embX s ≠ 0 := fun h0 => hs_ne (hembX_inj (by rwa [map_zero]))
  have hwt_sum : R0.support.sup φ = (embX s).support.sup φ + (f1.support.sup φ + g1.support.sup φ) := by
    rw [hR0_fac, sup_weight_mul_field φ hφ_add hemb_s_ne (mul_ne_zero hf1_ne hg1_ne),
      sup_weight_mul_field φ hφ_add hf1_ne hg1_ne]
  have hR0_ne : R0 ≠ 0 := by rw [hR0_fac]; exact mul_ne_zero hemb_s_ne (mul_ne_zero hf1_ne hg1_ne)
  have hR0_sup_lt : R0.support.sup φ < M := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hR0_ne) φ
    have heq_sup : R0.support.sup φ = φ m0 := by
      rw [← Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hR0_ne)]; exact hmax
    rw [heq_sup]; exact hR0_wt m0 hm0
  have hf1_wt : ∀ m ∈ f1.support, φ m < M := fun m hm =>
    lt_of_le_of_lt (Finset.le_sup (f := φ) hm) (by omega)
  have hg1_wt : ∀ m ∈ g1.support, φ m < M := fun m hm =>
    lt_of_le_of_lt (Finset.le_sup (f := φ) hm) (by omega)
  have hcf_B : algebraMap (Polynomial L) BaseField cf ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hcf_ne
  have hdf_B : algebraMap (Polynomial L) BaseField df ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hdf_ne
  have hcg_B : algebraMap (Polynomial L) BaseField cg ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hcg_ne
  have hdg_B : algebraMap (Polynomial L) BaseField dg ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr hdg_ne
  refine ⟨⟨f1, algebraMap (Polynomial L) BaseField cf * (algebraMap (Polynomial L) BaseField df)⁻¹,
    mul_ne_zero hcf_B (inv_ne_zero hdf_B), ?_, hf1_wt⟩,
    ⟨g1, algebraMap (Polynomial L) BaseField cg * (algebraMap (Polynomial L) BaseField dg)⁻¹,
    mul_ne_zero hcg_B (inv_ne_zero hdg_B), ?_, hg1_wt⟩⟩
  · have h1 := congrArg (MvPolynomial.C (algebraMap (Polynomial L) BaseField df)⁻¹ * ·) hf0_eq
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdf_B, map_one, one_mul, hf0_prim, map_mul, hembX_comp,
      ← mul_assoc, ← map_mul, mul_comm (algebraMap (Polynomial L) BaseField df)⁻¹] at h1
    exact h1
  · have h1 := congrArg (MvPolynomial.C (algebraMap (Polynomial L) BaseField dg)⁻¹ * ·) hg0_eq
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdg_B, map_one, one_mul, hg0_prim, map_mul, hembX_comp,
      ← mul_assoc, ← map_mul, mul_comm (algebraMap (Polynomial L) BaseField dg)⁻¹] at h1
    exact h1

/-- Extract the `(i, j)`-th `(z, v)`-coefficient of any `P : Source2` as a polynomial in `L[Y, Z, E, X]`. -/
def zvCoeff4 (P : Source2) (i j : ℕ) : MvPolynomial (Fin 4) L :=
  ∑ e ∈ P.support,
    ∑ a ∈ (P.coeff e).support,
      MvPolynomial.monomial
        (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) + Finsupp.single 3 a)
        (((P.coeff e).coeff a).coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j))

/-- Every `(z, v)`-coefficient `zvCoeff4 P i j` of `P ∈ TriWeightedAmbient D w t u A B k W` (`2 ≤ k`)
has `TrueWeightLT (embedL4 (zvCoeff4 P i j)) k W`. -/
lemma trueWeightLT_zvCoeff4 {D w t u A B k W : ℕ} (hk : 2 ≤ k)
    {P : Source2} (hP : P ∈ Koala7000.Plucker.TriWeightedAmbient D w t u A B k W) (i j : ℕ) :
    TrueWeightLT (embedL4 (zvCoeff4 P i j)) k W := by
  refine ⟨zvCoeff4 P i j, 1, one_ne_zero, by simp, fun m hm => ?_⟩
  rw [MvPolynomial.mem_support_iff, zvCoeff4, MvPolynomial.coeff_sum] at hm
  obtain ⟨e, he, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_sum] at hne1
  obtain ⟨a, ha, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  rw [MvPolynomial.coeff_monomial] at hne2
  split_ifs at hne2 with hm_eq
  · have hc_ne : Koala6971.Order2.coeffAt2 P e a (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := hne2
    by_contra hnot
    apply hc_ne
    apply hP e a (Finsupp.single 0 i + Finsupp.single 1 j)
    rintro ⟨_, _, hW⟩
    have hm0 : m 0 = e 0 := by rw [← hm_eq]; simp
    have hm1 : m 1 = e 1 := by rw [← hm_eq]; simp
    have hm2 : m 2 = e 2 := by rw [← hm_eq]; simp
    have hm3 : m 3 = a := by rw [← hm_eq]; simp
    simp only [Koala6971.Order2.grade2, Koala6971.Order2.jetOrder2, Fin.sum_univ_three] at hW
    rw [hm0, hm1, hm2, hm3] at hnot
    have h12 : e 1 + 2 * e 2 ≤ k * (e 0 + e 1 + e 2) := by nlinarith
    have hk1 : 1 ≤ k := by omega
    zify [hk, hk1, h12] at hW hnot
    nlinarith
  · exact (hne2 rfl).elim

/-- Any nonzero `z`-free divisor `G ∈ Poly4` of `embedL4 (zvCoeff4 P i j)` (when `zvCoeff4 P i j ≠ 0`)
for `P ∈ TriWeightedAmbient D w t u A B k W` satisfies `TrueWeightLT G k W`. -/
lemma trueWeightLT_of_dvd_zvCoeff4 {D w t u A B k W : ℕ} (hk : 2 ≤ k)
    {P : Source2} (hP : P ∈ Koala7000.Plucker.TriWeightedAmbient D w t u A B k W)
    {i j : ℕ} (hij : zvCoeff4 P i j ≠ 0) {G : Poly4} (hGZ : IsZFree G) (hGne : G ≠ 0)
    (hdvd : G ∣ embedL4 (zvCoeff4 P i j)) :
    TrueWeightLT G k W := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ
    -- Check `embedL4 (zvCoeff4 P i j) ≠ 0` by checking `zvCoeff4` isn't in `ker embedL4`?
    -- Actually `hQ` says `embedL4 (zvCoeff4 P i j) = 0`, contradicting `hij` via injectivity of `embedL4`:
    have hemb_ne : embedL4 (zvCoeff4 P i j) ≠ 0 := by
      -- Prove via support / `trueWeightLT_of_dvd`? Even simpler: `IsZFree` on `Q` follows from `IsZFree (G * Q)`!
      intro h0'
      -- Extract coefficient at `m ∈ (zvCoeff4 P i j).support`:
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hij
      let m3 : Fin 4 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2)
      let q : Polynomial L := ∑ w ∈ (zvCoeff4 P i j).support.filter (fun w => w 0 = m 0 ∧ w 1 = m 1 ∧ w 2 = m 2),
        Polynomial.monomial (w 3) ((zvCoeff4 P i j).coeff w)
      have h0c : (embedL4 (zvCoeff4 P i j)).coeff m3 = 0 := by rw [h0']; simp
      have hceq : (embedL4 (zvCoeff4 P i j)).coeff m3 = algebraMap (Polynomial L) BaseField q := by
        conv_lhs => rw [← (zvCoeff4 P i j).support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum]
        rw [map_sum, ← Finset.sum_subset (Finset.filter_subset (fun w : Fin 4 →₀ ℕ => w 0 = m 0 ∧ w 1 = m 1 ∧ w 2 = m 2) _)]
        · refine Finset.sum_congr rfl fun w hw => ?_
          obtain ⟨_, hw0, hw1, hw2⟩ := Finset.mem_filter.mp hw
          have hmon : embedL4 (MvPolynomial.monomial w ((zvCoeff4 P i j).coeff w)) =
              MvPolynomial.monomial m3 (algebraMap (Polynomial L) BaseField (Polynomial.monomial (w 3) ((zvCoeff4 P i j).coeff w))) := by
            rw [MvPolynomial.monomial_eq, map_mul, embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
              MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
              MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_four]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, m3, Finsupp.add_apply,
              Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, pow_zero, mul_one,
              hw0, hw1, hw2, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, MvPolynomial.C_mul, MvPolynomial.C_pow]
            rw [show algebraMap (Polynomial L) BaseField (Polynomial.C ((zvCoeff4 P i j).coeff w)) = algebraMap L BaseField ((zvCoeff4 P i j).coeff w) from rfl]
            ring
          rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        · intro w hw hnf
          have hnot : ¬ (w 0 = m 0 ∧ w 1 = m 1 ∧ w 2 = m 2) := fun h => hnf (Finset.mem_filter.mpr ⟨hw, h⟩)
          let mw : Fin 4 →₀ ℕ := Finsupp.single 0 (w 0) + Finsupp.single 1 (w 1) + Finsupp.single 2 (w 2)
          have hmon : embedL4 (MvPolynomial.monomial w ((zvCoeff4 P i j).coeff w)) =
              MvPolynomial.monomial mw (algebraMap (Polynomial L) BaseField (Polynomial.monomial (w 3) ((zvCoeff4 P i j).coeff w))) := by
            rw [MvPolynomial.monomial_eq, map_mul, embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
              MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
              MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_four]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mw, Finsupp.add_apply,
              Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, pow_zero, mul_one,
              ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, MvPolynomial.C_mul, MvPolynomial.C_pow]
            rw [show algebraMap (Polynomial L) BaseField (Polynomial.C ((zvCoeff4 P i j).coeff w)) = algebraMap L BaseField ((zvCoeff4 P i j).coeff w) from rfl]
            ring
          have hne : mw ≠ m3 := fun h => hnot ⟨by simpa [mw, m3] using congrArg (fun s : Fin 4 →₀ ℕ => s 0) h,
            by simpa [mw, m3] using congrArg (fun s : Fin 4 →₀ ℕ => s 1) h,
            by simpa [mw, m3] using congrArg (fun s : Fin 4 →₀ ℕ => s 2) h⟩
          rw [hmon, MvPolynomial.coeff_monomial, ite_eq_right hne]
      rw [hceq] at h0c
      have hq0 : q = 0 := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp h0c
      have hc := congrArg (fun s : Polynomial L => s.coeff (m 3)) hq0
      rw [Polynomial.coeff_zero] at hc; dsimp only [q] at hc
      rw [← Polynomial.lcoeff_apply, map_sum] at hc; simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply] at hc
      rw [Finset.sum_eq_single m (fun w hw hwm => by
          obtain ⟨_, hw0, hw1, hw2⟩ := Finset.mem_filter.mp hw
          exact ite_eq_right fun h3 => hwm (by ext t; fin_cases t <;> assumption))
        (fun hnm => (hnm (Finset.mem_filter.mpr ⟨hm, rfl, rfl, rfl⟩)).elim), ite_eq_left rfl] at hc
      exact MvPolynomial.mem_support_iff.mp hm hc
    exact hemb_ne hQ
  have hQZ : IsZFree Q := by
    have hdeg3 : (G * Q).degreeOf 3 = 0 := by
      rw [← hQ, MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => le_of_eq (isZFree_embedL4 _ m hm))
    have hmul3 := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hGne hQne
    have hQdeg3 : Q.degreeOf 3 = 0 := by omega
    intro m hm
    have hle : m 3 ≤ Q.degreeOf 3 := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
    omega
  exact (trueWeightLT_of_dvd hGZ hQZ hGne hQne (hQ ▸ trueWeightLT_zvCoeff4 hk hP i j)).1

/-- **Product Static Surface Bound (`static_surface_product_count`):**
For ANY nonzero `z`-free polynomial `G ∈ Poly4` of 4-cap `(P, 0)` with `Chamber4 P`, `P.1 < p7000`,
and `TrueWeightLT G k p7000`, the number of retained shifts vanishing on `G` is at most
`cpConst k * P.1^2 + csConst k * J4 P`. -/
theorem static_surface_product_count {u del} (M : P1.ModelAt 35561 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4527)
    {P : Cap4} (hCh : Chamber4 P) (hPlt : P.1 < p7000)
    {G : Poly4} (hGne : G ≠ 0) (hGcap : HasCap4 G (P, 0))
    (hwt : TrueWeightLT G (b7000 + M.overhead.toNat) p7000)
    {Γ_G : Finset K} (hsub : Γ_G ⊆ Γ)
    (honG : ∀ γ ∈ Γ_G, MvPolynomial.eval (staticJetPoint M F γ) G = 0) :
    (Γ_G.card : ℚ) ≤
      (cpConst (b7000 + M.overhead.toNat) : ℚ) * (P.1 : ℚ) ^ 2 +
        (csConst (b7000 + M.overhead.toNat) : ℚ) * (J4 P : ℚ) := by
  classical
  set k := b7000 + M.overhead.toNat
  -- Prove the sharper bound for `exactCap4 G` by strong induction on `G.totalDegree`!
  suffices hgen : ∀ (D : ℕ) (f : Poly4) (Γ_f : Finset K),
      f ≠ 0 → IsZFree f → f.totalDegree ≤ D → (exactCap4 f).1 < p7000 →
      TrueWeightLT f k p7000 → Γ_f ⊆ Γ →
      (∀ γ ∈ Γ_f, MvPolynomial.eval (staticJetPoint M F γ) f = 0) →
      (Γ_f.card : ℚ) ≤
        (cpConst k : ℚ) * ((exactCap4 f).1 : ℚ) ^ 2 + (csConst k : ℚ) * (J4 (exactCap4 f) : ℚ) by
    have hleP : leCap4 (exactCap4 G) P := leCap4_exactCap4_of_hasCap4 hGcap
    have hlt_ex : (exactCap4 G).1 < p7000 := lt_of_le_of_lt hleP.1 hPlt
    have hres := hgen G.totalDegree G Γ_G hGne (isZFree_of_hasCap4 hGcap) le_rfl hlt_ex hwt hsub honG
    have hd_le : ((exactCap4 G).1 : ℚ) ≤ (P.1 : ℚ) := by exact_mod_cast hleP.1
    have hJ_le : (J4 (exactCap4 G) : ℚ) ≤ (J4 P : ℚ) := by
      exact_mod_cast J4_mono (chamber4_exactCap4 G) hCh hleP
    have hsq : ((exactCap4 G).1 : ℚ) ^ 2 ≤ (P.1 : ℚ) ^ 2 := by nlinarith
    exact hres.trans (add_le_add
      (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hJ_le (Nat.cast_nonneg _)))
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro f Γ_f hfne hfZ hftd hflt hfwt hfsub honf
    have hJ4_nn : (0 : ℚ) ≤ (J4 (exactCap4 f) : ℚ) := by
      exact_mod_cast J4_nonneg (chamber4_exactCap4 f)
    by_cases htd0 : f.totalDegree = 0
    · have hfC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : f.coeff 0 ≠ 0 := fun h0 => hfne (by rw [hfC, h0, map_zero])
      have hemp : Γ_f = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ; have h0 := honf γ hγ; rw [hfC, MvPolynomial.eval_C] at h0; exact hc0 h0
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    · by_cases hirr : Irreducible f
      · by_cases hdeg2 : f.degreeOf 2 = 0
        · -- `E`-free irreducible factor -> `static_lower_count`!
          have hcap_lo : HasCap4 f (((exactCap4 f).1, (exactCap4 f).1, 0, (exactCap4 f).1), 0) := by
            intro m hm
            have hm_ex := hasCap4_exactCap4 hfZ m hm
            have hle2 : m 2 ≤ f.degreeOf 2 := by
              rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
            have hChf := chamber4_exactCap4 f
            simp only [Support4Cap, Set.mem_ofPred_eq] at hm_ex ⊢
            have htd : (exactCap4 f).2.1 ≤ (exactCap4 f).1 := hChf.2.1
            omega
          have hlo_cnt := static_lower_count M F hlo hhi hflt hfne hcap_lo hfsub honf
          have hcs_nn : (0 : ℚ) ≤ (csConst k : ℚ) * (J4 (exactCap4 f) : ℚ) := mul_nonneg (Nat.cast_nonneg _) hJ4_nn
          linarith
        · -- Positive-`E` irreducible factor -> `static_surface_irred_count`!
          have hRE : 1 ≤ f.degreeOf 2 := Nat.pos_of_ne_zero hdeg2
          have hu1 : 1 ≤ (exactCap4 f).2.2.1 := by
            have hne_s : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hfne
            obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 2)
            have hm2 : m 2 = f.degreeOf 2 := by rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm
            have hle : m 2 ≤ (exactCap4 f).2.2.1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
            omega
          have hhi_cnt := static_surface_irred_count M F hlo hhi (chamber4_exactCap4 f) hu1 hflt
            hirr (hasCap4_exactCap4 hfZ) hRE hfwt hfsub honf
          have hcp_nn : (0 : ℚ) ≤ (cpConst k : ℚ) * ((exactCap4 f).1 : ℚ) ^ 2 := by positivity
          linarith
      · -- Reducible (`¬ Irreducible f` and `f.totalDegree ≠ 0`): factor `f = f1 * f2` with smaller `totalDegree`!
        have hnu : ¬ IsUnit f := fun hu => by
          obtain ⟨_, hnil⟩ := MvPolynomial.isUnit_iff.mp hu
          have hfC : f = MvPolynomial.C (f.coeff 0) := by
            ext m
            by_cases hm : m = 0
            · subst hm; simp
            · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
              exact (hnil m hm).eq_zero
          apply htd0; rw [hfC, MvPolynomial.totalDegree_C]
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨f1, f2, hfac, hf1_nu, hf2_nu⟩ := hirr hnu
        have hf1_ne : f1 ≠ 0 := fun h0 => hfne (by rw [hfac, h0, zero_mul])
        have hf2_ne : f2 ≠ 0 := fun h0 => hfne (by rw [hfac, h0, mul_zero])
        have hf1_td_pos : 0 < f1.totalDegree := by
          by_contra h0; have hz : f1.totalDegree = 0 := by omega
          have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
          have hc0 : f1.coeff 0 ≠ 0 := fun h => hf1_ne (by rw [hC, h, map_zero])
          exact hf1_nu (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
        have hf2_td_pos : 0 < f2.totalDegree := by
          by_contra h0; have hz : f2.totalDegree = 0 := by omega
          have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
          have hc0 : f2.coeff 0 ≠ 0 := fun h => hf2_ne (by rw [hC, h, map_zero])
          exact hf2_nu (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
        have htd_eq : f.totalDegree = f1.totalDegree + f2.totalDegree := by
          rw [hfac]
          exact sup_weight_mul_field (fun m : Fin 4 →₀ ℕ => m.sum fun _ e => e)
            (fun a b => by simp [Finsupp.sum_add_index']) hf1_ne hf2_ne
        have hf1Z : IsZFree f1 := by
          have h3 : (f1 * f2).degreeOf 3 = 0 := by
            rw [← hfac, MvPolynomial.degreeOf_eq_sup]
            exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => le_of_eq (hfZ m hm))
          have hm3 := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf1_ne hf2_ne
          intro m hm
          have hle : m 3 ≤ f1.degreeOf 3 := by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
          omega
        have hf2Z : IsZFree f2 := by
          have h3 : (f1 * f2).degreeOf 3 = 0 := by
            rw [← hfac, MvPolynomial.degreeOf_eq_sup]
            exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => le_of_eq (hfZ m hm))
          have hm3 := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf1_ne hf2_ne
          intro m hm
          have hle : m 3 ≤ f2.degreeOf 3 := by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
          omega
        have hex_mul : exactCap4 f = addCap4 (exactCap4 f1) (exactCap4 f2) := by
          rw [hfac]; exact exactCap4_mul hf1_ne hf2_ne
        obtain ⟨hwt1, hwt2⟩ := trueWeightLT_of_dvd hf1Z hf2Z hf1_ne hf2_ne (hfac ▸ hfwt)
        let Γ1 := Γ_f.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) f1 = 0
        let Γ2 := Γ_f.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) f2 = 0
        have hcov : Γ_f ⊆ Γ1 ∪ Γ2 := fun γ hγ => by
          have h0 := honf γ hγ; rw [hfac, map_mul] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
        have hcard : (Γ_f.card : ℚ) ≤ (Γ1.card : ℚ) + (Γ2.card : ℚ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le Γ1 Γ2)
        have h1 := ih f1.totalDegree (by omega) f1 Γ1 hf1_ne hf1Z le_rfl
          (by rw [hex_mul] at hflt; dsimp [addCap4] at hflt; omega) hwt1
          ((Finset.filter_subset _ _).trans hfsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        have h2 := ih f2.totalDegree (by omega) f2 Γ2 hf2_ne hf2Z le_rfl
          (by rw [hex_mul] at hflt; dsimp [addCap4] at hflt; omega) hwt2
          ((Finset.filter_subset _ _).trans hfsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        have hJsup : (J4 (exactCap4 f1) : ℚ) + (J4 (exactCap4 f2) : ℚ) ≤ (J4 (exactCap4 f) : ℚ) := by
          rw [hex_mul]
          exact_mod_cast J4_superadd (chamber4_exactCap4 f1) (chamber4_exactCap4 f2)
        have hdsq : ((exactCap4 f1).1 : ℚ) ^ 2 + ((exactCap4 f2).1 : ℚ) ^ 2 ≤ ((exactCap4 f).1 : ℚ) ^ 2 := by
          rw [hex_mul]; dsimp only [addCap4]; push_cast
          have hnn1 : (0 : ℚ) ≤ ((exactCap4 f1).1 : ℚ) := Nat.cast_nonneg _
          have hnn2 : (0 : ℚ) ≤ ((exactCap4 f2).1 : ℚ) := Nat.cast_nonneg _
          nlinarith
        have hcp_nn : (0 : ℚ) ≤ (cpConst k : ℚ) := Nat.cast_nonneg _
        have hcs_nn : (0 : ℚ) ≤ (csConst k : ℚ) := Nat.cast_nonneg _
        nlinarith

end

end Koala7000.StaticSurface
