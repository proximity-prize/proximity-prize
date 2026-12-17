import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.SurfaceCanonical7000
import ProximityPrize.SubmissionLower.SurfaceCover7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Generic-Fiber Wrappers, Inseparable Curve Pole Degrees, and Basepoint-Free Pencils

This module provides the three structural bridges needed by `TameJung7000.lean`:
1. **Diamond-free `X ↔ z` symmetry & generic-fiber wrappers** (`swapK0`, `SwapK`, `FiberX`,
   `FiberZ`), proving `canonicalDiv`, `poleDivX`, and `poleDivZ` transform canonically under
   swapping `X0` and `z0`.
2. **Curve Pole Degree = Field Extension Degree** (`curve_poleDeg_eq_finrank`): for any
   algebraic function field `L / C` (`[IsAlgClosed C]`) with a separating transcendence basis `t`
   and any non-constant `x ∈ L`, `∑_v max(0, -ord_v(x)) = [L : C(x)]` in EVERY characteristic
   (including when `L / C(x)` is inseparable, proved via Frobenius descent `L = L^p(t)`).
3. **Basepoint-Free Pencil Intersection Theory** (`NoBasePt`): self-intersection zero (`A^2 = 0`,
   `B^2 = 0`), nefness (`A · D ≥ 0`, `B · D ≥ 0`), vanishing on vertical components, and exact
   fiber degree `A · D = [ResidueField D : C(X0)]` on every horizontal prime divisor `D`.
-/

namespace CurveFiberDeg7000

open IsLocalRing Polynomial
open scoped Polynomial nonZeroDivisors
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
  SurfaceCanonical7000 SurfaceCover7000

/-! ## Section 1: `X0 ↔ z0` Swap Automorphism and Generic-Fiber Wrappers -/

section SwapAndFibers

/-- Involution on `Polynomial (Polynomial C)` swapping inner `C X` and outer `X`. -/
noncomputable def swapPoly2 (C : Type*) [Field C] :
    Polynomial (Polynomial C) ≃ₐ[C] Polynomial (Polynomial C) := by
  let φC : Polynomial C →+* Polynomial (Polynomial C) :=
    (Polynomial.aeval (R := C) (Polynomial.X : Polynomial (Polynomial C))).toRingHom
  let sRing : Polynomial (Polynomial C) →+* Polynomial (Polynomial C) :=
    Polynomial.eval₂RingHom φC (Polynomial.C Polynomial.X)
  let s : Polynomial (Polynomial C) →ₐ[C] Polynomial (Polynomial C) :=
    { sRing with
      commutes' := fun c => by
        change Polynomial.eval₂ φC (Polynomial.C Polynomial.X) (Polynomial.C (Polynomial.C c)) =
          Polynomial.C (Polynomial.C c)
        rw [Polynomial.eval₂_C]
        change Polynomial.aeval (R := C) (Polynomial.X : Polynomial (Polynomial C)) (Polynomial.C c) = _
        rw [Polynomial.aeval_C]; rfl }
  have hs_C_X : s (Polynomial.C Polynomial.X) = Polynomial.X := by
    change Polynomial.eval₂ φC (Polynomial.C Polynomial.X) (Polynomial.C Polynomial.X) = Polynomial.X
    rw [Polynomial.eval₂_C]; exact Polynomial.aeval_X _
  have hs_X : s Polynomial.X = Polynomial.C Polynomial.X :=
    Polynomial.eval₂_X φC (Polynomial.C Polynomial.X)
  have hs_C_inv : ∀ q : Polynomial C, s (s (Polynomial.C q)) = Polynomial.C q := fun q => by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [Polynomial.C_add, map_add, map_add, h₁, h₂]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
        map_mul, map_pow, map_mul, map_pow, hs_C_X, hs_X]
      have hcc : s (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) := s.commutes c
      rw [hcc, hcc]
  have hs_invol : s.comp s = AlgHom.id C (Polynomial (Polynomial C)) := by
    refine AlgHom.ext fun p => ?_
    change s (s p) = p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | monomial n q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hs_X, hs_C_X,
        hs_C_inv q]
  exact AlgEquiv.ofAlgHom s s hs_invol hs_invol

lemma swapPoly2_C_X (C : Type*) [Field C] :
    swapPoly2 C (Polynomial.C Polynomial.X) = Polynomial.X := by
  unfold swapPoly2
  change Polynomial.eval₂
      (Polynomial.aeval (R := C) (Polynomial.X : Polynomial (Polynomial C))).toRingHom
      (Polynomial.C Polynomial.X) (Polynomial.C Polynomial.X) = Polynomial.X
  rw [Polynomial.eval₂_C]; exact Polynomial.aeval_X _

lemma swapPoly2_X (C : Type*) [Field C] :
    swapPoly2 C Polynomial.X = Polynomial.C Polynomial.X := by
  unfold swapPoly2; exact Polynomial.eval₂_X _ _

lemma swapPoly2_swapPoly2 (C : Type*) [Field C] (p : Polynomial (Polynomial C)) :
    swapPoly2 C (swapPoly2 C p) = p :=
  (swapPoly2 C).symm_apply_apply p

lemma P1xP1_chartEquiv_zero_C_X (C : Type*) [Field C] :
    (P1xP1_chartEquiv C 0 (Polynomial.C Polynomial.X)).1 = K0Field.X0 C := by
  unfold P1xP1_chartEquiv; simpa using evalPoly2_C_X (C := C) (K0Field.X0 C) (K0Field.z0 C)

lemma P1xP1_chartEquiv_zero_X (C : Type*) [Field C] :
    (P1xP1_chartEquiv C 0 Polynomial.X).1 = K0Field.z0 C := by
  unfold P1xP1_chartEquiv; simpa using evalPoly2_X (C := C) (K0Field.X0 C) (K0Field.z0 C)

/-- Canonical `C`-algebra involution `swapK0 C : K0Field C ≃ₐ[C] K0Field C` swapping `X0 ↔ z0`. -/
noncomputable def swapK0 (C : Type*) [Field C] : K0Field C ≃ₐ[C] K0Field C := by
  let A0 := (P1xP1Model C).affineChart 0
  have : IsFractionRing A0 (K0Field C) := (P1xP1Model C).affineChart_isFractionRing 0
  let e0 : Polynomial (Polynomial C) ≃ₐ[C] A0 := P1xP1_chartEquiv C 0
  let eA : A0 ≃ₐ[C] A0 := e0.symm.trans ((swapPoly2 C).trans e0)
  have heA_invol : ∀ a : A0, eA (eA a) = a := fun a => by
    change e0 (swapPoly2 C (e0.symm (e0 (swapPoly2 C (e0.symm a))))) = a
    rw [e0.symm_apply_apply, swapPoly2_swapPoly2, e0.apply_symm_apply]
  have hu : ∀ s : nonZeroDivisors A0, IsUnit ((A0.val.toRingHom.comp eA.toRingHom) s.1) := fun s =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero s.2 (eA.injective ((Subtype.ext h0).trans (map_zero eA).symm))
  let fRing : K0Field C →+* K0Field C := IsLocalization.lift (M := nonZeroDivisors A0) hu
  have hf_A0 : ∀ a : A0, fRing a.1 = (eA a).1 := fun a => IsLocalization.lift_eq hu a
  let f : K0Field C →ₐ[C] K0Field C :=
    { fRing with
      commutes' := fun c => by
        change fRing (algebraMap C A0 c).1 = algebraMap C (K0Field C) c
        rw [hf_A0, eA.commutes]; rfl }
  have hf_invol : f.comp f = AlgHom.id C (K0Field C) := by
    refine AlgHom.ext fun x => ?_
    change fRing (fRing x) = x
    obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors A0) x
    have hs0 : s.1.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
    have hx_eq : x = a.1 / s.1.1 := eq_div_of_mul_eq hs0 hxs
    rw [hx_eq, map_div₀, map_div₀, hf_A0 a, hf_A0 s.1, hf_A0 (eA a), hf_A0 (eA s.1),
      heA_invol a, heA_invol s.1]
  exact AlgEquiv.ofAlgHom f f hf_invol hf_invol

lemma swapK0_swapK0 (C : Type*) [Field C] (x : K0Field C) :
    swapK0 C (swapK0 C x) = x :=
  (swapK0 C).symm_apply_apply x

lemma swapK0_X0 (C : Type*) [Field C] :
    swapK0 C (K0Field.X0 C) = K0Field.z0 C := by
  let A0 := (P1xP1Model C).affineChart 0
  have : IsFractionRing A0 (K0Field C) := (P1xP1Model C).affineChart_isFractionRing 0
  let e0 : Polynomial (Polynomial C) ≃ₐ[C] A0 := P1xP1_chartEquiv C 0
  let xA : A0 := e0 (Polynomial.C Polynomial.X)
  have hxA : xA.1 = K0Field.X0 C := P1xP1_chartEquiv_zero_C_X C
  rw [← hxA]
  unfold swapK0
  change IsLocalization.lift (M := nonZeroDivisors A0) _ (algebraMap A0 (K0Field C) xA) = K0Field.z0 C
  rw [IsLocalization.lift_eq]
  change (e0 (swapPoly2 C (e0.symm (e0 (Polynomial.C Polynomial.X))))).1 = K0Field.z0 C
  rw [e0.symm_apply_apply, swapPoly2_C_X]
  exact P1xP1_chartEquiv_zero_X C

lemma swapK0_z0 (C : Type*) [Field C] :
    swapK0 C (K0Field.z0 C) = K0Field.X0 C := by
  rw [← swapK0_X0 C, swapK0_swapK0]

/-- `derX0` and `derZ0` on `K0Field C` are interchanged by `swapK0 C`! -/
lemma swapK0_derX0_and_derZ0 (C : Type*) [Field C] :
    (∀ r : K0Field C, derX0 C (swapK0 C r) = swapK0 C (derZ0 C r)) ∧
    (∀ r : K0Field C, derZ0 C (swapK0 C r) = swapK0 C (derX0 C r)) := by
  let A0 := (P1xP1Model C).affineChart 0
  have : IsFractionRing A0 (K0Field C) := (P1xP1Model C).affineChart_isFractionRing 0
  let e0 : Polynomial (Polynomial C) ≃ₐ[C] A0 := P1xP1_chartEquiv C 0
  have hcheck : ∀ (D₁ D₂ : Derivation C (K0Field C) (K0Field C)),
      D₁ (K0Field.X0 C) = D₂ (K0Field.X0 C) → D₁ (K0Field.z0 C) = D₂ (K0Field.z0 C) →
      ∀ r : K0Field C, D₁ r = D₂ r := by
    intro D₁ D₂ hX hz
    have he0X : (e0 Polynomial.X).1 = K0Field.z0 C := P1xP1_chartEquiv_zero_X C
    have he0CX : (e0 (Polynomial.C Polynomial.X)).1 = K0Field.X0 C := P1xP1_chartEquiv_zero_C_X C
    have hA0 : ∀ a : A0, D₁ a.1 = D₂ a.1 := by
      intro a
      obtain ⟨p, rfl⟩ := e0.surjective a
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp only [map_add, Subalgebra.coe_add, h₁, h₂]
      | monomial n q =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul,
          Subalgebra.coe_pow, he0X, D₁.leibniz, D₂.leibniz,
          D₁.leibniz_pow, D₂.leibniz_pow, hz]
        have hq : D₁ (e0 (Polynomial.C q)).1 = D₂ (e0 (Polynomial.C q)).1 := by
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ h₁ h₂ => simp only [map_add, Subalgebra.coe_add, h₁, h₂]
          | monomial m c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
              map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, he0CX,
              D₁.leibniz, D₂.leibniz, D₁.leibniz_pow, D₂.leibniz_pow, hX]
            have hcc : (e0 (Polynomial.C (Polynomial.C c))).1 = algebraMap C (K0Field C) c := by
              change (e0 (algebraMap C _ c)).1 = _; rw [e0.commutes]; rfl
            rw [hcc, D₁.map_algebraMap, D₂.map_algebraMap]
        rw [hq]
    intro r
    obtain ⟨⟨a, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors A0) r
    have hs0 : s.1.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
    have hr_eq : r = a.1 / s.1.1 := eq_div_of_mul_eq hs0 hrs
    rw [hr_eq, D₁.leibniz_div, D₂.leibniz_div, hA0 a, hA0 s.1]
  -- Conjugate derivations `D ↦ swap ∘ D ∘ swap`!
  let conjDer : Derivation C (K0Field C) (K0Field C) → Derivation C (K0Field C) (K0Field C) := fun D =>
    { toFun := fun r => swapK0 C (D (swapK0 C r))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [map_smul, D.map_smul, map_smul]
      map_one_eq_zero' := by
        change swapK0 C (D (swapK0 C 1)) = 0
        rw [map_one, D.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change swapK0 C (D (swapK0 C (a * b))) =
          a • swapK0 C (D (swapK0 C b)) + b • swapK0 C (D (swapK0 C a))
        rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          map_mul, map_mul, swapK0_swapK0, swapK0_swapK0] }
  have h1 : ∀ r, derX0 C r = conjDer (derZ0 C) r :=
    hcheck (derX0 C) (conjDer (derZ0 C))
      (by change derX0 C (K0Field.X0 C) = swapK0 C (derZ0 C (swapK0 C (K0Field.X0 C)))
          rw [derX0_X0, swapK0_X0, derZ0_z0, map_one])
      (by change derX0 C (K0Field.z0 C) = swapK0 C (derZ0 C (swapK0 C (K0Field.z0 C)))
          rw [derX0_z0, swapK0_z0, derZ0_X0, map_zero])
  have h2 : ∀ r, derZ0 C r = conjDer (derX0 C) r :=
    hcheck (derZ0 C) (conjDer (derX0 C))
      (by change derZ0 C (K0Field.X0 C) = swapK0 C (derX0 C (swapK0 C (K0Field.X0 C)))
          rw [derZ0_X0, swapK0_X0, derX0_z0, map_zero])
      (by change derZ0 C (K0Field.z0 C) = swapK0 C (derX0 C (swapK0 C (K0Field.z0 C)))
          rw [derZ0_z0, swapK0_z0, derX0_X0, map_one])
  refine ⟨fun r => ?_, fun r => ?_⟩
  · have h := h1 (swapK0 C r)
    change derX0 C (swapK0 C r) = swapK0 C (derZ0 C (swapK0 C (swapK0 C r))) at h
    rw [swapK0_swapK0] at h; exact h
  · have h := h2 (swapK0 C r)
    change derZ0 C (swapK0 C r) = swapK0 C (derX0 C (swapK0 C (swapK0 C r))) at h
    rw [swapK0_swapK0] at h; exact h

/-- Opaque wrapper around `K` whose `K0Field C`-algebra structure is twisted by `swapK0 C`,
swapping the roles of `X0` and `z0` while leaving `C`, `K`, and all `SmoothProjSurface C K` data
definitionally unchanged! -/
def SwapK (C K : Type*) [Field C] [Field K] [Algebra C K] [Algebra (K0Field C) K] : Type _ := K

namespace SwapK

variable (C K : Type*) [Field C] [Field K] [Algebra C K] [Algebra (K0Field C) K]

noncomputable instance instField : Field (SwapK C K) := inferInstanceAs (Field K)

noncomputable instance instAlgebraC : Algebra C (SwapK C K) := inferInstanceAs (Algebra C K)

noncomputable instance instAlgebraK0 : Algebra (K0Field C) (SwapK C K) :=
  ((algebraMap (K0Field C) K).comp (swapK0 C).toRingHom).toAlgebra

instance instIsScalarTower [IsScalarTower C (K0Field C) K] :
    IsScalarTower C (K0Field C) (SwapK C K) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C K c = algebraMap (K0Field C) K (swapK0 C (algebraMap C (K0Field C) c))
    rw [(swapK0 C).commutes, ← IsScalarTower.algebraMap_apply C (K0Field C) K]

/-- View a smooth projective surface `S` over `K` as a smooth projective surface over `SwapK C K`. -/
abbrev toSwap {C K : Type*} [Field C] [Field K] [Algebra C K] [Algebra (K0Field C) K]
    (S : SmoothProjSurface C K) : SmoothProjSurface C (SwapK C K) := S

lemma algebraMap_X0 :
    algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C) =
      algebraMap (K0Field C) K (K0Field.z0 C) := by
  change algebraMap (K0Field C) K (swapK0 C (K0Field.X0 C)) = _
  rw [swapK0_X0]

lemma algebraMap_z0 :
    algebraMap (K0Field C) (SwapK C K) (K0Field.z0 C) =
      algebraMap (K0Field C) K (K0Field.X0 C) := by
  change algebraMap (K0Field C) K (swapK0 C (K0Field.z0 C)) = _
  rw [swapK0_z0]

lemma finrank_eq [FiniteDimensional (K0Field C) K] :
    FiniteDimensional (K0Field C) (SwapK C K) ∧
      Module.finrank (K0Field C) (SwapK C K) = Module.finrank (K0Field C) K := by
  let b := Module.finBasis (K0Field C) K
  let bS : Fin (Module.finrank (K0Field C) K) → SwapK C K := fun i => b i
  have hli : LinearIndependent (K0Field C) bS := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hgK : ∑ j, swapK0 C (g j) • b j = 0 := by
      simp only [Algebra.smul_def] at hg ⊢
      exact hg
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => swapK0 C (g j)) hgK i
    exact (swapK0 C).injective (h0.trans (map_zero (swapK0 C)).symm)
  have hsp : ⊤ ≤ Submodule.span (K0Field C) (Set.range bS) := by
    intro x _
    let xK : K := x
    have hx := b.sum_repr xK
    have hxS : ∑ i, swapK0 C (b.repr xK i) • bS i = x := by
      simp only [Algebra.smul_def]
      change ∑ i, algebraMap (K0Field C) K (swapK0 C (swapK0 C (b.repr xK i))) * b i = xK
      simp_rw [swapK0_swapK0]
      simpa [Algebra.smul_def] using hx
    rw [← hxS]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let B : Module.Basis (Fin (Module.finrank (K0Field C) K)) (K0Field C) (SwapK C K) :=
    Module.Basis.mk hli hsp
  exact ⟨Module.Finite.of_basis B, by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]⟩

instance instFiniteDimensional [FiniteDimensional (K0Field C) K] :
    FiniteDimensional (K0Field C) (SwapK C K) :=
  (finrank_eq C K).1

instance instIsSeparable [FiniteDimensional (K0Field C) K] [hsep : Algebra.IsSeparable (K0Field C) K] :
    Algebra.IsSeparable (K0Field C) (SwapK C K) := by
  refine ⟨fun x => ?_⟩
  let xK : K := x
  have hsepK : (minpoly (K0Field C) xK).Separable := hsep.1 xK
  let P : Polynomial (K0Field C) := minpoly (K0Field C) xK
  let P' : Polynomial (K0Field C) := P.map (swapK0 C).toRingHom
  have hP'_sep : P'.Separable := Polynomial.Separable.map hsepK
  have hP'_aeval : Polynomial.aeval (R := K0Field C) (A := SwapK C K) x P' = 0 := by
    have heq : (Polynomial.aeval (R := K0Field C) (A := SwapK C K) x P' : K) =
        Polynomial.aeval (R := K0Field C) (A := K) xK P := by
      dsimp only [P']
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (K0Field C) (SwapK C K)).comp (swapK0 C).toRingHom =
          algebraMap (K0Field C) K := RingHom.ext fun r => by
        change algebraMap (K0Field C) K (swapK0 C (swapK0 C r)) = algebraMap (K0Field C) K r
        rw [swapK0_swapK0]
      rw [hcomp]; rfl
    change (Polynomial.aeval (R := K0Field C) (A := SwapK C K) x P' : K) = 0
    rw [heq]; exact minpoly.aeval (K0Field C) xK
  exact hP'_sep.of_dvd (minpoly.dvd (K0Field C) x hP'_aeval)

lemma derX_eq_derZ [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] (x : K) :
    derX C (SwapK C K) x = derZ C K x := by
  let D_sw : Derivation C (SwapK C K) (SwapK C K) := derZ C K
  have heq : derX C (SwapK C K) = D_sw := by
    apply derivation_ext_unique (E := K0Field C)
    intro r
    rw [derX, extDerivation_algebraMap]
    change algebraMap (K0Field C) K (swapK0 C (derX0 C r)) =
      derZ C K (algebraMap (K0Field C) K (swapK0 C r))
    rw [derZ, extDerivation_algebraMap, (swapK0_derX0_and_derZ0 C).2 r]
  exact congr_arg (fun D : Derivation C (SwapK C K) (SwapK C K) => D x) heq

lemma derZ_eq_derX [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] (x : K) :
    derZ C (SwapK C K) x = derX C K x := by
  let D_sw : Derivation C (SwapK C K) (SwapK C K) := derX C K
  have heq : derZ C (SwapK C K) = D_sw := by
    apply derivation_ext_unique (E := K0Field C)
    intro r
    rw [derZ, extDerivation_algebraMap]
    change algebraMap (K0Field C) K (swapK0 C (derZ0 C r)) =
      derX C K (algebraMap (K0Field C) K (swapK0 C r))
    rw [derX, extDerivation_algebraMap, (swapK0_derX0_and_derZ0 C).1 r]
  exact congr_arg (fun D : Derivation C (SwapK C K) (SwapK C K) => D x) heq

lemma jac_eq_neg [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] (u v : K) :
    jac (C := C) (K := SwapK C K) u v = - jac (C := C) (K := K) u v := by
  unfold jac
  have h1 : (derX C (SwapK C K) u : K) = derZ C K u := derX_eq_derZ C K u
  have h2 : (derZ C (SwapK C K) v : K) = derX C K v := derZ_eq_derX C K v
  have h3 : (derZ C (SwapK C K) u : K) = derX C K u := derZ_eq_derX C K u
  have h4 : (derX C (SwapK C K) v : K) = derZ C K v := derX_eq_derZ C K v
  have hK : (derX C (SwapK C K) u : K) * (derZ C (SwapK C K) v : K) -
      (derZ C (SwapK C K) u : K) * (derX C (SwapK C K) v : K) =
    - (derX C K u * derZ C K v - derZ C K u * derX C K v) := by
    rw [h1, h2, h3, h4]
    exact (neg_sub (derX C K u * derZ C K v) (derZ C K u * derX C K v)).symm
  exact hK

lemma canonicalDiv_eq [IsAlgClosed C] [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
    (S : SmoothProjSurface C K) :
    canonicalDiv (toSwap S) = canonicalDiv S := by
  ext D
  let D_K : S.toProjModel.PrimeDiv := D
  obtain ⟨P, hPD⟩ := D.exists_closedPt_onDiv
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have h1 : canonicalDiv (toSwap S) D =
      - (toSwap S).ordVal D (jac (C := C) (K := SwapK C K) u.1 v.1) :=
    canonicalDiv_eq_neg_ordVal_jac (toSwap S) hPD hmax
  let P_K : S.toProjModel.ClosedPt := P
  have hPD_K : P_K.onDiv D_K := hPD
  have hmax_K : maximalIdeal P_K.1 = Ideal.span ({(u : P_K.1), (v : P_K.1)} : Set P_K.1) := hmax
  have h2 : canonicalDiv S D_K = - S.ordVal D_K (jac (C := C) (K := K) u.1 v.1) :=
    canonicalDiv_eq_neg_ordVal_jac S hPD_K hmax_K
  rw [h1]
  change - S.ordVal D_K (jac (C := C) (K := SwapK C K) u.1 v.1) = canonicalDiv S D_K
  rw [h2, jac_eq_neg C K u.1 v.1, ordVal_neg]

lemma poleDivX_eq [IsAlgClosed C] (S : SmoothProjSurface C K) :
    poleDivX (toSwap S) = poleDivZ S := by
  ext D
  let D_K : S.toProjModel.PrimeDiv := D
  have h1 := poleDivX_apply (toSwap S) D
  have h2 := poleDivZ_apply S D_K
  rw [h1]
  change max 0 (- S.ordVal D_K (algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C))) = poleDivZ S D_K
  rw [h2, algebraMap_X0]

lemma poleDivZ_eq [IsAlgClosed C] (S : SmoothProjSurface C K) :
    poleDivZ (toSwap S) = poleDivX S := by
  ext D
  let D_K : S.toProjModel.PrimeDiv := D
  have h1 := poleDivZ_apply (toSwap S) D
  have h2 := poleDivX_apply S D_K
  rw [h1]
  change max 0 (- S.ordVal D_K (algebraMap (K0Field C) (SwapK C K) (K0Field.z0 C))) = poleDivX S D_K
  rw [h2, algebraMap_z0]

end SwapK

/-- Opaque wrapper around `K` equipping it with the exact `CurveRR7000` generic `X`-fiber
algebra tower over `F = RatFunc C`, where `RatFunc.X : RatFunc F` maps to `z0` and
`RatFunc.X : F` maps to `X0`! -/
def FiberX (C K : Type*) [Field C] [Field K] [Algebra (K0Field C) K] : Type _ := K

namespace FiberX

variable (C K : Type*) [Field C] [Field K] [Algebra (K0Field C) K]

noncomputable instance instField : Field (FiberX C K) := inferInstanceAs (Field K)

noncomputable instance instAlgebraRatFunc : Algebra (RatFunc (RatFunc C)) (FiberX C K) :=
  inferInstanceAs (Algebra (K0Field C) K)

noncomputable instance instAlgebraBase : Algebra (RatFunc C) (FiberX C K) :=
  ((algebraMap (RatFunc (RatFunc C)) (FiberX C K)).comp
    (algebraMap (RatFunc C) (RatFunc (RatFunc C)))).toAlgebra

instance instIsScalarTowerBase : IsScalarTower (RatFunc C) (RatFunc (RatFunc C)) (FiberX C K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

noncomputable instance instAlgebraPoly : Algebra (Polynomial (RatFunc C)) (FiberX C K) :=
  ((algebraMap (RatFunc (RatFunc C)) (FiberX C K)).comp
    (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)))).toAlgebra

instance instIsScalarTowerPoly :
    IsScalarTower (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) (FiberX C K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instIsScalarTowerBasePoly :
    IsScalarTower (RatFunc C) (Polynomial (RatFunc C)) (FiberX C K) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap (RatFunc (RatFunc C)) (FiberX C K) (algebraMap (RatFunc C) _ c) =
      algebraMap (RatFunc (RatFunc C)) (FiberX C K)
        (algebraMap (Polynomial (RatFunc C)) _ (algebraMap (RatFunc C) _ c))
    rw [← IsScalarTower.algebraMap_apply (RatFunc C) (Polynomial (RatFunc C)) (RatFunc (RatFunc C))]

noncomputable instance instAlgebraInfty :
    Algebra (CurveRR7000.InftyRing (RatFunc C)) (FiberX C K) :=
  ((algebraMap (RatFunc (RatFunc C)) (FiberX C K)).comp
    (algebraMap (CurveRR7000.InftyRing (RatFunc C)) (RatFunc (RatFunc C)))).toAlgebra

instance instIsScalarTowerInfty :
    IsScalarTower (CurveRR7000.InftyRing (RatFunc C)) (RatFunc (RatFunc C)) (FiberX C K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instIsScalarTowerBaseInfty :
    IsScalarTower (RatFunc C) (CurveRR7000.InftyRing (RatFunc C)) (FiberX C K) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap (RatFunc (RatFunc C)) (FiberX C K) (algebraMap (RatFunc C) _ c) =
      algebraMap (RatFunc (RatFunc C)) (FiberX C K)
        (algebraMap (CurveRR7000.InftyRing (RatFunc C)) _ (algebraMap (RatFunc C) _ c))
    rw [← IsScalarTower.algebraMap_apply (RatFunc C) (CurveRR7000.InftyRing (RatFunc C))
      (RatFunc (RatFunc C))]

instance instFiniteDimensional [FiniteDimensional (K0Field C) K] :
    FiniteDimensional (RatFunc (RatFunc C)) (FiberX C K) :=
  inferInstanceAs (FiniteDimensional (K0Field C) K)

lemma finrank_eq [FiniteDimensional (K0Field C) K] :
    Module.finrank (RatFunc (RatFunc C)) (FiberX C K) = Module.finrank (K0Field C) K := rfl

instance instIsSeparable [Algebra.IsSeparable (K0Field C) K] :
    Algebra.IsSeparable (RatFunc (RatFunc C)) (FiberX C K) :=
  inferInstanceAs (Algebra.IsSeparable (K0Field C) K)

lemma algebraMap_base_X :
    algebraMap (RatFunc C) (FiberX C K) (RatFunc.X : RatFunc C) =
      algebraMap (K0Field C) K (K0Field.X0 C) := rfl

lemma algebraMap_curve_X :
    algebraMap (RatFunc (RatFunc C)) (FiberX C K) (RatFunc.X : RatFunc (RatFunc C)) =
      algebraMap (K0Field C) K (K0Field.z0 C) := rfl

lemma ringChar_ratFunc : ringChar (RatFunc C) = ringChar C := by
  have : CharP (RatFunc C) (ringChar C) :=
    (RingHom.charP_iff_charP (algebraMap C (RatFunc C)) (ringChar C)).mp (ringChar.charP C)
  exact ringChar.eq (RatFunc C) (ringChar C)

end FiberX

/-- Generic `z`-fiber wrapper: `FiberZ C K := FiberX C (SwapK C K)`. -/
abbrev FiberZ (C K : Type*) [Field C] [Field K] [Algebra C K] [Algebra (K0Field C) K] : Type _ :=
  FiberX C (SwapK C K)

end SwapAndFibers

/-! ## Section 2: Curve Pole Degree Equals Field Extension Degree (All Characteristics) -/

section CurvePoleDegree

variable {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]

/-- Derivative of an embedded polynomial in `RatFunc C` under `derRatFuncX`. -/
lemma derRatFuncX_algebraMap_poly (C : Type*) [Field C] (p : C[X]) :
    derRatFuncX C (algebraMap C[X] (RatFunc C) p) = algebraMap C[X] (RatFunc C) p.derivative := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow, map_mul, map_pow,
      Derivation.leibniz, show algebraMap C[X] (RatFunc C) (Polynomial.C c) = algebraMap C (RatFunc C) c from rfl,
      Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Derivation.leibniz_pow,
      show algebraMap C[X] (RatFunc C) Polynomial.X = (RatFunc.X : RatFunc C) from rfl,
      derRatFuncX_X]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_pow, map_natCast]
      rw [show algebraMap C[X] (RatFunc C) (Polynomial.C c) = algebraMap C (RatFunc C) c from rfl,
          show algebraMap C[X] (RatFunc C) Polynomial.X = (RatFunc.X : RatFunc C) from rfl]
      ring

/-- Over an algebraically closed field `C`, any element `x : L` not in the image of `C` is
transcendental over `C` (`Polynomial.aeval x` is injective). -/
lemma aeval_injective_of_notMem_range {x : L} (hx : x ∉ Set.range (algebraMap C L)) :
    Function.Injective (Polynomial.aeval (R := C) x) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro p hp
  rw [RingHom.mem_ker] at hp
  rw [Ideal.mem_bot]
  by_contra hp0
  suffices ∀ n : ℕ, ∀ q : C[X], q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval x q ≠ 0 from
    this p.natDegree p le_rfl hp0 hp
  intro n
  induction n with
  | zero =>
    intro q hdeg hq0 hev
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hq0 hev
    rw [Polynomial.aeval_C] at hev
    exact hq0 (by rw [(algebraMap C L).injective (hev.trans (map_zero _).symm), map_zero])
  | succ m ih =>
    intro q hdeg hq0 hev
    by_cases h0 : q.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq0 hev
      rw [Polynomial.aeval_C] at hev
      exact hq0 (by rw [(algebraMap C L).injective (hev.trans (map_zero _).symm), map_zero])
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (fun hdeg0 =>
        h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdeg0.le))
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      have hr0 : r ≠ 0 := fun h => hq0 (by simp [hr, h])
      have hdeg_r : r.natDegree ≤ m := by
        have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hr0
        rw [← hr, Polynomial.natDegree_X_sub_C] at hmul
        omega
      rw [hr, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hev
      have hxc : x - algebraMap C L c ≠ 0 := fun h => hx ⟨c, (sub_eq_zero.mp h).symm⟩
      exact ih r hdeg_r hr0 ((mul_eq_zero.mp hev).resolve_left hxc)

/-- Canonical `C`-algebra embedding `RatFunc C →ₐ[C] L` sending `RatFunc.X ↦ x` for `x ∉ C`. -/
noncomputable def ratFuncHomOfTrans {x : L} (hx : x ∉ Set.range (algebraMap C L)) :
    RatFunc C →ₐ[C] L := by
  have hinj := aeval_injective_of_notMem_range (C := C) hx
  have hu : ∀ s : nonZeroDivisors C[X], IsUnit (Polynomial.aeval (R := C) x s.1) := fun s =>
    isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (hinj (h0.trans (map_zero _).symm))
  exact
    { IsLocalization.lift (M := nonZeroDivisors C[X]) (g := (Polynomial.aeval (R := C) x).toRingHom) hu with
      commutes' := fun c => by
        change IsLocalization.lift (M := nonZeroDivisors C[X]) _ (algebraMap C[X] (RatFunc C) (Polynomial.C c)) = _
        rw [IsLocalization.lift_eq]
        exact Polynomial.aeval_C x c }

lemma ratFuncHomOfTrans_algebraMap_poly {x : L} (hx : x ∉ Set.range (algebraMap C L)) (p : C[X]) :
    ratFuncHomOfTrans hx (algebraMap C[X] (RatFunc C) p) = Polynomial.aeval x p := by
  unfold ratFuncHomOfTrans; exact IsLocalization.lift_eq _ p

lemma ratFuncHomOfTrans_X {x : L} (hx : x ∉ Set.range (algebraMap C L)) :
    ratFuncHomOfTrans hx (RatFunc.X : RatFunc C) = x := by
  have h1 := ratFuncHomOfTrans_algebraMap_poly hx Polynomial.X
  rw [Polynomial.aeval_X] at h1; exact h1

/-- Opaque alias for `L` equipped with the `RatFunc C`-curve algebra tower sending `RatFunc.X ↦ x`. -/
def LxOf {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
    {x : L} (_hx : x ∉ Set.range (algebraMap C L)) : Type _ := L

namespace LxOf

variable {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
variable {x : L} (hx : x ∉ Set.range (algebraMap C L))

noncomputable instance instField : Field (LxOf hx) := inferInstanceAs (Field L)
noncomputable instance instAlgebraC : Algebra C (LxOf hx) := inferInstanceAs (Algebra C L)
noncomputable instance instAlgebraRF : Algebra (RatFunc C) (LxOf hx) :=
  (ratFuncHomOfTrans hx).toRingHom.toAlgebra
instance instTower1 : IsScalarTower C (RatFunc C) (LxOf hx) :=
  IsScalarTower.of_algebraMap_eq fun c => ((ratFuncHomOfTrans hx).commutes c).symm
noncomputable instance instAlgebraPoly : Algebra C[X] (LxOf hx) :=
  ((algebraMap (RatFunc C) (LxOf hx)).comp (algebraMap C[X] (RatFunc C))).toAlgebra
instance instTowerP1 : IsScalarTower C[X] (RatFunc C) (LxOf hx) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance instTowerP2 : IsScalarTower C C[X] (LxOf hx) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = ratFuncHomOfTrans hx (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
    rw [← IsScalarTower.algebraMap_apply C C[X] (RatFunc C), (ratFuncHomOfTrans hx).commutes]
noncomputable instance instAlgebraInfty : Algebra (CurveRR7000.InftyRing C) (LxOf hx) :=
  ((algebraMap (RatFunc C) (LxOf hx)).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
instance instTowerI1 : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (LxOf hx) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance instTowerI2 : IsScalarTower C (CurveRR7000.InftyRing C) (LxOf hx) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c =
      ratFuncHomOfTrans hx (algebraMap (CurveRR7000.InftyRing C) (RatFunc C)
        (algebraMap C (CurveRR7000.InftyRing C) c))
    rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
      (ratFuncHomOfTrans hx).commutes]

end LxOf

/-- Two surjective `ℤᵐ⁰`-valued discrete valuations on the same field `K` with the same
valuation subring are equal! (Field-agnostic, zero algebra typeclass requirements.) -/
lemma valuation_eq_of_valuationSubring_eq_general {F : Type*} [Field F]
    (v₁ v₂ : Valuation F (WithZero (Multiplicative ℤ)))
    (hsurj₁ : ∃ π₁ : F, v₁ π₁ = WithZero.exp (-1 : ℤ))
    (hsurj₂ : ∃ π₂ : F, v₂ π₂ = WithZero.exp (-1 : ℤ))
    (hsub : v₁.valuationSubring = v₂.valuationSubring) :
    ∀ z : F, v₁ z = v₂ z := by
  have hle_iff : ∀ z : F, v₁ z ≤ 1 ↔ v₂ z ≤ 1 := fun z =>
    show z ∈ v₁.valuationSubring ↔ z ∈ v₂.valuationSubring by rw [hsub]
  have hlt_iff : ∀ z : F, v₁ z < 1 ↔ v₂ z < 1 := fun z => by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · constructor <;> intro hlt
      · have h1 : ¬ (v₁ z⁻¹ ≤ 1) := by
          rw [map_inv₀]; intro hle
          have hz_pos : 0 < (v₁ z)⁻¹ :=
            WithZero.pos_iff_ne_zero.mpr (inv_ne_zero ((Valuation.ne_zero_iff v₁).mpr hz0))
          have h2 : (1 : WithZero (Multiplicative ℤ)) ≤ v₁ z := by
            have := inv_anti₀ hz_pos hle; rwa [inv_inv, inv_one] at this
          exact not_le_of_gt hlt h2
        have h2 : ¬ (v₂ z⁻¹ ≤ 1) := fun h => h1 ((hle_iff z⁻¹).mpr h)
        rw [map_inv₀] at h2
        have h3 : 1 < (v₂ z)⁻¹ := lt_of_not_ge h2
        have h4 := inv_strictAnti₀ (by simp) h3
        rwa [inv_inv, inv_one] at h4
      · have h1 : ¬ (v₂ z⁻¹ ≤ 1) := by
          rw [map_inv₀]; intro hle
          have hz_pos : 0 < (v₂ z)⁻¹ :=
            WithZero.pos_iff_ne_zero.mpr (inv_ne_zero ((Valuation.ne_zero_iff v₂).mpr hz0))
          have h2 : (1 : WithZero (Multiplicative ℤ)) ≤ v₂ z := by
            have := inv_anti₀ hz_pos hle; rwa [inv_inv, inv_one] at this
          exact not_le_of_gt hlt h2
        have h2 : ¬ (v₁ z⁻¹ ≤ 1) := fun h => h1 ((hle_iff z⁻¹).mp h)
        rw [map_inv₀] at h2
        have h3 : 1 < (v₁ z)⁻¹ := lt_of_not_ge h2
        have h4 := inv_strictAnti₀ (by simp) h3
        rwa [inv_inv, inv_one] at h4
  obtain ⟨π₁, hπ₁⟩ := hsurj₁
  obtain ⟨π₂, hπ₂⟩ := hsurj₂
  have hπ₁_ne0 : π₁ ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ₁; exact WithZero.zero_ne_coe hπ₁
  have hπ₂_ne0 : π₂ ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ₂; exact WithZero.zero_ne_coe hπ₂
  have hv₂_π₁_lt : v₂ π₁ < 1 := (hlt_iff π₁).mp (by rw [hπ₁, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have hv₁_π₂_lt : v₁ π₂ < 1 := (hlt_iff π₂).mpr (by rw [hπ₂, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have hv₂_π₁ : v₂ π₁ = WithZero.exp (-1 : ℤ) := by
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v₂).mpr hπ₁_ne0)
    have hm_eq : v₂ π₁ = WithZero.exp (Multiplicative.toAdd m) := hm.symm
    have hm_neg : Multiplicative.toAdd m ≤ -1 := by
      rw [hm_eq, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hv₂_π₁_lt; omega
    have hm_ge : -1 ≤ Multiplicative.toAdd m := by
      by_contra hlt; push Not at hlt
      have hdiv_lt : v₂ (π₁ / π₂) < 1 := by
        rw [map_div₀, hm_eq, hπ₂, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      have hdiv_lt1 : v₁ (π₁ / π₂) < 1 := (hlt_iff (π₁ / π₂)).mpr hdiv_lt
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v₁).mpr hπ₂_ne0)
      have hk_eq : v₁ π₂ = WithZero.exp (Multiplicative.toAdd k) := hk.symm
      have hk_neg : Multiplicative.toAdd k ≤ -1 := by
        rw [hk_eq, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hv₁_π₂_lt; omega
      rw [map_div₀, hπ₁, hk_eq, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hdiv_lt1
      omega
    rw [hm_eq, show Multiplicative.toAdd m = -1 by omega]
  intro z
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v₁).mpr hz0)
    have hk_eq : v₁ z = WithZero.exp (Multiplicative.toAdd k) := hk.symm
    let u : F := z * π₁ ^ (Multiplicative.toAdd k)
    have hu1 : v₁ u = 1 := by
      dsimp only [u]; rw [map_mul, map_zpow₀, hk_eq, hπ₁, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp [← WithZero.exp_zero]
    have hu_le : v₂ u ≤ 1 := (hle_iff u).mp hu1.le
    have hu_inv_le : v₂ u⁻¹ ≤ 1 := (hle_iff u⁻¹).mp (by rw [map_inv₀, hu1, inv_one])
    have hu2 : v₂ u = 1 := le_antisymm hu_le (by
      rw [map_inv₀] at hu_inv_le
      have h0 : v₂ u ≠ 0 := (Valuation.ne_zero_iff v₂).mpr (mul_ne_zero hz0 (zpow_ne_zero _ hπ₁_ne0))
      have := inv_anti₀ (WithZero.pos_iff_ne_zero.mpr (inv_ne_zero h0)) hu_inv_le
      rwa [inv_inv, inv_one] at this)
    have hmul : v₂ z * WithZero.exp (-(Multiplicative.toAdd k)) = 1 := by
      simpa [u, map_mul, map_zpow₀, hv₂_π₁, ← WithZero.exp_zsmul] using hu2
    have hres := congr_arg (· * WithZero.exp (Multiplicative.toAdd k)) hmul
    rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one, one_mul] at hres
    rw [hk_eq, hres]

/-- Convert a valuation subring between `L` and `LxOf hx`. -/
def LxOf.toValSubring {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
    {x : L} (hx : x ∉ Set.range (algebraMap C L)) (V : ValuationSubring L) :
    ValuationSubring (LxOf hx) :=
  { toSubring := V.toSubring
    mem_or_inv_mem' := V.mem_or_inv_mem' }

def LxOf.ofValSubring {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
    {x : L} (hx : x ∉ Set.range (algebraMap C L)) (V : ValuationSubring (LxOf hx)) :
    ValuationSubring L :=
  { toSubring := V.toSubring
    mem_or_inv_mem' := V.mem_or_inv_mem' }

/-- If `f ∈ C[X]` has `f.derivative = 0` in prime characteristic `p = ringChar C > 0`,
then `f` is a `p`-th power in `C[X]` (using `[IsAlgClosed C]`). -/
lemma exists_pow_char_poly_of_deriv_eq_zero {p : ℕ} [Fact p.Prime] [CharP C p]
    {f : C[X]} (hf : f.derivative = 0) :
    ∃ g : C[X], g ^ p = f := by
  have hdiv : ∀ k : ℕ, ¬ (p ∣ k) → f.coeff k = 0 := by
    intro k hk
    cases k with
    | zero => exact absurd (dvd_zero p) hk
    | succ m =>
      have h0 : f.derivative.coeff m = 0 := by rw [hf, Polynomial.coeff_zero]
      rw [Polynomial.coeff_derivative] at h0
      have hne : ((m + 1 : ℕ) : C) ≠ 0 := fun h =>
        hk ((CharP.cast_eq_zero_iff C p (m + 1)).mp h)
      exact (mul_eq_zero.mp (by simpa [Nat.cast_add, Nat.cast_one] using h0)).resolve_right hne
  have hroot : ∀ c : C, ∃ a : C, a ^ p = c := fun c => by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C c) (by
      have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · rw [Polynomial.degree_X_pow]; exact_mod_cast hp0
      · rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Fact.out : p.Prime).pos))
    refine ⟨a, sub_eq_zero.mp ?_⟩
    simpa [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] using ha
  choose rt hrt using hroot
  let g : C[X] := ∑ j ∈ Finset.range (f.natDegree + 1), Polynomial.monomial j (rt (f.coeff (p * j)))
  refine ⟨g, ?_⟩
  have hpow : g ^ p = ∑ j ∈ Finset.range (f.natDegree + 1), (Polynomial.monomial j (rt (f.coeff (p * j)))) ^ p := by
    change frobenius C[X] p g = _
    dsimp only [g]; rw [map_sum]; rfl
  rw [hpow]
  ext k
  rw [show (∑ j ∈ Finset.range (f.natDegree + 1), (Polynomial.monomial j (rt (f.coeff (p * j)))) ^ p).coeff k =
      ∑ j ∈ Finset.range (f.natDegree + 1), ((Polynomial.monomial j (rt (f.coeff (p * j)))) ^ p).coeff k from
    map_sum (Polynomial.lcoeff C k) _ _]
  by_cases hpk : p ∣ k
  · obtain ⟨j, rfl⟩ := hpk
    by_cases hj : j < f.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.monomial_pow, hrt, mul_comm j p, Polynomial.coeff_monomial_same]
      · intro i _ hij
        rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne fun h => hij (mul_left_cancel₀ (Fact.out : p.Prime).ne_zero (by rw [mul_comm p i]; exact h.symm))
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero]
      · have hgt : f.natDegree < p * j := by have := (Fact.out : p.Prime).one_le; nlinarith
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
      · intro i hi
        rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
        have hi_lt : i < f.natDegree + 1 := Finset.mem_range.mp hi
        exact Finsupp.single_eq_of_ne fun h => by
          have : i = j := mul_left_cancel₀ (Fact.out : p.Prime).ne_zero (by rw [mul_comm p i]; exact h.symm)
          omega
  · rw [hdiv k hpk, Finset.sum_eq_zero]
    intro i _
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
    exact Finsupp.single_eq_of_ne fun (h : k = i * p) => hpk ⟨i, by rw [mul_comm p i]; exact h⟩

/-- If `r : RatFunc C` has `derRatFuncX C r = 0`:
- in `char C = 0`, `r` lies in `Set.range (algebraMap C (RatFunc C))`;
- in `char C = p > 0`, `r` is a `p`-th power in `RatFunc C`. -/
lemma derRatFuncX_eq_zero_dichotomy {r : RatFunc C} (hr : derRatFuncX C r = 0) :
    (ringChar C = 0 → r ∈ Set.range (algebraMap C (RatFunc C))) ∧
    (∀ p : ℕ, [Fact p.Prime] → [CharP C p] → ∃ s : RatFunc C, s ^ p = r) := by
  classical
  obtain ⟨a₀, b₀, hb₀, hr_eq⟩ := IsFractionRing.div_surjective (A := C[X]) r
  have hb₀0 : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀
  let d : C[X] := EuclideanDomain.gcd a₀ b₀
  have hd0 : d ≠ 0 := fun h => hb₀0 (by
    have h1 : d ∣ b₀ := EuclideanDomain.gcd_dvd_right a₀ b₀
    rw [h, zero_dvd_iff] at h1; exact h1)
  obtain ⟨a, ha_eq⟩ := EuclideanDomain.gcd_dvd_left a₀ b₀
  obtain ⟨b, hb_eq⟩ := EuclideanDomain.gcd_dvd_right a₀ b₀
  have hb0 : b ≠ 0 := fun h => hb₀0 (by rw [hb_eq, h, mul_zero])
  have hcop : IsCoprime a b := by
    have huv : d = a₀ * EuclideanDomain.gcdA a₀ b₀ + b₀ * EuclideanDomain.gcdB a₀ b₀ :=
      EuclideanDomain.gcd_eq_gcd_ab a₀ b₀
    have h1 : d * (EuclideanDomain.gcdA a₀ b₀ * a + EuclideanDomain.gcdB a₀ b₀ * b) = d * 1 := by
      calc d * (EuclideanDomain.gcdA a₀ b₀ * a + EuclideanDomain.gcdB a₀ b₀ * b)
          = (d * a) * EuclideanDomain.gcdA a₀ b₀ + (d * b) * EuclideanDomain.gcdB a₀ b₀ := by ring
        _ = a₀ * EuclideanDomain.gcdA a₀ b₀ + b₀ * EuclideanDomain.gcdB a₀ b₀ := by rw [← ha_eq, ← hb_eq]
        _ = d := huv.symm
        _ = d * 1 := (mul_one d).symm
    exact ⟨EuclideanDomain.gcdA a₀ b₀, EuclideanDomain.gcdB a₀ b₀, mul_left_cancel₀ hd0 h1⟩
  have hr_ab : r = algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) b := by
    have ha' : a₀ = d * a := ha_eq
    have hb' : b₀ = d * b := hb_eq
    rw [← hr_eq, ha', hb', map_mul, map_mul]
    have hdK : algebraMap C[X] (RatFunc C) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hd0
    exact mul_div_mul_left _ _ hdK
  have hderiv_rel : b * a.derivative = a * b.derivative := by
    have hD := hr
    rw [hr_ab, Derivation.leibniz_div, derRatFuncX_algebraMap_poly, derRatFuncX_algebraMap_poly] at hD
    have hbK : algebraMap C[X] (RatFunc C) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hb0
    have hnum0 : algebraMap C[X] (RatFunc C) (b * a.derivative - a * b.derivative) = 0 := by
      rw [map_sub, map_mul, map_mul]
      have hmul := congr_arg (fun z => (algebraMap C[X] (RatFunc C) b) ^ 2 * z) hD
      simp only [mul_zero, smul_eq_mul] at hmul
      have hsimp : (algebraMap C[X] (RatFunc C) b) ^ 2 *
          ((algebraMap C[X] (RatFunc C) b)⁻¹ ^ 2 *
            (algebraMap C[X] (RatFunc C) b * algebraMap C[X] (RatFunc C) a.derivative -
             algebraMap C[X] (RatFunc C) a * algebraMap C[X] (RatFunc C) b.derivative)) =
          algebraMap C[X] (RatFunc C) b * algebraMap C[X] (RatFunc C) a.derivative -
          algebraMap C[X] (RatFunc C) a * algebraMap C[X] (RatFunc C) b.derivative := by
        field_simp [hbK]
      rw [← hsimp]; exact hmul
    exact sub_eq_zero.mp (IsFractionRing.injective C[X] (RatFunc C) (hnum0.trans (map_zero _).symm))
  have ha'_eq0 : a.derivative = 0 := by
    have hdvd : a ∣ a.derivative := hcop.dvd_of_dvd_mul_left ⟨b.derivative, hderiv_rel⟩
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt := Polynomial.natDegree_derivative_lt (p := a)
      (fun h0 => hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]))
    omega
  have hb'_eq0 : b.derivative = 0 := by
    have hdvd : b ∣ b.derivative := hcop.symm.dvd_of_dvd_mul_left ⟨a.derivative, hderiv_rel.symm⟩
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt := Polynomial.natDegree_derivative_lt (p := b)
      (fun h0 => hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]))
    omega
  constructor
  · intro hchar0
    have : CharP C 0 := hchar0 ▸ ringChar.charP C
    have : CharZero C := CharP.charP_to_charZero C
    have haC := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp ha'_eq0)
    have hbC := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hb'_eq0)
    refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
    rw [hr_ab, map_div₀]
    conv_rhs => rw [haC, hbC]
    rfl
  · intro p hp hcp
    obtain ⟨ga, hga⟩ := exists_pow_char_poly_of_deriv_eq_zero (p := p) ha'_eq0
    obtain ⟨gb, hgb⟩ := exists_pow_char_poly_of_deriv_eq_zero (p := p) hb'_eq0
    refine ⟨algebraMap C[X] (RatFunc C) ga / algebraMap C[X] (RatFunc C) gb, ?_⟩
    rw [div_pow, ← map_pow, ← map_pow, hga, hgb, ← hr_ab]

/-- **Separable Case of Curve Pole Degree = Extension Degree**:
If `LxOf hx` is finite and separable over `RatFunc C`, then the sum of pole orders of `x` across
places of `L` equals `[LxOf hx : RatFunc C]`! -/
lemma curve_poleDeg_of_separable
    [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra C[X] L] [IsScalarTower C[X] (RatFunc C) L] [IsScalarTower C C[X] L]
    [Algebra (CurveRR7000.InftyRing C) L] [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
    [IsScalarTower C (CurveRR7000.InftyRing C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    {x : L} (hx : x ∉ Set.range (algebraMap C L))
    [FiniteDimensional (RatFunc C) (LxOf hx)] [Algebra.IsSeparable (RatFunc C) (LxOf hx)] :
    ∑ v ∈ (CurveRR7000.principalDiv C L x).support,
      max 0 (-CurveRR7000.Place.ord C L v x) =
        (Module.finrank (RatFunc C) (LxOf hx) : ℤ) := by
  classical
  have hx0 : x ≠ 0 := fun h0 => hx ⟨0, by rw [map_zero, h0]⟩
  have hval_ne_top_t : ∀ v : CurveRR7000.Place C L, (CurveRR7000.Place.val C L v).valuationSubring ≠ ⊤ := by
    intro v htop
    obtain ⟨π, _, hπ⟩ := CurveRR7000.Place.exists_uniformizer C L v
    have hmem : π⁻¹ ∈ (CurveRR7000.Place.val C L v).valuationSubring :=
      htop.symm ▸ ValuationSubring.mem_top π⁻¹
    have hle : CurveRR7000.Place.val C L v π⁻¹ ≤ 1 := hmem
    rw [map_inv₀, hπ, ← WithZero.exp_zero, ← WithZero.exp_neg, neg_neg, WithZero.exp_le_exp] at hle
    omega
  have hval_C_t : ∀ (v : CurveRR7000.Place C L) (c : C),
      algebraMap C L c ∈ (CurveRR7000.Place.val C L v).valuationSubring := fun v c => by
    cases v with
    | inl v₀ =>
      change v₀.valuation L (algebraMap C L c) ≤ 1
      rw [IsScalarTower.algebraMap_apply C (CurveRR7000.O_fin C L) L]; exact v₀.valuation_le_one _
    | inr w₀ =>
      change w₀.valuation L (algebraMap C L c) ≤ 1
      rw [IsScalarTower.algebraMap_apply C (CurveRR7000.O_inf C L) L]; exact w₀.valuation_le_one _
  have hto_x : ∀ v : CurveRR7000.Place C L,
      ∃! w : CurveRR7000.Place C (LxOf hx),
        (CurveRR7000.Place.val C (LxOf hx) w).valuationSubring =
          LxOf.toValSubring hx (CurveRR7000.Place.val C L v).valuationSubring := fun v =>
    exists_unique_place_of_valuationSubring (C := C) (L := LxOf hx)
      (LxOf.toValSubring hx (CurveRR7000.Place.val C L v).valuationSubring)
      (fun c => hval_C_t v c)
      (fun htop => hval_ne_top_t v (SetLike.ext fun z => by
        have h1 : (z : LxOf hx) ∈ LxOf.toValSubring hx (CurveRR7000.Place.val C L v).valuationSubring :=
          htop.symm ▸ ValuationSubring.mem_top (z : LxOf hx)
        exact ⟨fun _ => ValuationSubring.mem_top z, fun _ => h1⟩))
  let toX : CurveRR7000.Place C L → CurveRR7000.Place C (LxOf hx) := fun v => (hto_x v).choose
  have htoX_sub : ∀ v, (CurveRR7000.Place.val C (LxOf hx) (toX v)).valuationSubring =
      LxOf.toValSubring hx (CurveRR7000.Place.val C L v).valuationSubring := fun v => (hto_x v).choose_spec.1
  have htoX_val : ∀ v (z : L),
      CurveRR7000.Place.val C (LxOf hx) (toX v) (z : LxOf hx) = CurveRR7000.Place.val C L v z := fun v z => by
    let v1 : Valuation L (WithZero (Multiplicative ℤ)) := CurveRR7000.Place.val C (LxOf hx) (toX v)
    let v2 : Valuation L (WithZero (Multiplicative ℤ)) := CurveRR7000.Place.val C L v
    have hsub12 : v1.valuationSubring = v2.valuationSubring :=
      SetLike.ext fun u =>
        show (u : LxOf hx) ∈ (CurveRR7000.Place.val C (LxOf hx) (toX v)).valuationSubring ↔ _ by
          rw [htoX_sub v]; rfl
    obtain ⟨π₁, _, hπ₁⟩ := CurveRR7000.Place.exists_uniformizer C (LxOf hx) (toX v)
    obtain ⟨π₂, _, hπ₂⟩ := CurveRR7000.Place.exists_uniformizer C L v
    exact valuation_eq_of_valuationSubring_eq_general v1 v2 ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ hsub12 z
  have htoX_ord : ∀ v (z : L),
      CurveRR7000.Place.ord C (LxOf hx) (toX v) (z : LxOf hx) = CurveRR7000.Place.ord C L v z := fun v z => by
    let zLx : LxOf hx := z
    unfold CurveRR7000.Place.ord
    by_cases hz : z = 0
    · subst hz
      have hz0 : zLx = 0 := rfl
      change (if zLx = 0 then 0 else _) = (if (0 : L) = 0 then 0 else _)
      rw [ite_eq_left hz0, ite_eq_left rfl]
    · have hzLx : zLx ≠ 0 := hz
      change (if zLx = 0 then 0 else -WithZero.log (CurveRR7000.Place.val C (LxOf hx) (toX v) zLx)) =
        (if z = 0 then 0 else -WithZero.log (CurveRR7000.Place.val C L v z))
      rw [ite_eq_right hzLx, ite_eq_right hz, htoX_val v z]
  have htoX_inj : Function.Injective toX := fun v₁ v₂ h => by
    have hEq : (CurveRR7000.Place.val C L v₁).valuationSubring =
        (CurveRR7000.Place.val C L v₂).valuationSubring := by
      refine SetLike.ext fun z => ?_
      change (z : LxOf hx) ∈ LxOf.toValSubring hx (CurveRR7000.Place.val C L v₁).valuationSubring ↔
        (z : LxOf hx) ∈ LxOf.toValSubring hx (CurveRR7000.Place.val C L v₂).valuationSubring
      rw [← htoX_sub v₁, ← htoX_sub v₂, h]
    exact (exists_unique_place_of_valuationSubring (C := C) (L := L)
      (CurveRR7000.Place.val C L v₂).valuationSubring (hval_C_t v₂) (hval_ne_top_t v₂)).unique hEq rfl
  have htoX_surj : Function.Surjective toX := fun w => by
    have hne : LxOf.ofValSubring hx (CurveRR7000.Place.val C (LxOf hx) w).valuationSubring ≠ ⊤ := by
      intro htop
      obtain ⟨π, _, hπ⟩ := CurveRR7000.Place.exists_uniformizer C (LxOf hx) w
      have hmem : (π⁻¹ : L) ∈ LxOf.ofValSubring hx (CurveRR7000.Place.val C (LxOf hx) w).valuationSubring :=
        htop.symm ▸ ValuationSubring.mem_top (π⁻¹ : L)
      have hle : CurveRR7000.Place.val C (LxOf hx) w π⁻¹ ≤ 1 := hmem
      rw [map_inv₀, hπ, ← WithZero.exp_zero, ← WithZero.exp_neg, neg_neg, WithZero.exp_le_exp] at hle
      omega
    have hC_w : ∀ c : C, algebraMap C L c ∈
        LxOf.ofValSubring hx (CurveRR7000.Place.val C (LxOf hx) w).valuationSubring := fun c => by
      cases w with
      | inl v' =>
        change v'.valuation (LxOf hx) (algebraMap C (LxOf hx) c) ≤ 1
        rw [IsScalarTower.algebraMap_apply C (CurveRR7000.O_fin C (LxOf hx)) (LxOf hx)]
        exact v'.valuation_le_one _
      | inr w' =>
        change w'.valuation (LxOf hx) (algebraMap C (LxOf hx) c) ≤ 1
        rw [IsScalarTower.algebraMap_apply C (CurveRR7000.O_inf C (LxOf hx)) (LxOf hx)]
        exact w'.valuation_le_one _
    obtain ⟨v, hv, _⟩ := exists_unique_place_of_valuationSubring (C := C) (L := L)
      (LxOf.ofValSubring hx (CurveRR7000.Place.val C (LxOf hx) w).valuationSubring) hC_w hne
    have hback : (CurveRR7000.Place.val C (LxOf hx) w).valuationSubring =
        LxOf.toValSubring hx (CurveRR7000.Place.val C L v).valuationSubring := by
      refine SetLike.ext fun z => ?_
      change (z : L) ∈ LxOf.ofValSubring hx (CurveRR7000.Place.val C (LxOf hx) w).valuationSubring ↔
        (z : L) ∈ (CurveRR7000.Place.val C L v).valuationSubring
      rw [hv]
    exact ⟨v, (hto_x v).unique (htoX_sub v) hback⟩
  let xLx : LxOf hx := x
  have hxLx0 : xLx ≠ 0 := hx0
  have hord_x_eq : ∀ w : CurveRR7000.Place C (LxOf hx),
      max 0 (-CurveRR7000.Place.ord C (LxOf hx) w xLx) =
        CurveRR7000.poleDivX C (LxOf hx) w := by
    intro w
    have hx_alg : xLx = algebraMap (RatFunc C) (LxOf hx) (RatFunc.X : RatFunc C) :=
      (ratFuncHomOfTrans_X hx).symm
    cases w with
    | inl v' =>
      rw [CurveRR7000.poleDivX_inl C (LxOf hx) v']
      have hle1 : v'.valuation (LxOf hx) xLx ≤ 1 := by
        rw [hx_alg]
        change v'.valuation (LxOf hx) (algebraMap C[X] (LxOf hx) Polynomial.X) ≤ 1
        rw [IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C (LxOf hx)) (LxOf hx)]
        exact v'.valuation_le_one _
      have hge0 : 0 ≤ CurveRR7000.Place.ord C (LxOf hx) (Sum.inl v') xLx := by
        have h := (CurveRR7000.Place.val_le_exp_iff C (LxOf hx) (Sum.inl v') hxLx0 0).mp
          (by simpa [CurveRR7000.Place.val] using hle1)
        omega
      exact max_eq_left (by omega)
    | inr w' =>
      rw [CurveRR7000.poleDivX_inr C (LxOf hx) w']
      have := CurveRR7000.inftyPlace_liesOver C (LxOf hx) w'
      have hval_inv : w'.valuation (LxOf hx) xLx⁻¹ =
          WithZero.exp (-(w'.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) : ℤ)) := by
        have hxinv : xLx⁻¹ = algebraMap (CurveRR7000.InftyRing C) (LxOf hx) (CurveRR7000.tInv C) := by
          rw [hx_alg, IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (RatFunc C) (LxOf hx)]
          change (algebraMap (RatFunc C) (LxOf hx) RatFunc.X)⁻¹ =
            algebraMap (RatFunc C) (LxOf hx) (RatFunc.X : RatFunc C)⁻¹
          rw [map_inv₀]
        rw [hxinv, IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (RatFunc C) (LxOf hx),
          ← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver (A := CurveRR7000.InftyRing C)
            (K := RatFunc C) (L := LxOf hx) (CurveRR7000.inftyMaxIdeal C) w',
          CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal]
        change CurveRR7000.inftyVal C (RatFunc.X : RatFunc C)⁻¹ ^
          w'.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) = _
        rw [CurveRR7000.inftyVal_X_inv, ← WithZero.exp_nsmul]; simp
      have hval_x : w'.valuation (LxOf hx) xLx =
          WithZero.exp (w'.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) : ℤ) := by
        have h1 : (w'.valuation (LxOf hx) xLx)⁻¹ =
            WithZero.exp (-(w'.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) : ℤ)) := by
          rw [← map_inv₀, hval_inv]
        have h2 := congr_arg Inv.inv h1
        rw [inv_inv, ← WithZero.exp_neg, neg_neg] at h2
        exact h2
      have hord_eq : CurveRR7000.Place.ord C (LxOf hx) (Sum.inr w') xLx =
          -(w'.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) : ℤ) := by
        unfold CurveRR7000.Place.ord; rw [ite_eq_right hxLx0]
        change -WithZero.log (w'.valuation (LxOf hx) xLx) = _
        rw [hval_x, WithZero.log_exp]
      rw [hord_eq, neg_neg]; exact max_eq_right (Nat.cast_nonneg _)
  rw [← CurveRR7000.deg_poleDivX C (LxOf hx)]
  unfold CurveRR7000.Divisor.deg
  rw [Finsupp.sum]
  have hsupp_sub : (CurveRR7000.poleDivX C (LxOf hx)).support ⊆
      (CurveRR7000.principalDiv C L x).support.image toX := by
    intro w hw
    obtain ⟨v, rfl⟩ := htoX_surj w
    refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
    rw [Finsupp.mem_support_iff, CurveRR7000.principalDiv_apply C L hx0]
    intro h0
    apply Finsupp.mem_support_iff.mp hw
    rw [← hord_x_eq (toX v), htoX_ord v x, h0, neg_zero, max_self]
  rw [Finset.sum_subset hsupp_sub]
  · rw [Finset.sum_image (fun _ _ _ _ h => htoX_inj h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [CurveRR7000.Place.deg_eq_one_of_isAlgClosed C (LxOf hx) (toX v), Nat.cast_one, mul_one,
      ← hord_x_eq (toX v), htoX_ord v x]
  · intro w _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]

/-- If `L / C(t)` is finite separable and `x ∈ L \ C` satisfies `D_t x ≠ 0` (where `D_t` extends
`d/dt`), then `LxOf hx` is finite and separable over `RatFunc C`! -/
lemma curve_finite_and_separable_of_der_ne_zero
    [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    {x : L} (hx : x ∉ Set.range (algebraMap C L))
    (hDx : extDerivation (C := C) (E := RatFunc C) (L := L) (derRatFuncX C) x ≠ 0) :
    FiniteDimensional (RatFunc C) (LxOf hx) ∧ Algebra.IsSeparable (RatFunc C) (LxOf hx) := by
  let t : L := algebraMap (RatFunc C) L RatFunc.X
  let tLx : LxOf hx := t
  let Dt : Derivation C L L := extDerivation (C := C) (E := RatFunc C) (L := L) (derRatFuncX C)
  have hDt_t : Dt t = 1 := by
    change extDerivation (L := L) (derRatFuncX C) (algebraMap (RatFunc C) L RatFunc.X) = 1
    rw [extDerivation_algebraMap, derRatFuncX_X, map_one]
  let φx := ratFuncHomOfTrans hx
  -- Step 1: `tLx` is algebraic over `C(x)` (inside `LxOf hx`)!
  have hCx_alg_t : IsAlgebraic (RatFunc C) tLx := by
    obtain ⟨P, hP0, hPx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc C) x)
    have hclear : ∀ i : ℕ, ∃ a b : C[X], b ≠ 0 ∧
        P.coeff i = algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) b := fun i => by
      obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := C[X]) (P.coeff i)
      exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩
    choose ca cb hcb hcab using hclear
    let D_den : C[X] := ∏ i ∈ Finset.range (P.natDegree + 1), cb i
    have hD_den0 : D_den ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hcb i
    have hcoeff_int : ∀ i ∈ Finset.range (P.natDegree + 1), ∃ q : C[X],
        algebraMap C[X] (RatFunc C) D_den * P.coeff i = algebraMap C[X] (RatFunc C) q := fun i hi => by
      obtain ⟨rem, hrem⟩ := Finset.dvd_prod_of_mem cb hi
      refine ⟨ca i * rem, ?_⟩
      dsimp only [D_den]
      rw [hcab i, hrem, map_mul, map_mul]
      have hcbK : algebraMap C[X] (RatFunc C) (cb i) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (hcb i)
      field_simp [hcbK]
    let cq : ℕ → C[X] := fun i =>
      if hi : i ∈ Finset.range (P.natDegree + 1) then (hcoeff_int i hi).choose else 0
    have hcq_spec : ∀ i, algebraMap C[X] (RatFunc C) D_den * P.coeff i = algebraMap C[X] (RatFunc C) (cq i) := by
      intro i
      by_cases hi : i ∈ Finset.range (P.natDegree + 1)
      · simp only [cq, dite_eq_left hi]; exact (hcoeff_int i hi).choose_spec
      · simp only [cq, dite_eq_right hi, map_zero]
        have hgt : P.natDegree < i := by simp only [Finset.mem_range] at hi; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    let Q : Polynomial (Polynomial C) :=
      ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (cq i)
    have hQ0 : Q ≠ 0 := by
      intro h0
      have hlead : cq P.natDegree = 0 := by
        have hc := congr_arg (fun f : Polynomial (Polynomial C) => f.coeff P.natDegree) h0
        rw [show (∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (cq i)).coeff P.natDegree =
            ∑ i ∈ Finset.range (P.natDegree + 1), (Polynomial.monomial i (cq i)).coeff P.natDegree from
          map_sum (Polynomial.lcoeff C[X] P.natDegree) _ _,
          Finset.sum_eq_single P.natDegree] at hc
        · simpa [Polynomial.coeff_monomial_same] using hc
        · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
      have h1 := hcq_spec P.natDegree
      rw [hlead, map_zero] at h1
      have hDK : algebraMap C[X] (RatFunc C) D_den ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hD_den0
      exact (Polynomial.leadingCoeff_ne_zero.mpr hP0) ((mul_eq_zero.mp h1).resolve_left hDK)
    have hpoly_t : ∀ f : C[X], algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) f) =
        Polynomial.aeval (R := C) t f := fun f => by
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        have h1 : algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (Polynomial.C c)) =
            algebraMap C L c := by
          rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply C C[X] (RatFunc C),
            ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
        rw [h1]; rfl
    have hQ_eval : evalPoly2 t x Q = 0 := by
      have hDK : algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) D_den) *
          Polynomial.aeval (R := RatFunc C) x P = evalPoly2 t x Q := by
        rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
        dsimp only [Q]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalPoly2_C, evalPoly2_X,
          Algebra.smul_def, ← mul_assoc, ← map_mul, hcq_spec i, hpoly_t]
      rw [← hDK, hPx, mul_zero]
    let Qs : Polynomial (Polynomial C) := swapPoly2 C Q
    have hQs0 : Qs ≠ 0 := (map_ne_zero_iff (swapPoly2 C) (swapPoly2 C).injective).mpr hQ0
    have hQs_eval : evalPoly2 x t Qs = evalPoly2 t x Q := by
      dsimp only [Qs]
      induction Q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | monomial i p =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          swapPoly2_X, evalPoly2_C_X, map_mul, map_pow, evalPoly2_C, evalPoly2_X]
        congr 1
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
            map_mul, map_pow, swapPoly2_C_X, map_mul, map_pow, evalPoly2_X,
            map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          have hcc : swapPoly2 C (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) :=
            (swapPoly2 C).commutes c
          rw [hcc, evalPoly2_C, Polynomial.aeval_C]
    let R_poly : Polynomial (RatFunc C) := Qs.map (algebraMap C[X] (RatFunc C))
    have hR0 : R_poly ≠ 0 := by
      intro h0
      apply Polynomial.leadingCoeff_ne_zero.mpr hQs0
      have hlc := congr_arg (fun f : Polynomial (RatFunc C) => f.coeff Qs.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hlc
      exact IsFractionRing.injective C[X] (RatFunc C) (hlc.trans (map_zero _).symm)
    refine ⟨R_poly, hR0, ?_⟩
    have hR_eq : (Polynomial.aeval (R := RatFunc C) tLx R_poly : L) = evalPoly2 x t Qs := by
      dsimp only [R_poly]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (RatFunc C) (LxOf hx)).comp (algebraMap C[X] (RatFunc C)) =
          (Polynomial.aeval (R := C) x).toRingHom := RingHom.ext fun p =>
        ratFuncHomOfTrans_algebraMap_poly hx p
      change Polynomial.eval₂ ((algebraMap (RatFunc C) (LxOf hx)).comp (algebraMap C[X] (RatFunc C))) t Qs = _
      rw [hcomp]; rfl
    exact hR_eq.trans (hQs_eval.trans hQ_eval)
  -- Helper: `C(t)` embeds in `E := (RatFunc C)⟮tLx⟯ ⊆ LxOf hx`!
  let E : IntermediateField (RatFunc C) (LxOf hx) :=
    IntermediateField.adjoin (RatFunc C) ({tLx} : Set (LxOf hx))
  have ht_E : tLx ∈ E := IntermediateField.subset_adjoin (RatFunc C) ({tLx} : Set (LxOf hx)) rfl
  have hCt_in_E : ∀ p : C[X], (Polynomial.aeval (R := C) t p : LxOf hx) ∈ E := fun p => by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact E.add_mem hf hg
    | monomial n c =>
      rw [Polynomial.aeval_monomial]
      have hcE : (algebraMap C L c : LxOf hx) ∈ E := by
        have : (algebraMap C L c : LxOf hx) = algebraMap (RatFunc C) (LxOf hx) (algebraMap C (RatFunc C) c) :=
          ((ratFuncHomOfTrans hx).commutes c).symm
        rw [this]; exact E.algebraMap_mem _
      exact E.mul_mem hcE (E.toSubring.pow_mem ht_E n)
  have hRat_in_E : ∀ r : RatFunc C, (algebraMap (RatFunc C) L r : LxOf hx) ∈ E := fun r => by
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) r
    rw [map_div₀]
    have hpoly : ∀ f : C[X], algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) f) =
        Polynomial.aeval (R := C) t f := fun f => by
      induction f using Polynomial.induction_on' with
      | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        have hc : algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (Polynomial.C c)) = algebraMap C L c := by
          rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply C C[X] (RatFunc C),
            ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
        rw [hc]; rfl
    rw [hpoly p, hpoly q]
    exact E.div_mem (hCt_in_E p) (hCt_in_E q)
  -- Step 2: `LxOf hx` is finite over `RatFunc C` (via `RatFunc C ⊆ E ⊆ LxOf hx`)!
  have hfin_L : FiniteDimensional (RatFunc C) (LxOf hx) := by
    have : FiniteDimensional (RatFunc C) E :=
      IntermediateField.adjoin.finiteDimensional (IsAlgebraic.isIntegral hCx_alg_t)
    let bL := Module.finBasis (RatFunc C) L
    let bLx : Fin (Module.finrank (RatFunc C) L) → LxOf hx := fun i => bL i
    have : FiniteDimensional E (LxOf hx) := by
      refine Module.Finite.of_fg_top
        (Submodule.fg_def.mpr ⟨Set.range bLx, Set.finite_range _, ?_⟩)
      rw [eq_top_iff]
      intro z _
      let zL : L := z
      have hz := bL.sum_repr zL
      have hz' : ∑ i, (⟨(algebraMap (RatFunc C) L (bL.repr zL i) : LxOf hx), hRat_in_E (bL.repr zL i)⟩ : E) •
          bLx i = z := by
        change ∑ i, (algebraMap (RatFunc C) L (bL.repr zL i)) * (bL i) = zL
        simpa [Algebra.smul_def] using hz
      rw [← hz']
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact Module.Finite.trans E (LxOf hx)
  -- Step 3: `tLx` is separable over `RatFunc C` (in `LxOf hx`), hence `LxOf hx` is separable!
  have hsep_t : IsSeparable (RatFunc C) tLx := by
    let P : Polynomial (RatFunc C) := minpoly (RatFunc C) tLx
    have hP_irred : Irreducible P := minpoly.irreducible (IsAlgebraic.isIntegral hCx_alg_t)
    have hP_mon : P.Monic := minpoly.monic (IsAlgebraic.isIntegral hCx_alg_t)
    have hP_deriv_ne0 : P.derivative ≠ 0 := by
      intro hderiv0
      have hDt_rf : ∀ r : RatFunc C, Dt (φx r) = φx (derRatFuncX C r) * Dt x := by
        have hpoly : ∀ q : C[X], Dt (φx (algebraMap C[X] (RatFunc C) q)) =
            φx (derRatFuncX C (algebraMap C[X] (RatFunc C) q)) * Dt x := fun q => by
          rw [ratFuncHomOfTrans_algebraMap_poly hx, derRatFuncX_algebraMap_poly,
            ratFuncHomOfTrans_algebraMap_poly hx]
          have h := derivation_aeval_eq (C := C) (A := C) (B := L) 0 Dt (fun c => by
            change Dt (algebraMap C L c) = algebraMap C L 0; rw [Dt.map_algebraMap, map_zero]) q x
          have hcoeff0 : polyCoeffDer (0 : Derivation C C C) q = 0 := by
            ext i; rw [coeff_polyCoeffDer]; rfl
          rw [hcoeff0, map_zero, zero_add] at h
          exact h
        intro r
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) r
        rw [map_div₀, Dt.leibniz_div, Derivation.leibniz_div, hpoly a, hpoly b]
        simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀]
        ring
      let toL : LxOf hx → L := id
      have hDt_aeval : ∀ Q : Polynomial (RatFunc C),
          Dt (toL (Polynomial.aeval (R := RatFunc C) tLx Q)) =
            toL (Polynomial.aeval (R := RatFunc C) tLx (polyCoeffDer (derRatFuncX C) Q)) * Dt x +
            toL (Polynomial.aeval (R := RatFunc C) tLx Q.derivative) * Dt t := fun Q => by
        induction Q using Polynomial.induction_on' with
        | add f g hf hg =>
          have h1 : toL (Polynomial.aeval (R := RatFunc C) tLx (f + g)) =
              toL (Polynomial.aeval (R := RatFunc C) tLx f) + toL (Polynomial.aeval (R := RatFunc C) tLx g) :=
            map_add _ _ _
          have h2 : toL (Polynomial.aeval (R := RatFunc C) tLx (polyCoeffDer (derRatFuncX C) (f + g))) =
              toL (Polynomial.aeval (R := RatFunc C) tLx (polyCoeffDer (derRatFuncX C) f)) +
              toL (Polynomial.aeval (R := RatFunc C) tLx (polyCoeffDer (derRatFuncX C) g)) := by
            rw [map_add, map_add]; rfl
          have h3 : toL (Polynomial.aeval (R := RatFunc C) tLx (f + g).derivative) =
              toL (Polynomial.aeval (R := RatFunc C) tLx f.derivative) +
              toL (Polynomial.aeval (R := RatFunc C) tLx g.derivative) := by
            rw [Polynomial.derivative_add, map_add]; rfl
          rw [h1, map_add, h2, h3, hf, hg]; ring
        | monomial n r =>
          rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
          have hc : polyCoeffDer (derRatFuncX C) (Polynomial.monomial n r) =
              Polynomial.monomial n (derRatFuncX C r) := by
            ext i; rw [coeff_polyCoeffDer, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
            by_cases h : n = i <;> simp [h]
          rw [hc, Polynomial.aeval_monomial]
          change Dt (φx r * t ^ n) = (φx (derRatFuncX C r) * t ^ n) * Dt x +
            (φx (r * (n : RatFunc C)) * t ^ (n - 1)) * Dt t
          rw [Dt.leibniz, Dt.leibniz_pow, hDt_rf r]
          cases n with
          | zero => simp [smul_eq_mul]
          | succ k =>
            change φx r * ((k + 1 : ℕ) • (t ^ k * Dt t)) + t ^ (k + 1) * (φx (derRatFuncX C r) * Dt x) =
              φx (derRatFuncX C r) * t ^ (k + 1) * Dt x + φx (r * ((k + 1 : ℕ) : RatFunc C)) * t ^ k * Dt t
            simp only [nsmul_eq_mul, map_mul, map_natCast]; ring
      have hDt_P := hDt_aeval P
      have hmin0 : toL (Polynomial.aeval (R := RatFunc C) tLx P) = 0 := minpoly.aeval (RatFunc C) tLx
      rw [hmin0, map_zero, hderiv0, map_zero] at hDt_P
      have hzeroL : toL (0 : LxOf hx) = 0 := rfl
      rw [hzeroL, zero_mul, add_zero] at hDt_P
      have hpc_eval0 : Polynomial.aeval (R := RatFunc C) tLx (polyCoeffDer (derRatFuncX C) P) = 0 :=
        (mul_eq_zero.mp hDt_P.symm).resolve_right hDx
      have hpc_eq0 : polyCoeffDer (derRatFuncX C) P = 0 := by
        by_contra hne
        have hlt : (polyCoeffDer (derRatFuncX C) P).natDegree < P.natDegree := by
          apply lt_of_le_of_ne
          · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
            rw [coeff_polyCoeffDer, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
          · intro heq
            have hlead := Polynomial.leadingCoeff_ne_zero.mpr hne
            rw [Polynomial.leadingCoeff, heq, coeff_polyCoeffDer] at hlead
            have h1 : P.coeff P.natDegree = 1 := hP_mon.leadingCoeff
            rw [h1, Derivation.map_one_eq_zero] at hlead
            exact hlead rfl
        have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd (RatFunc C) tLx hpc_eval0) hne
        dsimp only [P] at hlt hle
        omega
      have hchar_pos : ringChar C ≠ 0 := by
        intro h0
        have : CharP C 0 := h0 ▸ ringChar.charP C
        have : CharZero C := CharP.charP_to_charZero C
        have : CharZero (RatFunc C) := charZero_of_injective_algebraMap (algebraMap C (RatFunc C)).injective
        have hdeg0 := Polynomial.derivative_eq_zero.mp hderiv0
        have hpos : 0 < P.natDegree := minpoly.natDegree_pos (IsAlgebraic.isIntegral hCx_alg_t)
        omega
      let p := ringChar C
      have hp_pr : p.Prime := (CharP.char_is_prime_or_zero C p).resolve_right hchar_pos
      have : Fact p.Prime := ⟨hp_pr⟩
      have : CharP C p := ringChar.charP C
      have : CharP (RatFunc C) p :=
        (RingHom.charP_iff_charP (algebraMap C (RatFunc C)) p).mp (ringChar.charP C)
      have hcoeff_root : ∀ k : ℕ, ∃ s : RatFunc C, s ^ p = P.coeff k := fun k => by
        have hdk : derRatFuncX C (P.coeff k) = 0 := by
          rw [← coeff_polyCoeffDer, hpc_eq0, Polynomial.coeff_zero]
        exact (derRatFuncX_eq_zero_dichotomy hdk).2 p
      choose sr hsr using hcoeff_root
      have hdiv_k : ∀ k : ℕ, ¬ (p ∣ k) → P.coeff k = 0 := fun k hk => by
        cases k with
        | zero => exact absurd (dvd_zero p) hk
        | succ m =>
          have h0 : P.derivative.coeff m = 0 := by rw [hderiv0, Polynomial.coeff_zero]
          rw [Polynomial.coeff_derivative] at h0
          have hne : ((m + 1 : ℕ) : RatFunc C) ≠ 0 := fun h =>
            hk ((CharP.cast_eq_zero_iff (RatFunc C) p (m + 1)).mp h)
          exact (mul_eq_zero.mp (by simpa [Nat.cast_add, Nat.cast_one] using h0)).resolve_right hne
      let G : Polynomial (RatFunc C) :=
        ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j (sr (p * j))
      have hGp : G ^ p = P := by
        have hpow : G ^ p = ∑ j ∈ Finset.range (P.natDegree + 1), (Polynomial.monomial j (sr (p * j))) ^ p := by
          change frobenius (Polynomial (RatFunc C)) p G = _
          dsimp only [G]; rw [map_sum]; rfl
        rw [hpow]
        ext k
        rw [show (∑ j ∈ Finset.range (P.natDegree + 1), (Polynomial.monomial j (sr (p * j))) ^ p).coeff k =
            ∑ j ∈ Finset.range (P.natDegree + 1), ((Polynomial.monomial j (sr (p * j))) ^ p).coeff k from
          map_sum (Polynomial.lcoeff (RatFunc C) k) _ _]
        by_cases hpk : p ∣ k
        · obtain ⟨j, rfl⟩ := hpk
          by_cases hj : j < P.natDegree + 1
          · rw [Finset.sum_eq_single j]
            · rw [Polynomial.monomial_pow, hsr, mul_comm j p, Polynomial.coeff_monomial_same]
            · intro i _ hij
              rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
              exact Finsupp.single_eq_of_ne fun h => hij (mul_left_cancel₀ hp_pr.ne_zero (by rw [mul_comm p i]; exact h.symm))
            · intro h; exact absurd (Finset.mem_range.mpr hj) h
          · rw [Finset.sum_eq_zero]
            · have hgt : P.natDegree < p * j := by have := hp_pr.one_le; nlinarith
              exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
            · intro i hi
              rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
              have hi_lt : i < P.natDegree + 1 := Finset.mem_range.mp hi
              exact Finsupp.single_eq_of_ne fun h => by
                have : i = j := mul_left_cancel₀ hp_pr.ne_zero (by rw [mul_comm p i]; exact h.symm)
                omega
        · rw [hdiv_k k hpk, Finset.sum_eq_zero]
          intro i _
          rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne fun (h : k = i * p) => hpk ⟨i, by rw [mul_comm p i]; exact h⟩
      have hG_not_unit : ¬ IsUnit G := fun hu => hP_irred.not_isUnit (hGp ▸ hu.pow p)
      have hp2 : 2 ≤ p := hp_pr.two_le
      have hfac : P = G * G ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hp_pr.one_le, hGp]
      rcases hP_irred.isUnit_or_isUnit hfac with hu | hu
      · exact hG_not_unit hu
      · exact hG_not_unit ((isUnit_pow_iff (by omega : p - 1 ≠ 0)).mp hu)
    -- `P` irreducible + `P.derivative ≠ 0` ⇒ `IsCoprime P P.derivative` = `P.Separable`!
    have hnot_dvd : ¬ (P ∣ P.derivative) := fun hdvd => by
      have hle := Polynomial.natDegree_le_of_dvd hdvd hP_deriv_ne0
      have hpos : 0 < P.natDegree := minpoly.natDegree_pos (IsAlgebraic.isIntegral hCx_alg_t)
      have hlt := Polynomial.natDegree_derivative_lt (by omega : P.natDegree ≠ 0)
      omega
    exact hP_irred.coprime_iff_not_dvd.mpr hnot_dvd
  have : Algebra.IsSeparable (RatFunc C) E :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (RatFunc C) (LxOf hx)).mpr hsep_t
  have : Algebra.IsSeparable E (LxOf hx) := by
    refine ⟨fun z => ?_⟩
    let zL : L := z
    have hz_sep : (minpoly (RatFunc C) zL).Separable := Algebra.IsSeparable.isSeparable (RatFunc C) zL
    let P := minpoly (RatFunc C) zL
    let ιE : RatFunc C →+* E := (algebraMap (RatFunc C) L).codRestrict E.toSubring hRat_in_E
    let PE : Polynomial E := P.map ιE
    have hPE_ev : Polynomial.aeval (R := E) z PE = 0 := by
      dsimp only [PE]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact minpoly.aeval (RatFunc C) zL
    exact (Polynomial.Separable.map hz_sep).of_dvd (minpoly.dvd E z hPE_ev)
  exact ⟨hfin_L, Algebra.IsSeparable.trans (RatFunc C) E (LxOf hx)⟩

/-- If `L / C(t)` is finite separable and `x ∈ L \ C` has `D_t x = 0`, then `char C = p > 0`
and `x = y ^ p` for some `y ∈ L`! -/
lemma exists_pth_root_of_der_eq_zero
    [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    {x : L} (hx : x ∉ Set.range (algebraMap C L))
    (hDx : extDerivation (C := C) (E := RatFunc C) (L := L) (derRatFuncX C) x = 0) :
    ∃ (p : ℕ) (_ : p.Prime) (_ : CharP C p) (y : L), y ^ p = x := by
  let t : L := algebraMap (RatFunc C) L RatFunc.X
  let Dt : Derivation C L L := extDerivation (C := C) (E := RatFunc C) (L := L) (derRatFuncX C)
  have hDt_t : Dt t = 1 := by
    change extDerivation (L := L) (derRatFuncX C) (algebraMap (RatFunc C) L RatFunc.X) = 1
    rw [extDerivation_algebraMap, derRatFuncX_X, map_one]
  have hchar_ne0 : ringChar C ≠ 0 := by
    intro h0
    let P : Polynomial (RatFunc C) := minpoly (RatFunc C) x
    have hP_mon : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hP_irred : Irreducible P := minpoly.irreducible (Algebra.IsIntegral.isIntegral x)
    have hDt_aeval := derivation_aeval_eq (C := C) (A := RatFunc C) (B := L)
      (derRatFuncX C) Dt (fun r => extDerivation_algebraMap (L := L) (derRatFuncX C) r) P x
    rw [minpoly.aeval, map_zero, hDx, mul_zero, add_zero] at hDt_aeval
    have hpc0 : polyCoeffDer (derRatFuncX C) P = 0 := by
      by_contra hne
      have hlt : (polyCoeffDer (derRatFuncX C) P).natDegree < P.natDegree := by
        apply lt_of_le_of_ne
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
          rw [coeff_polyCoeffDer, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
        · intro heq
          have hlead := Polynomial.leadingCoeff_ne_zero.mpr hne
          rw [Polynomial.leadingCoeff, heq, coeff_polyCoeffDer] at hlead
          have h1 : P.coeff P.natDegree = 1 := hP_mon.leadingCoeff
          rw [h1, Derivation.map_one_eq_zero] at hlead
          exact hlead rfl
      have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd (RatFunc C) x hDt_aeval.symm) hne
      dsimp only [P] at hlt hle
      omega
    have hcoeffC : ∀ k : ℕ, ∃ c : C, algebraMap C (RatFunc C) c = P.coeff k := fun k => by
      have hdk : derRatFuncX C (P.coeff k) = 0 := by
        rw [← coeff_polyCoeffDer, hpc0, Polynomial.coeff_zero]
      exact (derRatFuncX_eq_zero_dichotomy hdk).1 h0
    choose cc hcc using hcoeffC
    let PC : C[X] := ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (cc k)
    have hPC_map : PC.map (algebraMap C (RatFunc C)) = P := by
      ext k
      rw [Polynomial.coeff_map,
        show PC.coeff k = ∑ j ∈ Finset.range (P.natDegree + 1), (Polynomial.monomial j (cc j)).coeff k from
          map_sum (Polynomial.lcoeff C k) _ _]
      by_cases hk : k < P.natDegree + 1
      · rw [Finset.sum_eq_single k (fun j _ hj => by simp [Polynomial.coeff_monomial, hj])
          (fun h => absurd (Finset.mem_range.mpr hk) h), Polynomial.coeff_monomial_same, hcc k]
      · rw [Finset.sum_eq_zero (fun j hj => by
          have := Finset.mem_range.mp hj; simp [Polynomial.coeff_monomial, show j ≠ k by omega]),
          map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hPC0 : PC ≠ 0 := fun h => hP_irred.ne_zero (by rw [← hPC_map, h, Polynomial.map_zero])
    have hPC_ev : Polynomial.aeval (R := C) x PC = 0 := by
      have h1 : Polynomial.aeval (R := RatFunc C) x (PC.map (algebraMap C (RatFunc C))) =
          Polynomial.aeval (R := C) x PC := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap (RatFunc C) L).comp (algebraMap C (RatFunc C)) = algebraMap C L :=
          RingHom.ext fun c => (IsScalarTower.algebraMap_apply C (RatFunc C) L c).symm
        rw [hcomp]; rfl
      rw [← h1, hPC_map]; exact minpoly.aeval (RatFunc C) x
    exact hPC0 (aeval_injective_of_notMem_range hx (hPC_ev.trans (map_zero _).symm))
  let p := ringChar C
  have hp_pr : p.Prime := (CharP.char_is_prime_or_zero C p).resolve_right hchar_ne0
  have : Fact p.Prime := ⟨hp_pr⟩
  have : CharP C p := ringChar.charP C
  have : CharP L p := (RingHom.charP_iff_charP (algebraMap C L) p).mp (ringChar.charP C)
  let frobL : L →+* L := frobenius L p
  let Lp : Subfield L := frobL.fieldRange
  have hC_in_Lp : ∀ c : C, algebraMap C L c ∈ Lp := fun c => by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C c) (by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · rw [Polynomial.degree_X_pow]; exact_mod_cast hp_pr.ne_zero
      · rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hp_pr.pos))
    have hap : a ^ p = c := sub_eq_zero.mp (by
      simpa [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] using ha)
    exact ⟨algebraMap C L a, by change (algebraMap C L a) ^ p = algebraMap C L c; rw [← map_pow, hap]⟩
  have hDt_Lp : ∀ a ∈ Lp, Dt a = 0 := by
    rintro _ ⟨z, rfl⟩
    change Dt (z ^ p) = 0
    rw [Dt.leibniz_pow]
    simp [nsmul_eq_mul]
  let E := IntermediateField.adjoin Lp ({t} : Set L)
  have ht_E : t ∈ E := IntermediateField.subset_adjoin Lp {t} rfl
  have hRat_in_E : ∀ r : RatFunc C, algebraMap (RatFunc C) L r ∈ E := by
    have hpoly : ∀ f : C[X], algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) f) ∈ E := fun f => by
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => rw [map_add, map_add]; exact E.add_mem h₁ h₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have hc : algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (Polynomial.C c)) =
            algebraMap C L c := by
          rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply C C[X] (RatFunc C),
            ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
        rw [hc]
        exact E.mul_mem (E.algebraMap_mem ⟨algebraMap C L c, hC_in_Lp c⟩) (E.toSubring.pow_mem ht_E n)
    intro r
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) r
    rw [map_div₀]; exact E.div_mem (hpoly a) (hpoly b)
  have hE_eq_top : ∀ z : L, z ∈ E := by
    intro z
    have hz_sep : IsSeparable E z := by
      let P := minpoly (RatFunc C) z
      have hP_sep : P.Separable := Algebra.IsSeparable.isSeparable (RatFunc C) z
      let ιE : RatFunc C →+* E := (algebraMap (RatFunc C) L).codRestrict E.toSubring hRat_in_E
      let PE : Polynomial E := P.map ιE
      have hPE_ev : Polynomial.aeval (R := E) z PE = 0 := by
        dsimp only [PE]; rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact minpoly.aeval (RatFunc C) z
      exact hP_sep.map.of_dvd (minpoly.dvd E z hPE_ev)
    let Q : Polynomial E := Polynomial.X ^ p - Polynomial.C ⟨z ^ p, E.algebraMap_mem ⟨z ^ p, ⟨z, rfl⟩⟩⟩
    have hQ_ev : Polynomial.aeval (R := E) z Q = 0 := by
      dsimp only [Q]; rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _
    have hdvd_E : minpoly E z ∣ Q := minpoly.dvd E z hQ_ev
    have hdeg1 : (minpoly E z).natDegree = 1 := by
      have hdvd_L : (minpoly E z).map (algebraMap E L) ∣ (Polynomial.X - Polynomial.C z) ^ p := by
        have hQL : Q.map (algebraMap E L) = (Polynomial.X - Polynomial.C z) ^ p := by
          dsimp only [Q]
          rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
          change Polynomial.X ^ p - Polynomial.C (z ^ p) = (Polynomial.X - Polynomial.C z) ^ p
          have hsub : (Polynomial.X - Polynomial.C z : Polynomial L) ^ p =
              Polynomial.X ^ p - (Polynomial.C z) ^ p :=
            (frobenius (Polynomial L) p).map_sub Polynomial.X (Polynomial.C z)
          rw [hsub, Polynomial.C_pow]
        rw [← hQL]; exact Polynomial.map_dvd (algebraMap E L) hdvd_E
      have hsep_L : ((minpoly E z).map (algebraMap E L)).Separable := Polynomial.Separable.map hz_sep
      have hpr_X : Prime (Polynomial.X - Polynomial.C z : Polynomial L) :=
        (Polynomial.irreducible_X_sub_C z).prime
      obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow hpr_X p).mp hdvd_L
      have hk_ne0 : k ≠ 0 := by
        intro hk0; subst hk0; rw [pow_zero] at hassoc
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit (hassoc.isUnit_iff.mpr isUnit_one)
        have hpos : 0 < (minpoly E z).natDegree :=
          minpoly.natDegree_pos ⟨Q, Polynomial.monic_X_pow_sub_C _ hp_pr.ne_zero, hQ_ev⟩
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap E L).injective] at h0
        omega
      have hk_le1 : k ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hsq : (Polynomial.X - Polynomial.C z) ^ 2 ∣ (minpoly E z).map (algebraMap E L) :=
          (pow_dvd_pow _ hgt).trans hassoc.symm.dvd
        obtain ⟨r, hr⟩ := hsq
        have hq_dvd_P : (Polynomial.X - Polynomial.C z) ∣ (minpoly E z).map (algebraMap E L) :=
          ⟨(Polynomial.X - Polynomial.C z) * r, by rw [hr]; ring⟩
        have hq_dvd_dP : (Polynomial.X - Polynomial.C z) ∣ ((minpoly E z).map (algebraMap E L)).derivative := by
          rw [hr, Polynomial.derivative_mul, Polynomial.derivative_pow]
          refine ⟨Polynomial.C (2 : L) * (Polynomial.X - Polynomial.C z).derivative * r +
            (Polynomial.X - Polynomial.C z) * r.derivative, ?_⟩
          simp only [Nat.cast_ofNat]; ring
        obtain ⟨a, b, hab⟩ := hsep_L
        have hq_dvd_1 : (Polynomial.X - Polynomial.C z) ∣ 1 := by
          rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hq_dvd_P a) (dvd_mul_of_dvd_right hq_dvd_dP b)
        exact (Polynomial.irreducible_X_sub_C z).not_isUnit (isUnit_of_dvd_one hq_dvd_1)
      have hk1 : k = 1 := by omega
      subst hk1; rw [pow_one] at hassoc
      obtain ⟨u, hu⟩ := hassoc
      have hu_deg : (u : Polynomial L).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hm_ne0 : (minpoly E z).map (algebraMap E L) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hu; exact Polynomial.X_sub_C_ne_zero z hu.symm
      have hdeg_eq : ((minpoly E z).map (algebraMap E L)).natDegree = (Polynomial.X - Polynomial.C z).natDegree := by
        rw [← hu, Polynomial.natDegree_mul hm_ne0 u.ne_zero, hu_deg, add_zero]
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap E L).injective,
        Polynomial.natDegree_X_sub_C] at hdeg_eq
      exact hdeg_eq
    have hmon := minpoly.monic (⟨Q, Polynomial.monic_X_pow_sub_C _ hp_pr.ne_zero, hQ_ev⟩ : IsIntegral E z)
    have hlin : minpoly E z = Polynomial.X + Polynomial.C ((minpoly E z).coeff 0) := by
      ext k
      rcases k with _ | _ | m
      · simp
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
        have h1 : (minpoly E z).coeff (minpoly E z).natDegree = 1 := hmon.leadingCoeff
        rw [hdeg1] at h1
        exact congr_arg Subtype.val h1
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega), Polynomial.coeff_C_succ, add_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hev := minpoly.aeval E z
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
    have hz_eq : z = -((minpoly E z).coeff 0 : L) := eq_neg_of_add_eq_zero_left hev
    rw [hz_eq]; exact E.neg_mem ((minpoly E z).coeff 0).2
  have hx_span : x ∈ Submodule.span Lp (Set.range fun j : Fin p => t ^ (j : ℕ)) := by
    let S : Subalgebra Lp L :=
      { carrier := (Submodule.span Lp (Set.range fun j : Fin p => t ^ (j : ℕ)) : Set L)
        mul_mem' := fun {a b} ha hb => by
          refine Submodule.span_induction (p := fun u _ => u * b ∈ _) ?_ ?_ ?_ ?_ ha
          · rintro _ ⟨i, rfl⟩
            refine Submodule.span_induction (p := fun v _ => t ^ (i : ℕ) * v ∈ _) ?_ ?_ ?_ ?_ hb
            · rintro _ ⟨j, rfl⟩
              rw [← pow_add]
              by_cases hlt : (i : ℕ) + (j : ℕ) < p
              · exact Submodule.subset_span ⟨⟨(i : ℕ) + (j : ℕ), hlt⟩, rfl⟩
              · have hsub : (i : ℕ) + (j : ℕ) = p + ((i : ℕ) + (j : ℕ) - p) := by omega
                have hlt2 : (i : ℕ) + (j : ℕ) - p < p := by omega
                rw [hsub, pow_add]
                change (⟨t ^ p, ⟨t, rfl⟩⟩ : Lp) • t ^ ((i : ℕ) + (j : ℕ) - p) ∈ _
                exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(i : ℕ) + (j : ℕ) - p, hlt2⟩, rfl⟩)
            · simp
            · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
            · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
          · simp
          · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
          · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
        one_mem' := Submodule.subset_span ⟨⟨0, hp_pr.pos⟩, by simp⟩
        add_mem' := fun ha hb => Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        algebraMap_mem' := fun c => by
          rw [show algebraMap Lp L c = c • (1 : L) by rw [Algebra.smul_def, mul_one]]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨0, hp_pr.pos⟩, by simp⟩) }
    have : FiniteDimensional Lp S := by
      refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨Set.range fun j : Fin p =>
        (⟨t ^ (j : ℕ), Submodule.subset_span ⟨j, rfl⟩⟩ : S), Set.finite_range _, ?_⟩)
      rw [eq_top_iff]; rintro ⟨z, hz⟩ _
      refine Submodule.span_induction (p := fun w (hw : w ∈ _) => (⟨w, hw⟩ : S) ∈ _) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
      · exact Submodule.zero_mem _
      · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
      · intro c u _ hu; exact Submodule.smul_mem _ c hu
    have hS_inv : ∀ z : L, z ∈ S → z⁻¹ ∈ S := fun z hz => by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [S.zero_mem]
      · have hfin_alg : Algebra.IsIntegral Lp S := Algebra.IsIntegral.of_finite Lp S
        let : Field S := ((Algebra.IsIntegral.isField_iff_isField (R := Lp) (S := S)
          (algebraMap Lp S).injective).mp (Field.toIsField Lp)).toField
        have hu : IsUnit (⟨z, hz⟩ : S) := isUnit_iff_ne_zero.mpr fun h0 => hz0 (congr_arg Subtype.val h0)
        obtain ⟨u, hu'⟩ := hu
        have h1 : z * (u⁻¹ : Sˣ).1.1 = 1 :=
          congr_arg Subtype.val (show (⟨z, hz⟩ : S) * (u⁻¹ : Sˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)
        have heq : z⁻¹ = (u⁻¹ : Sˣ).1.1 := mul_left_cancel₀ hz0 (by rw [mul_inv_cancel₀ hz0, h1])
        exact heq ▸ (u⁻¹ : Sˣ).1.2
    let E_S : IntermediateField Lp L := { S with inv_mem' := fun {z} hz => hS_inv z hz }
    have hE_le : E ≤ E_S := IntermediateField.adjoin_le_iff.mpr (by
      rw [Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨⟨1, hp_pr.one_lt⟩, by simp⟩)
    exact hE_le (hE_eq_top x)
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
  obtain ⟨c, hc⟩ := hx_span
  have hder_shift : ∀ (g : Fin p → Lp),
      Dt (∑ j : Fin p, (g j : L) * t ^ (j : ℕ)) =
        ∑ j : Fin p,
          (if hlt : (j : ℕ) + 1 < p then
            (((j : ℕ) + 1 : ℕ) : L) * (g ⟨(j : ℕ) + 1, hlt⟩ : L) else 0) * t ^ (j : ℕ) := by
    intro g
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pr.one_le).symm
    let fL : ℕ → L := fun k => if hk : k < p then Dt ((g ⟨k, hk⟩ : L) * t ^ k) else 0
    let fR : ℕ → L := fun k =>
      if hk : k < p then
        (if hlt : k + 1 < p then ((k + 1 : ℕ) : L) * (g ⟨k + 1, hlt⟩ : L) else 0) * t ^ k
      else 0
    have hL : Dt (∑ j : Fin p, (g j : L) * t ^ (j : ℕ)) = ∑ k ∈ Finset.range p, fL k := by
      rw [map_sum, ← Fin.sum_univ_eq_sum_range fL p]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [fL, j.2]
    have hR : (∑ j : Fin p,
        (if hlt : (j : ℕ) + 1 < p then
          (((j : ℕ) + 1 : ℕ) : L) * (g ⟨(j : ℕ) + 1, hlt⟩ : L) else 0) * t ^ (j : ℕ)) =
        ∑ k ∈ Finset.range p, fR k := by
      rw [← Fin.sum_univ_eq_sum_range fR p]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [fR, j.2]
    rw [hL, hR, hp1, Finset.sum_range_succ', Finset.sum_range_succ]
    have hfL0 : fL 0 = 0 := by
      simp only [fL, dite_eq_left hp_pr.pos, pow_zero, mul_one]
      exact hDt_Lp _ (g ⟨0, hp_pr.pos⟩).2
    have hfRm : fR (p - 1) = 0 := by
      have h2 : ¬ (p - 1 + 1 < p) := by omega
      simp [fR, dite_eq_right h2]
    rw [hfL0, hfRm, add_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < p - 1 := Finset.mem_range.mp hk
    have hk1 : k + 1 < p := by omega
    have hkp : k < p := by omega
    simp only [fL, fR, dite_eq_left hk1, dite_eq_left hkp]
    rw [Dt.leibniz, hDt_Lp _ (g ⟨k + 1, hk1⟩).2, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      Dt.leibniz_pow, hDt_t]
    simp [nsmul_eq_mul]; ring
  have hnat_Lp : ∀ n : ℕ, (n : L) ∈ Lp := fun n => by
    obtain ⟨y, hy⟩ := hC_in_Lp (n : C)
    exact ⟨y, by change y ^ p = (n : L); have hc : algebraMap C L (n : C) = (n : L) := map_natCast _ _; rw [← hc]; exact hy⟩
  have hli : ∀ n : ℕ, n ≤ p → ∀ (g : Fin p → Lp),
      (∀ j : Fin p, n ≤ (j : ℕ) → g j = 0) →
      (∑ j : Fin p, (g j : L) * t ^ (j : ℕ) = 0) → ∀ j : Fin p, g j = 0 := by
    intro n
    induction n with
    | zero => intro _ g hg _ j; exact hg j (Nat.zero_le _)
    | succ m ih =>
      intro hm g hg hsum
      have hDsum : Dt (∑ j : Fin p, (g j : L) * t ^ (j : ℕ)) = 0 := by rw [hsum, map_zero]
      let g' : Fin p → Lp := fun j =>
        if hlt : (j : ℕ) + 1 < p then
          ⟨(((j : ℕ) + 1 : ℕ) : L) * (g ⟨(j : ℕ) + 1, hlt⟩ : L),
            Lp.mul_mem (hnat_Lp ((j : ℕ) + 1)) (g ⟨(j : ℕ) + 1, hlt⟩).2⟩
        else 0
      have hg'_bound : ∀ j : Fin p, m ≤ (j : ℕ) → g' j = 0 := fun j hj => by
        dsimp only [g']
        split_ifs with hlt
        · apply Subtype.ext
          change (((j : ℕ) + 1 : ℕ) : L) * (g ⟨(j : ℕ) + 1, hlt⟩ : L) = 0
          rw [hg ⟨(j : ℕ) + 1, hlt⟩ (by simp; omega)]; simp
        · rfl
      have hsum' : ∑ j : Fin p, (g' j : L) * t ^ (j : ℕ) = 0 := by
        rw [← hDsum, hder_shift g]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [g']; split_ifs <;> rfl
      have hg'0 := ih (by omega) g' hg'_bound hsum'
      have hpos0 : ∀ k : Fin p, 0 < (k : ℕ) → g k = 0 := fun k hk => by
        have hk_lt : (k : ℕ) < p := k.2
        have hk1 : (k : ℕ) - 1 < p := by omega
        have hlt : (k : ℕ) - 1 + 1 < p := by omega
        have hval : (g' ⟨(k : ℕ) - 1, hk1⟩ : L) = 0 := congr_arg Subtype.val (hg'0 ⟨(k : ℕ) - 1, hk1⟩)
        simp only [g', dite_eq_left hlt] at hval
        have heq_k : (⟨(k : ℕ) - 1 + 1, hlt⟩ : Fin p) = k := Fin.ext (by dsimp only; omega)
        rw [heq_k] at hval
        have hne_c : (((k : ℕ) - 1 + 1 : ℕ) : L) ≠ 0 := by
          intro hc0
          have hdvd := (CharP.cast_eq_zero_iff L p ((k : ℕ) - 1 + 1)).mp hc0
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        exact Subtype.ext ((mul_eq_zero.mp hval).resolve_left hne_c)
      intro j
      rcases eq_or_ne (j : ℕ) 0 with hj0 | hjpos
      · have h0_eq : (g j : L) = 0 := by
          have hs := hsum
          rw [Finset.sum_eq_single j] at hs
          · simpa [hj0] using hs
          · intro k _ hkj
            have hkpos : 0 < (k : ℕ) := by by_contra h0; apply hkj; exact Fin.ext (by omega)
            rw [hpos0 k hkpos]; simp
          · intro h; exact absurd (Finset.mem_univ j) h
        exact Subtype.ext h0_eq
      · exact hpos0 j (Nat.pos_of_ne_zero hjpos)
  have hx_eq : x = ∑ j : Fin p, (c j : L) * t ^ (j : ℕ) := by
    rw [← hc]; refine Finset.sum_congr rfl fun j _ => rfl
  have hDx_sum : Dt (∑ j : Fin p, (c j : L) * t ^ (j : ℕ)) = 0 := by rw [← hx_eq]; exact hDx
  have hc_pos : ∀ j : Fin p, 0 < (j : ℕ) → c j = 0 := by
    let g' : Fin p → Lp := fun j =>
      if hlt : (j : ℕ) + 1 < p then
        ⟨(((j : ℕ) + 1 : ℕ) : L) * (c ⟨(j : ℕ) + 1, hlt⟩ : L),
          Lp.mul_mem (hnat_Lp ((j : ℕ) + 1)) (c ⟨(j : ℕ) + 1, hlt⟩).2⟩
      else 0
    have hsum' : ∑ j : Fin p, (g' j : L) * t ^ (j : ℕ) = 0 := by
      rw [← hDx_sum, hder_shift c]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [g']; split_ifs <;> rfl
    have hg0 := hli p le_rfl g' (fun j hj => by have := j.2; omega) hsum'
    intro j hj
    have hj_lt : (j : ℕ) < p := j.2
    have hk1 : (j : ℕ) - 1 < p := by omega
    have hlt : (j : ℕ) - 1 + 1 < p := by omega
    have hval : (g' ⟨(j : ℕ) - 1, hk1⟩ : L) = 0 := congr_arg Subtype.val (hg0 ⟨(j : ℕ) - 1, hk1⟩)
    simp only [g', dite_eq_left hlt] at hval
    have heq_j : (⟨(j : ℕ) - 1 + 1, hlt⟩ : Fin p) = j := Fin.ext (by dsimp only; omega)
    rw [heq_j] at hval
    have hne_c : (((j : ℕ) - 1 + 1 : ℕ) : L) ≠ 0 := by
      intro hc0
      have hdvd := (CharP.cast_eq_zero_iff L p ((j : ℕ) - 1 + 1)).mp hc0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    exact Subtype.ext ((mul_eq_zero.mp hval).resolve_left hne_c)
  have hx_c0 : x = (c ⟨0, hp_pr.pos⟩ : L) := by
    rw [hx_eq, Finset.sum_eq_single ⟨0, hp_pr.pos⟩]
    · simp
    · intro k _ hne
      have hkpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0)
      rw [hc_pos k hkpos]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨y, hy⟩ := (c ⟨0, hp_pr.pos⟩).2
  exact ⟨p, hp_pr, inferInstance, y, by rw [hx_c0]; exact hy⟩

omit [IsAlgClosed C] in
/-- Non-constancy of `RatFunc.X ^ p` in `RatFunc C` for `p > 0`. -/
lemma ratFunc_X_pow_notMem_range {p : ℕ} (hp : 0 < p) :
    (RatFunc.X : RatFunc C) ^ p ∉ Set.range (algebraMap C (RatFunc C)) := by
  rintro ⟨c, hc⟩
  have h1 : algebraMap C[X] (RatFunc C) ((Polynomial.X : C[X]) ^ p - Polynomial.C c) = 0 := by
    rw [map_sub, map_pow]
    change (RatFunc.X : RatFunc C) ^ p - algebraMap C (RatFunc C) c = 0
    rw [hc, sub_self]
  have h0 := IsFractionRing.injective C[X] (RatFunc C) (h1.trans (map_zero _).symm)
  have hc_p := congr_arg (fun f : C[X] => f.coeff p) h0
  simp [Polynomial.coeff_C, show p ≠ 0 by omega] at hc_p

/-- For any positive integer `p ≥ 1`, `[LxOf (ratFunc_X_pow_notMem_range hp) : RatFunc C] = p`. -/
lemma finrank_ratFunc_pow_self (p : ℕ) (hp : 0 < p) :
    FiniteDimensional (RatFunc C) (LxOf (ratFunc_X_pow_notMem_range (C := C) hp)) ∧
    Module.finrank (RatFunc C) (LxOf (ratFunc_X_pow_notMem_range (C := C) hp)) = p := by
  let hx_not := ratFunc_X_pow_notMem_range (C := C) hp
  let φp : RatFunc C →ₐ[C] RatFunc C := ratFuncHomOfTrans hx_not
  let Lxp := LxOf hx_not
  let b : Fin p → Lxp := fun j => (RatFunc.X : RatFunc C) ^ (j : ℕ)
  have hli : LinearIndependent (RatFunc C) b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcl : ∀ j : Fin p, ∃ a d : C[X], d ≠ 0 ∧
        g j = algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) d := fun j => by
      obtain ⟨a, d, hd, h⟩ := IsFractionRing.div_surjective (A := C[X]) (g j)
      exact ⟨a, d, nonZeroDivisors.ne_zero hd, h.symm⟩
    choose ca cd hcd hgj using hcl
    let D : C[X] := ∏ j : Fin p, cd j
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hcd j
    have hnum : ∀ j : Fin p, ∃ q : C[X],
        algebraMap C[X] (RatFunc C) D * g j = algebraMap C[X] (RatFunc C) q := fun j => by
      obtain ⟨rem, hrem⟩ := Finset.dvd_prod_of_mem cd (Finset.mem_univ j)
      refine ⟨ca j * rem, ?_⟩
      dsimp only [D]; rw [hgj j, hrem, map_mul, map_mul]
      have hcdK : algebraMap C[X] (RatFunc C) (cd j) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (hcd j)
      field_simp [hcdK]
    choose cq hcq using hnum
    have hpoly_eq : ∀ f : C[X],
        φp (algebraMap C[X] (RatFunc C) f) = algebraMap C[X] (RatFunc C) (f.comp (Polynomial.X ^ p)) := fun f => by
      rw [ratFuncHomOfTrans_algebraMap_poly hx_not]
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp only [map_add, Polynomial.add_comp, h₁, h₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X]
        rw [show algebraMap C (RatFunc C) c = algebraMap C[X] (RatFunc C) (Polynomial.C c) from rfl,
            show (RatFunc.X : RatFunc C) ^ p = algebraMap C[X] (RatFunc C) (Polynomial.X ^ p) by rw [map_pow]; rfl]
    have hsum0 : ∑ j : Fin p, (cq j).comp (Polynomial.X ^ p) * Polynomial.X ^ (j : ℕ) = 0 := by
      apply IsFractionRing.injective C[X] (RatFunc C)
      rw [map_zero, map_sum]
      have hmul := congr_arg (fun z : RatFunc C => φp (algebraMap C[X] (RatFunc C) D) * z)
        (show (∑ j : Fin p, φp (g j) * (RatFunc.X : RatFunc C) ^ (j : ℕ)) = 0 from hg)
      rw [mul_zero, Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, ← hpoly_eq (cq j), ← hcq j, map_mul, mul_assoc]; rfl
    intro j
    have hcq0 : cq j = 0 := by
      ext k
      have hk := congr_arg (fun f : C[X] => f.coeff (p * k + (j : ℕ))) hsum0
      have hsum_coeff : (∑ i : Fin p, (cq i).comp (Polynomial.X ^ p) * Polynomial.X ^ (i : ℕ)).coeff (p * k + (j : ℕ)) =
          ∑ i : Fin p, ((cq i).comp (Polynomial.X ^ p) * Polynomial.X ^ (i : ℕ)).coeff (p * k + (j : ℕ)) :=
        map_sum (Polynomial.lcoeff C (p * k + (j : ℕ))) _ _
      rw [Polynomial.coeff_zero, hsum_coeff] at hk
      have hcoeff_term : ∀ i : Fin p,
          ((cq i).comp (Polynomial.X ^ p) * Polynomial.X ^ (i : ℕ)).coeff (p * k + (j : ℕ)) =
            if i = j then (cq j).coeff k else 0 := fun i => by
        rw [Polynomial.coeff_mul_X_pow']
        by_cases hle : (i : ℕ) ≤ p * k + (j : ℕ)
        · rw [ite_eq_left hle]
          have hcomp_coeff : ∀ (f : C[X]) (m : ℕ),
              (f.comp (Polynomial.X ^ p)).coeff m = if p ∣ m then f.coeff (m / p) else 0 := fun f m => by
            induction f using Polynomial.induction_on' with
            | add f₁ f₂ h₁ h₂ =>
              rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, h₁, h₂]
              split_ifs <;> ring
            | monomial n c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
                Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
                Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
              by_cases hpm : p ∣ m
              · rw [ite_eq_left hpm]
                obtain ⟨q, rfl⟩ := hpm
                rw [Nat.mul_div_cancel_left q hp]
                by_cases hnq : n = q
                · subst hnq; simp [mul_comm p n]
                · have hne : p * n ≠ p * q := fun h => hnq (mul_left_cancel₀ (by omega) h)
                  simp [hnq, hne, eq_comm]
              · rw [ite_eq_right hpm]
                exact ite_eq_right fun h => hpm ⟨n, h⟩
          rw [hcomp_coeff]
          by_cases hij : i = j
          · subst hij
            rw [ite_eq_left rfl, Nat.add_sub_cancel, ite_eq_left (dvd_mul_right p k), Nat.mul_div_cancel_left k hp]
          · rw [ite_eq_right hij]
            have hndvd : ¬ (p ∣ p * k + (j : ℕ) - (i : ℕ)) := by
              intro ⟨q, hq⟩
              have hj := j.2
              have hi := i.2
              have hne_nat : (i : ℕ) ≠ (j : ℕ) := fun h0 => hij (Fin.ext h0)
              by_cases hji : (i : ℕ) ≤ (j : ℕ)
              · have hdvd1 : p ∣ (j : ℕ) - (i : ℕ) := ⟨q - k, by
                  have h1 : p * k + ((j : ℕ) - (i : ℕ)) = p * q := by omega
                  have hkq : k ≤ q := by nlinarith
                  rw [Nat.mul_sub_left_distrib]; omega⟩
                have hle_p := Nat.le_of_dvd (by omega) hdvd1
                omega
              · have hdvd1 : p ∣ (i : ℕ) - (j : ℕ) := ⟨k - q, by
                  have h1 : p * q + ((i : ℕ) - (j : ℕ)) = p * k := by omega
                  have hqk : q ≤ k := by nlinarith
                  rw [Nat.mul_sub_left_distrib]; omega⟩
                have hle_p := Nat.le_of_dvd (by omega) hdvd1
                omega
            exact ite_eq_right hndvd
        · rw [ite_eq_right hle]
          exact (ite_eq_right fun h => hle (by rw [h]; omega)).symm
      simp_rw [hcoeff_term] at hk
      simpa using hk
    have h1 := hcq j
    rw [hcq0, map_zero] at h1
    have hDK : algebraMap C[X] (RatFunc C) D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hD0
    exact (mul_eq_zero.mp h1).resolve_left hDK
  have hsp : ⊤ ≤ Submodule.span (RatFunc C) (Set.range b) := by
    intro r _
    let emb : RatFunc C → Lxp := id
    let rRF : RatFunc C := r
    obtain ⟨a, d, hd, hr_eq⟩ := IsFractionRing.div_surjective (A := C[X]) rRF
    have hpoly_span : ∀ f : C[X], emb (algebraMap C[X] (RatFunc C) f) ∈ Submodule.span (RatFunc C) (Set.range b) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ =>
        have hadd : emb (algebraMap C[X] (RatFunc C) (f₁ + f₂)) =
            emb (algebraMap C[X] (RatFunc C) f₁) + emb (algebraMap C[X] (RatFunc C) f₂) := map_add _ _ _
        rw [hadd]; exact Submodule.add_mem _ h₁ h₂
      | monomial n c =>
        let q := n / p
        let rem := n % p
        have hrem_lt : rem < p := Nat.mod_lt n hp
        have hn_eq : n = p * q + rem := (Nat.div_add_mod n p).symm
        have hpow_eq : emb (algebraMap C[X] (RatFunc C) (Polynomial.monomial n c)) =
            (algebraMap C[X] (RatFunc C) (Polynomial.monomial q c) : RatFunc C) • b ⟨rem, hrem_lt⟩ := by
          change algebraMap C[X] (RatFunc C) (Polynomial.monomial n c) =
            φp (algebraMap C[X] (RatFunc C) (Polynomial.monomial q c)) * (RatFunc.X : RatFunc C) ^ rem
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            ratFuncHomOfTrans_algebraMap_poly hx_not, Polynomial.aeval_monomial, ← pow_mul, mul_assoc,
            ← pow_add, ← hn_eq]
          rfl
        rw [hpow_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨rem, hrem_lt⟩, rfl⟩)
    let S : Subalgebra (RatFunc C) Lxp :=
      { carrier := (Submodule.span (RatFunc C) (Set.range b) : Set Lxp)
        mul_mem' := fun {u v} hu hv => by
          refine Submodule.span_induction (p := fun u _ => u * v ∈ _) ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨i, rfl⟩
            refine Submodule.span_induction (p := fun v _ => b i * v ∈ _) ?_ ?_ ?_ ?_ hv
            · rintro _ ⟨j, rfl⟩
              have hmul_b : b i * b j = emb ((RatFunc.X : RatFunc C) ^ ((i : ℕ) + (j : ℕ))) := by
                change (RatFunc.X : RatFunc C) ^ (i : ℕ) * (RatFunc.X : RatFunc C) ^ (j : ℕ) = _
                rw [← pow_add]; rfl
              rw [hmul_b]
              by_cases hlt : (i : ℕ) + (j : ℕ) < p
              · exact Submodule.subset_span ⟨⟨(i : ℕ) + (j : ℕ), hlt⟩, rfl⟩
              · have hsub : (i : ℕ) + (j : ℕ) = p + ((i : ℕ) + (j : ℕ) - p) := by omega
                have hlt2 : (i : ℕ) + (j : ℕ) - p < p := by omega
                have heq : emb ((RatFunc.X : RatFunc C) ^ ((i : ℕ) + (j : ℕ))) =
                    (RatFunc.X : RatFunc C) • b ⟨(i : ℕ) + (j : ℕ) - p, hlt2⟩ := by
                  change (RatFunc.X : RatFunc C) ^ ((i : ℕ) + (j : ℕ)) =
                    φp (RatFunc.X : RatFunc C) * (RatFunc.X : RatFunc C) ^ ((i : ℕ) + (j : ℕ) - p)
                  rw [ratFuncHomOfTrans_X hx_not, ← pow_add, ← hsub]
                rw [heq]
                exact Submodule.smul_mem _ (RatFunc.X : RatFunc C)
                  (Submodule.subset_span ⟨⟨(i : ℕ) + (j : ℕ) - p, hlt2⟩, rfl⟩)
            · simp
            · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
            · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
          · simp
          · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
        one_mem' := Submodule.subset_span ⟨⟨0, hp⟩, by change (RatFunc.X : RatFunc C) ^ 0 = 1; exact pow_zero _⟩
        add_mem' := fun hu hv => Submodule.add_mem _ hu hv
        zero_mem' := Submodule.zero_mem _
        algebraMap_mem' := fun c => by
          rw [show algebraMap (RatFunc C) Lxp c = c • (1 : Lxp) by rw [Algebra.smul_def, mul_one]]
          exact Submodule.smul_mem _ c
            (Submodule.subset_span ⟨⟨0, hp⟩, by change (RatFunc.X : RatFunc C) ^ 0 = 1; exact pow_zero _⟩) }
    have : FiniteDimensional (RatFunc C) S := by
      refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨Set.range fun j : Fin p =>
        (⟨b j, Submodule.subset_span ⟨j, rfl⟩⟩ : S), Set.finite_range _, ?_⟩)
      rw [eq_top_iff]; rintro ⟨z, hz⟩ _
      refine Submodule.span_induction (p := fun w (hw : w ∈ _) => (⟨w, hw⟩ : S) ∈ _) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
      · exact Submodule.zero_mem _
      · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
      · intro c u hu hmem; exact Submodule.smul_mem _ c hmem
    let dL : Lxp := emb (algebraMap C[X] (RatFunc C) d)
    have hd_S : dL ∈ S := hpoly_span d
    have hd_inv_S : dL⁻¹ ∈ S := by
      have hdK : dL ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (nonZeroDivisors.ne_zero hd)
      have hfin_alg : Algebra.IsIntegral (RatFunc C) S := Algebra.IsIntegral.of_finite (RatFunc C) S
      let : Field S := ((Algebra.IsIntegral.isField_iff_isField (R := RatFunc C) (S := S)
        (algebraMap (RatFunc C) S).injective).mp (Field.toIsField (RatFunc C))).toField
      have hu : IsUnit (⟨dL, hd_S⟩ : S) :=
        isUnit_iff_ne_zero.mpr fun h0 => hdK (congr_arg Subtype.val h0)
      obtain ⟨u, hu'⟩ := hu
      have h1 : dL * (u⁻¹ : Sˣ).1.1 = 1 :=
        congr_arg Subtype.val (show (⟨dL, hd_S⟩ : S) * (u⁻¹ : Sˣ).1 = 1 by
          rw [← hu']; exact Units.mul_inv u)
      have heq : dL⁻¹ = (u⁻¹ : Sˣ).1.1 :=
        mul_left_cancel₀ hdK (by rw [mul_inv_cancel₀ hdK, h1])
      exact heq ▸ (u⁻¹ : Sˣ).1.2
    have hr_mul : r = emb (algebraMap C[X] (RatFunc C) a) * dL⁻¹ := by
      change rRF = algebraMap C[X] (RatFunc C) a * (algebraMap C[X] (RatFunc C) d)⁻¹
      rw [← div_eq_mul_inv, hr_eq]
    rw [hr_mul]
    exact S.mul_mem (hpoly_span a) hd_inv_S
  let B : Module.Basis (Fin p) (RatFunc C) Lxp := Module.Basis.mk hli hsp
  exact ⟨Module.Finite.of_basis B, by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]⟩

omit [IsAlgClosed C] in
private lemma place_ord_pow
    [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra C[X] L] [IsScalarTower C[X] (RatFunc C) L] [IsScalarTower C C[X] L]
    [Algebra (CurveRR7000.InftyRing C) L] [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
    [IsScalarTower C (CurveRR7000.InftyRing C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    (v : CurveRR7000.Place C L) {y : L} (hy0 : y ≠ 0) :
    ∀ k : ℕ, CurveRR7000.Place.ord C L v (y ^ k) = (k : ℤ) * CurveRR7000.Place.ord C L v y
  | 0 => by simp [CurveRR7000.Place.ord_one]
  | m + 1 => by
    rw [pow_succ, CurveRR7000.Place.ord_mul C L v (pow_ne_zero m hy0) hy0, place_ord_pow v hy0 m]
    push_cast; ring

private lemma finrank_LxOf_pow {y z : L} {p : ℕ} (hp : 0 < p) (hyp : y ^ p = z)
    (hy : y ∉ Set.range (algebraMap C L)) (hz : z ∉ Set.range (algebraMap C L))
    (hfin_y : FiniteDimensional (RatFunc C) (LxOf hy)) :
    FiniteDimensional (RatFunc C) (LxOf hz) ∧
      Module.finrank (RatFunc C) (LxOf hz) = p * Module.finrank (RatFunc C) (LxOf hy) := by
  let hxp_not := ratFunc_X_pow_notMem_range (C := C) hp
  let φz := ratFuncHomOfTrans hz
  let φy := ratFuncHomOfTrans hy
  let φp := ratFuncHomOfTrans hxp_not
  have hcomp_zy : φy.comp φp = φz := by
    refine AlgHom.ext fun r => ?_
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) r
    change φy (φp (algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) b)) =
      φz (algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) b)
    have hpoly : ∀ f : C[X], φy (φp (algebraMap C[X] (RatFunc C) f)) = φz (algebraMap C[X] (RatFunc C) f) := by
      intro f
      rw [ratFuncHomOfTrans_algebraMap_poly hxp_not, ratFuncHomOfTrans_algebraMap_poly hz]
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
          φy.commutes, map_pow, ratFuncHomOfTrans_X hy, hyp]
    rw [map_div₀, map_div₀, map_div₀, hpoly a, hpoly b]
  obtain ⟨hfin_p, hrank_p⟩ := finrank_ratFunc_pow_self (C := C) p hp
  let Lxp := LxOf hxp_not
  let : Algebra Lxp (LxOf hz) := φy.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc C) Lxp (LxOf hz) :=
    IsScalarTower.of_algebraMap_eq fun r => (AlgHom.congr_fun hcomp_zy r).symm
  have : FiniteDimensional Lxp (LxOf hz) := hfin_y
  have hfin_z : FiniteDimensional (RatFunc C) (LxOf hz) := Module.Finite.trans Lxp (LxOf hz)
  have hrank_mul := Module.finrank_mul_finrank (RatFunc C) Lxp (LxOf hz)
  refine ⟨hfin_z, ?_⟩
  rw [← hrank_mul, hrank_p]
  rfl

private lemma curve_poleDeg_pos
    [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra C[X] L] [IsScalarTower C[X] (RatFunc C) L] [IsScalarTower C C[X] L]
    [Algebra (CurveRR7000.InftyRing C) L] [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
    [IsScalarTower C (CurveRR7000.InftyRing C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    {z : L} (hz : z ∉ Set.range (algebraMap C L)) :
    0 < ∑ v ∈ (CurveRR7000.principalDiv C L z).support,
      max 0 (-CurveRR7000.Place.ord C L v z) := by
  classical
  have hz0 : z ≠ 0 := fun h0 => hz ⟨0, by rw [map_zero, h0]⟩
  have hnn : 0 ≤ ∑ v ∈ (CurveRR7000.principalDiv C L z).support,
      max 0 (-CurveRR7000.Place.ord C L v z) :=
    Finset.sum_nonneg fun _ _ => le_max_left 0 _
  by_contra hle; push Not at hle
  have hzero : ∑ v ∈ (CurveRR7000.principalDiv C L z).support,
      max 0 (-CurveRR7000.Place.ord C L v z) = 0 := le_antisymm hle hnn
  have hord_ge0 : ∀ v : CurveRR7000.Place C L, 0 ≤ CurveRR7000.Place.ord C L v z := by
    intro v
    by_cases hv : v ∈ (CurveRR7000.principalDiv C L z).support
    · have hle0 : max 0 (-CurveRR7000.Place.ord C L v z) ≤ 0 := by
        have h1 := Finset.single_le_sum (f := fun w => max 0 (-CurveRR7000.Place.ord C L w z))
          (fun _ _ => le_max_left 0 _) hv
        omega
      have := le_trans (le_max_right 0 (-CurveRR7000.Place.ord C L v z)) hle0
      omega
    · have h0 := Finsupp.notMem_support_iff.mp hv
      rw [CurveRR7000.principalDiv_apply C L hz0] at h0; omega
  have hinf_nonempty : Nonempty (IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_inf C L)) := by
    have hdeg := CurveRR7000.deg_poleDivX C L
    have hpos : 0 < (Module.finrank (RatFunc C) L : ℤ) := Nat.cast_pos.mpr Module.finrank_pos
    have hne : (CurveRR7000.poleDivX C L).support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      unfold CurveRR7000.Divisor.deg at hdeg
      rw [Finsupp.sum, hemp, Finset.sum_empty] at hdeg; omega
    obtain ⟨P, hP⟩ := hne
    cases P with
    | inl v => exact absurd (CurveRR7000.poleDivX_inl C L v) (Finsupp.mem_support_iff.mp hP)
    | inr w => exact ⟨w⟩
  obtain ⟨w₀⟩ := hinf_nonempty
  have hz_le1 : w₀.valuation L z ≤ 1 := by
    have h1 := (CurveRR7000.Place.val_le_exp_iff C L (Sum.inr w₀) hz0 0).mpr (by simpa using hord_ge0 (Sum.inr w₀))
    simpa [CurveRR7000.Place.val] using h1
  have hdeg1 : Module.finrank C (CurveRR7000.O_inf C L ⧸ w₀.asIdeal) = 1 :=
    CurveRR7000.Place.deg_eq_one_of_isAlgClosed C L (Sum.inr w₀)
  have hsurj_w : Function.Surjective (algebraMap C (CurveRR7000.O_inf C L ⧸ w₀.asIdeal)) := by
    let : Field (CurveRR7000.O_inf C L ⧸ w₀.asIdeal) := Ideal.Quotient.field w₀.asIdeal
    have : FiniteDimensional C (CurveRR7000.O_inf C L ⧸ w₀.asIdeal) :=
      Module.finite_of_finrank_pos (by omega)
    have hinj : Function.Injective (Algebra.linearMap C (CurveRR7000.O_inf C L ⧸ w₀.asIdeal)) :=
      (algebraMap C (CurveRR7000.O_inf C L ⧸ w₀.asIdeal)).injective
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_self, hdeg1])).mp hinj
  have hloc_surj : ∃ a b : CurveRR7000.O_inf C L, b ∉ w₀.asIdeal ∧
      z = algebraMap (CurveRR7000.O_inf C L) L a / algebraMap (CurveRR7000.O_inf C L) L b := by
    obtain ⟨a₀, b₀, hb₀, hab⟩ := IsFractionRing.div_surjective (A := CurveRR7000.O_inf C L) z
    have hb₀_ne : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀
    have hba : w₀.intValuation a₀ ≤ w₀.intValuation b₀ := by
      have h1 : w₀.valuation L (algebraMap (CurveRR7000.O_inf C L) L a₀ /
          algebraMap (CurveRR7000.O_inf C L) L b₀) ≤ 1 := by rwa [hab]
      rw [map_div₀, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at h1
      exact (div_le_one₀ (WithZero.pos_iff_ne_zero.mpr (w₀.intValuation_ne_zero' ⟨b₀, hb₀⟩))).mp h1
    let Lw := Localization.AtPrime w₀.asIdeal
    let φLw : Lw →+* L := IsLocalization.lift (M := w₀.asIdeal.primeCompl)
      (g := algebraMap (CurveRR7000.O_inf C L) L)
      (fun s => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective (CurveRR7000.O_inf C L) L)).mpr
        (nonZeroDivisors.ne_zero (w₀.asIdeal.primeCompl_le_nonZeroDivisors s.2))))
    have hφLw : ∀ r : CurveRR7000.O_inf C L,
        φLw (algebraMap (CurveRR7000.O_inf C L) Lw r) = algebraMap (CurveRR7000.O_inf C L) L r :=
      fun r => IsLocalization.lift_eq _ r
    have : IsDiscreteValuationRing Lw := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (CurveRR7000.O_inf C L) w₀.ne_bot Lw
    have ha_dvd : (algebraMap (CurveRR7000.O_inf C L) Lw b₀) ∣ (algebraMap (CurveRR7000.O_inf C L) Lw a₀) := by
      rw [← Ideal.span_singleton_le_span_singleton]
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Lw
      have hbL0 : algebraMap (CurveRR7000.O_inf C L) Lw b₀ ≠ 0 :=
        (map_ne_zero_iff _ (IsLocalization.injective Lw w₀.asIdeal.primeCompl_le_nonZeroDivisors)).mpr hb₀_ne
      rcases eq_or_ne a₀ 0 with rfl | ha₀_ne
      · simp
      have haL0 : algebraMap (CurveRR7000.O_inf C L) Lw a₀ ≠ 0 :=
        (map_ne_zero_iff _ (IsLocalization.injective Lw w₀.asIdeal.primeCompl_le_nonZeroDivisors)).mpr ha₀_ne
      obtain ⟨na, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible haL0 hϖ
      obtain ⟨nb, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hbL0 hϖ
      have hle_n : nb ≤ na := by
        by_contra hlt; push Not at hlt
        have hmul_b : algebraMap (CurveRR7000.O_inf C L) Lw b₀ =
            (ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) * algebraMap (CurveRR7000.O_inf C L) Lw a₀ := by
          rw [hua, hub]
          have hpow : ϖ ^ (nb - na) * ϖ ^ na = ϖ ^ nb := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          calc (ub : Lw) * ϖ ^ nb = (ub : Lw) * (1 * (ϖ ^ (nb - na) * ϖ ^ na)) := by rw [one_mul, hpow]
            _ = (ub : Lw) * ((ua⁻¹ : Lwˣ) * (ua : Lw) * (ϖ ^ (nb - na) * ϖ ^ na)) := by simp
            _ = (ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) * ((ua : Lw) * ϖ ^ na) := by rw [Units.val_mul]; ring
        have hϖ_m : ϖ ∈ maximalIdeal Lw := (IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit
        have hmem_m : (ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) ∈ maximalIdeal Lw :=
          (maximalIdeal Lw).mul_mem_left _ (Ideal.pow_mem_of_mem (maximalIdeal Lw) hϖ_m (nb - na) (by omega))
        rw [← Localization.AtPrime.map_eq_maximalIdeal] at hmem_m
        obtain ⟨⟨⟨r, hr⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff w₀.asIdeal.primeCompl Lw).mp hmem_m
        have hEqL : algebraMap (CurveRR7000.O_inf C L) L b₀ * algebraMap (CurveRR7000.O_inf C L) L s.1 =
            algebraMap (CurveRR7000.O_inf C L) L r * algebraMap (CurveRR7000.O_inf C L) L a₀ := by
          have hLw : algebraMap (CurveRR7000.O_inf C L) Lw b₀ * algebraMap (CurveRR7000.O_inf C L) Lw s.1 =
              algebraMap (CurveRR7000.O_inf C L) Lw r * algebraMap (CurveRR7000.O_inf C L) Lw a₀ := by
            calc _ = ((ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) * algebraMap (CurveRR7000.O_inf C L) Lw s.1) *
                  algebraMap (CurveRR7000.O_inf C L) Lw a₀ := by rw [hmul_b]; ring
              _ = algebraMap (CurveRR7000.O_inf C L) Lw r * algebraMap (CurveRR7000.O_inf C L) Lw a₀ := by rw [hs]
          have := congr_arg φLw hLw
          simpa only [map_mul, hφLw] using this
        have hv := congr_arg (w₀.valuation L) hEqL
        simp only [map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hv
        have hs1 : w₀.intValuation s.1 = 1 := w₀.intValuation_eq_one_iff.mpr s.2
        have hr_lt : w₀.intValuation r < 1 := (w₀.intValuation_lt_one_iff_mem r).mpr hr
        rw [hs1, mul_one] at hv
        have hlt2 : w₀.intValuation r * w₀.intValuation a₀ < w₀.intValuation b₀ := by
          rcases eq_or_ne (w₀.intValuation r) 0 with hr0 | hr0
          · rw [hr0, zero_mul]; exact WithZero.pos_iff_ne_zero.mpr (w₀.intValuation_ne_zero' ⟨b₀, hb₀⟩)
          · have ha0_v : w₀.intValuation a₀ ≠ 0 := w₀.intValuation_ne_zero' ⟨a₀, mem_nonZeroDivisors_of_ne_zero ha₀_ne⟩
            have hb0_v : w₀.intValuation b₀ ≠ 0 := w₀.intValuation_ne_zero' ⟨b₀, hb₀⟩
            obtain ⟨kr, hkr⟩ := WithZero.ne_zero_iff_exists.mp hr0
            obtain ⟨ka, hka⟩ := WithZero.ne_zero_iff_exists.mp ha0_v
            obtain ⟨kb, hkb⟩ := WithZero.ne_zero_iff_exists.mp hb0_v
            have hkr_e : w₀.intValuation r = WithZero.exp (Multiplicative.toAdd kr) := hkr.symm
            have hka_e : w₀.intValuation a₀ = WithZero.exp (Multiplicative.toAdd ka) := hka.symm
            have hkb_e : w₀.intValuation b₀ = WithZero.exp (Multiplicative.toAdd kb) := hkb.symm
            rw [hkr_e, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hr_lt
            rw [hka_e, hkb_e, WithZero.exp_le_exp] at hba
            rw [hkr_e, hka_e, hkb_e, ← WithZero.exp_add, WithZero.exp_lt_exp]
            omega
        rw [← hv] at hlt2
        exact lt_irrefl _ hlt2
      refine Ideal.span_singleton_le_span_singleton.mpr ⟨(ua * ub⁻¹ : Lwˣ).1 * ϖ ^ (na - nb), ?_⟩
      rw [hua, hub]
      have hpow : ϖ ^ nb * ϖ ^ (na - nb) = ϖ ^ na := by rw [← pow_add, Nat.add_sub_cancel' hle_n]
      calc (ua : Lw) * ϖ ^ na = (ua : Lw) * (1 * (ϖ ^ nb * ϖ ^ (na - nb))) := by rw [one_mul, hpow]
        _ = (ua : Lw) * ((ub⁻¹ : Lwˣ) * (ub : Lw) * (ϖ ^ nb * ϖ ^ (na - nb))) := by simp
        _ = (ub : Lw) * ϖ ^ nb * ((ua * ub⁻¹ : Lwˣ).1 * ϖ ^ (na - nb)) := by rw [Units.val_mul]; ring
    obtain ⟨q, hq⟩ := ha_dvd
    obtain ⟨⟨a, s⟩, hqs⟩ := IsLocalization.surj w₀.asIdeal.primeCompl q
    refine ⟨a, s.1, s.2, ?_⟩
    have hLw_eq : algebraMap (CurveRR7000.O_inf C L) Lw a₀ * algebraMap (CurveRR7000.O_inf C L) Lw s.1 =
        algebraMap (CurveRR7000.O_inf C L) Lw b₀ * algebraMap (CurveRR7000.O_inf C L) Lw a := by
      rw [hq, mul_assoc, hqs]
    have hL_eq : algebraMap (CurveRR7000.O_inf C L) L a₀ * algebraMap (CurveRR7000.O_inf C L) L s.1 =
        algebraMap (CurveRR7000.O_inf C L) L b₀ * algebraMap (CurveRR7000.O_inf C L) L a := by
      have := congr_arg φLw hLw_eq
      simpa only [map_mul, hφLw] using this
    have hb0L : algebraMap (CurveRR7000.O_inf C L) L b₀ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (CurveRR7000.O_inf C L) L)).mpr hb₀_ne
    have hs0L : algebraMap (CurveRR7000.O_inf C L) L s.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (CurveRR7000.O_inf C L) L)).mpr
        (fun h0 => s.2 (by rw [h0]; exact w₀.asIdeal.zero_mem))
    rw [← hab, div_eq_div_iff hb0L hs0L]; rw [hL_eq]; ring
  obtain ⟨a, b, hb_not, hz_ab⟩ := hloc_surj
  let : Field (CurveRR7000.O_inf C L ⧸ w₀.asIdeal) := Ideal.Quotient.field w₀.asIdeal
  have hb_q0 : Ideal.Quotient.mk w₀.asIdeal b ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hb_not
  obtain ⟨c, hc⟩ := hsurj_w (Ideal.Quotient.mk w₀.asIdeal a / Ideal.Quotient.mk w₀.asIdeal b)
  have hzc0 : z - algebraMap C L c ≠ 0 := fun h0 => hz ⟨c, (sub_eq_zero.mp h0).symm⟩
  have hzc_ge0 : ∀ v : CurveRR7000.Place C L, 0 ≤ CurveRR7000.Place.ord C L v (z - algebraMap C L c) := by
    intro v
    have hz_le : CurveRR7000.Place.val C L v z ≤ 1 := by
      have := (CurveRR7000.Place.val_le_exp_iff C L v hz0 0).mpr (by simpa using hord_ge0 v)
      simpa using this
    have hc_le : CurveRR7000.Place.val C L v (algebraMap C L c) ≤ 1 := by
      cases v with
      | inl v₀ =>
        change v₀.valuation L (algebraMap C L c) ≤ 1
        rw [IsScalarTower.algebraMap_apply C (CurveRR7000.O_fin C L) L]; exact v₀.valuation_le_one _
      | inr w =>
        change w.valuation L (algebraMap C L c) ≤ 1
        rw [IsScalarTower.algebraMap_apply C (CurveRR7000.O_inf C L) L]; exact w.valuation_le_one _
    have hsub_le : CurveRR7000.Place.val C L v (z - algebraMap C L c) ≤ 1 :=
      (Valuation.map_sub _ _ _).trans (max_le hz_le hc_le)
    have := (CurveRR7000.Place.val_le_exp_iff C L v hzc0 0).mp (by simpa using hsub_le)
    omega
  have hzc_pos_w₀ : 0 < CurveRR7000.Place.ord C L (Sum.inr w₀) (z - algebraMap C L c) := by
    have hmem : a - algebraMap C (CurveRR7000.O_inf C L) c * b ∈ w₀.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
      change Ideal.Quotient.mk w₀.asIdeal a - algebraMap C (CurveRR7000.O_inf C L ⧸ w₀.asIdeal) c *
        Ideal.Quotient.mk w₀.asIdeal b = 0
      rw [hc, div_mul_cancel₀ _ hb_q0, sub_self]
    have hval_lt : w₀.valuation L (z - algebraMap C L c) < 1 := by
      have hb0L : algebraMap (CurveRR7000.O_inf C L) L b ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (CurveRR7000.O_inf C L) L)).mpr
          (fun h0 => hb_not (by rw [h0]; exact w₀.asIdeal.zero_mem))
      have heq : z - algebraMap C L c =
          algebraMap (CurveRR7000.O_inf C L) L (a - algebraMap C (CurveRR7000.O_inf C L) c * b) /
            algebraMap (CurveRR7000.O_inf C L) L b := by
        rw [hz_ab, map_sub, map_mul, ← IsScalarTower.algebraMap_apply C (CurveRR7000.O_inf C L) L]
        field_simp [hb0L]
      rw [heq, map_div₀, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        w₀.intValuation_eq_one_iff.mpr hb_not, div_one]
      exact (w₀.intValuation_lt_one_iff_mem _).mpr hmem
    have hne1 : CurveRR7000.Place.ord C L (Sum.inr w₀) (z - algebraMap C L c) ≠ 0 := by
      intro h0
      have := CurveRR7000.Place.val_eq_exp_neg_ord C L (Sum.inr w₀) hzc0
      rw [h0, neg_zero, WithZero.exp_zero] at this
      exact ne_of_lt hval_lt this
    have := hzc_ge0 (Sum.inr w₀)
    omega
  have hdeg0 := CurveRR7000.deg_principalDiv C L hzc0
  unfold CurveRR7000.Divisor.deg at hdeg0
  rw [Finsupp.sum] at hdeg0
  have hw₀_supp : Sum.inr w₀ ∈ (CurveRR7000.principalDiv C L (z - algebraMap C L c)).support :=
    Finsupp.mem_support_iff.mpr (by rw [CurveRR7000.principalDiv_apply C L hzc0]; omega)
  have hge_single : CurveRR7000.Place.ord C L (Sum.inr w₀) (z - algebraMap C L c) ≤
      ∑ v ∈ (CurveRR7000.principalDiv C L (z - algebraMap C L c)).support,
        CurveRR7000.principalDiv C L (z - algebraMap C L c) v * (CurveRR7000.Place.deg C L v : ℤ) := by
    have h1 := Finset.single_le_sum (f := fun v =>
        CurveRR7000.principalDiv C L (z - algebraMap C L c) v * (CurveRR7000.Place.deg C L v : ℤ))
      (fun v _ => by
        rw [CurveRR7000.principalDiv_apply C L hzc0]
        exact mul_nonneg (hzc_ge0 v) (Nat.cast_nonneg _)) hw₀_supp
    rw [CurveRR7000.principalDiv_apply C L hzc0,
      CurveRR7000.Place.deg_eq_one_of_isAlgClosed C L (Sum.inr w₀), Nat.cast_one, mul_one] at h1
    exact h1
  omega

/-- **Universal Curve Pole Degree = Field Extension Degree (All Characteristics, Separable or Inseparable)**:
For any 1D algebraic function field `L / C` (`[IsAlgClosed C]`) with a separating curve structure
`RatFunc C → L`, and ANY non-constant `x ∈ L \ C`, `LxOf hx` is finite over `RatFunc C` and
the degree of the pole divisor of `x` equals `[LxOf hx : RatFunc C]`! -/
theorem curve_poleDeg_eq_finrank
    [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra C[X] L] [IsScalarTower C[X] (RatFunc C) L] [IsScalarTower C C[X] L]
    [Algebra (CurveRR7000.InftyRing C) L] [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
    [IsScalarTower C (CurveRR7000.InftyRing C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    {x : L} (hx : x ∉ Set.range (algebraMap C L)) :
    FiniteDimensional (RatFunc C) (LxOf hx) ∧
    ∑ v ∈ (CurveRR7000.principalDiv C L x).support,
      max 0 (-CurveRR7000.Place.ord C L v x) =
        (Module.finrank (RatFunc C) (LxOf hx) : ℤ) := by
  classical
  let poleDeg : L → ℤ := fun z =>
    ∑ v ∈ (CurveRR7000.principalDiv C L z).support, max 0 (-CurveRR7000.Place.ord C L v z)
  have hpoleDeg_pos : ∀ z : L, z ∉ Set.range (algebraMap C L) → 0 < poleDeg z :=
    fun _ hz => curve_poleDeg_pos hz
  suffices ∀ n : ℕ, ∀ z : L, (hz : z ∉ Set.range (algebraMap C L)) → (poleDeg z).toNat ≤ n →
      FiniteDimensional (RatFunc C) (LxOf hz) ∧ poleDeg z = (Module.finrank (RatFunc C) (LxOf hz) : ℤ) from
    this (poleDeg x).toNat x hx le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hle
    let Dt := extDerivation (C := C) (E := RatFunc C) (L := L) (derRatFuncX C)
    by_cases hDz : Dt z ≠ 0
    · obtain ⟨hfin_z, hsep_z⟩ := curve_finite_and_separable_of_der_ne_zero hz hDz
      exact ⟨hfin_z, curve_poleDeg_of_separable hz⟩
    · push Not at hDz
      obtain ⟨p, hp_pr, hcp, y, hyp⟩ := exists_pth_root_of_der_eq_zero hz hDz
      have hy_not : y ∉ Set.range (algebraMap C L) := by
        rintro ⟨c, rfl⟩; exact hz ⟨c ^ p, by rw [map_pow, hyp]⟩
      have hord_pow : ∀ v : CurveRR7000.Place C L,
          CurveRR7000.Place.ord C L v z = (p : ℤ) * CurveRR7000.Place.ord C L v y := by
        intro v
        have hy0 : y ≠ 0 := fun h0 => hy_not ⟨0, by rw [map_zero, h0]⟩
        rw [← hyp]
        exact place_ord_pow v hy0 p
      have hpole_mul : poleDeg z = (p : ℤ) * poleDeg y := by
        have hy0 : y ≠ 0 := fun h0 => hy_not ⟨0, by rw [map_zero, h0]⟩
        have hz0 : z ≠ 0 := fun h0 => hz ⟨0, by rw [map_zero, h0]⟩
        have hsupp_eq : (CurveRR7000.principalDiv C L z).support = (CurveRR7000.principalDiv C L y).support := by
          ext v
          simp only [Finsupp.mem_support_iff, CurveRR7000.principalDiv_apply C L hz0,
            CurveRR7000.principalDiv_apply C L hy0, hord_pow v]
          constructor <;> intro h h0
          · exact h (by rw [h0, mul_zero])
          · exact h ((mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hp_pr.ne_zero))
        dsimp only [poleDeg]
        rw [hsupp_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hord_pow v]
        set m : ℤ := CurveRR7000.Place.ord C L v y
        have hp_nn : (0 : ℤ) ≤ p := Nat.cast_nonneg p
        by_cases hneg : m ≤ 0
        · have hm1 : 0 ≤ -(p * m) := by nlinarith
          have hm2 : 0 ≤ -m := by omega
          rw [max_eq_right hm1, max_eq_right hm2]; ring
        · have hm1 : -(p * m) ≤ 0 := by nlinarith
          have hm2 : -m ≤ 0 := by omega
          rw [max_eq_left hm1, max_eq_left hm2, mul_zero]
      have hy_pos : 0 < poleDeg y := hpoleDeg_pos y hy_not
      have hp2 : 2 ≤ p := hp_pr.two_le
      have hlt_n : (poleDeg y).toNat < n := by
        have h1 : (poleDeg z).toNat = p * (poleDeg y).toNat := by
          have hcast : ((p * (poleDeg y).toNat : ℕ) : ℤ) = poleDeg z := by
            rw [Nat.cast_mul, Int.toNat_of_nonneg hy_pos.le, ← hpole_mul]
          omega
        have hy_toNat_pos : 0 < (poleDeg y).toNat := by omega
        nlinarith
      obtain ⟨hfin_y, hdeg_y⟩ := ih (poleDeg y).toNat hlt_n y hy_not le_rfl
      obtain ⟨hfin_z, hrank_z⟩ := finrank_LxOf_pow hp_pr.pos hyp hy_not hz hfin_y
      refine ⟨hfin_z, ?_⟩
      calc poleDeg z = (p : ℤ) * poleDeg y := hpole_mul
        _ = (p : ℤ) * (Module.finrank (RatFunc C) (LxOf hy_not) : ℤ) := congrArg ((p : ℤ) * ·) hdeg_y
        _ = ((p * Module.finrank (RatFunc C) (LxOf hy_not) : ℕ) : ℤ) := (Nat.cast_mul p _).symm
        _ = (Module.finrank (RatFunc C) (LxOf hz) : ℤ) := congrArg Nat.cast hrank_z.symm

end CurvePoleDegree

/-! ## Section 3: Basepoint-Free Pencils on Smooth Projective Surfaces -/

section BasepointFreePencils

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- A rational function `f ∈ K` is **basepoint-free** on `S` if at every closed point `P` of `S`,
either `f ∈ P.1` or `f⁻¹ ∈ P.1` (equivalently `f` defines a morphism `S → P¹`). -/
def NoBasePt (S : SmoothProjSurface C K) (f : K) : Prop :=
  ∀ P : S.toProjModel.ClosedPt, f ∈ P.1 ∨ f⁻¹ ∈ P.1

/-- Any smooth projective surface `S` dominating `normCover Y` over a smooth surface `Y`
dominating `P¹ × P¹` has BOTH `X0` and `z0` basepoint-free! -/
lemma noBasePt_X0_and_z0_of_dominates_normCover
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
    {Y : SmoothProjSurface C (K0Field C)}
    (hdomY : Dominates Y.toProjModel (P1xP1 C).toProjModel)
    {S : SmoothProjSurface C K}
    (hdomS : Dominates S.toProjModel (normCover (K := K) Y)) :
    NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)) ∧
    NoBasePt S (algebraMap (K0Field C) K (K0Field.z0 C)) := by
  have hP0_mem : ∀ P₀ : (P1xP1 C).toProjModel.ClosedPt,
      (K0Field.X0 C ∈ P₀.1 ∨ (K0Field.X0 C)⁻¹ ∈ P₀.1) ∧
      (K0Field.z0 C ∈ P₀.1 ∨ (K0Field.z0 C)⁻¹ ∈ P₀.1) := by
    intro P₀
    obtain ⟨j, mj, hmj, hPj⟩ := P₀.2
    have hAj : (P1xP1 C).affineChart j ≤ P₀.1 :=
      hPj.symm ▸ @le_locSubalgebra C (K0Field C) _ _ _ ((P1xP1 C).affineChart j) mj hmj.isPrime
    have hX0 := K0Field.X0_ne_zero C
    have hz0 := K0Field.z0_ne_zero C
    fin_cases j
    · refine ⟨Or.inl (hAj ?_), Or.inl (hAj ?_)⟩
      · have h := (P1xP1 C).ratio_mem_affineChart 1 0
        have heq : (P1xP1 C).coords 1 / (P1xP1 C).coords 0 = K0Field.X0 C := by
          change K0Field.X0 C / 1 = K0Field.X0 C; ring
        exact heq ▸ h
      · have h := (P1xP1 C).ratio_mem_affineChart 2 0
        have heq : (P1xP1 C).coords 2 / (P1xP1 C).coords 0 = K0Field.z0 C := by
          change K0Field.z0 C / 1 = K0Field.z0 C; ring
        exact heq ▸ h
    · refine ⟨Or.inr (hAj ?_), Or.inl (hAj ?_)⟩
      · have h := (P1xP1 C).ratio_mem_affineChart 0 1
        have heq : (P1xP1 C).coords 0 / (P1xP1 C).coords 1 = (K0Field.X0 C)⁻¹ := by
          change 1 / K0Field.X0 C = (K0Field.X0 C)⁻¹; exact one_div _
        exact heq ▸ h
      · have h := (P1xP1 C).ratio_mem_affineChart 3 1
        have heq : (P1xP1 C).coords 3 / (P1xP1 C).coords 1 = K0Field.z0 C := by
          change K0Field.X0 C * K0Field.z0 C / K0Field.X0 C = K0Field.z0 C; field_simp [hX0]
        exact heq ▸ h
    · refine ⟨Or.inl (hAj ?_), Or.inr (hAj ?_)⟩
      · have h := (P1xP1 C).ratio_mem_affineChart 3 2
        have heq : (P1xP1 C).coords 3 / (P1xP1 C).coords 2 = K0Field.X0 C := by
          change K0Field.X0 C * K0Field.z0 C / K0Field.z0 C = K0Field.X0 C; field_simp [hz0]
        exact heq ▸ h
      · have h := (P1xP1 C).ratio_mem_affineChart 0 2
        have heq : (P1xP1 C).coords 0 / (P1xP1 C).coords 2 = (K0Field.z0 C)⁻¹ := by
          change 1 / K0Field.z0 C = (K0Field.z0 C)⁻¹; exact one_div _
        exact heq ▸ h
    · refine ⟨Or.inr (hAj ?_), Or.inr (hAj ?_)⟩
      · have h := (P1xP1 C).ratio_mem_affineChart 2 3
        have heq : (P1xP1 C).coords 2 / (P1xP1 C).coords 3 = (K0Field.X0 C)⁻¹ := by
          change K0Field.z0 C / (K0Field.X0 C * K0Field.z0 C) = (K0Field.X0 C)⁻¹; field_simp [hX0, hz0]
        exact heq ▸ h
      · have h := (P1xP1 C).ratio_mem_affineChart 1 3
        have heq : (P1xP1 C).coords 1 / (P1xP1 C).coords 3 = (K0Field.z0 C)⁻¹ := by
          change K0Field.X0 C / (K0Field.X0 C * K0Field.z0 C) = (K0Field.z0 C)⁻¹; field_simp [hX0, hz0]
        exact heq ▸ h
  have hlift : ∀ P : S.toProjModel.ClosedPt, ∃ P₀ : (P1xP1 C).toProjModel.ClosedPt,
      ∀ x ∈ P₀.1, algebraMap (K0Field C) K x ∈ P.1 := fun P => by
    let Q := mapClosedPt hdomS P
    have hQP : Q.1 ≤ P.1 := mapClosedPt_le hdomS P
    obtain ⟨PY, hPYQ, _⟩ := normCover_exists_unique_base_pt Y Q
    let P₀ := mapClosedPt hdomY PY
    have hP₀Y : P₀.1 ≤ PY.1 := mapClosedPt_le hdomY PY
    exact ⟨P₀, fun x hx => hQP (hPYQ.1 x (hP₀Y hx))⟩
  constructor <;> intro P
  · obtain ⟨P₀, hP₀⟩ := hlift P
    rcases (hP0_mem P₀).1 with h | h
    · exact Or.inl (hP₀ _ h)
    · exact Or.inr (by rw [← map_inv₀]; exact hP₀ _ h)
  · obtain ⟨P₀, hP₀⟩ := hlift P
    rcases (hP0_mem P₀).2 with h | h
    · exact Or.inl (hP₀ _ h)
    · exact Or.inr (by rw [← map_inv₀]; exact hP₀ _ h)

/-- Pole divisor `(f)_∞` of a nonzero rational function `f ∈ K` on `S`. -/
noncomputable def poleDiv (S : SmoothProjSurface C K) (f : K) : S.Div :=
  open scoped Classical in
  Finsupp.onFinset (S.principalDiv f).support (fun D => max 0 (-S.ordVal D f))
    (fun D h => by
      by_cases hf0 : f = 0
      · subst hf0; simp [SmoothProjSurface.ordVal, dvrOrd_zero] at h
      · rw [Finsupp.mem_support_iff, S.principalDiv_apply hf0]
        intro h0; exact h (by simp [h0]))

/-- Zero divisor `(f)_0` of a nonzero rational function `f ∈ K` on `S`. -/
noncomputable def zeroDiv (S : SmoothProjSurface C K) (f : K) : S.Div :=
  open scoped Classical in
  Finsupp.onFinset (S.principalDiv f).support (fun D => max 0 (S.ordVal D f))
    (fun D h => by
      by_cases hf0 : f = 0
      · subst hf0; simp [SmoothProjSurface.ordVal, dvrOrd_zero] at h
      · rw [Finsupp.mem_support_iff, S.principalDiv_apply hf0]
        intro h0; exact h (by simp [h0]))

lemma poleDiv_apply (S : SmoothProjSurface C K) (f : K) (D : S.toProjModel.PrimeDiv) :
    poleDiv S f D = max 0 (-S.ordVal D f) := rfl

lemma zeroDiv_apply (S : SmoothProjSurface C K) (f : K) (D : S.toProjModel.PrimeDiv) :
    zeroDiv S f D = max 0 (S.ordVal D f) := rfl

lemma poleDiv_nonneg (S : SmoothProjSurface C K) (f : K) : 0 ≤ poleDiv S f :=
  fun D => by rw [Finsupp.zero_apply, poleDiv_apply]; exact le_max_left 0 _

lemma zeroDiv_nonneg (S : SmoothProjSurface C K) (f : K) : 0 ≤ zeroDiv S f :=
  fun D => by rw [Finsupp.zero_apply, zeroDiv_apply]; exact le_max_left 0 _

lemma poleDiv_X0_eq [Algebra (K0Field C) K] (S : SmoothProjSurface C K) :
    poleDiv S (algebraMap (K0Field C) K (K0Field.X0 C)) = poleDivX S := by
  ext D; rfl

lemma poleDiv_z0_eq [Algebra (K0Field C) K] (S : SmoothProjSurface C K) :
    poleDiv S (algebraMap (K0Field C) K (K0Field.z0 C)) = poleDivZ S := by
  ext D; rfl

lemma principalDiv_eq_zeroDiv_sub_poleDiv (S : SmoothProjSurface C K) {f : K} (hf0 : f ≠ 0) :
    S.principalDiv f = zeroDiv S f - poleDiv S f := by
  ext D
  rw [S.principalDiv_apply hf0, Finsupp.sub_apply, zeroDiv_apply, poleDiv_apply]
  by_cases h : 0 ≤ S.ordVal D f
  · rw [max_eq_right h, max_eq_left (by omega), sub_zero]
  · rw [max_eq_left (by omega), max_eq_right (by omega), zero_sub, neg_neg]

lemma poleDiv_sub_const (S : SmoothProjSurface C K) {f : K} (c : C)
    (hfc : f - algebraMap C K c ≠ 0) :
    poleDiv S (f - algebraMap C K c) = poleDiv S f := by
  ext D
  rw [poleDiv_apply, poleDiv_apply]
  rcases eq_or_ne f 0 with rfl | hf0
  · have hcc : (0 : K) - algebraMap C K c = algebraMap C K (-c) := by rw [map_neg]; ring
    have hc0 : -c ≠ 0 := fun h0 => hfc (by rw [hcc, h0, map_zero])
    have hu : IsUnit (⟨algebraMap C K (-c), D.1.algebraMap_mem (-c)⟩ : D.1) :=
      isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (-c)⁻¹, D.1.algebraMap_mem (-c)⁻¹⟩,
        Subtype.ext (by change algebraMap C K (-c) * algebraMap C K (-c)⁻¹ = 1
                        rw [← map_mul, mul_inv_cancel₀ hc0, map_one])⟩
    have h0 : S.ordVal D (0 - algebraMap C K c) = 0 := by
      rw [hcc]
      exact (dvrOrd_eq_zero_iff_unit D.1 (by rwa [← hcc])).mpr ⟨D.1.algebraMap_mem (-c), hu⟩
    rw [h0]; simp [SmoothProjSurface.ordVal, dvrOrd_zero]
  · by_cases hnn : 0 ≤ S.ordVal D f
    · have hf_in : f ∈ D.1 := (dvrOrd_nonneg_iff D.1 hf0).mp hnn
      have hsub_in : f - algebraMap C K c ∈ D.1 := D.1.sub_mem hf_in (D.1.algebraMap_mem c)
      have hsub_nn : 0 ≤ S.ordVal D (f - algebraMap C K c) := (dvrOrd_nonneg_iff D.1 hfc).mpr hsub_in
      rw [max_eq_left (by omega), max_eq_left (by omega)]
    · have hinv_pos : 0 < S.ordVal D f⁻¹ := by
        unfold SmoothProjSurface.ordVal at hnn ⊢; rw [dvrOrd_inv D.1 f]; omega
      have hinv_m : f⁻¹ ∈ D.1 ∧ (⟨f⁻¹, (dvrOrd_nonneg_iff D.1 (inv_ne_zero hf0)).mp hinv_pos.le⟩ : D.1) ∈ maximalIdeal D.1 := by
        obtain ⟨h1, h2⟩ := (dvrOrd_pos_iff D.1 (inv_ne_zero hf0)).mp hinv_pos
        exact ⟨h1, h2⟩
      let w : D.1 := ⟨1 - algebraMap C K c * f⁻¹, D.1.sub_mem D.1.one_mem (D.1.mul_mem (D.1.algebraMap_mem c) hinv_m.1)⟩
      have hw_unit : IsUnit w := by
        by_contra hnu
        have hwm : w ∈ maximalIdeal D.1 := (IsLocalRing.mem_maximalIdeal _).mpr hnu
        have hcf_m : (⟨algebraMap C K c * f⁻¹, D.1.mul_mem (D.1.algebraMap_mem c) hinv_m.1⟩ : D.1) ∈ maximalIdeal D.1 :=
          (maximalIdeal D.1).mul_mem_left (algebraMap C D.1 c) hinv_m.2
        have h1m : (1 : D.1) ∈ maximalIdeal D.1 := by
          have heq : (1 : D.1) = w + ⟨algebraMap C K c * f⁻¹, D.1.mul_mem (D.1.algebraMap_mem c) hinv_m.1⟩ :=
            Subtype.ext (by change (1 : K) = (1 - algebraMap C K c * f⁻¹) + algebraMap C K c * f⁻¹; ring)
          rw [heq]; exact (maximalIdeal D.1).add_mem hwm hcf_m
        exact (IsLocalRing.maximalIdeal.isMaximal D.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      have hw0 : w.1 ≠ 0 := fun h0 => hw_unit.ne_zero (Subtype.ext h0)
      have hfac : f - algebraMap C K c = f * w.1 := by
        change f - algebraMap C K c = f * (1 - algebraMap C K c * f⁻¹)
        field_simp [hf0]
      have hw_ord : S.ordVal D w.1 = 0 := (dvrOrd_eq_zero_iff_unit D.1 hw0).mpr ⟨w.2, hw_unit⟩
      have heq_ord : S.ordVal D (f - algebraMap C K c) = S.ordVal D f := by
        rw [hfac, ordVal_mul S D hf0 hw0, hw_ord, add_zero]
      rw [heq_ord]

/-- If `f` is basepoint-free on `S`, then for any `c : C`, every component `D₁` of `(f - c)_0`
and every component `D₂` of `(f)_∞` have `primeInter S D₁ D₂ = 0`! -/
lemma primeInter_zeroDiv_poleDiv_eq_zero (S : SmoothProjSurface C K) {f : K} (hf0 : f ≠ 0)
    (hno : NoBasePt S f) (c : C) (hfc : f - algebraMap C K c ≠ 0)
    {D₁ D₂ : S.toProjModel.PrimeDiv}
    (h1 : 0 < S.ordVal D₁ (f - algebraMap C K c))
    (h2 : S.ordVal D₂ f < 0) :
    primeInter S D₁ D₂ = 0 := by
  have hne : D₁ ≠ D₂ := by
    rintro rfl
    have hf_in : f ∈ D₁.1 := by
      have hsub := (dvrOrd_nonneg_iff D₁.1 hfc).mp h1.le
      have heq : f = (f - algebraMap C K c) + algebraMap C K c := by ring
      rw [heq]; exact D₁.1.add_mem hsub (D₁.1.algebraMap_mem c)
    have hnn : 0 ≤ S.ordVal D₁ f := (dvrOrd_nonneg_iff D₁.1 hf0).mpr hf_in
    omega
  rw [primeInter_of_ne S hne]
  suffices h0 : primeInterDistinct S D₁ D₂ = 0 by rw [h0]; rfl
  rw [primeInterDistinct_eq_sum_of_subset S hne ∅]
  · simp
  · intro P hP1 hP2
    rcases hno P with hfP | hfinvP
    · have hnn : 0 ≤ S.ordVal D₂ f := (dvrOrd_nonneg_iff D₂.1 hf0).mpr (hP2 hfP)
      omega
    · have hfinv_m : (⟨f⁻¹, hfinvP⟩ : P.1) ∈ maximalIdeal P.1 := by
        by_contra hnot
        have hfP : f ∈ P.1 := by
          have := inv_mem_of_notMem_maximalIdeal hfinvP hnot; rwa [inv_inv] at this
        have hnn : 0 ≤ S.ordVal D₂ f := (dvrOrd_nonneg_iff D₂.1 hf0).mpr (hP2 hfP)
        omega
      let w : P.1 := ⟨1 - algebraMap C K c * f⁻¹, P.1.sub_mem P.1.one_mem (P.1.mul_mem (P.1.algebraMap_mem c) hfinvP)⟩
      have hw_not_m : w ∉ maximalIdeal P.1 := by
        intro hwm
        have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
          have hcf : (⟨algebraMap C K c * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c) hfinvP⟩ : P.1) ∈ maximalIdeal P.1 :=
            (maximalIdeal P.1).mul_mem_left (algebraMap C P.1 c) hfinv_m
          have heq : (1 : P.1) = w + ⟨algebraMap C K c * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c) hfinvP⟩ :=
            Subtype.ext (by change (1 : K) = (1 - algebraMap C K c * f⁻¹) + algebraMap C K c * f⁻¹; ring)
          rw [heq]; exact (maximalIdeal P.1).add_mem hwm hcf
        exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      have hwinv_P : w.1⁻¹ ∈ P.1 := inv_mem_of_notMem_maximalIdeal w.2 hw_not_m
      have hsub_inv_P : (f - algebraMap C K c)⁻¹ ∈ P.1 := by
        have heq : (f - algebraMap C K c)⁻¹ = f⁻¹ * w.1⁻¹ := by
          change (f - algebraMap C K c)⁻¹ = f⁻¹ * (1 - algebraMap C K c * f⁻¹)⁻¹
          have hw0 : (1 - algebraMap C K c * f⁻¹ : K) ≠ 0 := fun h0 => by
            apply hfc
            have h1 : f - algebraMap C K c = f * (1 - algebraMap C K c * f⁻¹) := by field_simp [hf0]
            rw [h1, h0, mul_zero]
          field_simp [hf0, hfc, hw0]
        rw [heq]; exact P.1.mul_mem hfinvP hwinv_P
      have hnn : 0 ≤ S.ordVal D₁ (f - algebraMap C K c)⁻¹ :=
        (dvrOrd_nonneg_iff D₁.1 (inv_ne_zero hfc)).mpr (hP1 hsub_inv_P)
      rw [ordVal_inv S D₁ hfc] at hnn
      omega

/-- **Self-Intersection Zero (`A^2 = 0`, `B^2 = 0`)**:
For any basepoint-free rational function `f ≠ 0` on `S`, `inter S (poleDiv S f) (poleDiv S f) = 0`! -/
theorem inter_poleDiv_self_eq_zero (S : SmoothProjSurface C K) {f : K} (hf0 : f ≠ 0)
    (hno : NoBasePt S f) :
    inter S (poleDiv S f) (poleDiv S f) = 0 := by
  have hlin : poleDiv S f = zeroDiv S f - S.principalDiv f := by
    rw [principalDiv_eq_zeroDiv_sub_poleDiv S hf0]; abel
  conv_lhs => arg 1; rw [hlin]
  rw [map_sub, LinearMap.sub_apply, inter_principalDiv_left S f (poleDiv S f), sub_zero]
  have hsum : ∀ (E₁ E₂ : S.Div),
      (∀ D₁ ∈ E₁.support, ∀ D₂ ∈ E₂.support, primeInter S D₁ D₂ = 0) →
      inter S E₁ E₂ = 0 := by
    intro E₁ E₂ hzero
    rw [← Finsupp.sum_single E₁, Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun D₁ hD₁ => ?_
    rw [show Finsupp.single D₁ (E₁ D₁) = (E₁ D₁) • Finsupp.single D₁ 1 by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply, smul_eq_mul,
      inter_comm, inter_single_one_right, Finsupp.sum]
    have h0 : ∑ D₂ ∈ E₂.support, E₂ D₂ * primeInter S D₂ D₁ = 0 :=
      Finset.sum_eq_zero fun D₂ hD₂ => by
        rw [primeInter_comm, hzero D₁ hD₁ D₂ hD₂, mul_zero]
    rw [h0, mul_zero]
  refine hsum (zeroDiv S f) (poleDiv S f) fun D₁ hD₁ D₂ hD₂ => ?_
  have h1 : 0 < S.ordVal D₁ f := by
    have hne := Finsupp.mem_support_iff.mp hD₁; rw [zeroDiv_apply] at hne; omega
  have h2 : S.ordVal D₂ f < 0 := by
    have hne := Finsupp.mem_support_iff.mp hD₂; rw [poleDiv_apply] at hne; omega
  have hfc : f - algebraMap C K 0 ≠ 0 := by simpa using hf0
  exact primeInter_zeroDiv_poleDiv_eq_zero S hf0 hno 0 hfc (by simpa using h1) h2

/-- **Nefness of `A` and `B` (`A · D ≥ 0`, `B · D ≥ 0`)**:
For any basepoint-free rational function `f ∉ C` on `S` and EVERY prime divisor `D`,
`0 ≤ inter S (poleDiv S f) (Finsupp.single D 1)`! -/
theorem inter_poleDiv_single_nonneg (S : SmoothProjSurface C K) {f : K}
    (hf_nc : f ∉ Set.range (algebraMap C K))
    (D : S.toProjModel.PrimeDiv) :
    0 ≤ inter S (poleDiv S f) (Finsupp.single D 1) := by
  have hfc : ∀ c : C, f - algebraMap C K c ≠ 0 := fun c h0 => hf_nc ⟨c, (sub_eq_zero.mp h0).symm⟩
  have hex_c : ∃ c : C, S.ordVal D (f - algebraMap C K c) ≤ 0 := by
    by_cases h0 : S.ordVal D (f - algebraMap C K 0) ≤ 0
    · exact ⟨0, h0⟩
    · refine ⟨1, ?_⟩
      by_contra h1; push Not at h0 h1
      obtain ⟨hf0_in, hf0_m⟩ := (dvrOrd_pos_iff D.1 (hfc 0)).mp h0
      obtain ⟨hf1_in, hf1_m⟩ := (dvrOrd_pos_iff D.1 (hfc 1)).mp h1
      have h1m : (1 : D.1) ∈ maximalIdeal D.1 := by
        have heq : (1 : D.1) = ⟨f - algebraMap C K 0, hf0_in⟩ - ⟨f - algebraMap C K 1, hf1_in⟩ :=
          Subtype.ext (by change (1 : K) = (f - algebraMap C K 0) - (f - algebraMap C K 1)
                          rw [map_zero, map_one]; ring)
        rw [heq]; exact (maximalIdeal D.1).sub_mem hf0_m hf1_m
      exact (IsLocalRing.maximalIdeal.isMaximal D.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  obtain ⟨c, hc⟩ := hex_c
  rw [← poleDiv_sub_const S c (hfc c)]
  have hlin : poleDiv S (f - algebraMap C K c) = zeroDiv S (f - algebraMap C K c) - S.principalDiv (f - algebraMap C K c) := by
    rw [principalDiv_eq_zeroDiv_sub_poleDiv S (hfc c)]; abel
  rw [hlin, map_sub, LinearMap.sub_apply, inter_principalDiv_left, sub_zero, inter_single_one_right, Finsupp.sum]
  refine Finset.sum_nonneg fun D₁ hD₁ => ?_
  have hne : D₁ ≠ D := by
    rintro rfl
    have hne0 := Finsupp.mem_support_iff.mp hD₁; rw [zeroDiv_apply] at hne0; omega
  exact mul_nonneg (zeroDiv_nonneg S (f - algebraMap C K c) D₁) (primeInter_nonneg_of_ne S hne)

/-- **Vertical Vanishing (`A · D = 0` for vertical `D`)**:
If `f` is basepoint-free (`f ∉ C`) and `D` is vertical over `P¹_f` (`ord_D(f) < 0` or
`∃ c₀, 0 < ord_D(f - c₀)`), then `inter S (poleDiv S f) (Finsupp.single D 1) = 0`! -/
theorem inter_poleDiv_single_vertical_eq_zero (S : SmoothProjSurface C K) {f : K}
    (hf_nc : f ∉ Set.range (algebraMap C K)) (hno : NoBasePt S f)
    {D : S.toProjModel.PrimeDiv}
    (hvert : S.ordVal D f < 0 ∨ ∃ c₀ : C, 0 < S.ordVal D (f - algebraMap C K c₀)) :
    inter S (poleDiv S f) (Finsupp.single D 1) = 0 := by
  have hf0 : f ≠ 0 := fun h0 => hf_nc ⟨0, by rw [map_zero, h0]⟩
  have hfc : ∀ c : C, f - algebraMap C K c ≠ 0 := fun c h0 => hf_nc ⟨c, (sub_eq_zero.mp h0).symm⟩
  rcases hvert with hneg | ⟨c₀, hpos⟩
  · have hlin : poleDiv S f = zeroDiv S f - S.principalDiv f := by
      rw [principalDiv_eq_zeroDiv_sub_poleDiv S hf0]; abel
    rw [hlin, map_sub, LinearMap.sub_apply, inter_principalDiv_left, sub_zero,
      inter_single_one_right, Finsupp.sum]
    refine Finset.sum_eq_zero fun D₁ hD₁ => ?_
    have h1 : 0 < S.ordVal D₁ f := by
      have hne := Finsupp.mem_support_iff.mp hD₁; rw [zeroDiv_apply] at hne; omega
    rw [primeInter_zeroDiv_poleDiv_eq_zero S hf0 hno 0 (hfc 0) (by simpa using h1) hneg, mul_zero]
  · let c₁ : C := c₀ + 1
    have hc_ne : c₁ ≠ c₀ := fun h => one_ne_zero (add_left_cancel (h.trans (add_zero c₀).symm))
    rw [← poleDiv_sub_const S c₁ (hfc c₁)]
    have hlin : poleDiv S (f - algebraMap C K c₁) =
        zeroDiv S (f - algebraMap C K c₁) - S.principalDiv (f - algebraMap C K c₁) := by
      rw [principalDiv_eq_zeroDiv_sub_poleDiv S (hfc c₁)]; abel
    rw [hlin, map_sub, LinearMap.sub_apply, inter_principalDiv_left, sub_zero,
      inter_single_one_right, Finsupp.sum]
    refine Finset.sum_eq_zero fun D₁ hD₁ => ?_
    have h1 : 0 < S.ordVal D₁ (f - algebraMap C K c₁) := by
      have hne := Finsupp.mem_support_iff.mp hD₁; rw [zeroDiv_apply] at hne; omega
    have hne : D₁ ≠ D := by
      rintro rfl
      obtain ⟨h1_in, h1_m⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₁)).mp h1
      obtain ⟨h0_in, h0_m⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₀)).mp hpos
      have hdiff_m : (⟨algebraMap C K (c₁ - c₀), D₁.1.algebraMap_mem _⟩ : D₁.1) ∈ maximalIdeal D₁.1 := by
        have heq : (⟨algebraMap C K (c₁ - c₀), D₁.1.algebraMap_mem _⟩ : D₁.1) =
            ⟨f - algebraMap C K c₀, h0_in⟩ - ⟨f - algebraMap C K c₁, h1_in⟩ :=
          Subtype.ext (by change algebraMap C K (c₁ - c₀) = (f - algebraMap C K c₀) - (f - algebraMap C K c₁)
                          rw [map_sub]; ring)
        rw [heq]; exact (maximalIdeal D₁.1).sub_mem h0_m h1_m
      have hu : IsUnit (⟨algebraMap C K (c₁ - c₀), D₁.1.algebraMap_mem _⟩ : D₁.1) :=
        isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (c₁ - c₀)⁻¹, D₁.1.algebraMap_mem _⟩,
          Subtype.ext (by change algebraMap C K (c₁ - c₀) * algebraMap C K (c₁ - c₀)⁻¹ = 1
                          rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hc_ne), map_one])⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hdiff_m hu
    have hzero : primeInter S D₁ D = 0 := by
      rw [primeInter_of_ne S hne]
      suffices primeInterDistinct S D₁ D = 0 by rw [this]; rfl
      rw [primeInterDistinct_eq_sum_of_subset S hne ∅]
      · simp
      · intro P hP1 hP0
        have hcontra_fP : f ∈ P.1 → False := fun hfP => by
          have hf0_P : (⟨f - algebraMap C K c₀, P.1.sub_mem hfP (P.1.algebraMap_mem c₀)⟩ : P.1) ∈ maximalIdeal P.1 := by
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
            obtain ⟨_, hmD⟩ := (dvrOrd_pos_iff D.1 (hfc c₀)).mp hpos
            exact (IsLocalRing.mem_maximalIdeal _).mp hmD (hu.map (Subalgebra.inclusion hP0).toRingHom)
          have hf1_P : (⟨f - algebraMap C K c₁, P.1.sub_mem hfP (P.1.algebraMap_mem c₁)⟩ : P.1) ∈ maximalIdeal P.1 := by
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
            obtain ⟨_, hmD⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₁)).mp h1
            exact (IsLocalRing.mem_maximalIdeal _).mp hmD (hu.map (Subalgebra.inclusion hP1).toRingHom)
          have hdiff_m : (⟨algebraMap C K (c₁ - c₀), P.1.algebraMap_mem _⟩ : P.1) ∈ maximalIdeal P.1 := by
            have heq : (⟨algebraMap C K (c₁ - c₀), P.1.algebraMap_mem _⟩ : P.1) =
                ⟨f - algebraMap C K c₀, P.1.sub_mem hfP (P.1.algebraMap_mem c₀)⟩ -
                ⟨f - algebraMap C K c₁, P.1.sub_mem hfP (P.1.algebraMap_mem c₁)⟩ :=
              Subtype.ext (by change algebraMap C K (c₁ - c₀) = (f - algebraMap C K c₀) - (f - algebraMap C K c₁)
                              rw [map_sub]; ring)
            rw [heq]; exact (maximalIdeal P.1).sub_mem hf0_P hf1_P
          have hu : IsUnit (⟨algebraMap C K (c₁ - c₀), P.1.algebraMap_mem _⟩ : P.1) :=
            isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (c₁ - c₀)⁻¹, P.1.algebraMap_mem _⟩,
              Subtype.ext (by change algebraMap C K (c₁ - c₀) * algebraMap C K (c₁ - c₀)⁻¹ = 1
                              rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hc_ne), map_one])⟩
          exact (IsLocalRing.mem_maximalIdeal _).mp hdiff_m hu
        rcases hno P with hfP | hfinvP
        · exact (hcontra_fP hfP).elim
        · have hfinv_m : (⟨f⁻¹, hfinvP⟩ : P.1) ∈ maximalIdeal P.1 := by
            by_contra hnot
            exact hcontra_fP (by have := inv_mem_of_notMem_maximalIdeal hfinvP hnot; rwa [inv_inv] at this)
          let w : P.1 := ⟨1 - algebraMap C K c₀ * f⁻¹, P.1.sub_mem P.1.one_mem (P.1.mul_mem (P.1.algebraMap_mem c₀) hfinvP)⟩
          have hw_not_m : w ∉ maximalIdeal P.1 := by
            intro hwm
            have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
              have hcf : (⟨algebraMap C K c₀ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₀) hfinvP⟩ : P.1) ∈ maximalIdeal P.1 :=
                (maximalIdeal P.1).mul_mem_left (algebraMap C P.1 c₀) hfinv_m
              have heq : (1 : P.1) = w + ⟨algebraMap C K c₀ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₀) hfinvP⟩ :=
                Subtype.ext (by change (1 : K) = (1 - algebraMap C K c₀ * f⁻¹) + algebraMap C K c₀ * f⁻¹; ring)
              rw [heq]; exact (maximalIdeal P.1).add_mem hwm hcf
            exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
          have hsub_inv_P : (f - algebraMap C K c₀)⁻¹ ∈ P.1 := by
            have heq : (f - algebraMap C K c₀)⁻¹ = f⁻¹ * w.1⁻¹ := by
              change (f - algebraMap C K c₀)⁻¹ = f⁻¹ * (1 - algebraMap C K c₀ * f⁻¹)⁻¹
              have hw0 : (1 - algebraMap C K c₀ * f⁻¹ : K) ≠ 0 := fun h0 => by
                apply hfc c₀
                have h1 : f - algebraMap C K c₀ = f * (1 - algebraMap C K c₀ * f⁻¹) := by field_simp [hf0]
                rw [h1, h0, mul_zero]
              field_simp [hf0, hfc c₀, hw0]
            rw [heq]; exact P.1.mul_mem hfinvP (inv_mem_of_notMem_maximalIdeal w.2 hw_not_m)
          have hnn : 0 ≤ S.ordVal D (f - algebraMap C K c₀)⁻¹ :=
            (dvrOrd_nonneg_iff D.1 (inv_ne_zero (hfc c₀))).mpr (hP0 hsub_inv_P)
          rw [ordVal_inv S D (hfc c₀)] at hnn; omega
    rw [hzero, mul_zero]

private lemma finite_and_separable_of_algEquiv {C F L : Type*} [Field C] [Field F] [Field L]
    [Algebra C F] [Algebra C L]
    (e : F ≃ₐ[C] L) (ψ₀ : RatFunc C →ₐ[C] F)
    (hfin₀ : @FiniteDimensional (RatFunc C) F _ _ ψ₀.toRingHom.toAlgebra.toModule)
    (hsep₀ : @Algebra.IsSeparable (RatFunc C) F _ _ ψ₀.toRingHom.toAlgebra) :
    let _ : Algebra (RatFunc C) L := (e.toAlgHom.comp ψ₀).toRingHom.toAlgebra
    FiniteDimensional (RatFunc C) L ∧ Algebra.IsSeparable (RatFunc C) L := by
  let : Algebra (RatFunc C) F := ψ₀.toRingHom.toAlgebra
  let : Algebra (RatFunc C) L := (e.toAlgHom.comp ψ₀).toRingHom.toAlgebra
  have hfin : FiniteDimensional (RatFunc C) L := by
    let eLin : F ≃ₗ[RatFunc C] L :=
      { toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply, right_inv := e.apply_symm_apply,
        map_add' := e.map_add,
        map_smul' := fun r x => by
          rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]; rfl }
    exact Module.Finite.equiv eLin
  have hsep : Algebra.IsSeparable (RatFunc C) L := by
    refine ⟨fun x => ?_⟩
    have hx_sep : (minpoly (RatFunc C) (e.symm x)).Separable := hsep₀.1 (e.symm x)
    let P := minpoly (RatFunc C) (e.symm x)
    have hP_ev : Polynomial.aeval (R := RatFunc C) x P = 0 := by
      have h1 := congr_arg e (minpoly.aeval (RatFunc C) (e.symm x))
      rw [map_zero] at h1
      have heq : e (Polynomial.aeval (R := RatFunc C) (e.symm x) P) =
          Polynomial.aeval (R := RatFunc C) x P := by
        induction P using Polynomial.induction_on' with
        | add f g hf hg => simp only [map_add, hf, hg]
        | monomial n r =>
          rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow, e.apply_symm_apply]
          rfl
      rw [← heq]; exact h1
    exact hx_sep.of_dvd (minpoly.dvd (RatFunc C) x hP_ev)
  exact ⟨hfin, hsep⟩

/-- **Horizontal Fiber Intersection Degree (`A · D = [ResidueField D : C(fbar)]`)**:
If `f ∉ C` is basepoint-free on `S` and `C₀` is horizontal (`ord_{C₀}(f) = 0` and
`∀ c, ord_{C₀}(f - c) = 0`), then `fbar := residue C₀.1 f` is non-constant in `L = ResidueField C₀.1`
and `inter S (poleDiv S f) (Finsupp.single C₀ 1) = [LxOf hfbar_nc : RatFunc C]`! -/
theorem inter_poleDiv_single_horiz_eq_finrank (S : SmoothProjSurface C K) {f : K}
    (hf_nc : f ∉ Set.range (algebraMap C K)) (hno : NoBasePt S f)
    {C₀ : S.toProjModel.PrimeDiv}
    (hfC₀ : S.ordVal C₀ f = 0)
    (hhoriz : ∀ c : C, S.ordVal C₀ (f - algebraMap C K c) = 0) :
    let hf0 : f ≠ 0 := fun h0 => hf_nc ⟨0, by rw [map_zero, h0]⟩
    let L := IsLocalRing.ResidueField C₀.1
    let fbar : L := IsLocalRing.residue C₀.1
      ⟨f, (dvrOrd_nonneg_iff C₀.1 hf0).mp (by unfold SmoothProjSurface.ordVal at hfC₀; omega)⟩
    ∃ hfbar_nc : fbar ∉ Set.range (algebraMap C L),
      FiniteDimensional (RatFunc C) (LxOf hfbar_nc) ∧
      inter S (poleDiv S f) (Finsupp.single C₀ 1) =
        (Module.finrank (RatFunc C) (LxOf hfbar_nc) : ℤ) := by
  classical
  have hf0 : f ≠ 0 := fun h0 => hf_nc ⟨0, by rw [map_zero, h0]⟩
  let L := IsLocalRing.ResidueField C₀.1
  have hf_in : f ∈ C₀.1 := (dvrOrd_nonneg_iff C₀.1 hf0).mp (by unfold SmoothProjSurface.ordVal at hfC₀; omega)
  let fbar : L := IsLocalRing.residue C₀.1 ⟨f, hf_in⟩
  have hfbar_nc : fbar ∉ Set.range (algebraMap C L) := by
    rintro ⟨c, hc⟩
    have hsub_m : (⟨f - algebraMap C K c, C₀.1.sub_mem hf_in (C₀.1.algebraMap_mem c)⟩ : C₀.1) ∈ maximalIdeal C₀.1 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change IsLocalRing.residue C₀.1 ⟨f, hf_in⟩ - algebraMap C L c = 0
      rw [hc, sub_self]
    have hne : f - algebraMap C K c ≠ 0 := fun h0 => hf_nc ⟨c, (sub_eq_zero.mp h0).symm⟩
    have hpos : 0 < S.ordVal C₀ (f - algebraMap C K c) := (dvrOrd_pos_iff C₀.1 hne).mpr ⟨_, hsub_m⟩
    have := hhoriz c; omega
  refine ⟨hfbar_nc, ?_⟩
  obtain ⟨j₀, p₀_raw, hp₀_raw, hp₀_bot_raw, hp₀_nmax_raw, hC₀_O⟩ := C₀.2
  have hle_j₀ : S.affineChart j₀ ≤ C₀.1 :=
    hC₀_O.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j₀) p₀_raw hp₀_raw
  obtain ⟨hp₀, hp₀_bot, hp₀_nmax, hC₀_loc₀⟩ := C₀.eq_locSubalgebra_of_le j₀ hle_j₀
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
  let ι₀ : R₀ →ₐ[C] L :=
    Ideal.Quotient.liftₐ p₀
      { (IsLocalRing.residue C₀.1).comp (Subalgebra.inclusion hle_j₀).toRingHom with
        commutes' := fun _ => rfl }
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have hι₀_inj : Function.Injective ι₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : Ideal.Quotient.mk (maximalIdeal C₀.1) ⟨a.1, hle_j₀ a.2⟩ = 0 := hx
    have ha_m : (⟨a.1, hle_j₀ a.2⟩ : C₀.1) ∈ maximalIdeal C₀.1 := Ideal.Quotient.eq_zero_iff_mem.mp hx'
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha_m
  let : Algebra R₀ L := ι₀.toRingHom.toAlgebra
  have : IsScalarTower C R₀ L := ⟨fun c r x => by
    change ι₀ (c • r) * x = c • (ι₀ r * x); rw [map_smul, Algebra.smul_mul_assoc]⟩
  have : IsFractionRing R₀ L := by
    refine ⟨⟨fun s => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ι₀ hι₀_inj).mpr (nonZeroDivisors.ne_zero s.2)),
      fun z => ?_, fun h => ⟨1, by simp [hι₀_inj h]⟩⟩⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hy_loc : y.1 ∈ locSubalgebra (S.affineChart j₀) p₀ := (SetLike.ext_iff.mp hC₀_loc₀ y.1).mp y.2
    obtain ⟨a, s, hs, hy_eq⟩ := hy_loc
    have hs_R₀ : Ideal.Quotient.mk p₀ s ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hs
    refine ⟨(Ideal.Quotient.mk p₀ a, ⟨Ideal.Quotient.mk p₀ s, mem_nonZeroDivisors_of_ne_zero hs_R₀⟩), ?_⟩
    change IsLocalRing.residue C₀.1 y * IsLocalRing.residue C₀.1 ⟨s.1, hle_j₀ s.2⟩ =
      IsLocalRing.residue C₀.1 ⟨a.1, hle_j₀ a.2⟩
    rw [← map_mul]; congr 1; apply Subtype.ext
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact p₀.zero_mem)
    change y.1 * s.1 = a.1; rw [hy_eq, div_mul_cancel₀ _ hs0]
  obtain ⟨ψ₀, hfin₀, hsep₀⟩ := SurfaceAtlas7000.exists_separating_transcendence_basis_1D (C := C)
    (R := R₀) hR₀_not_field hR₀_dim1
  let eR : FractionRing R₀ ≃ₐ[R₀] L := IsLocalization.algEquiv (nonZeroDivisors R₀) (FractionRing R₀) L
  let eL : FractionRing R₀ ≃ₐ[C] L :=
    { toRingEquiv := eR.toRingEquiv
      commutes' := fun c => by
        change eR (algebraMap C (FractionRing R₀) c) = algebraMap C L c
        rw [IsScalarTower.algebraMap_apply C R₀ (FractionRing R₀), eR.commutes,
          ← IsScalarTower.algebraMap_apply C R₀ L] }
  let ψ : RatFunc C →ₐ[C] L := eL.toAlgHom.comp ψ₀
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
      algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C)
        (algebraMap C (CurveRR7000.InftyRing C) c))
    rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
      ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  obtain ⟨hfinL, hsepL⟩ := finite_and_separable_of_algEquiv eL ψ₀ hfin₀ hsep₀
  have : FiniteDimensional (RatFunc C) L := hfinL
  have : Algebra.IsSeparable (RatFunc C) L := hsepL
  obtain ⟨hfin_fbar, hdeg_fbar⟩ := curve_poleDeg_eq_finrank (C := C) (L := L) hfbar_nc
  refine ⟨hfin_fbar, ?_⟩
  rw [← hdeg_fbar, ← inter_poleDiv_single_eq_curve_poleDeg S C₀ hf0 hfC₀ hno, inter_single_one_right, Finsupp.sum]
  symm
  have hsub : (poleDiv S f).support ⊆ (S.principalDiv f).support := by
    intro D hD
    have hne := Finsupp.mem_support_iff.mp hD
    rw [poleDiv_apply] at hne
    exact Finsupp.mem_support_iff.mpr (by rw [S.principalDiv_apply hf0]; omega)
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun D _ => rfl
  · intro D _ hnot
    have h0 := Finsupp.notMem_support_iff.mp hnot
    rw [poleDiv_apply] at h0; rw [h0, zero_mul]

end BasepointFreePencils

end CurveFiberDeg7000
