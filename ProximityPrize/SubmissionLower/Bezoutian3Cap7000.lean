import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertPolynomial
import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap
import ProximityPrize.SubmissionLower.IsolatedJet22JSpec
import ProximityPrize.SubmissionLower.BezoutianSpan7000
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.CurveRRConst7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.SurfaceCanonical7000
import ProximityPrize.SubmissionLower.CurveFiberDeg7000
import ProximityPrize.SubmissionLower.TameJung7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Function Field Setup, Bezoutian Spanning & 3-Cap Degree Bridge (`Bezoutian3Cap7000.lean`)

Connects the frozen `Koala7000.IsolatedJet22J` interface to the algebraic geometry stack
(`CurveRR7000`, `CurveRRConst7000`, `TameJung7000`, `BezoutianSpan7000`):

1. **Unified Function Field `CurveK C hC`:**
   For any `hC : IsolatedCurve22J k L0 C`, `C.map toPoly3Z` is a maximal ideal of `Poly3Z` whose
   quotient `CurveK C hC` carries global diamond-free `Field`, `Algebra L`, `Algebra (K0Field L)`,
   `IsScalarTower L (K0Field L) (CurveK C hC)`, `FiniteDimensional (K0Field L)`, and
   `Algebra.IsSeparable (K0Field L)` instances, with `CurveK.fromPoly4 C hC : Poly4 →+* CurveK C hC`
   having exact kernel `C`.
2. **Bezoutian Spanning (`support3Cap3_spans_curveK`):**
   Applies `BezoutianSpan7000.support3Cap3_spans_of_isMinimalPrime` to conclude that the monomials
   in `Support3Cap3 L0.1 L0.2.1 L0.2.2` span `FiberX L (CurveK C hC)` over `RatFunc (RatFunc L)`.
3. **Exact 3-Cap Degree Bridge (`deg3Cap_eq_poleDiv3Cap_deg`, `one_le_deg_poleDiv3Cap`):**
   Constructs a generic separating element `u` in the 3-cap linear system `V_S(1)` with
   `poleDivElem u = Δ_S` and `D_z u ≠ 0`, proves `FiberX L (CurveK C hC) / F(u)` is separable of
   degree `Divisor.deg Δ_S`, sandwiches `MvPolynomial.affineHilbertFunction`, and concludes
   `deg3Cap C L0 = (Divisor.deg (poleDiv3Cap hC) : ℚ) ≥ 1`.
-/

namespace Bezoutian3Cap7000

noncomputable section

open scoped BigOperators Classical Polynomial Pointwise
open Koala7000.IsolatedJet22J
open K1_14 (L)
open SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000 CurveFiberDeg7000 TameJung7000
open CurveRR7000 CurveRRConst7000 BezoutianSpan7000

/-! ## Section 1: Characteristic and Canonical Field Equivalences -/

section FieldSetup

lemma charP_L : CharP L p7000 :=
  charP_of_injective_algebraMap (algebraMap K1.K L).injective p7000

lemma prime_p7000 : Nat.Prime p7000 := by
  have : CharP L p7000 := charP_L
  have h0 : p7000 ≠ 0 := by decide
  exact (CharP.char_is_prime_or_zero L p7000).resolve_right h0

lemma ringChar_L : ringChar L = p7000 := by
  have : CharP L p7000 := charP_L
  exact ringChar.eq L p7000

lemma charP_baseField : CharP BaseField p7000 := by
  have : CharP L p7000 := charP_L
  have hinj : Function.Injective ((algebraMap (Polynomial L) BaseField).comp Polynomial.C) :=
    (IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective
  exact charP_of_injective_ringHom hinj p7000

lemma charP_ratZ : CharP RatZ p7000 := by
  have : CharP BaseField p7000 := charP_baseField
  have hinj : Function.Injective ((algebraMap (Polynomial BaseField) RatZ).comp Polynomial.C) :=
    (IsFractionRing.injective (Polynomial BaseField) RatZ).comp Polynomial.C_injective
  exact charP_of_injective_ringHom hinj p7000

/-- Canonical `L`-algebra isomorphism `BaseField = FractionRing L[X] ≃ₐ[L] RatFunc L`. -/
def baseFieldEquivRatFunc : BaseField ≃ₐ[L] RatFunc L :=
  (IsLocalization.algEquiv (nonZeroDivisors (Polynomial L)) BaseField (RatFunc L)).restrictScalars L

lemma baseFieldEquivRatFunc_algebraMap (f : Polynomial L) :
    baseFieldEquivRatFunc (algebraMap (Polynomial L) BaseField f) =
      algebraMap (Polynomial L) (RatFunc L) f :=
  (IsLocalization.algEquiv (nonZeroDivisors (Polynomial L)) BaseField (RatFunc L)).commutes f

lemma baseFieldEquivRatFunc_X :
    baseFieldEquivRatFunc (algebraMap (Polynomial L) BaseField Polynomial.X) =
      (RatFunc.X : RatFunc L) := by
  rw [baseFieldEquivRatFunc_algebraMap]; rfl

private def polyBaseToRatFunc : Polynomial BaseField →+* RatFunc (RatFunc L) :=
  (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))).comp
    (Polynomial.mapRingHom baseFieldEquivRatFunc.toRingHom)

private def polyRatFuncToRatZ : Polynomial (RatFunc L) →+* RatZ :=
  (algebraMap (Polynomial BaseField) RatZ).comp
    (Polynomial.mapRingHom baseFieldEquivRatFunc.symm.toRingHom)

private lemma polyBaseToRatFunc_units (s : nonZeroDivisors (Polynomial BaseField)) :
    IsUnit (polyBaseToRatFunc s.1) := by
  refine @Ne.isUnit (RatFunc (RatFunc L)) _ _ fun h0 => ?_
  have h1 : s.1.map baseFieldEquivRatFunc.toRingHom = 0 :=
    (map_eq_zero_iff (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
      (IsFractionRing.injective (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).mp h0
  exact nonZeroDivisors.ne_zero s.2
    (Polynomial.map_injective baseFieldEquivRatFunc.toRingHom baseFieldEquivRatFunc.injective
      (by rw [h1, Polynomial.map_zero]))

private lemma polyRatFuncToRatZ_units (s : nonZeroDivisors (Polynomial (RatFunc L))) :
    IsUnit (polyRatFuncToRatZ s.1) := by
  refine @Ne.isUnit RatZ _ _ fun h0 => ?_
  have h1 : s.1.map baseFieldEquivRatFunc.symm.toRingHom = 0 :=
    (map_eq_zero_iff (algebraMap (Polynomial BaseField) RatZ)
      (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp h0
  exact nonZeroDivisors.ne_zero s.2
    (Polynomial.map_injective baseFieldEquivRatFunc.symm.toRingHom baseFieldEquivRatFunc.symm.injective
      (by rw [h1, Polynomial.map_zero]))

private def ratZToRatFuncHom : RatZ →+* RatFunc (RatFunc L) :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial BaseField)) polyBaseToRatFunc_units

private def ratFuncToRatZHom : RatFunc (RatFunc L) →+* RatZ :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial (RatFunc L))) polyRatFuncToRatZ_units

private lemma ratZToRatFuncHom_apply (q : Polynomial BaseField) :
    ratZToRatFuncHom (algebraMap (Polynomial BaseField) RatZ q) =
      algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
        (q.map baseFieldEquivRatFunc.toRingHom) :=
  IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial BaseField)) polyBaseToRatFunc_units q

private lemma ratFuncToRatZHom_apply (q : Polynomial (RatFunc L)) :
    ratFuncToRatZHom (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q) =
      algebraMap (Polynomial BaseField) RatZ (q.map baseFieldEquivRatFunc.symm.toRingHom) :=
  IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial (RatFunc L))) polyRatFuncToRatZ_units q

/-- Canonical `L`-algebra isomorphism `RatZ = FractionRing BaseField[z] ≃ₐ[L] RatFunc (RatFunc L)`. -/
def ratZEquivRatFunc : RatZ ≃ₐ[L] RatFunc (RatFunc L) := by
  have hleft : Function.LeftInverse ratFuncToRatZHom ratZToRatFuncHom := fun x => by
    obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial BaseField)) x
    have hs0 : algebraMap (Polynomial BaseField) RatZ s.1 ≠ 0 :=
      fun h0 => nonZeroDivisors.ne_zero s.2
        ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
    have hx : x = algebraMap (Polynomial BaseField) RatZ a /
        algebraMap (Polynomial BaseField) RatZ s.1 := eq_div_of_mul_eq hs0 hxs
    have h1 : ∀ q : Polynomial BaseField,
        ratFuncToRatZHom (ratZToRatFuncHom (algebraMap (Polynomial BaseField) RatZ q)) =
          algebraMap (Polynomial BaseField) RatZ q := fun q => by
      rw [ratZToRatFuncHom_apply, ratFuncToRatZHom_apply, Polynomial.map_map]
      have hcomp : baseFieldEquivRatFunc.symm.toRingHom.comp baseFieldEquivRatFunc.toRingHom =
          RingHom.id BaseField := RingHom.ext fun r => baseFieldEquivRatFunc.symm_apply_apply r
      rw [hcomp, Polynomial.map_id]
    rw [hx, map_div₀, map_div₀, h1 a, h1 s.1]
  have hright : Function.RightInverse ratFuncToRatZHom ratZToRatFuncHom := fun y => by
    obtain ⟨⟨a, s⟩, hys⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) y
    have hs0 : algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 ≠ 0 :=
      fun h0 => nonZeroDivisors.ne_zero s.2
        ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
    have h1 : ∀ q : Polynomial (RatFunc L),
        ratZToRatFuncHom (ratFuncToRatZHom (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q)) =
          algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q := fun q => by
      rw [ratFuncToRatZHom_apply, ratZToRatFuncHom_apply, Polynomial.map_map]
      have hcomp : baseFieldEquivRatFunc.toRingHom.comp baseFieldEquivRatFunc.symm.toRingHom =
          RingHom.id (RatFunc L) := RingHom.ext fun r => baseFieldEquivRatFunc.apply_symm_apply r
      rw [hcomp, Polynomial.map_id]
    have hmul : ratZToRatFuncHom (ratFuncToRatZHom y) *
          algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 =
        y * algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 :=
      calc ratZToRatFuncHom (ratFuncToRatZHom y) *
              algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1
          = ratZToRatFuncHom (ratFuncToRatZHom y) *
              ratZToRatFuncHom (ratFuncToRatZHom
                (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)) := by rw [h1 s.1]
        _ = ratZToRatFuncHom (ratFuncToRatZHom
              (y * algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)) := by
            rw [← map_mul, ← map_mul]
        _ = ratZToRatFuncHom (ratFuncToRatZHom
              (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) a)) := by rw [hys]
        _ = algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) a := h1 a
        _ = y * algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 := hys.symm
    have hinv : algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 *
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹ = 1 :=
      @mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hs0
    calc ratZToRatFuncHom (ratFuncToRatZHom y)
        = ratZToRatFuncHom (ratFuncToRatZHom y) * 1 := (mul_one _).symm
      _ = ratZToRatFuncHom (ratFuncToRatZHom y) *
            (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 *
              (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹) := by rw [hinv]
      _ = (ratZToRatFuncHom (ratFuncToRatZHom y) *
            algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1) *
            (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹ := (mul_assoc _ _ _).symm
      _ = (y * algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1) *
            (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹ := by rw [hmul]
      _ = y * (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 *
            (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹) := mul_assoc _ _ _
      _ = y * 1 := by rw [hinv]
      _ = y := mul_one _
  let re : RatZ ≃+* RatFunc (RatFunc L) :=
    { toFun := ratZToRatFuncHom
      invFun := ratFuncToRatZHom
      left_inv := hleft
      right_inv := hright
      map_mul' := map_mul ratZToRatFuncHom
      map_add' := map_add ratZToRatFuncHom }
  refine AlgEquiv.ofRingEquiv (f := re) fun c => ?_
  change ratZToRatFuncHom (algebraMap (Polynomial BaseField) RatZ (Polynomial.C (algebraMap L BaseField c))) =
    algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C (algebraMap L (RatFunc L) c))
  rw [ratZToRatFuncHom_apply, Polynomial.map_C]
  congr 2
  exact baseFieldEquivRatFunc.commutes c

lemma ratZEquivRatFunc_algebraMap_poly (q : Polynomial BaseField) :
    ratZEquivRatFunc (algebraMap (Polynomial BaseField) RatZ q) =
      algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
        (q.map baseFieldEquivRatFunc.toRingHom) := by
  change ratZToRatFuncHom (algebraMap (Polynomial BaseField) RatZ q) = _
  exact ratZToRatFuncHom_apply q

lemma ratZEquivRatFunc_algebraMap_base (r : BaseField) :
    ratZEquivRatFunc (algebraMap BaseField RatZ r) =
      algebraMap (RatFunc L) (RatFunc (RatFunc L)) (baseFieldEquivRatFunc r) := by
  have h1 : algebraMap BaseField RatZ r = algebraMap (Polynomial BaseField) RatZ (Polynomial.C r) := rfl
  rw [h1, ratZEquivRatFunc_algebraMap_poly, Polynomial.map_C]
  rfl

lemma ratZEquivRatFunc_X :
    ratZEquivRatFunc (algebraMap (Polynomial BaseField) RatZ Polynomial.X) =
      (RatFunc.X : RatFunc (RatFunc L)) := by
  rw [ratZEquivRatFunc_algebraMap_poly, Polynomial.map_X]; rfl

/-- Canonical `L`-algebra isomorphism `RatZ ≃ₐ[L] K0Field L`. -/
def ratZEquivK0Field : RatZ ≃ₐ[L] K0Field L :=
  ratZEquivRatFunc.trans ((K0Field.equivRatFunc L).symm.restrictScalars L)

lemma ratZEquivK0Field_X :
    ratZEquivK0Field (algebraMap BaseField RatZ (algebraMap (Polynomial L) BaseField Polynomial.X)) =
      K0Field.X0 L := by
  unfold ratZEquivK0Field
  rw [AlgEquiv.trans_apply, ratZEquivRatFunc_algebraMap_base, baseFieldEquivRatFunc_X]
  rfl

lemma ratZEquivK0Field_z :
    ratZEquivK0Field (algebraMap (Polynomial BaseField) RatZ Polynomial.X) =
      K0Field.z0 L := by
  unfold ratZEquivK0Field
  rw [AlgEquiv.trans_apply, ratZEquivRatFunc_X]
  rfl

end FieldSetup

/-! ## Section 2: Localization of `Poly4` to `Poly3Z` and Unified `CurveK C hC` -/

section CurveKSetup

/-- Multiplicative submonoid of nonzero polynomials in `z = X 3` inside `Poly4`. -/
def poly4SubmonoidZ : Submonoid Poly4 where
  carrier := {s | ∃ f : Polynomial BaseField, f ≠ 0 ∧ s = Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) f}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_ne_zero hf hg, by rw [map_mul]⟩

lemma toPoly3Z_aeval_X3 (f : Polynomial BaseField) :
    toPoly3Z (Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) f) =
      MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ f) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
    have hC : toPoly3Z (MvPolynomial.C r) =
        MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ (Polynomial.C r)) := by
      unfold toPoly3Z; rw [MvPolynomial.eval₂Hom_C]; rfl
    have hX : toPoly3Z (MvPolynomial.X (3 : Fin 4)) =
        MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X) := by
      unfold toPoly3Z; rw [MvPolynomial.eval₂Hom_X']; rfl
    change toPoly3Z (MvPolynomial.C r) * toPoly3Z (MvPolynomial.X (3 : Fin 4)) ^ n = _
    rw [hC, hX]

lemma toPoly3Z_X_lt (i : Fin 3) :
    toPoly3Z (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
  fin_cases i <;> (unfold toPoly3Z; rw [MvPolynomial.eval₂Hom_X']; rfl)

lemma toPoly3Z_C (r : BaseField) :
    toPoly3Z (MvPolynomial.C r) = MvPolynomial.C (algebraMap BaseField RatZ r) := by
  unfold toPoly3Z; rw [MvPolynomial.eval₂Hom_C]; rfl

/-- Embed a `Fin 3` exponent into `Fin 4` with `z`-exponent `0`. -/
def embed3 (m : Fin 3 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2)

/-- Project a `Fin 4` exponent onto its first 3 coordinates `(0, 1, 2)`. -/
def proj3 (m : Fin 4 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2)

private lemma eq_of_proj3_eq_of_apply3 {m m' : Fin 4 →₀ ℕ}
    (hproj : proj3 m' = proj3 m) (h3 : m' 3 = m 3) : m' = m := by
  ext i
  fin_cases i
  · have h0 := DFunLike.congr_fun hproj 0; simpa [proj3] using h0
  · have h1 := DFunLike.congr_fun hproj 1; simpa [proj3] using h1
  · have h2 := DFunLike.congr_fun hproj 2; simpa [proj3] using h2
  · exact h3

lemma toPoly3Z_monomial_embed3 (m : Fin 3 →₀ ℕ) :
    toPoly3Z (MvPolynomial.monomial (embed3 m) (1 : BaseField)) =
      MvPolynomial.monomial m (1 : RatZ) := by
  have h4 : (MvPolynomial.monomial (embed3 m) (1 : BaseField) : Poly4) =
      MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four]
    simp [embed3]
  have h3 : (MvPolynomial.monomial m (1 : RatZ) : Poly3Z) =
      MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  rw [h4, h3, map_mul, map_mul, map_pow, map_pow, map_pow]
  have h0 : toPoly3Z (MvPolynomial.X (0 : Fin 4)) = MvPolynomial.X 0 := toPoly3Z_X_lt 0
  have h1 : toPoly3Z (MvPolynomial.X (1 : Fin 4)) = MvPolynomial.X 1 := toPoly3Z_X_lt 1
  have h2 : toPoly3Z (MvPolynomial.X (2 : Fin 4)) = MvPolynomial.X 2 := toPoly3Z_X_lt 2
  rw [h0, h1, h2]

private lemma toPoly3Z_monomial_eq (m : Fin 4 →₀ ℕ) (r : BaseField) :
    toPoly3Z (MvPolynomial.monomial m r) =
      MvPolynomial.monomial (proj3 m)
        (algebraMap (Polynomial BaseField) RatZ (Polynomial.monomial (m 3) r)) := by
  have hm_eq : (MvPolynomial.monomial m r : Poly4) =
      MvPolynomial.C r * MvPolynomial.monomial (embed3 (proj3 m)) 1 *
        MvPolynomial.X (3 : Fin 4) ^ m 3 := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four, Fin.prod_univ_four]
    have h0 : embed3 (proj3 m) 0 = m 0 := by simp [embed3, proj3]
    have h1 : embed3 (proj3 m) 1 = m 1 := by simp [embed3, proj3]
    have h2 : embed3 (proj3 m) 2 = m 2 := by simp [embed3, proj3]
    have h3 : embed3 (proj3 m) 3 = 0 := by simp [embed3]
    rw [h0, h1, h2, h3, pow_zero, mul_one]; ring
  rw [hm_eq, map_mul, map_mul, map_pow, toPoly3Z_C, toPoly3Z_monomial_embed3]
  have hX3 : toPoly3Z (MvPolynomial.X (3 : Fin 4)) =
      MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X) := by
    unfold toPoly3Z; rw [MvPolynomial.eval₂Hom_X']; rfl
  rw [hX3, ← map_pow, mul_comm (MvPolynomial.C _ * MvPolynomial.monomial (proj3 m) 1),
    ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
  congr 1
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_comm]; rfl

lemma toPoly3Z_coeff_eq (p : Poly4) (α : Fin 3 →₀ ℕ) :
    (toPoly3Z p).coeff α = algebraMap (Polynomial BaseField) RatZ
      (∑ m ∈ p.support.filter (fun m => proj3 m = α),
        Polynomial.monomial (m 3) (p.coeff m)) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum, map_sum]
  have hterm : ∀ m ∈ p.support,
      (toPoly3Z (MvPolynomial.monomial m (p.coeff m))).coeff α =
      if proj3 m = α then algebraMap (Polynomial BaseField) RatZ (Polynomial.monomial (m 3) (p.coeff m))
      else 0 := fun m _ => by
    rw [toPoly3Z_monomial_eq, MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]

lemma toPoly3Z_injective : Function.Injective toPoly3Z := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext m
  by_contra hm_ne
  have hm_supp : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hm_ne
  have h0 : (toPoly3Z p).coeff (proj3 m) = 0 := by rw [hp]; simp
  rw [toPoly3Z_coeff_eq] at h0
  have hpoly0 : (∑ m' ∈ p.support.filter (fun m' => proj3 m' = proj3 m),
      Polynomial.monomial (m' 3) (p.coeff m')) = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp h0
  have hc0 := congr_arg (fun q : Polynomial BaseField => q.coeff (m 3)) hpoly0
  rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc0
  have hterm : ∀ m' ∈ p.support.filter (fun m' => proj3 m' = proj3 m),
      Polynomial.lcoeff BaseField (m 3) (Polynomial.monomial (m' 3) (p.coeff m')) =
      if m' = m then p.coeff m else 0 := fun m' hm' => by
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hEq : m' = m
    · subst hEq; simp
    · have h3ne : m' 3 ≠ m 3 := fun h3 => hEq (eq_of_proj3_eq_of_apply3 (Finset.mem_filter.mp hm').2 h3)
      simp [h3ne, hEq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hc0
  have hm_filt : m ∈ p.support.filter (fun m' => proj3 m' = proj3 m) :=
    Finset.mem_filter.mpr ⟨hm_supp, rfl⟩
  rw [ite_eq_left hm_filt] at hc0
  exact hm_ne hc0

/-- `Poly3Z` is the localization of `Poly4` along `toPoly3Z` at `poly4SubmonoidZ`. -/
lemma isLocalization_poly3Z :
    letI : Algebra Poly4 Poly3Z := toPoly3Z.toAlgebra
    IsLocalization poly4SubmonoidZ Poly3Z := by
  let : Algebra Poly4 Poly3Z := toPoly3Z.toAlgebra
  refine
    { map_units := ?_
      surj := ?_
      exists_of_eq := ?_ }
  · rintro ⟨s, f, hf, rfl⟩
    change IsUnit (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) f))
    rw [toPoly3Z_aeval_X3]
    have hne : algebraMap (Polynomial BaseField) RatZ f ≠ 0 :=
      fun h0 => hf ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
    exact (IsUnit.mk0 _ hne).map MvPolynomial.C
  · intro g
    have hcoeff_clear : ∀ α : Fin 3 →₀ ℕ, ∃ (num : Polynomial BaseField) (den : Polynomial BaseField),
        den ≠ 0 ∧ g.coeff α * algebraMap (Polynomial BaseField) RatZ den =
          algebraMap (Polynomial BaseField) RatZ num := fun α => by
      obtain ⟨⟨num, ⟨den, hden⟩⟩, hEq⟩ :=
        IsLocalization.surj (nonZeroDivisors (Polynomial BaseField)) (g.coeff α)
      exact ⟨num, den, nonZeroDivisors.ne_zero hden, hEq⟩
    choose num den hden_ne hden_eq using hcoeff_clear
    let D : Polynomial BaseField := ∏ α ∈ g.support, den α
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α _ => hden_ne α
    let s : poly4SubmonoidZ := ⟨Polynomial.aeval (MvPolynomial.X 3) D, D, hD_ne, rfl⟩
    let h_poly : Poly4 := ∑ α ∈ g.support,
      Polynomial.aeval (MvPolynomial.X 3) (num α * ∏ β ∈ g.support.erase α, den β) *
        MvPolynomial.monomial (embed3 α) 1
    refine ⟨⟨h_poly, s⟩, ?_⟩
    change g * toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) D) = toPoly3Z h_poly
    rw [toPoly3Z_aeval_X3]
    conv_lhs => rw [g.as_sum, Finset.sum_mul]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [map_mul, toPoly3Z_aeval_X3, toPoly3Z_monomial_embed3, MvPolynomial.C_mul_monomial, mul_one,
      mul_comm, MvPolynomial.C_mul_monomial]
    congr 1
    have hD_split : D = den α * ∏ β ∈ g.support.erase α, den β :=
      (Finset.mul_prod_erase g.support den hα).symm
    rw [hD_split, map_mul, map_mul]
    calc algebraMap (Polynomial BaseField) RatZ (den α) *
            algebraMap (Polynomial BaseField) RatZ (∏ β ∈ g.support.erase α, den β) * g.coeff α
        = (g.coeff α * algebraMap (Polynomial BaseField) RatZ (den α)) *
            algebraMap (Polynomial BaseField) RatZ (∏ β ∈ g.support.erase α, den β) := by ring
      _ = algebraMap (Polynomial BaseField) RatZ (num α) *
            algebraMap (Polynomial BaseField) RatZ (∏ β ∈ g.support.erase α, den β) := by
          rw [hden_eq α]
  · intro x y hxy
    refine ⟨1, ?_⟩
    change (1 : Poly4) * x = (1 : Poly4) * y
    rw [one_mul, one_mul]
    exact toPoly3Z_injective hxy

lemma isPrime_map_toPoly3Z {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) :
    (C.map toPoly3Z).IsPrime := by
  let : Algebra Poly4 Poly3Z := toPoly3Z.toAlgebra
  have hloc := isLocalization_poly3Z
  have hdisj : Disjoint (poly4SubmonoidZ : Set Poly4) (C : Set Poly4) := by
    rw [Set.disjoint_left]
    rintro _ ⟨f, hf, rfl⟩ hmem
    exact hC.dom_z f hf hmem
  exact IsLocalization.isPrime_of_isPrime_disjoint poly4SubmonoidZ Poly3Z C hC.isPrime hdisj

lemma comap_map_toPoly3Z {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) :
    (C.map toPoly3Z).comap toPoly3Z = C := by
  let : Algebra Poly4 Poly3Z := toPoly3Z.toAlgebra
  have hloc := isLocalization_poly3Z
  apply le_antisymm
  · intro p hp
    change toPoly3Z p ∈ C.map (algebraMap Poly4 Poly3Z) at hp
    rw [IsLocalization.mem_map_algebraMap_iff poly4SubmonoidZ Poly3Z] at hp
    obtain ⟨⟨⟨c, hcC⟩, ⟨s, f, hf, rfl⟩⟩, hEq⟩ := hp
    have hmul : Polynomial.aeval (MvPolynomial.X 3) f * p = c :=
      toPoly3Z_injective (by rw [map_mul, mul_comm]; exact hEq)
    have hmem : Polynomial.aeval (MvPolynomial.X 3) f * p ∈ C := hmul ▸ hcC
    exact (hC.isPrime.mem_or_mem hmem).resolve_left (hC.dom_z f hf)
  · exact Ideal.le_comap_map

lemma isMaximal_map_toPoly3Z {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) :
    (C.map toPoly3Z).IsMaximal := by
  have : (C.map toPoly3Z).IsPrime := isPrime_map_toPoly3Z hC
  have : IsDomain (Poly3Z ⧸ C.map toPoly3Z) := Ideal.Quotient.isDomain _
  have : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z) := hC.fin_over_z
  have : Algebra.IsIntegral RatZ (Poly3Z ⧸ C.map toPoly3Z) :=
    Algebra.IsIntegral.of_finite RatZ _
  have hinj : Function.Injective (algebraMap RatZ (Poly3Z ⧸ C.map toPoly3Z)) :=
    RingHom.injective _
  have hfield : IsField (Poly3Z ⧸ C.map toPoly3Z) :=
    (Algebra.IsIntegral.isField_iff_isField (R := RatZ) (S := Poly3Z ⧸ C.map toPoly3Z) hinj).mp
      (Field.toIsField RatZ)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient (C.map toPoly3Z)).mpr hfield

/-- Unified diamond-free function field `CurveK C hC` wrapping `Poly3Z ⧸ C.map toPoly3Z` for an
isolated curve `C` satisfying `hC : IsolatedCurve22J k L0 C`, carrying global diamond-free `Field`,
`Algebra L`, `Algebra (K0Field L)`, `IsScalarTower L (K0Field L) (CurveK C hC)`,
`FiniteDimensional (K0Field L)`, and `Algebra.IsSeparable (K0Field L)` instances. -/
structure CurveK {k : ℕ} {L0 : ℕ × ℕ × ℕ} (C : Ideal Poly4) (_hC : IsolatedCurve22J k L0 C) where
  val : Poly3Z ⧸ C.map toPoly3Z

namespace CurveK

variable {k : ℕ} {L0 : ℕ × ℕ × ℕ} (C : Ideal Poly4) (hC : IsolatedCurve22J k L0 C)

/-- Underlying type equivalence `CurveK C hC ≃ Poly3Z ⧸ C.map toPoly3Z`. -/
def equivQuot : CurveK C hC ≃ (Poly3Z ⧸ C.map toPoly3Z) where
  toFun := CurveK.val
  invFun := CurveK.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instField : Field (CurveK C hC) :=
  letI : (C.map toPoly3Z).IsMaximal := isMaximal_map_toPoly3Z hC
  letI : Field (Poly3Z ⧸ C.map toPoly3Z) := Ideal.Quotient.field (C.map toPoly3Z)
  (equivQuot C hC).field

/-- Ring isomorphism `CurveK C hC ≃+* Poly3Z ⧸ C.map toPoly3Z`. -/
def ringEquivQuot : CurveK C hC ≃+* (Poly3Z ⧸ C.map toPoly3Z) where
  toFun := CurveK.val
  invFun := CurveK.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Quotient map `Poly3Z →+* CurveK C hC` typed directly against `CurveK.instField`. -/
def mkQuot : Poly3Z →+* CurveK C hC :=
  (ringEquivQuot C hC).symm.toRingHom.comp (Ideal.Quotient.mk (C.map toPoly3Z))

/-- `RatZ`-algebra structure on `CurveK C hC` (built on `instField` so there is zero diamond!). -/
instance instAlgebraRatZ : Algebra RatZ (CurveK C hC) :=
  ((mkQuot C hC).comp MvPolynomial.C).toAlgebra

/-- `K0Field L`-algebra structure transported along `ratZEquivK0Field.symm`. -/
instance instAlgebraK0 : Algebra (K0Field L) (CurveK C hC) :=
  ((algebraMap RatZ (CurveK C hC)).comp ratZEquivK0Field.symm.toRingHom).toAlgebra

/-- `L`-algebra structure factored through `K0Field L` (definitionally tower-compatible). -/
instance instAlgebraL : Algebra L (CurveK C hC) :=
  ((algebraMap (K0Field L) (CurveK C hC)).comp (algebraMap L (K0Field L))).toAlgebra

instance instIsScalarTowerLK0 : IsScalarTower L (K0Field L) (CurveK C hC) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Canonical ring homomorphism `Poly4 →+* CurveK C hC` with kernel `C`. -/
def fromPoly4 : Poly4 →+* CurveK C hC :=
  (mkQuot C hC).comp toPoly3Z

lemma fromPoly4_eq_mk_toPoly3Z (p : Poly4) :
    fromPoly4 C hC p = CurveK.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p)) := rfl

lemma fromPoly4_C (r : BaseField) :
    fromPoly4 C hC (MvPolynomial.C r) =
      algebraMap RatZ (CurveK C hC) (algebraMap BaseField RatZ r) := by
  rw [fromPoly4_eq_mk_toPoly3Z, toPoly3Z_C]; rfl

lemma fromPoly4_X3 :
    fromPoly4 C hC (MvPolynomial.X (3 : Fin 4)) =
      algebraMap (K0Field L) (CurveK C hC) (K0Field.z0 L) := by
  rw [fromPoly4_eq_mk_toPoly3Z]
  have h1 : toPoly3Z (MvPolynomial.X (3 : Fin 4)) =
      MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X) := by
    unfold toPoly3Z; rw [MvPolynomial.eval₂Hom_X']; rfl
  rw [h1]
  change algebraMap RatZ (CurveK C hC) (algebraMap (Polynomial BaseField) RatZ Polynomial.X) =
    algebraMap RatZ (CurveK C hC) (ratZEquivK0Field.symm (K0Field.z0 L))
  rw [← ratZEquivK0Field_z, AlgEquiv.symm_apply_apply]

lemma fromPoly4_C_baseField (r : BaseField) :
    fromPoly4 C hC (MvPolynomial.C r) =
      algebraMap (K0Field L) (CurveK C hC)
        (algebraMap (RatFunc L) (K0Field L) (baseFieldEquivRatFunc r)) := by
  rw [fromPoly4_C]
  change algebraMap RatZ (CurveK C hC) (algebraMap BaseField RatZ r) =
    algebraMap RatZ (CurveK C hC)
      (ratZEquivK0Field.symm (algebraMap (RatFunc L) (K0Field L) (baseFieldEquivRatFunc r)))
  congr 1
  apply ratZEquivK0Field.injective
  rw [AlgEquiv.apply_symm_apply]
  unfold ratZEquivK0Field
  rw [AlgEquiv.trans_apply, ratZEquivRatFunc_algebraMap_base]
  rfl

lemma fromPoly4_X0_base :
    fromPoly4 C hC (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)) =
      algebraMap (K0Field L) (CurveK C hC) (K0Field.X0 L) := by
  rw [fromPoly4_C_baseField, baseFieldEquivRatFunc_X]; rfl

lemma ker_fromPoly4 : RingHom.ker (fromPoly4 C hC) = C := by
  ext p
  rw [RingHom.mem_ker, fromPoly4_eq_mk_toPoly3Z]
  change CurveK.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p)) = CurveK.mk 0 ↔ p ∈ C
  rw [show (CurveK.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p)) = CurveK.mk 0) ↔
      Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p) = 0 from
      ⟨fun h => congr_arg CurveK.val h, fun h => congr_arg CurveK.mk h⟩,
    Ideal.Quotient.eq_zero_iff_mem]
  have h := comap_map_toPoly3Z hC
  exact ⟨fun hp => by rw [← h]; exact hp, fun hp => by rw [← h] at hp; exact hp⟩

/-- `RatZ`-linear equivalence between `CurveK C hC` and `Poly3Z ⧸ C.map toPoly3Z`. -/
def toQuotEquiv : CurveK C hC ≃ₗ[RatZ] (Poly3Z ⧸ C.map toPoly3Z) where
  toFun := CurveK.val
  invFun := CurveK.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective x.val
    change Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.C r) * x.val = r • x.val
    rw [← hp, ← map_mul, ← MvPolynomial.smul_eq_C_mul]
    exact map_smul (Ideal.Quotient.mkₐ RatZ (C.map toPoly3Z)) r p

instance instFiniteDimensionalRatZ : FiniteDimensional RatZ (CurveK C hC) :=
  haveI : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z) := hC.fin_over_z
  (toQuotEquiv C hC).symm.finiteDimensional

instance instFiniteDimensionalK0 : FiniteDimensional (K0Field L) (CurveK C hC) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := RatZ) (M := CurveK C hC)
  refine Module.Finite.of_fg_top ⟨s, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span RatZ (s : Set (CurveK C hC)) := by rw [hs]; trivial
  refine Submodule.span_induction
    (p := fun y _ => y ∈ Submodule.span (K0Field L) (s : Set (CurveK C hC)))
    (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
    (fun r y _ hy => ?_) hx
  have hsmul : r • y = (ratZEquivK0Field r) • y := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change algebraMap RatZ (CurveK C hC) r * y =
      algebraMap RatZ (CurveK C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r)) * y
    rw [AlgEquiv.symm_apply_apply]
  rw [hsmul]
  exact Submodule.smul_mem _ _ hy

lemma finrank_K0_eq :
    Module.finrank (K0Field L) (CurveK C hC) = Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) := by
  let b := Module.finBasis RatZ (CurveK C hC)
  let e : CurveK C hC ≃ₗ[K0Field L] (Fin (Module.finrank RatZ (CurveK C hC)) → K0Field L) :=
    { toFun := fun x i => ratZEquivK0Field (b.repr x i)
      invFun := fun v => ∑ i, (ratZEquivK0Field.symm (v i)) • b i
      map_add' := fun x y => funext fun i => by simp [map_add]
      map_smul' := fun r x => funext fun i => by
        have hsmul : r • x = (ratZEquivK0Field.symm r) • x := by
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
          AlgEquiv.apply_symm_apply]; rfl
      left_inv := fun x => by
        dsimp only
        conv_rhs => rw [← b.sum_repr x]
        refine Finset.sum_congr rfl fun i _ => by rw [AlgEquiv.symm_apply_apply]
      right_inv := fun v => funext fun i => by
        dsimp only
        rw [map_sum]
        change ratZEquivK0Field ((Finsupp.applyAddHom i)
          (∑ x, b.repr (ratZEquivK0Field.symm (v x) • b x))) = v i
        rw [map_sum, Finset.sum_eq_single i]
        · simp [AlgEquiv.apply_symm_apply]
        · intro j _ hji; simp [hji.symm]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot }
  rw [e.finrank_eq, Module.finrank_fin_fun, (toQuotEquiv C hC).finrank_eq]

/-- Any irreducible polynomial with nonzero derivative over a field is separable. -/
lemma separable_of_irreducible_deriv_ne_zero {E : Type*} [Field E] {p : Polynomial E}
    (hp : Irreducible p) (hder : p.derivative ≠ 0) : p.Separable := by
  refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
  have hdeg_ne : p.natDegree ≠ 0 := fun h0 =>
    hder (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
  have hle : p.natDegree ≤ p.derivative.natDegree := Polynomial.natDegree_le_of_dvd hdvd hder
  have hlt : p.derivative.natDegree < p.natDegree := Polynomial.natDegree_derivative_lt hdeg_ne
  omega

/-- Any finite field extension of degree `< p` over a field of characteristic `p` (`p` prime) is
separable. -/
lemma isSeparable_of_finrank_lt_char {E F : Type*} [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F] {p : ℕ} [CharP E p] (_hp : Nat.Prime p)
    (hlt : Module.finrank E F < p) :
    Algebra.IsSeparable E F := by
  refine ⟨fun x => ?_⟩
  have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  have hirr : Irreducible (minpoly E x) := minpoly.irreducible hint
  have hdeg_pos : 0 < (minpoly E x).natDegree := minpoly.natDegree_pos hint
  have hdeg_le : (minpoly E x).natDegree ≤ Module.finrank E F := by
    let b := IntermediateField.adjoin.powerBasis hint
    have h1 : b.dim = (minpoly E x).natDegree := rfl
    have h2 : Module.finrank E (IntermediateField.adjoin E ({x} : Set F)) = b.dim := b.finrank
    have h3 : Module.finrank E (IntermediateField.adjoin E ({x} : Set F)) ≤ Module.finrank E F :=
      Submodule.finrank_le (IntermediateField.adjoin E ({x} : Set F)).toSubmodule
    omega
  have hdeg_lt : (minpoly E x).natDegree < p := lt_of_le_of_lt hdeg_le hlt
  have hderiv_ne : (minpoly E x).derivative ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q : Polynomial E => q.coeff ((minpoly E x).natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg_pos,
      Polynomial.coeff_natDegree, (minpoly.monic hint).leadingCoeff, one_mul,
      ← Nat.cast_add_one, Nat.sub_add_cancel hdeg_pos] at hc
    have hdvd : p ∣ (minpoly E x).natDegree := (CharP.cast_eq_zero_iff E p _).mp hc
    exact Nat.not_lt_of_ge (Nat.le_of_dvd hdeg_pos hdvd) hdeg_lt
  exact separable_of_irreducible_deriv_ne_zero hirr hderiv_ne

instance instIsSeparableK0 : Algebra.IsSeparable (K0Field L) (CurveK C hC) := by
  have : CharP RatZ p7000 := charP_ratZ
  have : CharP (K0Field L) p7000 :=
    charP_of_injective_ringHom ratZEquivK0Field.toRingHom.injective p7000
  have hlt : Module.finrank (K0Field L) (CurveK C hC) < p7000 := by
    rw [finrank_K0_eq C hC]; exact hC.deg_lt_p
  exact isSeparable_of_finrank_lt_char prime_p7000 hlt

lemma tame_K0 :
    ringChar L = 0 ∨ Module.finrank (K0Field L) (CurveK C hC) < ringChar L := by
  right
  rw [ringChar_L, finrank_K0_eq C hC]
  exact hC.deg_lt_p

end CurveK

end CurveKSetup

/-! ## Section 3: Bezoutian Spanning on `CurveK C hC` and `FiberX L (CurveK C hC)` -/

section BezoutianBridge

/-- **Proposition A.6 on `CurveK C hC`:** the images of the 3-cap monomials in
`Support3Cap3 L0.1 L0.2.1 L0.2.2` span `FiberX L (CurveK C hC)` over `RatFunc (RatFunc L)`. -/
theorem support3Cap3_spans_curveK {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) :
    Submodule.span (RatFunc (RatFunc L))
      ((fun m => TameJung7000.toFX L (CurveK C hC)
        (CurveK.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
          Support3Cap3 L0.1 L0.2.1 L0.2.2) = ⊤ := by
  have : (C.map toPoly3Z).IsMaximal := isMaximal_map_toPoly3Z hC
  let : Field (Poly3Z ⧸ C.map toPoly3Z) := Ideal.Quotient.field (C.map toPoly3Z)
  have : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z) := hC.fin_over_z
  have : CharP RatZ p7000 := charP_ratZ
  have : Algebra.IsSeparable RatZ (Poly3Z ⧸ C.map toPoly3Z) :=
    CurveK.isSeparable_of_finrank_lt_char prime_p7000 hC.deg_lt_p
  obtain ⟨s, P, _, hs1, hs2, hs3, hP, hmin⟩ := hC.isolated
  have hspan_ratZ :=
    BezoutianSpan7000.support3Cap3_spans_of_isMinimalPrime (C.map toPoly3Z) L0 s P
      hs1 hs2 hs3 hP hmin
  rw [eq_top_iff]
  intro x _
  let xQ : Poly3Z ⧸ C.map toPoly3Z := CurveK.toQuotEquiv C hC ((TameJung7000.toFX L (CurveK C hC)).symm x)
  have hx_mem : xQ ∈ Submodule.span RatZ
      ((fun α => Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1 : RatZ))) ''
        Cap3 L0.1 L0.2.1 L0.2.2) := by
    rw [hspan_ratZ]; trivial
  have hmem := Submodule.span_induction
    (p := fun y _ =>
      TameJung7000.toFX L (CurveK C hC) ((CurveK.toQuotEquiv C hC).symm y) ∈
        Submodule.span (RatFunc (RatFunc L))
          ((fun m => TameJung7000.toFX L (CurveK C hC)
            (CurveK.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
              Support3Cap3 L0.1 L0.2.1 L0.2.2))
    (by
      rintro _ ⟨α, hα, rfl⟩
      refine Submodule.subset_span ⟨α, hα, ?_⟩
      change TameJung7000.toFX L (CurveK C hC) (CurveK.fromPoly4 C hC (MvPolynomial.monomial (embed3 α) 1)) =
        TameJung7000.toFX L (CurveK C hC) ((CurveK.toQuotEquiv C hC).symm
          (Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1 : RatZ))))
      congr 1
      rw [CurveK.fromPoly4_eq_mk_toPoly3Z, toPoly3Z_monomial_embed3]; rfl)
    (by rw [map_zero, map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add, map_add]; exact Submodule.add_mem _ ha hb)
    (fun r y _ hy => by
      have hsmul : TameJung7000.toFX L (CurveK C hC) ((CurveK.toQuotEquiv C hC).symm (r • y)) =
          (ratZEquivRatFunc r) • TameJung7000.toFX L (CurveK C hC) ((CurveK.toQuotEquiv C hC).symm y) := by
        rw [map_smul]
        change TameJung7000.toFX L (CurveK C hC) (algebraMap RatZ (CurveK C hC) r * (CurveK.toQuotEquiv C hC).symm y) =
          algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (ratZEquivRatFunc r) *
            TameJung7000.toFX L (CurveK C hC) ((CurveK.toQuotEquiv C hC).symm y)
        rw [map_mul]
        congr 1
        change algebraMap RatZ (CurveK C hC) r =
          algebraMap RatZ (CurveK C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r))
        rw [AlgEquiv.symm_apply_apply]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hy) hx_mem
  simpa [xQ] using hmem

end BezoutianBridge

/-! ## Section 4: Exact 3-Cap Degree Bridge (`deg3Cap C L0 = deg (poleDiv3Cap hC)`) -/

section Deg3CapBridge

/-- Generic helper: over an infinite field `F`, a finite collection of proper `F`-subspaces of a
vector space `V` cannot cover `V`. -/
lemma exists_notMem_biUnion_of_infinite {F V : Type*} [Field F] [Infinite F]
    [AddCommGroup V] [Module F V] {ι : Type*} (s : Finset ι) (H : ι → Submodule F V)
    (hproper : ∀ i ∈ s, H i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ H i := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨v, hv⟩ := ih (fun i hi => hproper i (Finset.mem_insert_of_mem hi))
    by_cases hva : v ∉ H a
    · exact ⟨v, fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hva
        · exact hv i hit⟩
    · push Not at hva
      have hex_w : ∃ w : V, w ∉ H a := by
        by_contra hall; push Not at hall
        exact hproper a (Finset.mem_insert_self a t) (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨w, hw⟩ := hex_w
      have hbad_sub : ∀ i ∈ t, Set.Subsingleton {c : F | v + c • w ∈ H i} := fun i hi c₁ hc₁ c₂ hc₂ => by
        by_contra hne
        have hsub : (c₁ - c₂) • w ∈ H i := by
          have := (H i).sub_mem hc₁ hc₂
          simpa [sub_smul] using this
        have hw_i : w ∈ H i := by
          have := (H i).smul_mem (c₁ - c₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have hv_i : v ∈ H i := by
          have := (H i).sub_mem hc₁ ((H i).smul_mem c₁ hw_i)
          simpa using this
        exact hv i hi hv_i
      have hbad_fin : (⋃ i ∈ t, {c : F | v + c • w ∈ H i}).Finite :=
        t.finite_toSet.biUnion fun i hi => (hbad_sub i hi).finite
      have hex_c : ∃ c : F, c ≠ 0 ∧ c ∉ ⋃ i ∈ t, {c : F | v + c • w ∈ H i} := by
        have hfin' : ({(0 : F)} ∪ ⋃ i ∈ t, {c : F | v + c • w ∈ H i}).Finite :=
          (Set.finite_singleton 0).union hbad_fin
        obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset hfin'.toFinset
        rw [Set.Finite.mem_toFinset] at hc
        exact ⟨c, fun h0 => hc (Or.inl h0), fun hmem => hc (Or.inr hmem)⟩
      obtain ⟨c, hc0, hc_not⟩ := hex_c
      refine ⟨v + c • w, fun i hi => ?_⟩
      by_cases hia : i = a
      · subst hia
        intro hmem
        have hcw : c • w ∈ H i := by
          have := (H i).sub_mem hmem hva; simpa using this
        have hwa : w ∈ H i := by
          have := (H i).smul_mem c⁻¹ hcw
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
        exact hw hwa
      · have hit : i ∈ t := (Finset.mem_insert.mp hi).resolve_left hia
        intro hmem
        exact hc_not (Set.mem_biUnion hit hmem)

/-- Effective `rrSpace` upper bound on ANY function field `(F, K)` (not requiring `F` constant):
if `0 ≤ D`, then `(Module.finrank F (rrSpace F K D) : ℤ) ≤ Divisor.deg F K D + [constField F K : F]`. -/
lemma finrank_rrSpace_le_deg_add_constRank {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [Algebra F[X] K] [IsScalarTower F F[X] K] [IsScalarTower F[X] (RatFunc F) K]
    [Algebra (InftyRing F) K] [IsScalarTower F (InftyRing F) K]
    [IsScalarTower (InftyRing F) (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K]
    {D : Divisor F K} (hD : 0 ≤ D) :
    letI := ConstFiber.finiteDimensional_constField F K
    (Module.finrank F (rrSpace F K D) : ℤ) ≤
      Divisor.deg F K D + (Module.finrank F (constField F K) : ℤ) := by
  let : FiniteDimensional F (constField F K) := ConstFiber.finiteDimensional_constField F K
  obtain ⟨e, hval_eq, _, hdeg_eq⟩ := ConstFiber.exists_place_equiv_constField F K
  let F' := constField F K
  let K' := ConstFiber F K
  let D' : Divisor F' K' := Finsupp.equivMapDomain e D
  have hD'_apply : ∀ P : Place F K, D' (e P) = D P := fun P => by
    dsimp only [D']; rw [Finsupp.equivMapDomain_apply, e.symm_apply_apply]
  have hD'_nonneg : 0 ≤ D' := fun Q => by
    obtain ⟨P, rfl⟩ := e.surjective Q
    rw [Finsupp.zero_apply, hD'_apply]; exact hD P
  have hdeg_D : Divisor.deg F K D = (Module.finrank F F' : ℤ) * Divisor.deg F' K' D' := by
    unfold Divisor.deg
    have hD'_eq : D' = D.mapDomain e := Finsupp.equivMapDomain_eq_mapDomain e D
    rw [hD'_eq, Finsupp.sum_mapDomain_index_inj e.injective, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [hdeg_eq P, Nat.cast_mul]; ring
  let : Module F (rrSpace F' K' D') := Module.compHom (rrSpace F' K' D') (algebraMap F F')
  have : IsScalarTower F F' (rrSpace F' K' D') := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let eqSet : rrSpace F K D ≃ₗ[F] (rrSpace F' K' D') :=
    { toFun := fun x => ⟨x.1, fun Q => by
        obtain ⟨P, rfl⟩ := e.surjective Q
        rw [hval_eq P x.1, hD'_apply P]; exact x.2 P⟩
      invFun := fun y => ⟨y.1, fun P => by
        have h := y.2 (e P); rwa [hval_eq P y.1, hD'_apply P] at h⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun c x => Subtype.ext (by
        change c • (x.1 : K) = (algebraMap F F' c) • (x.1 : K)
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl)
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hfinrank_eq : Module.finrank F (rrSpace F K D) =
      Module.finrank F F' * Module.finrank F' (rrSpace F' K' D') := by
    rw [eqSet.finrank_eq]
    exact (Module.finrank_mul_finrank F F' (rrSpace F' K' D')).symm
  have hrr := CurveRR7000.riemannRoch F' K' D'
  have hW_mono : rrSpace F' K' (canonicalDiv F' K' - D') ≤ rrSpace F' K' (canonicalDiv F' K') :=
    rrSpace_mono F' K' (sub_le_self _ hD'_nonneg)
  have hlW_le : rrDim F' K' (canonicalDiv F' K' - D') ≤ genus F' K' := by
    have hspec := CurveRR7000.speciality_eq_rrDim_canonical_sub F' K' 0
    rw [sub_zero] at hspec
    change Module.finrank F' (rrSpace F' K' (canonicalDiv F' K' - D')) ≤ speciality F' K' 0
    rw [hspec]
    exact Submodule.finrank_mono hW_mono
  have hlD'_le : (Module.finrank F' (rrSpace F' K' D') : ℤ) ≤ Divisor.deg F' K' D' + 1 := by
    change (rrDim F' K' D' : ℤ) ≤ _; omega
  rw [hfinrank_eq, hdeg_D, Nat.cast_mul]
  have hr_nn : (0 : ℤ) ≤ (Module.finrank F F' : ℤ) := Nat.cast_nonneg _
  nlinarith

/-- Generic `ℚ[X]` degree-1 sandwich lemma: if `P : ℚ[X]` satisfies
`e * (N - M₁) ≤ P.eval (N : ℚ) ≤ e * N + C_up` for all sufficiently large `N : ℕ`, then
`P.coeff 1 = (e : ℚ)`. -/
lemma poly_coeff_one_eq_of_linear_sandwich (P : Polynomial ℚ) (e M₁ C_up N₀ : ℕ)
    (hlo : ∀ N ≥ N₀, (e : ℚ) * ((N : ℚ) - (M₁ : ℚ)) ≤ P.eval (N : ℚ))
    (hhi : ∀ N ≥ N₀, P.eval (N : ℚ) ≤ (e : ℚ) * (N : ℚ) + (C_up : ℚ)) :
    P.coeff 1 = (e : ℚ) := by
  have hdeg_le : P.natDegree ≤ 1 := by
    by_contra hgt; push Not at hgt
    let d := P.natDegree
    have hd2 : 2 ≤ d := hgt
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hgt; omega)
    let B : ℚ := ∑ i ∈ Finset.range d, |P.coeff i|
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdiff : ∀ N : ℕ, 1 ≤ N →
        |P.eval (N : ℚ) - P.leadingCoeff * (N : ℚ) ^ d| ≤ B * (N : ℚ) ^ (d - 1) := fun N hN1 => by
      have hN1_q : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN1
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
        add_sub_cancel_right]
      calc |∑ i ∈ Finset.range d, P.coeff i * (N : ℚ) ^ i|
          ≤ ∑ i ∈ Finset.range d, |P.coeff i * (N : ℚ) ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range d, |P.coeff i| * (N : ℚ) ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) N)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hN1_q (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (abs_nonneg _)
        _ = B * (N : ℚ) ^ (d - 1) := by rw [Finset.sum_mul]
    let K_big : ℚ := (B + (e : ℚ) + (C_up : ℚ) + (e : ℚ) * (M₁ : ℚ) + 2) / |P.leadingCoeff|
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt K_big
    let N : ℕ := max (max N₀ 1) N₁
    have hN_ge0 : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hN_ge1 : 1 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hN_ge1q : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN_ge1
    have hN_gt : K_big < (N : ℚ) := lt_of_lt_of_le hN₁ (by exact_mod_cast le_max_right _ _)
    have hlc_pos : 0 < |P.leadingCoeff| := abs_pos.mpr hlc_ne
    have hN_mul : B + (e : ℚ) + (C_up : ℚ) + (e : ℚ) * (M₁ : ℚ) + 2 < |P.leadingCoeff| * (N : ℚ) := by
      have := (div_lt_iff₀ hlc_pos).mp hN_gt
      linarith
    have hpow_ge : (N : ℚ) ≤ (N : ℚ) ^ (d - 1) := by
      calc (N : ℚ) = (N : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℚ) ^ (d - 1) := pow_le_pow_right₀ hN_ge1q (by omega)
    have hpow_pos : (0 : ℚ) < (N : ℚ) ^ (d - 1) := pow_pos (by linarith) _
    have hNd_eq : (N : ℚ) ^ d = (N : ℚ) * (N : ℚ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    have hlo_N := hlo N hN_ge0
    have hhi_N := hhi N hN_ge0
    have hP_abs : |P.eval (N : ℚ)| ≤ ((e : ℚ) + (C_up : ℚ) + (e : ℚ) * (M₁ : ℚ)) * (N : ℚ) ^ (d - 1) := by
      rw [abs_le]
      have h1 : (e : ℚ) * (N : ℚ) + (C_up : ℚ) ≤
          ((e : ℚ) + (C_up : ℚ) + (e : ℚ) * (M₁ : ℚ)) * (N : ℚ) ^ (d - 1) := by nlinarith
      have h2 : -(((e : ℚ) + (C_up : ℚ) + (e : ℚ) * (M₁ : ℚ)) * (N : ℚ) ^ (d - 1)) ≤
          (e : ℚ) * ((N : ℚ) - (M₁ : ℚ)) := by nlinarith
      exact ⟨le_trans h2 hlo_N, le_trans hhi_N h1⟩
    have htri := abs_sub_abs_le_abs_sub (P.leadingCoeff * (N : ℚ) ^ d) (P.eval (N : ℚ))
    rw [abs_sub_comm] at htri
    have hd_N := hdiff N hN_ge1
    rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) N), hNd_eq] at htri
    rw [hNd_eq] at hd_N
    nlinarith
  have heval_lin : ∀ x : ℚ, P.eval x = P.coeff 0 + P.coeff 1 * x := fun x => by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le), Finset.sum_range_succ,
      Finset.sum_range_one]
    simp
  by_contra hne
  have hpos : 0 < |P.coeff 1 - (e : ℚ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let K_b : ℚ := (|P.coeff 0| + (C_up : ℚ) + (e : ℚ) * (M₁ : ℚ) + 1) / |P.coeff 1 - (e : ℚ)|
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt K_b
  let N : ℕ := max N₀ N₁
  have hN_ge0 : N₀ ≤ N := le_max_left _ _
  have hN_gt : K_b < (N : ℚ) := lt_of_lt_of_le hN₁ (by exact_mod_cast le_max_right _ _)
  have hmul : |P.coeff 0| + (C_up : ℚ) + (e : ℚ) * (M₁ : ℚ) + 1 < |P.coeff 1 - (e : ℚ)| * (N : ℚ) := by
    have := (div_lt_iff₀ hpos).mp hN_gt; linarith
  have hlo_N := hlo N hN_ge0
  have hhi_N := hhi N hN_ge0
  rw [heval_lin] at hlo_N hhi_N
  have habs_le : |(P.coeff 1 - (e : ℚ)) * (N : ℚ)| ≤ |P.coeff 0| + (C_up : ℚ) + (e : ℚ) * (M₁ : ℚ) := by
    rw [abs_le]
    have h0 := neg_abs_le (P.coeff 0)
    have h1 := le_abs_self (P.coeff 0)
    constructor <;> nlinarith
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) N)] at habs_le
  linarith

private lemma place_ord_zero {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [Algebra F[X] K] [IsScalarTower F F[X] K] [IsScalarTower F[X] (RatFunc F) K]
    [Algebra (InftyRing F) K] [IsScalarTower F (InftyRing F) K]
    [IsScalarTower (InftyRing F) (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K]
    (v : Place F K) :
    Place.ord F K v 0 = 0 := by
  simp [Place.ord]

private lemma toNat_max_zero_neg_mul_le (e : ℕ) (a : ℤ) :
    (max 0 (-((e : ℤ) * a))).toNat ≤ e * (max 0 (-a)).toNat := by
  rcases le_or_gt 0 a with ha | ha
  · have h1 : (0 : ℤ) ≤ (e : ℤ) * a := mul_nonneg (Nat.cast_nonneg e) ha
    have h2 : max 0 (-((e : ℤ) * a)) = 0 := max_eq_left (by linarith)
    rw [h2]; simp
  · have h1 : (max 0 (-a)).toNat = (-a).toNat := by congr 1; exact max_eq_right (by omega)
    have h2 : (max 0 (-((e : ℤ) * a))).toNat = (-((e : ℤ) * a)).toNat := by
      congr 1; exact max_eq_right (by nlinarith [Nat.cast_nonneg (α := ℤ) e])
    rw [h1, h2]
    zify
    have ha1 : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    have ha2 : ((-((e : ℤ) * a)).toNat : ℤ) = -((e : ℤ) * a) :=
      Int.toNat_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℤ) e])
    rw [ha1, ha2]; ring_nf; exact le_rfl

private lemma exists_max_3cap_nat (d t u a pY pZ pE pz : ℕ) (hut : u ≤ t) (htd : t ≤ d) :
    ∃ (m0 m1 m2 m3 : ℕ),
      m0 + m1 + m2 ≤ d ∧ m1 + m2 ≤ t ∧ m2 ≤ u ∧ m3 ≤ a ∧
      (0 < m0 → 0 < pY) ∧ (0 < m1 → 0 < pZ) ∧ (0 < m2 → 0 < pE) ∧ (0 < m3 → 0 < pz) ∧
      m0 * pY + m1 * pZ + m2 * pE + m3 * pz =
        (d - t) * pY + (t - u) * max pY pZ + u * max (max pY pZ) pE + a * pz := by
  let m3 := if 0 < pz then a else 0
  have hm3_le : m3 ≤ a := by dsimp only [m3]; split_ifs <;> omega
  have hm3_pos : 0 < m3 → 0 < pz := by dsimp only [m3]; split_ifs <;> omega
  have hm3_eq : m3 * pz = a * pz := by dsimp only [m3]; split_ifs <;> simp_all
  rcases le_total pY pZ with hYZ | hZY
  · rw [max_eq_right hYZ]
    rcases le_total pZ pE with hZE | hEZ
    · rw [max_eq_right hZE]
      refine ⟨if 0 < pY then d - t else 0, if 0 < pZ then t - u else 0, if 0 < pE then u else 0, m3,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, hm3_le,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, hm3_pos, ?_⟩
      have h1 : (if 0 < pY then d - t else 0) * pY = (d - t) * pY := by split_ifs <;> simp_all
      have h2 : (if 0 < pZ then t - u else 0) * pZ = (t - u) * pZ := by split_ifs <;> simp_all
      have h3 : (if 0 < pE then u else 0) * pE = u * pE := by split_ifs <;> simp_all
      omega
    · rw [max_eq_left hEZ]
      refine ⟨if 0 < pY then d - t else 0, if 0 < pZ then t else 0, 0, m3,
        by split_ifs <;> omega, by split_ifs <;> omega, by omega, hm3_le,
        by split_ifs <;> omega, by split_ifs <;> omega, by omega, hm3_pos, ?_⟩
      have h1 : (if 0 < pY then d - t else 0) * pY = (d - t) * pY := by split_ifs <;> simp_all
      have h2 : (if 0 < pZ then t else 0) * pZ = t * pZ := by split_ifs <;> simp_all
      have h3 : (t - u) * pZ + u * pZ = t * pZ := by rw [← add_mul, Nat.sub_add_cancel hut]
      omega
  · rw [max_eq_left hZY]
    rcases le_total pY pE with hYE | hEY
    · rw [max_eq_right hYE]
      refine ⟨if 0 < pY then d - u else 0, 0, if 0 < pE then u else 0, m3,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, hm3_le,
        by split_ifs <;> omega, by omega, by split_ifs <;> omega, hm3_pos, ?_⟩
      have h1 : (if 0 < pY then d - u else 0) * pY = (d - u) * pY := by split_ifs <;> simp_all
      have h2 : (if 0 < pE then u else 0) * pE = u * pE := by split_ifs <;> simp_all
      have h3 : (d - t) * pY + (t - u) * pY = (d - u) * pY := by
        rw [← add_mul]; congr 1; omega
      omega
    · rw [max_eq_left hEY]
      refine ⟨if 0 < pY then d else 0, 0, 0, m3,
        by split_ifs <;> omega, by omega, by omega, hm3_le,
        by split_ifs <;> omega, by omega, by omega, hm3_pos, ?_⟩
      have h1 : (if 0 < pY then d else 0) * pY = d * pY := by split_ifs <;> simp_all
      have h3 : (d - t) * pY + (t - u) * pY + u * pY = d * pY := by
        rw [← add_mul, ← add_mul]; congr 1; omega
      omega

private lemma place_ord_pow {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [Algebra F[X] K] [IsScalarTower F F[X] K] [IsScalarTower F[X] (RatFunc F) K]
    [Algebra (InftyRing F) K] [IsScalarTower F (InftyRing F) K]
    [IsScalarTower (InftyRing F) (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K]
    (v : Place F K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    Place.ord F K v (x ^ n) = (n : ℤ) * Place.ord F K v x := by
  induction n with
  | zero => simp [Place.ord_one]
  | succ n ih =>
    rw [pow_succ, Place.ord_mul F K v (pow_ne_zero n hx) hx, ih, Nat.cast_succ]
    ring

section ForFixedCurve

variable {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4} (hC : IsolatedCurve22J k L0 C)

/-- Canonical ring homomorphism `Poly4 →+* FiberX L (CurveK C hC)` with kernel `C`. -/
def evalFX : Poly4 →+* FiberX L (CurveK C hC) :=
  (TameJung7000.toFX L (CurveK C hC)).toRingHom.comp (CurveK.fromPoly4 C hC)

lemma evalFX_C (r : BaseField) :
    evalFX hC (MvPolynomial.C r) =
      algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (baseFieldEquivRatFunc r) := by
  change TameJung7000.toFX L (CurveK C hC) (CurveK.fromPoly4 C hC (MvPolynomial.C r)) = _
  rw [CurveK.fromPoly4_C_baseField]
  rfl

lemma evalFX_X3 :
    evalFX hC (MvPolynomial.X (3 : Fin 4)) =
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (RatFunc.X : RatFunc (RatFunc L)) := by
  change TameJung7000.toFX L (CurveK C hC) (CurveK.fromPoly4 C hC (MvPolynomial.X (3 : Fin 4))) = _
  rw [CurveK.fromPoly4_X3, ← FiberX.algebraMap_curve_X L (CurveK C hC)]
  rfl

lemma ker_evalFX : RingHom.ker (evalFX hC) = C := by
  ext p
  rw [RingHom.mem_ker]
  change TameJung7000.toFX L (CurveK C hC) (CurveK.fromPoly4 C hC p) = 0 ↔ p ∈ C
  rw [map_eq_zero_iff _ (TameJung7000.toFX L (CurveK C hC)).injective, ← RingHom.mem_ker,
    CurveK.ker_fromPoly4 C hC]

/-- The finite set of places where at least one monomial in `S` has a pole. -/
private def poleSupportSet (S : Set (Fin 4 →₀ ℕ)) [Finite S] :
    Finset (Place (RatFunc L) (FiberX L (CurveK C hC))) :=
  S.toFinite.toFinset.biUnion fun m =>
    (poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) (evalFX hC (MvPolynomial.monomial m 1))).support

/-- System pole divisor `Δ_S` on `FiberX L (CurveK C hC)` for a finite set of 4-variable exponents `S`. -/
def poleDivOfSet (S : Set (Fin 4 →₀ ℕ)) [Finite S] :
    Divisor (RatFunc L) (FiberX L (CurveK C hC)) :=
  Finsupp.onFinset (poleSupportSet hC S)
    (fun v => (((S.toFinite.toFinset.sup fun m =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
        (evalFX hC (MvPolynomial.monomial m 1)))).toNat) : ℕ) : ℤ))
    (fun v hv => by
      have hpos : 0 < S.toFinite.toFinset.sup fun m =>
          (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
            (evalFX hC (MvPolynomial.monomial m 1)))).toNat := by
        have hne : (((S.toFinite.toFinset.sup fun m =>
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
              (evalFX hC (MvPolynomial.monomial m 1)))).toNat) : ℕ) : ℤ) ≠ 0 := hv
        omega
      obtain ⟨m, hm, hm_pos⟩ : ∃ m ∈ S.toFinite.toFinset,
          0 < (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
            (evalFX hC (MvPolynomial.monomial m 1)))).toNat := by
        by_contra hall; push Not at hall
        have h0 : (S.toFinite.toFinset.sup fun m =>
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
              (evalFX hC (MvPolynomial.monomial m 1)))).toNat) ≤ 0 :=
          Finset.sup_le fun m hm => Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (hall m hm))
        omega
      refine Finset.mem_biUnion.mpr ⟨m, hm, ?_⟩
      have hm_ne : evalFX hC (MvPolynomial.monomial m 1) ≠ 0 := fun h0 => by
        rw [h0, place_ord_zero] at hm_pos; simp at hm_pos
      rw [Finsupp.mem_support_iff, poleDivElem_apply hm_ne v]
      omega)

lemma poleDivOfSet_apply (S : Set (Fin 4 →₀ ℕ)) [Finite S]
    (v : Place (RatFunc L) (FiberX L (CurveK C hC))) :
    poleDivOfSet hC S v = (((S.toFinite.toFinset.sup fun m =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
        (evalFX hC (MvPolynomial.monomial m 1)))).toNat) : ℕ) : ℤ) := rfl

lemma poleDivOfSet_nonneg (S : Set (Fin 4 →₀ ℕ)) [Finite S] :
    0 ≤ poleDivOfSet hC S := fun v => by
  rw [Finsupp.zero_apply, poleDivOfSet_apply]
  exact Nat.cast_nonneg _

lemma monomial_mem_rrSpace_poleDivOfSet {S : Set (Fin 4 →₀ ℕ)} [Finite S]
    {m : Fin 4 →₀ ℕ} (hm : m ∈ S) :
    evalFX hC (MvPolynomial.monomial m 1) ∈
      rrSpace (RatFunc L) (FiberX L (CurveK C hC)) (poleDivOfSet hC S) := by
  intro v
  by_cases hx0 : evalFX hC (MvPolynomial.monomial m 1) = 0
  · rw [hx0, map_zero]; exact zero_le
  · rw [Place.val_le_exp_iff _ _ v hx0, poleDivOfSet_apply]
    have hm_fin : m ∈ S.toFinite.toFinset := S.toFinite.mem_toFinset.mpr hm
    have hsup : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
        (evalFX hC (MvPolynomial.monomial m 1)))).toNat ≤
        S.toFinite.toFinset.sup (fun m' =>
          (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
            (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) :=
      Finset.le_sup (f := fun m' =>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
          (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin
    omega

/-- Exact formula for `poleDivOfSet hC (Support3Cap d t u a)` at every place `v` (handling `Z = 0`
or `E = 0` on `C` automatically!):
`Δ(d, t, u, a)(v) = (d - t) a_v + (t - u) b_v + u c_v + a * pz`. -/
lemma poleDivOfSet_support3Cap_apply {d t u a : ℕ} (hut : u ≤ t) (htd : t ≤ d)
    (v : Place (RatFunc L) (FiberX L (CurveK C hC))) :
    let pY := (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (evalFX hC (MvPolynomial.X 0)))).toNat
    let pZ := (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (evalFX hC (MvPolynomial.X 1)))).toNat
    let pE := (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (evalFX hC (MvPolynomial.X 2)))).toNat
    let pz := (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (evalFX hC (MvPolynomial.X 3)))).toNat
    poleDivOfSet hC (Support3Cap d t u a) v =
      (((d - t) * pY + (t - u) * max pY pZ + u * max (max pY pZ) pE + a * pz : ℕ) : ℤ) := by
  intro pY pZ pE pz
  rw [poleDivOfSet_apply]
  congr 1
  let x : Fin 4 → FiberX L (CurveK C hC) := fun i => evalFX hC (MvPolynomial.X i)
  have hmon_eq : ∀ m : Fin 4 →₀ ℕ,
      evalFX hC (MvPolynomial.monomial m 1) = x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2 * x 3 ^ m 3 := fun m => by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  have hord_pow_le : ∀ (i : Fin 4) (e : ℕ),
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x i ^ e))).toNat ≤
        e * (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x i))).toNat := fun i e => by
    by_cases hxi : x i = 0
    · cases e with
      | zero => rw [pow_zero, Place.ord_one]; simp
      | succ e' => rw [hxi, zero_pow (Nat.succ_ne_zero e'), place_ord_zero]; simp
    · rw [place_ord_pow v hxi]
      exact toNat_max_zero_neg_mul_le e _
  apply le_antisymm
  · refine Finset.sup_le fun m hm => ?_
    have hmS : m ∈ Support3Cap d t u a := (support3Cap_finite d t u a).mem_toFinset.mp hm
    rw [hmon_eq m]
    by_cases hprod0 : x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2 * x 3 ^ m 3 = 0
    · rw [hprod0, place_ord_zero]; simp
    · have hne0 : x 0 ^ m 0 ≠ 0 := fun h => hprod0 (by simp [h])
      have hne1 : x 1 ^ m 1 ≠ 0 := fun h => hprod0 (by simp [h])
      have hne2 : x 2 ^ m 2 ≠ 0 := fun h => hprod0 (by simp [h])
      have hne3 : x 3 ^ m 3 ≠ 0 := fun h => hprod0 (by simp [h])
      have hord_mul : Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
          (x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2 * x 3 ^ m 3) =
          Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 0 ^ m 0) +
          Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 1 ^ m 1) +
          Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 2 ^ m 2) +
          Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 3 ^ m 3) := by
        rw [Place.ord_mul (RatFunc L) (FiberX L (CurveK C hC)) v (mul_ne_zero (mul_ne_zero hne0 hne1) hne2) hne3,
          Place.ord_mul (RatFunc L) (FiberX L (CurveK C hC)) v (mul_ne_zero hne0 hne1) hne2,
          Place.ord_mul (RatFunc L) (FiberX L (CurveK C hC)) v hne0 hne1]
      have h0 := hord_pow_le 0 (m 0)
      have h1 := hord_pow_le 1 (m 1)
      have h2 := hord_pow_le 2 (m 2)
      have h3 := hord_pow_le 3 (m 3)
      have hm1 := hmS.1; have hm2 := hmS.2.1; have hm3 := hmS.2.2.1; have hm4 := hmS.2.2.2
      have hbound : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
          (x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2 * x 3 ^ m 3))).toNat ≤
          m 0 * pY + m 1 * pZ + m 2 * pE + m 3 * pz := by
        rw [hord_mul]
        have hlin : (max 0 (-(Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 0 ^ m 0) +
            Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 1 ^ m 1) +
            Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 2 ^ m 2) +
            Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 3 ^ m 3)))).toNat ≤
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 0 ^ m 0))).toNat +
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 1 ^ m 1))).toNat +
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 2 ^ m 2))).toNat +
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 3 ^ m 3))).toNat := by omega
        have hp0 : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 0))).toNat = pY := rfl
        have hp1 : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 1))).toNat = pZ := rfl
        have hp2 : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 2))).toNat = pE := rfl
        have hp3 : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 3))).toNat = pz := rfl
        rw [hp0] at h0; rw [hp1] at h1; rw [hp2] at h2; rw [hp3] at h3
        exact le_trans hlin (by omega)
      have hstep : m 0 * pY + m 1 * pZ + m 2 * pE + m 3 * pz ≤
          (d - t) * pY + (t - u) * max pY pZ + u * max (max pY pZ) pE + a * pz := by
        have ha_le : pY ≤ max pY pZ := le_max_left _ _
        have hb_le : max pY pZ ≤ max (max pY pZ) pE := le_max_left _ _
        have hZ_le : pZ ≤ max pY pZ := le_max_right _ _
        have hE_le : pE ≤ max (max pY pZ) pE := le_max_right _ _
        have hstep1 : m 0 * pY + m 1 * pZ + m 2 * pE ≤
            m 0 * pY + m 1 * max pY pZ + m 2 * max (max pY pZ) pE := by gcongr
        have hstep2 : m 3 * pz ≤ a * pz := Nat.mul_le_mul_right pz hm4
        have hstep3 : m 0 * pY + m 1 * max pY pZ + m 2 * max (max pY pZ) pE ≤
            (d - t) * pY + (t - u) * max pY pZ + u * max (max pY pZ) pE := by
          zify [hut, htd]
          nlinarith
        omega
      exact le_trans hbound hstep
  · obtain ⟨m0, m1, m2, m3, hm012, hm12, hm2, hm3, hp0, hp1, hp2, hp3, harith⟩ :=
      exists_max_3cap_nat d t u a pY pZ pE pz hut htd
    let mStar : Fin 4 →₀ ℕ :=
      Finsupp.single 0 m0 + Finsupp.single 1 m1 + Finsupp.single 2 m2 + Finsupp.single 3 m3
    have hmStar_eval : mStar 0 = m0 ∧ mStar 1 = m1 ∧ mStar 2 = m2 ∧ mStar 3 = m3 := by
      simp [mStar]
    have hmStar_mem : mStar ∈ Support3Cap d t u a := by
      simp only [Support3Cap, Set.mem_ofPred_eq, hmStar_eval]
      exact ⟨hm012, hm12, hm2, hm3⟩
    have hpos_ne0 : ∀ i : Fin 4,
        0 < (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x i))).toNat → x i ≠ 0 := fun i hpos h0 => by
      rw [h0, place_ord_zero] at hpos; simp at hpos
    have hpow_ne : ∀ (i : Fin 4) (e : ℕ),
        (0 < e → 0 < (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x i))).toNat) →
        x i ^ e ≠ 0 := fun i e h => by
      cases e with
      | zero => rw [pow_zero]; exact one_ne_zero
      | succ e' => exact pow_ne_zero _ (hpos_ne0 i (h (Nat.succ_pos e')))
    have hne0 := hpow_ne 0 m0 hp0
    have hne1 := hpow_ne 1 m1 hp1
    have hne2 := hpow_ne 2 m2 hp2
    have hne3 := hpow_ne 3 m3 hp3
    have hord_pow_eq : ∀ (i : Fin 4) (e : ℕ),
        (0 < e → 0 < (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x i))).toNat) →
        Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x i ^ e) =
          -((e * (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x i))).toNat : ℕ) : ℤ) := fun i e h => by
      cases e with
      | zero => rw [pow_zero, Place.ord_one]; simp
      | succ e' =>
        have hp := h (Nat.succ_pos e')
        rw [place_ord_pow v (hpos_ne0 i hp)]
        have ha : Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x i) =
            -((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x i))).toNat : ℤ) := by omega
        conv_lhs => rw [ha]
        push_cast; ring
    have hord0 : Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 0 ^ m0) = -((m0 * pY : ℕ) : ℤ) :=
      hord_pow_eq 0 m0 hp0
    have hord1 : Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 1 ^ m1) = -((m1 * pZ : ℕ) : ℤ) :=
      hord_pow_eq 1 m1 hp1
    have hord2 : Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 2 ^ m2) = -((m2 * pE : ℕ) : ℤ) :=
      hord_pow_eq 2 m2 hp2
    have hord3 : Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v (x 3 ^ m3) = -((m3 * pz : ℕ) : ℤ) :=
      hord_pow_eq 3 m3 hp3
    have hval_eq : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
        (evalFX hC (MvPolynomial.monomial mStar 1)))).toNat =
        (d - t) * pY + (t - u) * max pY pZ + u * max (max pY pZ) pE + a * pz := by
      rw [hmon_eq mStar, hmStar_eval.1, hmStar_eval.2.1, hmStar_eval.2.2.1, hmStar_eval.2.2.2,
        Place.ord_mul (RatFunc L) (FiberX L (CurveK C hC)) v (mul_ne_zero (mul_ne_zero hne0 hne1) hne2) hne3,
        Place.ord_mul (RatFunc L) (FiberX L (CurveK C hC)) v (mul_ne_zero hne0 hne1) hne2,
        Place.ord_mul (RatFunc L) (FiberX L (CurveK C hC)) v hne0 hne1, hord0, hord1, hord2, hord3,
        ← harith]
      push_cast; omega
    rw [← hval_eq]
    exact Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat)
      ((support3Cap_finite d t u a).mem_toFinset.mpr hmStar_mem)

/-- The 3-cap pole divisor `Δ_{L0} = poleDivOfSet hC (Support3Cap L0.1 L0.2.1 L0.2.2 0)` on
`FiberX L (CurveK C hC)`. -/
def poleDiv3Cap : Divisor (RatFunc L) (FiberX L (CurveK C hC)) :=
  poleDivOfSet hC (Support3Cap L0.1 L0.2.1 L0.2.2 0)

lemma poleDivOfSet_sub_eq_poleDiv3Cap :
    poleDivOfSet hC (Support3Cap (2 * L0.1 + 1) (2 * L0.2.1 + 1) (2 * L0.2.2 + 1) 1) -
      poleDivOfSet hC (Support3Cap (L0.1 + 1) (L0.2.1 + 1) (L0.2.2 + 1) 1) =
      poleDiv3Cap hC := by
  ext v
  rw [Finsupp.sub_apply, poleDiv3Cap,
    poleDivOfSet_support3Cap_apply hC (by have := hC.cap_le_u; omega) (by have := hC.cap_le_t; omega) v,
    poleDivOfSet_support3Cap_apply hC (by have := hC.cap_le_u; omega) (by have := hC.cap_le_t; omega) v,
    poleDivOfSet_support3Cap_apply hC hC.cap_le_u hC.cap_le_t v]
  have h1 : 2 * L0.1 + 1 - (2 * L0.2.1 + 1) = 2 * (L0.1 - L0.2.1) := by have := hC.cap_le_t; omega
  have h2 : 2 * L0.2.1 + 1 - (2 * L0.2.2 + 1) = 2 * (L0.2.1 - L0.2.2) := by have := hC.cap_le_u; omega
  have h3 : L0.1 + 1 - (L0.2.1 + 1) = L0.1 - L0.2.1 := by have := hC.cap_le_t; omega
  have h4 : L0.2.1 + 1 - (L0.2.2 + 1) = L0.2.1 - L0.2.2 := by have := hC.cap_le_u; omega
  rw [h1, h2, h3, h4]
  push_cast
  ring

/-- Helper: transposing a bivariate polynomial `Q(Z, X)` to `Hpoly(X, Z)` preserves evaluation
and relates the `Z`-coefficient derivative of `Q` to `Hpoly.derivative`. -/
private lemma bivar_transpose_eval_and_deriv
    (u : FiberX L (CurveK C hC))
    (hu_trans : ∀ f : Polynomial (RatFunc L), f ≠ 0 →
      Polynomial.aeval (R := RatFunc L) u f ≠ 0)
    (Q : Polynomial (Polynomial (RatFunc L))) :
    let φu : Polynomial (RatFunc L) →+* FiberX L (CurveK C hC) :=
      (Polynomial.aeval (R := RatFunc L) u).toRingHom
    have hφu_inj : Function.Injective φu := by
      rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0; exact hu_trans f hf0 hf
    let ιu : RatFunc (RatFunc L) →+* FiberX L (CurveK C hC) := IsFractionRing.lift hφu_inj
    let zK : FiberX L (CurveK C hC) :=
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (RatFunc.X : RatFunc (RatFunc L))
    let mDeg : ℕ := Q.support.sup fun i => (Q.coeff i).natDegree
    let Hpoly : Polynomial (Polynomial (RatFunc L)) :=
      ∑ k ∈ Finset.range (mDeg + 1),
        Polynomial.monomial k (∑ i ∈ Q.support, Polynomial.monomial i ((Q.coeff i).coeff k))
    let H : Polynomial (RatFunc (RatFunc L)) :=
      Hpoly.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
    Polynomial.eval₂ ιu zK H =
      Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))) u Q ∧
    Polynomial.aeval u (polyCoeffDer (polyDerivDer (C := RatFunc L) (A := RatFunc L)) Q) =
      Polynomial.eval₂ ιu zK H.derivative := by
  intro φu hφu_inj ιu zK mDeg Hpoly H
  have hιu_poly : ∀ g : Polynomial (RatFunc L),
      ιu (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) g) =
        Polynomial.aeval (R := RatFunc L) u g := fun g =>
    IsFractionRing.lift_algebraMap hφu_inj g
  have hC_eq : ∀ c : RatFunc L,
      algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC)) (Polynomial.C c) =
        algebraMap (RatFunc L) (FiberX L (CurveK C hC)) c := fun c => by
    change algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))
      (algebraMap (RatFunc L) (Polynomial (RatFunc L)) c) = _
    rw [← IsScalarTower.algebraMap_apply (RatFunc L) (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))]
  have hX_eq : algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC)) Polynomial.X = zK := by
    rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))]; rfl
  have hH_eval_eq : ∀ (r : Polynomial (Polynomial (RatFunc L))),
      Polynomial.eval₂ ιu zK (r.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) =
      ∑ k ∈ r.support, Polynomial.aeval (R := RatFunc L) u (r.coeff k) * zK ^ k := fun r => by
    rw [Polynomial.eval₂_map]
    conv_lhs => rw [r.as_sum_support_C_mul_X_pow]
    change Polynomial.eval₂RingHom (ιu.comp (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) zK
      (∑ x ∈ r.support, Polynomial.C (r.coeff x) * Polynomial.X ^ x) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change Polynomial.eval₂ _ zK (Polynomial.C (r.coeff k) * Polynomial.X ^ k) = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, RingHom.comp_apply,
      hιu_poly]
  have hH_supp : ∀ k ∈ Finset.range (mDeg + 1),
      Hpoly.coeff k = ∑ i ∈ Q.support, Polynomial.monomial i ((Q.coeff i).coeff k) := fun k hk => by
    dsimp only [Hpoly]
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single k]
    · simp [Polynomial.lcoeff_apply]
    · intro j _ hjk; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hjk]
    · intro hnot; exact absurd hk hnot
  constructor
  · rw [hH_eval_eq Hpoly]
    have hQ_sum : Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))) u Q =
        ∑ i ∈ Q.support, Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))) u
          (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) := by
      conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
      exact map_sum (Polynomial.eval₂RingHom (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))) u) _ _
    rw [hQ_sum]
    have hQ_exp : ∑ i ∈ Q.support, Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))) u
        (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
        ∑ i ∈ Q.support, ∑ k ∈ Finset.range (mDeg + 1),
          algebraMap (RatFunc L) (FiberX L (CurveK C hC)) ((Q.coeff i).coeff k) * u ^ i * zK ^ k := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      have hdeg_le : (Q.coeff i).natDegree ≤ mDeg := Finset.le_sup (f := fun i => (Q.coeff i).natDegree) hi
      conv_lhs => rw [Polynomial.as_sum_range' (Q.coeff i) (mDeg + 1) (Nat.lt_succ_of_le hdeg_le)]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hC_eq, hX_eq]; ring
    rw [hQ_exp, Finset.sum_comm]
    have hH_sub : Hpoly.support ⊆ Finset.range (mDeg + 1) := by
      intro k hk
      by_contra hnot
      have h0 : Hpoly.coeff k = 0 := by
        dsimp only [Hpoly]
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≠ k := fun h => hnot (h ▸ hj)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hjk]
      exact (Polynomial.mem_support_iff.mp hk) h0
    rw [Finset.sum_subset hH_sub (fun k _ hnot => by
      rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul])]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hH_supp k hk, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_monomial]
  · have hH_der_eq : H.derivative = Hpoly.derivative.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))) := by
      dsimp only [H]; rw [Polynomial.derivative_map]
    rw [hH_der_eq, hH_eval_eq Hpoly.derivative]
    have hLHS : Polynomial.aeval u (polyCoeffDer (polyDerivDer (C := RatFunc L) (A := RatFunc L)) Q) =
        ∑ i ∈ Q.support, ∑ k ∈ Finset.range (mDeg + 1),
          algebraMap (RatFunc L) (FiberX L (CurveK C hC)) ((Q.coeff i).coeff k) *
            ((k : FiberX L (CurveK C hC)) * zK ^ (k - 1)) * u ^ i := by
      rw [Polynomial.aeval_def]
      have hsupp_sub : (polyCoeffDer (polyDerivDer (C := RatFunc L) (A := RatFunc L)) Q).support ⊆ Q.support := by
        intro i hi
        rw [Polynomial.mem_support_iff, coeff_polyCoeffDer] at hi
        rw [Polynomial.mem_support_iff]
        intro h0; exact hi (by rw [h0, map_zero])
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_subset hsupp_sub (fun i _ hnot => by
        rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [coeff_polyCoeffDer]
      change algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC)) (Q.coeff i).derivative * u ^ i = _
      have hdeg_le : (Q.coeff i).natDegree ≤ mDeg := Finset.le_sup (f := fun i => (Q.coeff i).natDegree) hi
      conv_lhs => rw [Polynomial.as_sum_range' (Q.coeff i) (mDeg + 1) (Nat.lt_succ_of_le hdeg_le)]
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel, map_mul, map_pow, map_natCast]
        rw [hC_eq, hX_eq]; ring
    rw [hLHS, Finset.sum_comm]
    have hHder_sub : Hpoly.derivative.support ⊆ Finset.range mDeg := by
      intro k hk
      have hlt : k < Hpoly.natDegree := by
        have := Polynomial.le_natDegree_of_mem_supp k hk
        have h2 := Polynomial.natDegree_derivative_lt (p := Hpoly) (by
          intro h0; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hk; simp at hk)
        omega
      have hH_le : Hpoly.natDegree ≤ mDeg := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        dsimp only [Hpoly]
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrj : r ≠ j := by have := Finset.mem_range.mp hr; omega
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hrj]
      exact Finset.mem_range.mpr (lt_of_lt_of_le hlt hH_le)
    rw [Finset.sum_subset hHder_sub (fun k _ hnot => by
      rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul])]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Polynomial.coeff_derivative]
    have hk1 : k + 1 ∈ Finset.range (mDeg + 1) :=
      Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hk) 1)
    rw [hH_supp (k + 1) hk1, map_mul, map_add, map_natCast, map_one, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_monomial, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- Helper: clears denominators of `minpoly (RatFunc (RatFunc L)) u` and transposes to a
polynomial `H ∈ (RatFunc (RatFunc L))[T]` over `F(u)` satisfied by `zK` with `H'(zK) ≠ 0`. -/
private lemma exists_separable_poly_for_z_over_u
    (u : FiberX L (CurveK C hC))
    (hu_trans : ∀ f : Polynomial (RatFunc L), f ≠ 0 →
      Polynomial.aeval (R := RatFunc L) u f ≠ 0)
    (hDz_ne : (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
        (L := FiberX L (CurveK C hC)) (derRatFuncX (RatFunc L))).1 u ≠ 0) :
    let φu : Polynomial (RatFunc L) →+* FiberX L (CurveK C hC) :=
      (Polynomial.aeval (R := RatFunc L) u).toRingHom
    have hφu_inj : Function.Injective φu := by
      rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0; exact hu_trans f hf0 hf
    let ιu : RatFunc (RatFunc L) →+* FiberX L (CurveK C hC) := IsFractionRing.lift hφu_inj
    let zK : FiberX L (CurveK C hC) :=
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (RatFunc.X : RatFunc (RatFunc L))
    ∃ H : Polynomial (RatFunc (RatFunc L)),
      Polynomial.eval₂ ιu zK H = 0 ∧ Polynomial.eval₂ ιu zK H.derivative ≠ 0 := by
  intro φu hφu_inj ιu zK
  let Dz : Derivation (RatFunc L) (FiberX L (CurveK C hC)) (FiberX L (CurveK C hC)) :=
    (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
      (L := FiberX L (CurveK C hC)) (derRatFuncX (RatFunc L))).1
  have hDz_base : ∀ e : RatFunc (RatFunc L),
      Dz (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) e) =
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (derRatFuncX (RatFunc L) e) :=
    (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
      (L := FiberX L (CurveK C hC)) (derRatFuncX (RatFunc L))).2
  let p : Polynomial (RatFunc (RatFunc L)) := minpoly (RatFunc (RatFunc L)) u
  have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) u
  have hp_deriv_ne : Polynomial.aeval u p.derivative ≠ 0 :=
    hp_sep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc (RatFunc L)) u)
  have hclr : ∀ i : ℕ, ∃ (num den : Polynomial (RatFunc L)), den ≠ 0 ∧
      p.coeff i * algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) den =
        algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) num := fun i => by
    obtain ⟨⟨num, ⟨den, hden⟩⟩, hEq⟩ :=
      IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) (p.coeff i)
    exact ⟨num, den, nonZeroDivisors.ne_zero hden, hEq⟩
  choose num den hden_ne hden_eq using hclr
  let D₀ : Polynomial (RatFunc L) := ∏ i ∈ p.support, den i
  have hD₀_ne : D₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i
  let Q : Polynomial (Polynomial (RatFunc L)) :=
    ∑ i ∈ p.support, Polynomial.monomial i (num i * ∏ j ∈ p.support.erase i, den j)
  have hQ_map : Q.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))) =
      Polynomial.C (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) D₀) * p := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ p.support
    · dsimp only [Q]
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single i]
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_same]
        have hD_sp : D₀ = den i * ∏ j ∈ p.support.erase i, den j :=
          (Finset.mul_prod_erase p.support den hi).symm
        have hmul1 : algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) D₀ * p.coeff i =
            (p.coeff i * algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (den i)) *
              algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (∏ j ∈ p.support.erase i, den j) := by
          rw [hD_sp, map_mul]; ring
        rw [hmul1, hden_eq i, ← map_mul]
      · intro j _ hji; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]
      · intro hnot; exact absurd hi hnot
    · have hp0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [hp0, mul_zero]
      dsimp only [Q]
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_zero]
      · exact map_zero _
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]
  have hD₀_K_ne : algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC)) D₀ ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))]
    have hinj : Function.Injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))) :=
      (injective_iff_map_eq_zero _).mpr fun r hr => by
        by_contra hr0
        have h1 : algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (r * r⁻¹) = 0 := by
          rw [map_mul, hr, zero_mul]
        rw [@mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hr0, map_one] at h1
        exact one_ne_zero h1
    exact (map_ne_zero_iff _ hinj).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).mpr hD₀_ne)
  have hQ_eval0 : Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))) u Q = 0 := by
    have h1 : Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))) u Q =
        Polynomial.aeval u (Q.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) := by
      rw [Polynomial.aeval_map_algebraMap]; rfl
    rw [h1, hQ_map, map_mul, minpoly.aeval, mul_zero]
  obtain ⟨hHz_eq_Q, hHder_eq⟩ := bivar_transpose_eval_and_deriv hC u hu_trans Q
  let mDeg : ℕ := Q.support.sup fun i => (Q.coeff i).natDegree
  let Hpoly : Polynomial (Polynomial (RatFunc L)) :=
    ∑ k ∈ Finset.range (mDeg + 1),
      Polynomial.monomial k (∑ i ∈ Q.support, Polynomial.monomial i ((Q.coeff i).coeff k))
  let H : Polynomial (RatFunc (RatFunc L)) :=
    Hpoly.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
  have hHz_zero : Polynomial.eval₂ ιu zK H = 0 := hHz_eq_Q.trans hQ_eval0
  have hcomp_der : ∀ g : Polynomial (RatFunc L),
      Dz (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC)) g) =
        algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC)) g.derivative := fun g => by
    rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)),
      hDz_base, CurveFiberDeg7000.derRatFuncX_algebraMap_poly (RatFunc L) g,
      ← IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))]
  have hDzQ : Dz (Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))) u Q) =
      Polynomial.eval₂ ιu zK H.derivative +
      Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))) u Q.derivative * Dz u := by
    have hchain := SurfaceCanonical7000.derivation_aeval_eq
      (SurfaceCanonical7000.polyDerivDer (C := RatFunc L) (A := RatFunc L)) Dz hcomp_der Q u
    change Dz (Polynomial.aeval u Q) = _
    rw [hchain, hHder_eq]; rfl
  have hQT_ne : Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))) u Q.derivative ≠ 0 := by
    have h1 : Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK C hC))) u Q.derivative =
        Polynomial.aeval u (Q.derivative.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) := by
      rw [Polynomial.aeval_map_algebraMap]; rfl
    rw [h1, ← Polynomial.derivative_map, hQ_map, Polynomial.derivative_C_mul, map_mul,
      Polynomial.aeval_C,
      ← IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))]
    exact mul_ne_zero hD₀_K_ne hp_deriv_ne
  refine ⟨H, hHz_zero, fun h0 => ?_⟩
  rw [hQ_eval0, map_zero, h0, zero_add] at hDzQ
  exact mul_ne_zero hQT_ne hDz_ne hDzQ.symm

/-- Separability of `FiberX L (CurveK C hC)` over `F(u)` for any element `u` with `D_z u ≠ 0`
(where `D_z` extends `d/dz` on `RatFunc (RatFunc L)`). -/
lemma isSeparable_over_element_of_derZ_ne_zero
    (u : FiberX L (CurveK C hC))
    (hu_trans : ∀ f : Polynomial (RatFunc L), f ≠ 0 →
      Polynomial.aeval (R := RatFunc L) u f ≠ 0)
    (hDz_ne : (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
        (L := FiberX L (CurveK C hC)) (derRatFuncX (RatFunc L))).1 u ≠ 0) :
    let φu : Polynomial (RatFunc L) →+* FiberX L (CurveK C hC) :=
      (Polynomial.aeval (R := RatFunc L) u).toRingHom
    have hφu_inj : Function.Injective φu := by
      rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0; exact hu_trans f hf0 hf
    let ιu : RatFunc (RatFunc L) →+* FiberX L (CurveK C hC) :=
      IsFractionRing.lift hφu_inj
    letI : Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) := ιu.toAlgebra
    FiniteDimensional (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) ∧
      Algebra.IsSeparable (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) := by
  intro φu hφu_inj ιu
  let zK : FiberX L (CurveK C hC) :=
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (RatFunc.X : RatFunc (RatFunc L))
  obtain ⟨H, hHz_zero, hH_deriv_ne⟩ := exists_separable_poly_for_z_over_u hC u hu_trans hDz_ne
  let algU : Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) := ιu.toAlgebra
  have hH_ne0 : H ≠ 0 := fun h0 => by
    rw [h0, Polynomial.derivative_zero, Polynomial.eval₂_zero] at hH_deriv_ne; exact hH_deriv_ne rfl
  let : Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) := algU
  have hz_int : IsIntegral (RatFunc (RatFunc L)) zK :=
    isAlgebraic_iff_isIntegral.mp ⟨H, hH_ne0, hHz_zero⟩
  have hz_sep : (minpoly (RatFunc (RatFunc L)) zK).Separable := by
    let mp := minpoly (RatFunc (RatFunc L)) zK
    obtain ⟨g, hg⟩ := minpoly.dvd (RatFunc (RatFunc L)) zK hHz_zero
    have hmp_deriv_ne : mp.derivative ≠ 0 := by
      intro h0
      have h1 := congr_arg Polynomial.derivative hg
      rw [Polynomial.derivative_mul, h0, zero_mul, zero_add] at h1
      have h2 : Polynomial.eval₂ (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))) zK H.derivative =
          Polynomial.eval₂ (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))) zK mp *
            Polynomial.eval₂ (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))) zK g.derivative := by
        rw [h1, Polynomial.eval₂_mul]
      have hmp0 : Polynomial.eval₂ (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))) zK mp = 0 :=
        minpoly.aeval (RatFunc (RatFunc L)) zK
      rw [hmp0, zero_mul] at h2
      exact hH_deriv_ne h2
    exact CurveK.separable_of_irreducible_deriv_ne_zero (minpoly.irreducible hz_int) hmp_deriv_ne
  let E_zu : IntermediateField (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) :=
    IntermediateField.adjoin (RatFunc (RatFunc L)) ({zK} : Set (FiberX L (CurveK C hC)))
  have hF_in_Ezu : ∀ c : RatFunc L,
      (FiberX.instAlgebraBase (C := L) (K := CurveK C hC)).algebraMap c ∈ E_zu := fun c => by
    have heq : (FiberX.instAlgebraBase (C := L) (K := CurveK C hC)).algebraMap c =
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))
          (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c)) := by
      change _ = ιu (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c))
      rw [IsFractionRing.lift_algebraMap hφu_inj]
      change algebraMap (RatFunc L) (FiberX L (CurveK C hC)) c = Polynomial.aeval (R := RatFunc L) u (Polynomial.C c)
      rw [Polynomial.aeval_C]
    rw [heq]; exact E_zu.algebraMap_mem _
  have hFz_in_Ezu : ∀ r : RatFunc (RatFunc L),
      (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).algebraMap r ∈ E_zu := by
    intro r
    obtain ⟨⟨a, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) r
    have hs0 : algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 ≠ 0 :=
      fun h0 => nonZeroDivisors.ne_zero s.2 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
    have hpoly_in : ∀ q : Polynomial (RatFunc L),
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).algebraMap
          (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q) ∈ E_zu := fun q => by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add]; exact E_zu.add_mem h₁ h₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have hX_zK : (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).algebraMap
            (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) Polynomial.X) = zK := rfl
        rw [hX_zK]
        exact E_zu.mul_mem (hF_in_Ezu c)
          (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton zK)) n)
    have hmul_E := congr_arg (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).algebraMap hrs
    rw [map_mul] at hmul_E
    have hs_K_ne : (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).algebraMap
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1) ≠ 0 := by
      intro h0
      have h1 := congr_arg (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).algebraMap
        (@mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hs0)
      rw [map_mul, h0, zero_mul, map_one] at h1
      exact zero_ne_one h1
    have hr_div : (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).algebraMap r =
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).algebraMap
          (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) a) /
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).algebraMap
          (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1) :=
      eq_div_of_mul_eq hs_K_ne hmul_E
    rw [hr_div]
    exact E_zu.div_mem (hpoly_in a) (hpoly_in s.1)
  have : FiniteDimensional (RatFunc (RatFunc L)) E_zu := IntermediateField.adjoin.finiteDimensional hz_int
  have : Algebra.IsSeparable (RatFunc (RatFunc L)) E_zu :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
      (RatFunc (RatFunc L)) (FiberX L (CurveK C hC))).mpr hz_sep
  have : FiniteDimensional E_zu (FiberX L (CurveK C hC)) := by
    obtain ⟨s, hs⟩ :=
      @Module.Finite.fg_top (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) _ _
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).toModule
        (FiberX.instFiniteDimensional (C := L) (K := CurveK C hC))
    refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun x _ => ?_⟩
    let : Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) :=
      FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)
    have hx : x ∈ Submodule.span (RatFunc (RatFunc L)) (s : Set (FiberX L (CurveK C hC))) := by
      rw [hs]; trivial
    refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span E_zu (s : Set (FiberX L (CurveK C hC))))
      (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun r y _ hy => ?_) hx
    let rE : E_zu := ⟨(FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).algebraMap r, hFz_in_Ezu r⟩
    change rE • y ∈ Submodule.span E_zu (s : Set (FiberX L (CurveK C hC)))
    exact Submodule.smul_mem _ rE hy
  have : Algebra.IsSeparable E_zu (FiberX L (CurveK C hC)) := by
    refine ⟨fun x => ?_⟩
    have hx_sep_z : (@minpoly (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) _ _
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)) x).Separable :=
      @Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) _ _
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC))
        (FiberX.instIsSeparable (C := L) (K := CurveK C hC)) x
    let ιFz : RatFunc (RatFunc L) →+* E_zu :=
      (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)).algebraMap.codRestrict E_zu.toSubring hFz_in_Ezu
    let qE : Polynomial E_zu :=
      (@minpoly (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) _ _
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)) x).map ιFz
    have hqE_sep : qE.Separable := hx_sep_z.map
    have hqE_root : Polynomial.aeval x qE = 0 := by
      dsimp only [qE]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact @minpoly.aeval (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) _ _
        (FiberX.instAlgebraRatFunc (C := L) (K := CurveK C hC)) x
    exact Polynomial.Separable.of_dvd hqE_sep (minpoly.dvd E_zu x hqE_root)
  exact ⟨Module.Finite.trans E_zu (FiberX L (CurveK C hC)),
    Algebra.IsSeparable.trans (RatFunc (RatFunc L)) E_zu (FiberX L (CurveK C hC))⟩

/-- Wrapper structure equipping `FiberX L (CurveK C hC)` with the `F(u)`-algebra structure for a
transcendental element `u`, enabling direct application of `CurveRRConst7000.deg_poleDivElem_eq_finrank`
with zero typeclass diamonds. -/
private structure FiberOverElem (u : FiberX L (CurveK C hC))
    (_hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) where
  val : FiberX L (CurveK C hC)

namespace FiberOverElem

private def equivFX {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4} (hC : IsolatedCurve22J k L0 C)
    (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    FiberOverElem hC u hu ≃ FiberX L (CurveK C hC) where
  toFun := FiberOverElem.val
  invFun := FiberOverElem.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance instField {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4} (hC : IsolatedCurve22J k L0 C)
    (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    Field (FiberOverElem hC u hu) :=
  (equivFX hC u hu).field

private def ringEquivFX {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4} (hC : IsolatedCurve22J k L0 C)
    (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    FiberOverElem hC u hu ≃+* FiberX L (CurveK C hC) where
  toFun := FiberOverElem.val
  invFun := FiberOverElem.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def ιuHom {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4} (hC : IsolatedCurve22J k L0 C)
    (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    RatFunc (RatFunc L) →+* FiberOverElem hC u hu :=
  let φu : Polynomial (RatFunc L) →+* FiberX L (CurveK C hC) :=
    (Polynomial.aeval (R := RatFunc L) u).toRingHom
  have hφu_inj : Function.Injective φu := by
    rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0; exact hu f hf0 hf
  (ringEquivFX hC u hu).symm.toRingHom.comp (IsFractionRing.lift hφu_inj)

private instance instAlgebraRatFunc {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    Algebra (RatFunc (RatFunc L)) (FiberOverElem hC u hu) :=
  (ιuHom hC u hu).toAlgebra

private instance instAlgebraBase {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    Algebra (RatFunc L) (FiberOverElem hC u hu) :=
  ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
    (algebraMap (RatFunc L) (RatFunc (RatFunc L)))).toAlgebra

private instance instIsScalarTowerBaseRatFunc {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    IsScalarTower (RatFunc L) (RatFunc (RatFunc L)) (FiberOverElem hC u hu) :=
  ⟨fun r x y => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def r x, map_mul, mul_assoc]
    rfl⟩

private instance instAlgebraPoly {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    Algebra (Polynomial (RatFunc L)) (FiberOverElem hC u hu) :=
  ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).toAlgebra

private instance instIsScalarTowerBasePoly {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    IsScalarTower (RatFunc L) (Polynomial (RatFunc L)) (FiberOverElem hC u hu) :=
  ⟨fun r p y => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    rfl⟩

private instance instIsScalarTowerPolyRatFunc {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    IsScalarTower (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberOverElem hC u hu) :=
  ⟨fun p x y => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def p x, map_mul, mul_assoc]
    rfl⟩

private instance instAlgebraInfty {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    Algebra (InftyRing (RatFunc L)) (FiberOverElem hC u hu) :=
  ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
    (algebraMap (InftyRing (RatFunc L)) (RatFunc (RatFunc L)))).toAlgebra

private instance instIsScalarTowerBaseInfty {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    IsScalarTower (RatFunc L) (InftyRing (RatFunc L)) (FiberOverElem hC u hu) :=
  ⟨fun r x y => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    congr 1⟩

private instance instIsScalarTowerInftyRatFunc {k : ℕ} {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J k L0 C) (u : FiberX L (CurveK C hC))
    (hu : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) :
    IsScalarTower (InftyRing (RatFunc L)) (RatFunc (RatFunc L)) (FiberOverElem hC u hu) :=
  ⟨fun x r y => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    rfl⟩

end FiberOverElem

private lemma evalFX_C_mul (r : BaseField) (q : Poly4) :
    evalFX hC (MvPolynomial.C r * q) = (baseFieldEquivRatFunc r) • evalFX hC q := by
  rw [map_mul, evalFX_C]
  exact (Algebra.smul_def (baseFieldEquivRatFunc r) (evalFX hC q)).symm

/-- Canonical injective ring hom `(MvPolynomial S BaseField ⧸ C.comap (monomialMap S)) →+* FiberX`. -/
private def ιQMap (S : Set (Fin 4 →₀ ℕ)) :
    (MvPolynomial S BaseField ⧸ C.comap (MvPolynomial.monomialMap BaseField S)) →+*
      FiberX L (CurveK C hC) :=
  Ideal.Quotient.lift (C.comap (MvPolynomial.monomialMap BaseField S))
    ((evalFX hC).comp (MvPolynomial.monomialMap BaseField S).toRingHom)
    fun p hp => by
      change evalFX hC (MvPolynomial.monomialMap BaseField S p) = 0
      rw [← RingHom.mem_ker, ker_evalFX hC]; exact hp

private lemma ιQMap_mk (S : Set (Fin 4 →₀ ℕ)) (p : MvPolynomial S BaseField) :
    ιQMap hC S (Ideal.Quotient.mk _ p) = evalFX hC (MvPolynomial.monomialMap BaseField S p) := rfl

private lemma ιQMap_injective (S : Set (Fin 4 →₀ ℕ)) : Function.Injective (ιQMap hC S) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [ιQMap_mk] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change MvPolynomial.monomialMap BaseField S p ∈ C
  rw [← ker_evalFX hC]; exact hx

private lemma ιQMap_smul (S : Set (Fin 4 →₀ ℕ)) (r : BaseField)
    (x : MvPolynomial S BaseField ⧸ C.comap (MvPolynomial.monomialMap BaseField S)) :
    ιQMap hC S (r • x) = (baseFieldEquivRatFunc r) • ιQMap hC S x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hsm : r • Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) p =
      Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) (MvPolynomial.C r * p) := by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact (map_smul (Ideal.Quotient.mkₐ BaseField (C.comap (MvPolynomial.monomialMap BaseField S))) r p).symm
  rw [hsm, ιQMap_mk, ιQMap_mk,
    map_mul, MvPolynomial.monomialMap, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    evalFX_C_mul]

/-- Helper: `imgSubmod hC S N` is the image of `quotientDegreeLE (C.comap (monomialMap BaseField S)) N`
inside `FiberX L (CurveK C hC)`, viewed as a `RatFunc L`-submodule. -/
private def imgSubmod (S : Set (Fin 4 →₀ ℕ)) (N : ℕ) :
    Submodule (RatFunc L) (FiberX L (CurveK C hC)) where
  carrier := ιQMap hC S '' (MvPolynomial.quotientDegreeLE (C.comap (MvPolynomial.monomialMap BaseField S)) N : Set _)
  add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, Submodule.add_mem _ ha hb, map_add (ιQMap hC S) a b⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, map_zero (ιQMap hC S)⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    refine ⟨(baseFieldEquivRatFunc.symm c) • a, Submodule.smul_mem _ _ ha, ?_⟩
    rw [ιQMap_smul, AlgEquiv.apply_symm_apply]

private lemma finrank_imgSubmod_eq_affineHilbertFunction (S : Set (Fin 4 →₀ ℕ)) [Finite S] (N : ℕ) :
    MvPolynomial.affineHilbertFunction (C.comap (MvPolynomial.monomialMap BaseField S)) N =
      Module.finrank (RatFunc L) (imgSubmod hC S N) := by
  let I_S := C.comap (MvPolynomial.monomialMap BaseField S)
  let ιQ := ιQMap hC S
  have hιQ_inj := ιQMap_injective hC S
  have hιQ_smul := ιQMap_smul hC S
  unfold MvPolynomial.affineHilbertFunction
  let b := Module.finBasis BaseField (MvPolynomial.quotientDegreeLE I_S N)
  let e : (imgSubmod hC S N) ≃ₗ[RatFunc L]
      (Fin (Module.finrank BaseField (MvPolynomial.quotientDegreeLE I_S N)) → RatFunc L) :=
    { toFun := fun y i => baseFieldEquivRatFunc (b.repr ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩ i)
      invFun := fun v => ⟨∑ i, (v i) • ιQ (b i).1, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (v i) ⟨(b i).1, (b i).2, rfl⟩⟩
      map_add' := fun y₁ y₂ => funext fun i => by
        let a₁ : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose y₁.2, (Classical.choose_spec y₁.2).1⟩
        let a₂ : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose y₂.2, (Classical.choose_spec y₂.2).1⟩
        let a12 : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose (y₁ + y₂).2, (Classical.choose_spec (y₁ + y₂).2).1⟩
        have heq : a12 = a₁ + a₂ := Subtype.ext (hιQ_inj (by
          rw [Submodule.coe_add, map_add, (Classical.choose_spec (y₁ + y₂).2).2,
            (Classical.choose_spec y₁.2).2, (Classical.choose_spec y₂.2).2]; rfl))
        change baseFieldEquivRatFunc (b.repr a12 i) =
          baseFieldEquivRatFunc (b.repr a₁ i) + baseFieldEquivRatFunc (b.repr a₂ i)
        rw [heq, map_add, Finsupp.add_apply, map_add]
      map_smul' := fun c y => funext fun i => by
        let a : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
        let ca : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose (c • y).2, (Classical.choose_spec (c • y).2).1⟩
        have heq : ca = (baseFieldEquivRatFunc.symm c) • a := Subtype.ext (hιQ_inj (by
          rw [Submodule.coe_smul, (Classical.choose_spec (c • y).2).2, hιQ_smul, AlgEquiv.apply_symm_apply,
            (Classical.choose_spec y.2).2]; rfl))
        change baseFieldEquivRatFunc (b.repr ca i) = c * baseFieldEquivRatFunc (b.repr a i)
        rw [heq, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]
      left_inv := fun y => Subtype.ext (by
        let a : MvPolynomial.quotientDegreeLE I_S N := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
        change ∑ i, (baseFieldEquivRatFunc (b.repr a i)) • ιQ (b i).1 = y.1
        have hspec : ιQ a.1 = y.1 := (Classical.choose_spec y.2).2
        rw [← hspec]
        have ha_sum : a.1 = ∑ i, (b.repr a i) • (b i).1 := by
          have := congr_arg Subtype.val (b.sum_repr a).symm
          rw [Submodule.coe_sum] at this
          exact this
        rw [ha_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => (hιQ_smul _ _).symm)
      right_inv := fun v => funext fun i => by
        let a_sum : MvPolynomial.quotientDegreeLE I_S N :=
          ∑ j, (baseFieldEquivRatFunc.symm (v j)) • b j
        have hsum_img : ιQ a_sum.1 = ∑ j, (v j) • ιQ (b j).1 := by
          have ha_val : a_sum.1 = ∑ j, (baseFieldEquivRatFunc.symm (v j)) • (b j).1 := by
            simp [a_sum]
          rw [ha_val, map_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [hιQ_smul, AlgEquiv.apply_symm_apply]
        let y_v : imgSubmod hC S N := ⟨∑ j, (v j) • ιQ (b j).1, Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ (v j) ⟨(b j).1, (b j).2, rfl⟩⟩
        have heq : (⟨Classical.choose y_v.2, (Classical.choose_spec y_v.2).1⟩ :
            MvPolynomial.quotientDegreeLE I_S N) = a_sum :=
          Subtype.ext (hιQ_inj ((Classical.choose_spec y_v.2).2.trans hsum_img.symm))
        change baseFieldEquivRatFunc (b.repr ⟨Classical.choose y_v.2, (Classical.choose_spec y_v.2).1⟩ i) = v i
        rw [heq]
        have hrepr_sum : b.repr a_sum = ∑ j, b.repr ((baseFieldEquivRatFunc.symm (v j)) • b j) :=
          map_sum b.repr.toLinearMap _ _
        rw [hrepr_sum]
        change baseFieldEquivRatFunc ((Finsupp.applyAddHom i)
          (∑ j, b.repr ((baseFieldEquivRatFunc.symm (v j)) • b j))) = v i
        rw [map_sum, Finset.sum_eq_single i]
        · simp [AlgEquiv.apply_symm_apply]
        · intro j _ hji; simp [hji.symm]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma imgSubmod_le_rrSpace {S : Set (Fin 4 →₀ ℕ)} [Finite S] (h0S : (0 : Fin 4 →₀ ℕ) ∈ S)
    (N : ℕ) :
    imgSubmod hC S N ≤ rrSpace (RatFunc L) (FiberX L (CurveK C hC)) ((N : ℤ) • poleDivOfSet hC S) := by
  have hmon_nsmul : ∀ (n : ℕ), ∀ m ∈ n • S,
      evalFX hC (MvPolynomial.monomial m 1) ∈
        rrSpace (RatFunc L) (FiberX L (CurveK C hC)) ((n : ℤ) • poleDivOfSet hC S) := fun n => by
    induction n with
    | zero =>
      intro m hm
      rw [zero_nsmul, Set.mem_zero] at hm
      subst hm
      have h1 : evalFX hC (MvPolynomial.monomial 0 (1 : BaseField)) = 1 := by simp
      rw [h1, Nat.cast_zero, zero_smul]
      intro v; simp
    | succ k ih =>
      intro m hm
      rw [succ_nsmul] at hm
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Set.mem_add.mp hm
      have hmul : evalFX hC (MvPolynomial.monomial (m₁ + m₂) (1 : BaseField)) =
          evalFX hC (MvPolynomial.monomial m₁ 1) * evalFX hC (MvPolynomial.monomial m₂ 1) := by
        rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmul, Nat.cast_succ, add_smul, one_smul]
      exact rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK C hC)) (ih m₁ hm₁)
        (monomial_mem_rrSpace_poleDivOfSet hC hm₂)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp_deg, rfl⟩ := MvPolynomial.mem_quotientDegreeLE.mp hx
  have hmem_nsmul : MvPolynomial.monomialMap BaseField S p ∈
      MvPolynomial.restrictSupport BaseField (N • S) :=
    MvPolynomial.monomialMap_mem_restrictSupport_nsmul h0S hp_deg
  let q := MvPolynomial.monomialMap BaseField S p
  rw [ιQMap_mk]
  change evalFX hC q ∈ rrSpace (RatFunc L) (FiberX L (CurveK C hC)) ((N : ℤ) • poleDivOfSet hC S)
  rw [q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [show MvPolynomial.monomial m (q.coeff m) =
      MvPolynomial.C (q.coeff m) * MvPolynomial.monomial m 1 from by
        rw [MvPolynomial.C_mul_monomial, mul_one], evalFX_C_mul]
  exact Submodule.smul_mem _ (baseFieldEquivRatFunc (q.coeff m)) (hmon_nsmul N m (hmem_nsmul hm))

private lemma exists_generic_separating_elem {S : Set (Fin 4 →₀ ℕ)} [Finite S]
    (h0S : (0 : Fin 4 →₀ ℕ) ∈ S) (h3S : Finsupp.single (3 : Fin 4) 1 ∈ S) :
    ∃ u : FiberX L (CurveK C hC),
      u ∈ imgSubmod hC S 1 ∧
      poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) u = poleDivOfSet hC S ∧
      (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
        (L := FiberX L (CurveK C hC)) (derRatFuncX (RatFunc L))).1 u ≠ 0 ∧
      (∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0) := by
  let Δ := poleDivOfSet hC S
  let Dz : Derivation (RatFunc L) (FiberX L (CurveK C hC)) (FiberX L (CurveK C hC)) :=
    (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
      (L := FiberX L (CurveK C hC)) (derRatFuncX (RatFunc L))).1
  have hDz_base : ∀ e : RatFunc (RatFunc L),
      Dz (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) e) =
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) (derRatFuncX (RatFunc L) e) :=
    (SurfaceCanonical7000.extDerivationSpec (C := RatFunc L) (E := RatFunc (RatFunc L))
      (L := FiberX L (CurveK C hC)) (derRatFuncX (RatFunc L))).2
  have hmon_in_img1 : ∀ m ∈ S, evalFX hC (MvPolynomial.monomial m 1) ∈ imgSubmod hC S 1 := fun m hm =>
    ⟨Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) (MvPolynomial.X ⟨m, hm⟩),
      MvPolynomial.mk_X_mem_quotientDegreeLE (C.comap (MvPolynomial.monomialMap BaseField S)) ⟨m, hm⟩,
      by rw [ιQMap_mk, MvPolynomial.monomialMap_X]⟩
  let H_der : Submodule (RatFunc L) (imgSubmod hC S 1) :=
    LinearMap.ker ((Dz.toLinearMap).comp (imgSubmod hC S 1).subtype)
  have hHder_proper : H_der ≠ ⊤ := by
    intro htop
    have hz_in : evalFX hC (MvPolynomial.X (3 : Fin 4)) ∈ imgSubmod hC S 1 := by
      simpa [MvPolynomial.X] using hmon_in_img1 (Finsupp.single 3 1) h3S
    have h0 : Dz (evalFX hC (MvPolynomial.X (3 : Fin 4))) = 0 := by
      have hmem : (⟨evalFX hC (MvPolynomial.X 3), hz_in⟩ : imgSubmod hC S 1) ∈ H_der := by
        rw [htop]; trivial
      exact hmem
    rw [evalFX_X3, hDz_base, derRatFuncX_X, map_one] at h0
    exact one_ne_zero h0
  let H_pole : Place (RatFunc L) (FiberX L (CurveK C hC)) → Submodule (RatFunc L) (imgSubmod hC S 1) :=
    fun v =>
      { carrier := {x | Place.val (RatFunc L) (FiberX L (CurveK C hC)) v x.1 < WithZero.exp (Δ v)}
        add_mem' := fun {a b} ha hb =>
          (Valuation.map_add (Place.val (RatFunc L) (FiberX L (CurveK C hC)) v) _ _).trans_lt (max_lt ha hb)
        zero_mem' := by simp
        smul_mem' := fun c {a} ha =>
          (Place.val_smul_F (RatFunc L) (FiberX L (CurveK C hC)) v c a.1).trans_lt ha }
  have hHpole_proper : ∀ v ∈ Δ.support, H_pole v ≠ ⊤ := fun v hv htop => by
    have hpos : 0 < Δ v := by
      have hne := Finsupp.mem_support_iff.mp hv
      have hnn := poleDivOfSet_nonneg hC S v
      rw [Finsupp.zero_apply] at hnn
      change 0 < poleDivOfSet hC S v
      change poleDivOfSet hC S v ≠ 0 at hne
      omega
    have hsup_pos : 0 < S.toFinite.toFinset.sup (fun m =>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
          (evalFX hC (MvPolynomial.monomial m 1)))).toNat) := by
      rw [show Δ v = poleDivOfSet hC S v from rfl, poleDivOfSet_apply] at hpos; omega
    obtain ⟨m, hm, hm_eq⟩ : ∃ m ∈ S.toFinite.toFinset,
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
          (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
          S.toFinite.toFinset.sup (fun m' =>
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
              (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) := by
      have hne : S.toFinite.toFinset.Nonempty := ⟨0, S.toFinite.mem_toFinset.mpr h0S⟩
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S.toFinite.toFinset
        (fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
          (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hne
      exact ⟨m, hm, le_antisymm
        (Finset.le_sup (f := fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
          (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm)
        (Finset.sup_le hmax)⟩
    have hm_S : m ∈ S := S.toFinite.mem_toFinset.mp hm
    let x_m : imgSubmod hC S 1 := ⟨evalFX hC (MvPolynomial.monomial m 1), hmon_in_img1 m hm_S⟩
    have hxm_val : x_m.1 = evalFX hC (MvPolynomial.monomial m 1) := rfl
    have hlt : Place.val (RatFunc L) (FiberX L (CurveK C hC)) v x_m.1 < WithZero.exp (Δ v) := by
      have hmem : x_m ∈ H_pole v := by rw [htop]; trivial
      exact hmem
    have hxm_ne : x_m.1 ≠ 0 := by
      intro h0
      have : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
          (evalFX hC (MvPolynomial.monomial m 1)))).toNat = 0 := by
        rw [← hxm_val, h0, place_ord_zero]; simp
      omega
    have hord_m : -Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v x_m.1 = Δ v := by
      rw [hxm_val, show Δ v = poleDivOfSet hC S v from rfl, poleDivOfSet_apply, ← hm_eq]; omega
    have hval_m : Place.val (RatFunc L) (FiberX L (CurveK C hC)) v x_m.1 = WithZero.exp (Δ v) := by
      rw [← hord_m]
      unfold Place.ord
      rw [ite_eq_right hxm_ne, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hxm_ne)]
    exact (lt_irrefl _) (hval_m ▸ hlt)
  let idxFin : Finset (Option (Place (RatFunc L) (FiberX L (CurveK C hC)))) :=
    insert none (Δ.support.image some)
  let H_all : Option (Place (RatFunc L) (FiberX L (CurveK C hC))) → Submodule (RatFunc L) (imgSubmod hC S 1)
    | none => H_der
    | some v => H_pole v
  have hHall_proper : ∀ i ∈ idxFin, H_all i ≠ ⊤ := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact hHder_proper
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hmem
      exact hHpole_proper v hv
  have : Infinite (RatFunc L) :=
    Infinite.of_injective (algebraMap L (RatFunc L)) (algebraMap L (RatFunc L)).injective
  obtain ⟨uSub, hu_avoid⟩ := exists_notMem_biUnion_of_infinite idxFin H_all hHall_proper
  let u : FiberX L (CurveK C hC) := uSub.1
  have hu_Dz : Dz u ≠ 0 := hu_avoid none (Finset.mem_insert_self none _)
  have hu0 : u ≠ 0 := fun h0 => hu_Dz (by rw [h0, map_zero])
  have hu_pole : poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) u = Δ := by
    ext v
    rw [poleDivElem_apply hu0 v]
    have hle_val : Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u ≤ WithZero.exp (Δ v) := by
      have hmem_rr := imgSubmod_le_rrSpace hC h0S 1 uSub.2
      rw [Nat.cast_one, one_smul] at hmem_rr
      exact hmem_rr v
    by_cases hv : v ∈ Δ.support
    · have hnot_lt : ¬ Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u < WithZero.exp (Δ v) :=
        hu_avoid (some v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hv))
      have hval_eq : Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u = WithZero.exp (Δ v) :=
        le_antisymm hle_val (not_lt.mp hnot_lt)
      have hord_u : Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v u = -Δ v := by
        unfold Place.ord; rw [ite_eq_right hu0, hval_eq, WithZero.log_exp]
      have hnn : 0 ≤ Δ v := poleDivOfSet_nonneg hC S v
      rw [hord_u, neg_neg, max_eq_right hnn]
    · have hΔ0 : Δ v = 0 := Finsupp.notMem_support_iff.mp hv
      rw [hΔ0] at hle_val ⊢
      have hord_nn : 0 ≤ Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v u := by
        have := (Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK C hC)) v hu0 0).mp hle_val
        omega
      omega
  have hu_trans : ∀ f : Polynomial (RatFunc L), f ≠ 0 → Polynomial.aeval (R := RatFunc L) u f ≠ 0 := by
    intro f hf0 hfu
    have hΔ0 : Δ = 0 := by
      rw [← hu_pole]
      ext v
      rw [poleDivElem_apply hu0 v, Finsupp.zero_apply]
      have hu_int : IsIntegral (RatFunc L) u := isAlgebraic_iff_isIntegral.mp ⟨f, hf0, hfu⟩
      have hval_le : Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u ≤ 1 := by
        by_contra hgt
        have h1lt : 1 < Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u := lt_of_not_ge hgt
        obtain ⟨q, hq_mon, hq_ev⟩ := hu_int
        have hq_ev' : q.aeval u = 0 := hq_ev
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
          hq_mon.coeff_natDegree, map_one, one_mul] at hq_ev'
        have hun_eq : u ^ q.natDegree =
            - ∑ i ∈ Finset.range q.natDegree,
              algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (q.coeff i) * u ^ i :=
          eq_neg_of_add_eq_zero_right hq_ev'
        have hval_un : Place.val (RatFunc L) (FiberX L (CurveK C hC)) v (u ^ q.natDegree) =
            Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u ^ q.natDegree := map_pow _ _ _
        have hterm_lt : ∀ i ∈ Finset.range q.natDegree,
            Place.val (RatFunc L) (FiberX L (CurveK C hC)) v
              (algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (q.coeff i) * u ^ i) <
            Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u ^ q.natDegree := fun i hi => by
          rw [map_mul, map_pow]
          have hc_le : Place.val (RatFunc L) (FiberX L (CurveK C hC)) v
              (algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (q.coeff i)) ≤ 1 := by
            rcases eq_or_ne (q.coeff i) 0 with hc0 | hc0
            · simp [hc0]
            · rw [Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK C hC)) v hc0]
          have hpow_lt : Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u ^ i <
              Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u ^ q.natDegree :=
            pow_lt_pow_right₀ h1lt (Finset.mem_range.mp hi)
          exact (mul_le_of_le_one_left' hc_le).trans_lt hpow_lt
        have hsum_lt : Place.val (RatFunc L) (FiberX L (CurveK C hC)) v
            (∑ i ∈ Finset.range q.natDegree,
              algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (q.coeff i) * u ^ i) <
            Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u ^ q.natDegree := by
          have hfin : ∀ s : Finset ℕ, (∀ i ∈ s,
              Place.val (RatFunc L) (FiberX L (CurveK C hC)) v
                (algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (q.coeff i) * u ^ i) <
              Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u ^ q.natDegree) →
              Place.val (RatFunc L) (FiberX L (CurveK C hC)) v
                (∑ i ∈ s, algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (q.coeff i) * u ^ i) <
              Place.val (RatFunc L) (FiberX L (CurveK C hC)) v u ^ q.natDegree := fun s => by
            induction s using Finset.induction_on with
            | empty => intro _; rw [Finset.sum_empty, map_zero]; exact zero_lt_one.trans_le (one_le_pow₀ h1lt.le)
            | insert a s ha ih =>
              intro hall
              rw [Finset.sum_insert ha]
              exact (Valuation.map_add _ _ _).trans_lt (max_lt
                (hall a (Finset.mem_insert_self a s))
                (ih fun i hi => hall i (Finset.mem_insert_of_mem hi)))
          exact hfin _ hterm_lt
        rw [hun_eq, Valuation.map_neg] at hval_un
        exact ne_of_lt hsum_lt hval_un
      have := (Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK C hC)) v hu0 0).mp
        (by rwa [WithZero.exp_zero])
      omega
    have hz_ne : evalFX hC (MvPolynomial.X (3 : Fin 4)) ≠ 0 := by
      intro h0
      have hmem : MvPolynomial.X (3 : Fin 4) ∈ C := (ker_evalFX hC).symm ▸ h0
      exact hC.dom_z Polynomial.X Polynomial.X_ne_zero (by simpa using hmem)
    have hz_pole_le : poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) (evalFX hC (MvPolynomial.X (3 : Fin 4))) ≤ Δ := fun v => by
      rw [poleDivElem_apply hz_ne v,
        show Δ v = poleDivOfSet hC S v from rfl, poleDivOfSet_apply]
      have hmem : Finsupp.single (3 : Fin 4) 1 ∈ S.toFinite.toFinset :=
        S.toFinite.mem_toFinset.mpr h3S
      have hle := Finset.le_sup (f := fun m' =>
        (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
          (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hmem
      have hX3 : MvPolynomial.monomial (Finsupp.single (3 : Fin 4) 1) (1 : BaseField) =
          MvPolynomial.X 3 := rfl
      rw [hX3] at hle
      have hleZ := Int.ofNat_le.mpr hle
      omega
    have hdeg_z : Divisor.deg (RatFunc L) (FiberX L (CurveK C hC))
        (poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) (evalFX hC (MvPolynomial.X (3 : Fin 4)))) =
        (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) : ℤ) := by
      rw [evalFX_X3, CurveRRConst7000.poleDivElem_X,
        CurveRR7000.deg_poleDivX (RatFunc L) (FiberX L (CurveK C hC))]
    have hdeg_le := Divisor.deg_mono (RatFunc L) (FiberX L (CurveK C hC)) hz_pole_le
    rw [hΔ0, Divisor.deg_zero, hdeg_z] at hdeg_le
    have hd_pos : 1 ≤ Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) := by
      rw [FiberX.finrank_eq, CurveK.finrank_K0_eq C hC]; exact hC.deg_pos
    omega
  exact ⟨u, uSub.2, hu_pole, hu_Dz, hu_trans⟩

private lemma transfer_fd_sep_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (alg₁ : Algebra (RatFunc (RatFunc L)) K₁) [Algebra (RatFunc (RatFunc L)) K₂] (e : K₁ ≃+* K₂)
    (hcomm : ∀ r : RatFunc (RatFunc L), e (alg₁.algebraMap r) = algebraMap (RatFunc (RatFunc L)) K₂ r)
    (hfd : @FiniteDimensional (RatFunc (RatFunc L)) K₁ _ _ alg₁.toModule)
    (hsep : @Algebra.IsSeparable (RatFunc (RatFunc L)) K₁ _ _ alg₁) :
    FiniteDimensional (RatFunc (RatFunc L)) K₂ ∧ Algebra.IsSeparable (RatFunc (RatFunc L)) K₂ := by
  let : Algebra (RatFunc (RatFunc L)) K₁ := alg₁
  let eA : K₁ ≃ₐ[RatFunc (RatFunc L)] K₂ :=
    { toRingEquiv := e
      commutes' := hcomm }
  refine ⟨eA.toLinearEquiv.finiteDimensional, ⟨fun x => ?_⟩⟩
  have hsep_x : (minpoly (RatFunc (RatFunc L)) (eA.symm x)).Separable :=
    Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) (eA.symm x)
  have heq_mp : minpoly (RatFunc (RatFunc L)) (eA.symm x) = minpoly (RatFunc (RatFunc L)) x :=
    minpoly.algEquiv_eq eA.symm x
  change (minpoly (RatFunc (RatFunc L)) x).Separable
  rwa [← heq_mp]

private lemma affineHilbertFunction_lower_bound {S : Set (Fin 4 →₀ ℕ)} [Finite S]
    (h0S : (0 : Fin 4 →₀ ℕ) ∈ S) (hsingleS : ∀ i : Fin 4, Finsupp.single i 1 ∈ S) :
    let eDeg := (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDivOfSet hC S)).toNat
    ∃ M₁ : ℕ, ∀ N : ℕ, M₁ ≤ N →
      (eDeg : ℚ) * ((N : ℚ) - (M₁ : ℚ)) ≤
        (MvPolynomial.affineHilbertFunction (C.comap (MvPolynomial.monomialMap BaseField S)) N : ℚ) := by
  intro eDeg
  let I_S := C.comap (MvPolynomial.monomialMap BaseField S)
  let Δ := poleDivOfSet hC S
  have hdeg_nonneg : 0 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) Δ := by
    have h0 := Divisor.deg_mono (RatFunc L) (FiberX L (CurveK C hC)) (poleDivOfSet_nonneg hC S)
    rwa [Divisor.deg_zero] at h0
  have heDeg_cast : (eDeg : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) Δ :=
    Int.toNat_of_nonneg hdeg_nonneg
  obtain ⟨u, hu_img1, hu_pole, hu_Dz, hu_trans⟩ := exists_generic_separating_elem hC h0S (hsingleS 3)
  let φu : Polynomial (RatFunc L) →+* FiberX L (CurveK C hC) := (Polynomial.aeval (R := RatFunc L) u).toRingHom
  have hφu_inj : Function.Injective φu := by
    rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0; exact hu_trans f hf0 hf
  let ιu : RatFunc (RatFunc L) →+* FiberX L (CurveK C hC) := IsFractionRing.lift hφu_inj
  obtain ⟨hfd_u, hsep_u⟩ := isSeparable_over_element_of_derZ_ne_zero hC u hu_trans hu_Dz
  let K_u := FiberOverElem hC u hu_trans
  obtain ⟨hfd_Ku, hsep_Ku⟩ := transfer_fd_sep_of_ringEquiv ιu.toAlgebra
    (FiberOverElem.ringEquivFX hC u hu_trans).symm (fun _ => rfl) hfd_u hsep_u
  have hfinrank_u : (Module.finrank (RatFunc (RatFunc L)) K_u : ℤ) =
      Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) Δ := by
    change (Module.finrank (RatFunc (RatFunc L)) K_u : ℤ) =
      Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDivOfSet hC S)
    rw [← hu_pole]
    let eId : FiberX L (CurveK C hC) ≃ₐ[RatFunc L] K_u :=
      { toRingEquiv := (FiberOverElem.ringEquivFX hC u hu_trans).symm
        commutes' := fun c => (FiberOverElem.ringEquivFX hC u hu_trans).injective (by
          change algebraMap (RatFunc L) (FiberX L (CurveK C hC)) c =
            IsFractionRing.lift hφu_inj
              (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c))
          rw [IsFractionRing.lift_algebraMap hφu_inj]
          simp [φu]) }
    have hu_eq_X : eId u = algebraMap (RatFunc (RatFunc L)) K_u (RatFunc.X : RatFunc (RatFunc L)) := by
      apply (FiberOverElem.ringEquivFX hC u hu_trans).injective
      change u = IsFractionRing.lift hφu_inj
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) Polynomial.X)
      rw [IsFractionRing.lift_algebraMap hφu_inj]
      simp [φu]
    exact (CurveRRConst7000.deg_poleDivElem_eq_finrank
      (F := RatFunc L) (K₁ := FiberX L (CurveK C hC)) (K₂ := K_u) eId u hu_eq_X).symm
  have hfinrank_u_nat : Module.finrank (RatFunc (RatFunc L)) K_u = eDeg := by omega
  have : Module.Free (RatFunc (RatFunc L)) K_u :=
    Module.Free.of_divisionRing (RatFunc (RatFunc L)) K_u
  let bU := Module.finBasis (RatFunc (RatFunc L)) K_u
  have hfrac_KX : ∀ y : FiberX L (CurveK C hC),
      ∃ (a s : Poly4), evalFX hC s ≠ 0 ∧ y * evalFX hC s = evalFX hC a := by
    intro y
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective ((TameJung7000.toFX L (CurveK C hC)).symm y).val
    let : Algebra Poly4 Poly3Z := toPoly3Z.toAlgebra
    have : IsLocalization poly4SubmonoidZ Poly3Z := isLocalization_poly3Z
    obtain ⟨⟨a, ⟨s, f, hf, rfl⟩⟩, hgs⟩ := IsLocalization.surj poly4SubmonoidZ g
    have hs_ne : evalFX hC (Polynomial.aeval (MvPolynomial.X 3) f) ≠ 0 := by
      intro h0
      have hmem : Polynomial.aeval (MvPolynomial.X 3) f ∈ C := by
        rw [← ker_evalFX hC]; exact h0
      exact hC.dom_z f hf hmem
    refine ⟨a, Polynomial.aeval (MvPolynomial.X 3) f, hs_ne, ?_⟩
    apply (TameJung7000.toFX L (CurveK C hC)).symm.injective
    rw [map_mul]
    apply CurveK.equivQuot C hC |>.injective
    change ((TameJung7000.toFX L (CurveK C hC)).symm y).val *
        Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) f)) =
      Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z a)
    rw [← hg, ← map_mul]
    exact congr_arg (Ideal.Quotient.mk (C.map toPoly3Z)) hgs
  choose numB denB hdenB_ne hdenB_eq using fun j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u) =>
    hfrac_KX (bU j).val
  let gPoly : Poly4 := ∏ j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u), denB j
  have hg_ne : evalFX hC gPoly ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hdenB_ne j
  have hw_in_range : ∀ j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
      ∃ p : Poly4, evalFX hC p = evalFX hC gPoly * (bU j).val := fun j => by
    refine ⟨numB j * ∏ i ∈ Finset.univ.erase j, denB i, ?_⟩
    have hg_sp : gPoly = denB j * ∏ i ∈ Finset.univ.erase j, denB i :=
      (Finset.mul_prod_erase Finset.univ denB (Finset.mem_univ j)).symm
    rw [hg_sp, map_mul, map_mul, mul_comm (evalFX hC (denB j)), mul_assoc, mul_comm (evalFX hC (denB j)),
      hdenB_eq j, mul_comm]
  choose pB hpB using hw_in_range
  have hlift_deg : ∀ j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
      ∃ M : ℕ, evalFX hC (pB j) ∈ imgSubmod hC S M := fun j => by
    obtain ⟨q, hq⟩ := MvPolynomial.monomialMap_surjective hsingleS (pB j)
    refine ⟨q.totalDegree, Ideal.Quotient.mk I_S q, MvPolynomial.mk_mem_quotientDegreeLE le_rfl, ?_⟩
    rw [ιQMap_mk, hq]
  choose degB hdegB using hlift_deg
  let M₁ : ℕ := Finset.univ.sup degB
  have himg_mono : ∀ {a b : ℕ}, a ≤ b → imgSubmod hC S a ≤ imgSubmod hC S b := fun hab _ ⟨x, hx, hEq⟩ =>
    ⟨x, MvPolynomial.quotientDegreeLE_mono I_S hab hx, hEq⟩
  have himg_mul : ∀ {a b : ℕ} {x y : FiberX L (CurveK C hC)},
      x ∈ imgSubmod hC S a → y ∈ imgSubmod hC S b → x * y ∈ imgSubmod hC S (a + b) := by
    rintro a b _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, MvPolynomial.mul_mem_quotientDegreeLE hx hy, map_mul _ x y⟩
  have hu_pow_mem : ∀ k : ℕ, u ^ k ∈ imgSubmod hC S k := fun k => by
    induction k with
    | zero =>
      rw [pow_zero]
      exact ⟨1, MvPolynomial.one_mem_quotientDegreeLE I_S 0, map_one _⟩
    | succ k ih =>
      rw [pow_succ]; exact himg_mul ih hu_img1
  refine ⟨M₁, fun N hMN => ?_⟩
  rw [finrank_imgSubmod_eq_affineHilbertFunction hC S N]
  let K_span := N - M₁
  let vec : Fin K_span × Fin (Module.finrank (RatFunc (RatFunc L)) K_u) → imgSubmod hC S N := fun ⟨k, j⟩ =>
    ⟨u ^ (k : ℕ) * (evalFX hC gPoly * (bU j).val), by
      have h1 : u ^ (k : ℕ) ∈ imgSubmod hC S (k : ℕ) := hu_pow_mem k
      have h2 : evalFX hC gPoly * (bU j).val ∈ imgSubmod hC S M₁ := by
        rw [← hpB j]
        exact himg_mono (Finset.le_sup (f := degB) (Finset.mem_univ j)) (hdegB j)
      exact himg_mono (by omega) (himg_mul h1 h2)⟩
  have hli : LinearIndependent (RatFunc L) vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval0 : ∑ p : Fin K_span × Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
        algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (c p) *
          (u ^ (p.1 : ℕ) * (evalFX hC gPoly * (bU p.2).val)) = 0 := by
      have h := congr_arg Subtype.val hc
      simpa [vec, Algebra.smul_def] using h
    have hfact : evalFX hC gPoly * ∑ j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
        (∑ k : Fin K_span, algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (c (k, j)) * u ^ (k : ℕ)) *
          (bU j).val = 0 := by
      rw [← hval0, Finset.mul_sum, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hsum0 : ∑ j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
        (∑ k : Fin K_span, algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (c (k, j)) * u ^ (k : ℕ)) *
          (bU j).val = 0 :=
      (mul_eq_zero.mp hfact).resolve_left hg_ne
    let q : Fin (Module.finrank (RatFunc (RatFunc L)) K_u) → Polynomial (RatFunc L) := fun j =>
      ∑ k : Fin K_span, Polynomial.monomial (k : ℕ) (c (k, j))
    have hq_eval : ∀ j, (algebraMap (RatFunc (RatFunc L)) K_u
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))).val =
        ∑ k : Fin K_span, algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (c (k, j)) * u ^ (k : ℕ) := fun j => by
      change IsFractionRing.lift hφu_inj
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j)) = _
      rw [IsFractionRing.lift_algebraMap hφu_inj]
      change Polynomial.aeval (R := RatFunc L) u (q j) = _
      dsimp only [q]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.aeval_monomial]
    have hlin_u : ∑ j : Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j)) • bU j = 0 := by
      apply (FiberOverElem.ringEquivFX hC u hu_trans).injective
      rw [map_sum, map_zero, ← hsum0]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (algebraMap (RatFunc (RatFunc L)) K_u
          (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j)) * bU j).val = _
      change (algebraMap (RatFunc (RatFunc L)) K_u
          (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))).val * (bU j).val = _
      rw [hq_eval j]
    have hq_zero := Fintype.linearIndependent_iff.mp bU.linearIndependent _ hlin_u
    intro ⟨k, j⟩
    have hqj0 : q j = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).mp (hq_zero j)
    have hcoeff := congr_arg (fun f : Polynomial (RatFunc L) => f.coeff (k : ℕ)) hqj0
    rw [Polynomial.coeff_zero] at hcoeff
    dsimp only [q] at hcoeff
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single k] at hcoeff
    · simpa [Polynomial.lcoeff_apply] using hcoeff
    · intro k' _ hk'k
      have hne : (k' : ℕ) ≠ (k : ℕ) := fun h => hk'k (Fin.ext h)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hne]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  have : FiniteDimensional (RatFunc L) (imgSubmod hC S N) :=
    Submodule.finiteDimensional_of_le (imgSubmod_le_rrSpace hC h0S N)
  have hcard_le := hli.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hfinrank_u_nat] at hcard_le
  have hnat : eDeg * (N - M₁) ≤ Module.finrank (RatFunc L) (imgSubmod hC S N) := by
    rwa [mul_comm] at hcard_le
  have hq : ((eDeg * (N - M₁) : ℕ) : ℚ) ≤ (Module.finrank (RatFunc L) (imgSubmod hC S N) : ℚ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_mul, Nat.cast_sub hMN] at hq

/-- **Affine Hilbert Polynomial Coefficient-1 = 3-Cap Pole Divisor Degree:**
For `S = Support3Cap d t u 1` with `1 ≤ u ≤ t ≤ d`,
`(affineHilbertPolynomial (C.comap (monomialMap BaseField S))).coeff 1 = (Divisor.deg (poleDivOfSet hC S) : ℚ)`. -/
theorem affineHilbertPolynomial_coeff_one_support3Cap {d t u : ℕ}
    (hu : 1 ≤ u) (hut : u ≤ t) (htd : t ≤ d) :
    (MvPolynomial.affineHilbertPolynomial
      (C.comap (MvPolynomial.monomialMap BaseField (Support3Cap d t u 1)))).coeff 1 =
      (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDivOfSet hC (Support3Cap d t u 1)) : ℚ) := by
  let S := Support3Cap d t u 1
  let I_S := C.comap (MvPolynomial.monomialMap BaseField S)
  let Δ := poleDivOfSet hC S
  have h0S : (0 : Fin 4 →₀ ℕ) ∈ S := by simp [S, Support3Cap]
  have hsingleS : ∀ i : Fin 4, Finsupp.single i 1 ∈ S := fun i => by
    fin_cases i <;> simp [S, Support3Cap] <;> omega
  let : FiniteDimensional (RatFunc L) (constField (RatFunc L) (FiberX L (CurveK C hC))) :=
    ConstFiber.finiteDimensional_constField (RatFunc L) (FiberX L (CurveK C hC))
  let rConst : ℕ := Module.finrank (RatFunc L) (constField (RatFunc L) (FiberX L (CurveK C hC)))
  have hdeg_nonneg : 0 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) Δ := by
    have h0 := Divisor.deg_mono (RatFunc L) (FiberX L (CurveK C hC)) (poleDivOfSet_nonneg hC S)
    rwa [Divisor.deg_zero] at h0
  let eDeg : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) Δ).toNat
  have heDeg_cast : (eDeg : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) Δ :=
    Int.toNat_of_nonneg hdeg_nonneg
  have hhi_bound : ∀ N : ℕ, (MvPolynomial.affineHilbertFunction I_S N : ℚ) ≤
      (eDeg : ℚ) * (N : ℚ) + (rConst : ℚ) := fun N => by
    rw [finrank_imgSubmod_eq_affineHilbertFunction hC S N]
    have hle1 : Module.finrank (RatFunc L) (imgSubmod hC S N) ≤
        Module.finrank (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK C hC)) ((N : ℤ) • Δ)) :=
      Submodule.finrank_mono (imgSubmod_le_rrSpace hC h0S N)
    have hle2 := finrank_rrSpace_le_deg_add_constRank
      (F := RatFunc L) (K := FiberX L (CurveK C hC)) (D := (N : ℤ) • Δ)
      (smul_nonneg (Nat.cast_nonneg N) (poleDivOfSet_nonneg hC S))
    rw [Divisor.deg_smul, ← heDeg_cast] at hle2
    have hZ : (Module.finrank (RatFunc L) (imgSubmod hC S N) : ℤ) ≤
        (eDeg : ℤ) * (N : ℤ) + (rConst : ℤ) := by
      have : (Module.finrank (RatFunc L) (imgSubmod hC S N) : ℤ) ≤
          (Module.finrank (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK C hC)) ((N : ℤ) • Δ)) : ℤ) :=
        Int.ofNat_le.mpr hle1
      linarith
    exact_mod_cast hZ
  obtain ⟨M₁, hlo_bound⟩ := affineHilbertFunction_lower_bound hC h0S hsingleS
  obtain ⟨N_hilb, hN_hilb⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial I_S
  have hcoeff1 := poly_coeff_one_eq_of_linear_sandwich
    (MvPolynomial.affineHilbertPolynomial I_S) eDeg M₁ rConst (max N_hilb M₁)
    (fun N hN => by
      rw [hN_hilb N (le_of_max_le_left hN)]
      exact hlo_bound N (le_of_max_le_right hN))
    (fun N hN => by
      rw [hN_hilb N (le_of_max_le_left hN)]
      exact hhi_bound N)
  rw [hcoeff1, ← heDeg_cast]
  exact_mod_cast rfl

/-- **Exact 3-Cap Degree Identity:**
`deg3Cap C L0 = (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) : ℚ)`. -/
theorem deg3Cap_eq_poleDiv3Cap_deg :
    deg3Cap C L0 =
      (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) : ℚ) := by
  unfold deg3Cap
  rw [affineHilbertPolynomial_coeff_one_support3Cap hC (by omega)
        (by have := hC.cap_le_u; omega) (by have := hC.cap_le_t; omega),
      affineHilbertPolynomial_coeff_one_support3Cap hC (by omega)
        (by have := hC.cap_le_u; omega) (by have := hC.cap_le_t; omega),
      ← Int.cast_sub, ← Divisor.deg_sub, poleDivOfSet_sub_eq_poleDiv3Cap hC]

/-- **Positivity of `deg3Cap C L0`:** since `1 ≤ L0.1` and `Y` is transcendental over `K_X`,
`poleDiv3Cap hC` has degree at least `1`. -/
theorem one_le_deg_poleDiv3Cap :
    1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) := by
  let Yk : FiberX L (CurveK C hC) := evalFX hC (MvPolynomial.X (0 : Fin 4))
  have hYk_ne : Yk ≠ 0 := fun h0 =>
    hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
      rw [← ker_evalFX hC, RingHom.mem_ker, Polynomial.aeval_X]; exact h0)
  have hY_in_S : Finsupp.single (0 : Fin 4) 1 ∈ Support3Cap L0.1 L0.2.1 L0.2.2 0 := by
    have := hC.cap_pos; simp [Support3Cap]; omega
  have hle : poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk ≤ poleDiv3Cap hC := fun v => by
    rw [poleDivElem_apply hYk_ne v, poleDiv3Cap, poleDivOfSet_apply]
    have hm := (support3Cap_finite L0.1 L0.2.1 L0.2.2 0).mem_toFinset.mpr hY_in_S
    have hsup := Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
    have hX0 : MvPolynomial.monomial (Finsupp.single (0 : Fin 4) 1) (1 : BaseField) =
        MvPolynomial.X 0 := rfl
    rw [hX0] at hsup
    have hsupZ : (((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK C hC)) v Yk)).toNat : ℕ) : ℤ) ≤ _ :=
      Int.ofNat_le.mpr hsup
    omega
  have hY_pole_pos : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK C hC))
      (poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk) := by
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk := fun v => by
      rw [Finsupp.zero_apply, poleDivElem_apply hYk_ne v]; omega
    have h0 : poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk = 0 := by
      ext v
      by_contra hne
      have hne' : poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk v ≠ 0 := by simpa using hne
      have hpos : 1 ≤ poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk v := by
        have := hnn v; rw [Finsupp.zero_apply] at this; omega
      have hdeg_pos : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK C hC))
          (poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk) := by
        unfold Divisor.deg
        rw [Finsupp.sum]
        have hv_mem : v ∈ (poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk).support :=
          Finsupp.mem_support_iff.mpr hne'
        have hterm : 1 ≤ poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk v *
            (Place.deg (RatFunc L) (FiberX L (CurveK C hC)) v : ℤ) :=
          one_le_mul_of_one_le_of_one_le hpos (by exact_mod_cast Place.deg_pos (RatFunc L) (FiberX L (CurveK C hC)) v)
        have hsum_ge := Finset.single_le_sum
          (f := fun w => poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk w *
            (Place.deg (RatFunc L) (FiberX L (CurveK C hC)) w : ℤ))
          (fun w _ => mul_nonneg (hnn w) (Nat.cast_nonneg _)) hv_mem
        linarith
      omega
    have hYk_rr0 : Yk ∈ rrSpace (RatFunc L) (FiberX L (CurveK C hC)) 0 := fun v => by
      have hv0 : poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk v = 0 := by rw [h0]; rfl
      rw [poleDivElem_apply hYk_ne v] at hv0
      rw [Finsupp.zero_apply, Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK C hC)) v hYk_ne 0]
      omega
    have hYk_alg : IsAlgebraic (RatFunc L) Yk := by
      let A0 : Subalgebra (RatFunc L) (FiberX L (CurveK C hC)) :=
        { carrier := (rrSpace (RatFunc L) (FiberX L (CurveK C hC)) 0 : Set (FiberX L (CurveK C hC)))
          add_mem' := (rrSpace (RatFunc L) (FiberX L (CurveK C hC)) 0).add_mem
          one_mem' := fun v => by simp
          mul_mem' := fun hf hg => by simpa using rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK C hC)) hf hg
          algebraMap_mem' := fun c v => by
            change Place.val (RatFunc L) (FiberX L (CurveK C hC)) v
              (algebraMap (RatFunc L) (FiberX L (CurveK C hC)) c) ≤ WithZero.exp 0
            rw [WithZero.exp_zero]
            rcases eq_or_ne c 0 with rfl | hc
            · simp
            · rw [Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK C hC)) v hc] }
      have : FiniteDimensional (RatFunc L) A0 :=
        inferInstanceAs (FiniteDimensional (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK C hC)) 0))
      exact (IsIntegral.map A0.val (Algebra.IsIntegral.isIntegral (⟨Yk, hYk_rr0⟩ : A0))).isAlgebraic
    obtain ⟨f, hf0, hfev⟩ := hYk_alg
    let fB : Polynomial BaseField := f.map baseFieldEquivRatFunc.symm.toRingHom
    have hfB0 : fB ≠ 0 := fun hzero => hf0 (Polynomial.map_injective _ baseFieldEquivRatFunc.symm.injective
      (by simpa [fB] using hzero))
    have hev_all : ∀ g : Polynomial (RatFunc L),
        evalFX hC (Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (g.map baseFieldEquivRatFunc.symm.toRingHom)) =
          Polynomial.aeval (R := RatFunc L) Yk g := fun g => by
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ h₁ h₂ => rw [Polynomial.map_add, map_add, map_add, map_add, h₁, h₂]
      | monomial n c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
          map_mul, map_pow, MvPolynomial.algebraMap_eq, evalFX_C]
        change algebraMap (RatFunc L) (FiberX L (CurveK C hC))
            (baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm c)) * Yk ^ n = _
        rw [AlgEquiv.apply_symm_apply]
    have hmemC : Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) fB ∈ C := by
      rw [← ker_evalFX hC, RingHom.mem_ker, hev_all f, hfev]
    exact hC.dom_Y fB hfB0 hmemC
  exact le_trans hY_pole_pos (Divisor.deg_mono (RatFunc L) (FiberX L (CurveK C hC)) hle)

end ForFixedCurve

end Deg3CapBridge

end
end Bezoutian3Cap7000
