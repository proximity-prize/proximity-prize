import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nakayama
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.PointBlowup7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.SurfaceInter7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Canonical Divisor, Jacobian 2-Forms, and Smooth Adjunction (`SurfaceCanonical7000`)

This module builds the canonical divisor `K_S` and smooth adjunction `(K_S + C) · C = 2 g(C) - 2`
on arbitrary smooth projective surfaces `S` over an algebraically closed field `C` whose function
field `K` is a finite separable extension of `K0Field C = C(X, z)`.

## Architecture
1. `FieldDerivations`: `C`-derivations `derX`, `derZ` on any finite separable `K / K0Field C`,
   extended uniquely via `Field.exists_primitive_element`, and the Jacobian `jac u v`.
2. `SurfaceJacobianCanonical`: Mod-`m_P^n` Jacobian chain rule + Krull's Intersection Theorem
   giving well-defined `canonicalDiv S`, exact evaluation `canonicalDiv (P1xP1 C) = -2 A_∞ - 2 B_∞`,
   point-blowup canonical formula `K_{Bl_P(S)} = π^* K_S + E`, adjunction drop under blowup,
   and effective different `K_S + 2 A + 2 B ≥ 0` on every smooth surface.
-/

namespace SurfaceCanonical7000

open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000
open IsLocalRing
open scoped Polynomial

/-! ### Section 1: Field Derivations and the Jacobian -/

section FieldDerivations

private lemma coeff_sum_monomial {A : Type*} [CommRing A] (f : A → A) (hf0 : f 0 = 0)
    (p : A[X]) (i : ℕ) :
    (p.sum (fun j a => Polynomial.monomial j (f a))).coeff i = f (p.coeff i) := by
  rw [Polynomial.sum_def]
  change Polynomial.lcoeff A i (∑ j ∈ p.support, Polynomial.monomial j (f (p.coeff j))) = f (p.coeff i)
  rw [map_sum]
  by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single i]
    · simp [Polynomial.lcoeff_apply]
    · intro j _ hji; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]
    · intro h; exact absurd hi h
  · rw [Polynomial.mem_support_iff, not_not] at hi
    rw [hi, hf0, Finset.sum_eq_zero]
    intro j hj
    have hji : j ≠ i := fun h => (Polynomial.mem_support_iff.mp hj) (h ▸ hi)
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]

/-- Apply a `C`-derivation `D : Derivation C A A` coefficientwise to polynomials in `A[X]`. -/
noncomputable def polyCoeffDer {C A : Type*} [CommRing C] [CommRing A] [Algebra C A]
    (D : Derivation C A A) : Derivation C A[X] A[X] where
  toFun p := p.sum (fun j a => Polynomial.monomial j (D a))
  map_add' p q := by
    ext i
    rw [Polynomial.coeff_add, coeff_sum_monomial D (map_zero D),
      coeff_sum_monomial D (map_zero D), coeff_sum_monomial D (map_zero D),
      Polynomial.coeff_add, map_add]
  map_smul' c p := by
    ext i
    rw [RingHom.id_apply, coeff_sum_monomial D (map_zero D)]
    have h1 : (c • p).coeff i = c • p.coeff i := by
      rw [Algebra.smul_def, Algebra.smul_def]
      change (Polynomial.C (algebraMap C A c) * p).coeff i = algebraMap C A c * p.coeff i
      exact Polynomial.coeff_C_mul p
    have h2 : (c • p.sum (fun j a => Polynomial.monomial j (D a))).coeff i = c • D (p.coeff i) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      change (Polynomial.C (algebraMap C A c) *
        p.sum (fun j a => Polynomial.monomial j (D a))).coeff i = algebraMap C A c * D (p.coeff i)
      rw [Polynomial.coeff_C_mul, coeff_sum_monomial D (map_zero D)]
    rw [h1, h2, D.map_smul]
  map_one_eq_zero' := by
    ext i
    change ((1 : A[X]).sum (fun j a => Polynomial.monomial j (D a))).coeff i = 0
    rw [coeff_sum_monomial D (map_zero D)]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [AddMonoidAlgebra.coeff_one_zero, D.map_one_eq_zero]
    · simp [Polynomial.coeff_one, hi0]
  leibniz' p q := by
    ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Polynomial.coeff_add]
    rw [mul_comm q, coeff_sum_monomial D (map_zero D),
      Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_sum_monomial D (map_zero D), coeff_sum_monomial D (map_zero D),
      D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (q.coeff x.2)]

lemma coeff_polyCoeffDer {C A : Type*} [CommRing C] [CommRing A] [Algebra C A]
    (D : Derivation C A A) (p : A[X]) (i : ℕ) :
    (polyCoeffDer D p).coeff i = D (p.coeff i) :=
  coeff_sum_monomial D (map_zero D) p i

lemma polyCoeffDer_C {C A : Type*} [CommRing C] [CommRing A] [Algebra C A]
    (D : Derivation C A A) (a : A) :
    polyCoeffDer D (Polynomial.C a) = Polynomial.C (D a) := by
  ext i
  rw [coeff_polyCoeffDer, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma polyCoeffDer_X {C A : Type*} [CommRing C] [CommRing A] [Algebra C A]
    (D : Derivation C A A) :
    polyCoeffDer D (Polynomial.X : A[X]) = 0 := by
  ext i
  rw [coeff_polyCoeffDer, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

lemma polyCoeffDer_map_algebraMap {C A : Type*} [CommRing C] [CommRing A] [Algebra C A]
    (D : Derivation C A A) (p : C[X]) :
    polyCoeffDer D (p.map (algebraMap C A)) = 0 := by
  ext i
  rw [coeff_polyCoeffDer, Polynomial.coeff_map, D.map_algebraMap, Polynomial.coeff_zero]

/-- Chain rule for a `C`-derivation `D_B` on `B` extending `D_A` on `A`, evaluated on a polynomial
`p ∈ A[X]` at `x ∈ B`: `D_B(aeval x p) = aeval x (polyCoeffDer D_A p) + aeval x p.derivative * D_B x`. -/
lemma derivation_aeval_eq {C A B : Type*} [CommRing C] [CommRing A] [CommRing B]
    [Algebra C A] [Algebra C B] [Algebra A B] [IsScalarTower C A B]
    (D_A : Derivation C A A) (D_B : Derivation C B B)
    (hext : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a))
    (p : A[X]) (x : B) :
    D_B (Polynomial.aeval x p) =
      Polynomial.aeval x (polyCoeffDer D_A p) + Polynomial.aeval x p.derivative * D_B x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    have hcoeff : polyCoeffDer D_A (Polynomial.monomial n a) = Polynomial.monomial n (D_A a) := by
      ext i
      rw [coeff_polyCoeffDer, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases h : n = i
      · simp [h]
      · simp [h]
    rw [hcoeff, Polynomial.aeval_monomial, D_B.leibniz, hext a, D_B.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    cases n with
    | zero => simp
    | succ k => simp; ring

/-- Polynomial `d/dX` viewed as a `C`-derivation on `A[X]`. -/
noncomputable def polyDerivDer {C A : Type*} [CommRing C] [CommRing A] [Algebra C A] :
    Derivation C A[X] A[X] where
  toFun := Polynomial.derivative
  map_add' _ _ := Polynomial.derivative_add
  map_smul' c p := by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply]
    change Polynomial.derivative (Polynomial.C (algebraMap C A c) * p) =
      Polynomial.C (algebraMap C A c) * Polynomial.derivative p
    rw [Polynomial.derivative_C_mul]
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [Polynomial.derivative_mul]
    ring

/-- Transport a `C`-derivation along a `C`-algebra equivalence `L₁ ≃ₐ[C] L₂`. -/
noncomputable def derOfAlgEquiv {C L₁ L₂ : Type*} [CommRing C] [CommRing L₁] [CommRing L₂]
    [Algebra C L₁] [Algebra C L₂] (e : L₁ ≃ₐ[C] L₂) (D : Derivation C L₁ L₁) :
    Derivation C L₂ L₂ where
  toFun x := e (D (e.symm x))
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_mul, D.leibniz, map_add,
      AlgEquiv.apply_symm_apply]

lemma derOfAlgEquiv_apply {C L₁ L₂ : Type*} [CommRing C] [CommRing L₁] [CommRing L₂]
    [Algebra C L₁] [Algebra C L₂] (e : L₁ ≃ₐ[C] L₂) (D : Derivation C L₁ L₁) (x : L₂) :
    derOfAlgEquiv e D x = e (D (e.symm x)) := rfl

private lemma fracDer_well_defined {C A L : Type*} [CommRing C] [CommRing A] [IsDomain A] [Field L]
    [Algebra C A] [Algebra C L] [Algebra A L] [IsScalarTower C A L] [IsFractionRing A L]
    (D : Derivation C A A) (a₁ b₁ a₂ b₂ : A) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hEq : algebraMap A L a₁ / algebraMap A L b₁ = algebraMap A L a₂ / algebraMap A L b₂) :
    (algebraMap A L (D a₁) * algebraMap A L b₁ - algebraMap A L a₁ * algebraMap A L (D b₁)) /
      (algebraMap A L b₁) ^ 2 =
    (algebraMap A L (D a₂) * algebraMap A L b₂ - algebraMap A L a₂ * algebraMap A L (D b₂)) /
      (algebraMap A L b₂) ^ 2 := by
  have hb₁L : algebraMap A L b₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₁
  have hb₂L : algebraMap A L b₂ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₂
  have hmul : a₁ * b₂ = a₂ * b₁ := by
    apply IsFractionRing.injective A L
    simp only [map_mul]
    exact (div_eq_div_iff hb₁L hb₂L).mp hEq
  have hder := congr_arg (algebraMap A L) (congr_arg D hmul)
  have hmulL := congr_arg (algebraMap A L) hmul
  simp only [D.leibniz, smul_eq_mul, map_add, map_mul] at hder hmulL
  rw [div_eq_div_iff (pow_ne_zero 2 hb₁L) (pow_ne_zero 2 hb₂L)]
  linear_combination algebraMap A L b₁ * algebraMap A L b₂ * hder -
    (algebraMap A L (D b₁) * algebraMap A L b₂ + algebraMap A L b₁ * algebraMap A L (D b₂)) * hmulL

/-- Unique extension of a `C`-derivation `D : Derivation C A A` on an integral domain `A` to its
fraction field `L` (`D(a/b) = (D(a)*b - a*D(b)) / b^2`). -/
noncomputable def fracDerSpec {C A L : Type*} [CommRing C] [CommRing A] [IsDomain A] [Field L]
    [Algebra C A] [Algebra C L] [Algebra A L] [IsScalarTower C A L] [IsFractionRing A L]
    (D : Derivation C A A) :
    { D' : Derivation C L L // ∀ a : A, D' (algebraMap A L a) = algebraMap A L (D a) } := by
  let f : L → L := fun x =>
    let a := (IsFractionRing.div_surjective (A := A) x).choose
    let b := (IsFractionRing.div_surjective (A := A) x).choose_spec.choose
    (algebraMap A L (D a) * algebraMap A L b - algebraMap A L a * algebraMap A L (D b)) /
      (algebraMap A L b) ^ 2
  have hf_div : ∀ (a b : A), b ≠ 0 →
      f (algebraMap A L a / algebraMap A L b) =
        (algebraMap A L (D a) * algebraMap A L b - algebraMap A L a * algebraMap A L (D b)) /
          (algebraMap A L b) ^ 2 := by
    intro a b hb
    dsimp only [f]
    set a₀ := (IsFractionRing.div_surjective (A := A) (algebraMap A L a / algebraMap A L b)).choose
    set b₀ := (IsFractionRing.div_surjective (A := A) (algebraMap A L a / algebraMap A L b)).choose_spec.choose
    have hb₀ : b₀ ≠ 0 :=
      nonZeroDivisors.ne_zero (IsFractionRing.div_surjective (A := A) _).choose_spec.choose_spec.1
    have hspec : algebraMap A L a₀ / algebraMap A L b₀ = algebraMap A L a / algebraMap A L b :=
      (IsFractionRing.div_surjective (A := A) _).choose_spec.choose_spec.2
    exact fracDer_well_defined D a₀ b₀ a b hb₀ hb hspec
  refine ⟨
    { toFun := f
      map_add' := fun x y => by
        obtain ⟨a₁, b₁, hb₁', rfl⟩ := IsFractionRing.div_surjective (A := A) x
        obtain ⟨a₂, b₂, hb₂', rfl⟩ := IsFractionRing.div_surjective (A := A) y
        have hb₁ : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁'
        have hb₂ : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂'
        have hb₁L : algebraMap A L b₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₁
        have hb₂L : algebraMap A L b₂ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₂
        have hadd : algebraMap A L a₁ / algebraMap A L b₁ + algebraMap A L a₂ / algebraMap A L b₂ =
            algebraMap A L (a₁ * b₂ + a₂ * b₁) / algebraMap A L (b₁ * b₂) := by
          simp only [map_add, map_mul]; field_simp [hb₁L, hb₂L]
        rw [hadd, hf_div _ _ (mul_ne_zero hb₁ hb₂), hf_div _ _ hb₁, hf_div _ _ hb₂]
        simp only [map_add, D.leibniz, smul_eq_mul, map_mul]
        field_simp [hb₁L, hb₂L]; ring
      map_smul' := fun c x => by
        obtain ⟨a, b, hb', rfl⟩ := IsFractionRing.div_surjective (A := A) x
        have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb'
        have hbL : algebraMap A L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb
        have hsmul : c • (algebraMap A L a / algebraMap A L b) =
            algebraMap A L (c • a) / algebraMap A L b := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply C A L, mul_div_assoc]
        rw [hsmul, hf_div _ _ hb, hf_div _ _ hb, RingHom.id_apply, D.map_smul,
          Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
          IsScalarTower.algebraMap_apply C A L]
        field_simp [hbL]
      map_one_eq_zero' := by
        change f 1 = 0
        have h1 : (1 : L) = algebraMap A L 1 / algebraMap A L 1 := by simp
        rw [h1, hf_div 1 1 one_ne_zero]
        simp
      leibniz' := fun x y => by
        obtain ⟨a₁, b₁, hb₁', rfl⟩ := IsFractionRing.div_surjective (A := A) x
        obtain ⟨a₂, b₂, hb₂', rfl⟩ := IsFractionRing.div_surjective (A := A) y
        have hb₁ : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁'
        have hb₂ : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂'
        have hb₁L : algebraMap A L b₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₁
        have hb₂L : algebraMap A L b₂ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₂
        have hmul : (algebraMap A L a₁ / algebraMap A L b₁) * (algebraMap A L a₂ / algebraMap A L b₂) =
            algebraMap A L (a₁ * a₂) / algebraMap A L (b₁ * b₂) := by
          simp only [map_mul]; field_simp [hb₁L, hb₂L]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
        rw [hmul, hf_div _ _ (mul_ne_zero hb₁ hb₂), hf_div _ _ hb₁, hf_div _ _ hb₂]
        simp only [D.leibniz, smul_eq_mul, map_add, map_mul]
        field_simp [hb₁L, hb₂L]; ring },
    fun a => by
      change f (algebraMap A L a) = algebraMap A L (D a)
      have h1 : algebraMap A L a = algebraMap A L a / algebraMap A L 1 := by simp
      rw [h1, hf_div a 1 one_ne_zero]
      simp⟩

noncomputable def fracDer {C A L : Type*} [CommRing C] [CommRing A] [IsDomain A] [Field L]
    [Algebra C A] [Algebra C L] [Algebra A L] [IsScalarTower C A L] [IsFractionRing A L]
    (D : Derivation C A A) : Derivation C L L :=
  (fracDerSpec (L := L) D).1

lemma fracDer_algebraMap {C A L : Type*} [CommRing C] [CommRing A] [IsDomain A] [Field L]
    [Algebra C A] [Algebra C L] [Algebra A L] [IsScalarTower C A L] [IsFractionRing A L]
    (D : Derivation C A A) (a : A) :
    fracDer (L := L) D (algebraMap A L a) = algebraMap A L (D a) :=
  (fracDerSpec (L := L) D).2 a

/-- The coordinate derivation `d/dX : Derivation C (RatFunc C) (RatFunc C)`. -/
noncomputable def derRatFuncX (C : Type*) [Field C] : Derivation C (RatFunc C) (RatFunc C) :=
  fracDer (C := C) (A := C[X]) (L := RatFunc C) (polyDerivDer (C := C) (A := C))

lemma derRatFuncX_X (C : Type*) [Field C] :
    derRatFuncX C (RatFunc.X : RatFunc C) = 1 := by
  unfold derRatFuncX
  have hX : (RatFunc.X : RatFunc C) = algebraMap C[X] (RatFunc C) Polynomial.X := rfl
  rw [hX, fracDer_algebraMap]
  change algebraMap C[X] (RatFunc C) Polynomial.X.derivative = 1
  rw [Polynomial.derivative_X, map_one]

/-- Helper instances exposing `(RatFunc C)[X]` as a polynomial subring with fraction field `K0Field C`. -/
private noncomputable def derK0OfPolyDer (C : Type*) [Field C]
    (Dpoly : Derivation C (RatFunc C)[X] (RatFunc C)[X]) :
    { D' : Derivation C (K0Field C) (K0Field C) //
        ∀ p : (RatFunc C)[X],
          D' ((K0Field.equivRatFunc C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) p)) =
            (K0Field.equivRatFunc C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Dpoly p)) } := by
  let φ : (RatFunc C)[X] →+* K0Field C :=
    (K0Field.equivRatFunc C).symm.toRingHom.comp (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)))
  letI : Algebra (RatFunc C)[X] (K0Field C) := φ.toAlgebra
  haveI : IsScalarTower C (RatFunc C)[X] (K0Field C) := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C (K0Field C) c =
      (K0Field.equivRatFunc C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C))
        (Polynomial.C (algebraMap C (RatFunc C) c)))
    change algebraMap (RatFunc C) (K0Field C) (algebraMap C (RatFunc C) c) = _
    rw [← (K0Field.equivRatFunc C).symm.commutes]
    rfl
  haveI : IsFractionRing (RatFunc C)[X] (K0Field C) := by
    let e : RatFunc (RatFunc C) ≃ₐ[(RatFunc C)[X]] K0Field C :=
      { toRingEquiv := (K0Field.equivRatFunc C).symm.toRingEquiv
        commutes' := fun _ => rfl }
    exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (RatFunc C)[X]) e
  exact fracDerSpec (C := C) (A := (RatFunc C)[X]) (L := K0Field C) Dpoly

/-- The partial derivative `∂/∂X` on `K0Field C = RatFunc (RatFunc C)`. -/
noncomputable def derX0 (C : Type*) [Field C] : Derivation C (K0Field C) (K0Field C) :=
  (derK0OfPolyDer C (polyCoeffDer (derRatFuncX C))).1

/-- The partial derivative `∂/∂z` on `K0Field C = RatFunc (RatFunc C)`. -/
noncomputable def derZ0 (C : Type*) [Field C] : Derivation C (K0Field C) (K0Field C) :=
  (derK0OfPolyDer C (polyDerivDer (C := C) (A := RatFunc C))).1

lemma derX0_X0 (C : Type*) [Field C] : derX0 C (K0Field.X0 C) = 1 := by
  have h1 : K0Field.X0 C = (K0Field.equivRatFunc C).symm
      (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Polynomial.C (RatFunc.X : RatFunc C))) := rfl
  rw [h1]
  unfold derX0
  rw [(derK0OfPolyDer C (polyCoeffDer (derRatFuncX C))).2, polyCoeffDer_C, derRatFuncX_X,
    map_one, map_one, map_one]

lemma derX0_z0 (C : Type*) [Field C] : derX0 C (K0Field.z0 C) = 0 := by
  have h1 : K0Field.z0 C = (K0Field.equivRatFunc C).symm
      (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) Polynomial.X) := rfl
  rw [h1]
  unfold derX0
  rw [(derK0OfPolyDer C (polyCoeffDer (derRatFuncX C))).2, polyCoeffDer_X, map_zero, map_zero]

lemma derZ0_X0 (C : Type*) [Field C] : derZ0 C (K0Field.X0 C) = 0 := by
  have h1 : K0Field.X0 C = (K0Field.equivRatFunc C).symm
      (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Polynomial.C (RatFunc.X : RatFunc C))) := rfl
  rw [h1]
  unfold derZ0
  rw [(derK0OfPolyDer C (polyDerivDer (C := C) (A := RatFunc C))).2]
  change (K0Field.equivRatFunc C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C))
    (Polynomial.C (RatFunc.X : RatFunc C)).derivative) = 0
  rw [Polynomial.derivative_C, map_zero, map_zero]

lemma derZ0_z0 (C : Type*) [Field C] : derZ0 C (K0Field.z0 C) = 1 := by
  have h1 : K0Field.z0 C = (K0Field.equivRatFunc C).symm
      (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) Polynomial.X) := rfl
  rw [h1]
  unfold derZ0
  rw [(derK0OfPolyDer C (polyDerivDer (C := C) (A := RatFunc C))).2]
  change (K0Field.equivRatFunc C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C))
    (Polynomial.X : (RatFunc C)[X]).derivative) = 1
  rw [Polynomial.derivative_X, map_one, map_one]

/-- Uniqueness of extension of a `C`-derivation from `E` to a finite separable field extension `L / E`. -/
theorem derivation_ext_unique {C E L : Type*} [Field C] [Field E] [Field L]
    [Algebra C E] [Algebra C L] [Algebra E L] [IsScalarTower C E L]
    [FiniteDimensional E L] [Algebra.IsSeparable E L]
    {D₁ D₂ : Derivation C L L}
    (hE : ∀ e : E, D₁ (algebraMap E L e) = D₂ (algebraMap E L e)) :
    D₁ = D₂ := by
  ext x
  have hsep : (minpoly E x).Separable := Algebra.IsSeparable.isSeparable E x
  have hderiv_ne : Polynomial.aeval x (minpoly E x).derivative ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval E x)
  let Ddiff : Derivation C L L := D₁ - D₂
  have hdiffE : ∀ e : E, Ddiff (algebraMap E L e) = 0 := fun e => by
    change D₁ (algebraMap E L e) - D₂ (algebraMap E L e) = 0
    rw [hE e, sub_self]
  have h0 : Ddiff (Polynomial.aeval x (minpoly E x)) = 0 := by rw [minpoly.aeval, map_zero]
  have hchain := derivation_aeval_eq (0 : Derivation C E E) Ddiff (fun e => by simp [hdiffE e])
    (minpoly E x) x
  have hzero_coeff : polyCoeffDer (0 : Derivation C E E) (minpoly E x) = 0 := by
    ext i; rw [coeff_polyCoeffDer]; simp
  rw [h0, hzero_coeff, map_zero, zero_add] at hchain
  have hdx : Ddiff x = 0 := (mul_eq_zero.mp hchain.symm).resolve_left hderiv_ne
  exact sub_eq_zero.mp hdx

/-- Bundled unique extension of a `C`-derivation `D : Derivation C E E` to any finite separable
field extension `L / E` via `Field.exists_primitive_element`. -/
noncomputable def extDerivationSpec {C E L : Type*} [Field C] [Field E] [Field L]
    [Algebra C E] [Algebra C L] [Algebra E L] [IsScalarTower C E L]
    [FiniteDimensional E L] [Algebra.IsSeparable E L]
    (D : Derivation C E E) :
    { D' : Derivation C L L // ∀ e : E, D' (algebraMap E L e) = algebraMap E L (D e) } := by
  classical
  have hprim := Field.exists_primitive_element E L
  let α : L := hprim.choose
  have hα_top : IntermediateField.adjoin E ({α} : Set L) = ⊤ := hprim.choose_spec
  have hα_int : IsIntegral E α := Algebra.IsIntegral.isIntegral α
  have hα_surj : Function.Surjective (Polynomial.aeval α : E[X] →ₐ[E] L) := by
    intro y
    have hy : y ∈ Algebra.adjoin E ({α} : Set L) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsIntegral.isAlgebraic hα_int)]
      have : y ∈ (⊤ : IntermediateField E L) := trivial
      rwa [← hα_top] at this
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    exact hy
  let p : E[X] := minpoly E α
  have hp_deriv : Polynomial.aeval α p.derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable E α).aeval_derivative_ne_zero (minpoly.aeval E α)
  let dα : L := - Polynomial.aeval α (polyCoeffDer D p) / Polynomial.aeval α p.derivative
  let Dpoly : E[X] → L := fun g =>
    Polynomial.aeval α (polyCoeffDer D g) + Polynomial.aeval α g.derivative * dα
  have hDpoly_p : Dpoly p = 0 := by
    dsimp only [Dpoly, dα]
    rw [mul_div_cancel₀ _ hp_deriv]
    ring
  have hDpoly_leibniz : ∀ f g : E[X],
      Dpoly (f * g) = Polynomial.aeval α f * Dpoly g + Polynomial.aeval α g * Dpoly f := by
    intro f g
    dsimp only [Dpoly]
    rw [(polyCoeffDer D).leibniz, Polynomial.derivative_mul]
    simp only [smul_eq_mul, map_add, map_mul]
    ring
  have hDpoly_eq : ∀ f g : E[X], Polynomial.aeval α f = Polynomial.aeval α g → Dpoly f = Dpoly g := by
    intro f g hfg
    have hsub : Polynomial.aeval α (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    obtain ⟨q, hq⟩ := minpoly.dvd E α hsub
    have hDsub : Dpoly (f - g) = 0 := by
      rw [hq, hDpoly_leibniz, minpoly.aeval E α, zero_mul, zero_add, hDpoly_p, mul_zero]
    have hlin : Dpoly (f - g) = Dpoly f - Dpoly g := by
      dsimp only [Dpoly]; simp only [map_sub]; ring
    exact sub_eq_zero.mp (hlin.symm.trans hDsub)
  let lift : L → L := fun y => Dpoly (hα_surj y).choose
  have hlift_aeval : ∀ g : E[X], lift (Polynomial.aeval α g) = Dpoly g := fun g =>
    hDpoly_eq _ g (hα_surj (Polynomial.aeval α g)).choose_spec
  refine ⟨
    { toFun := lift
      map_add' := fun x y => by
        obtain ⟨f, rfl⟩ := hα_surj x
        obtain ⟨g, rfl⟩ := hα_surj y
        rw [← map_add, hlift_aeval, hlift_aeval, hlift_aeval]
        dsimp only [Dpoly]; simp only [map_add]; ring
      map_smul' := fun c x => by
        obtain ⟨f, rfl⟩ := hα_surj x
        have hsm : c • Polynomial.aeval α f = Polynomial.aeval α (c • f) := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul,
            IsScalarTower.algebraMap_apply C E L,
            IsScalarTower.algebraMap_apply C E E[X]]
          change algebraMap E L (algebraMap C E c) * Polynomial.aeval α f =
            Polynomial.aeval α (Polynomial.C (algebraMap C E c)) * Polynomial.aeval α f
          rw [Polynomial.aeval_C]
        rw [hsm, hlift_aeval, hlift_aeval, RingHom.id_apply]
        dsimp only [Dpoly]
        have hder_smul : (c • f).derivative = c • f.derivative := by
          rw [Algebra.smul_def, Algebra.smul_def]
          change (Polynomial.C (algebraMap C E c) * f).derivative =
            Polynomial.C (algebraMap C E c) * f.derivative
          rw [Polynomial.derivative_C_mul]
        have hsm_aeval : ∀ h : E[X], Polynomial.aeval α (c • h) = c • Polynomial.aeval α h := fun h => by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul,
            IsScalarTower.algebraMap_apply C E L, IsScalarTower.algebraMap_apply C E E[X]]
          change Polynomial.aeval α (Polynomial.C (algebraMap C E c)) * Polynomial.aeval α h = _
          rw [Polynomial.aeval_C]
        rw [(polyCoeffDer D).map_smul, hder_smul, hsm_aeval, hsm_aeval, smul_add, smul_mul_assoc]
      map_one_eq_zero' := by
        change lift 1 = 0
        have h1 : (1 : L) = Polynomial.aeval α (1 : E[X]) := by simp
        rw [h1, hlift_aeval]
        dsimp only [Dpoly]; simp
      leibniz' := fun x y => by
        obtain ⟨f, rfl⟩ := hα_surj x
        obtain ⟨g, rfl⟩ := hα_surj y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
        rw [← map_mul, hlift_aeval, hlift_aeval, hlift_aeval, hDpoly_leibniz] },
    fun e => by
      change lift (algebraMap E L e) = algebraMap E L (D e)
      rw [← Polynomial.aeval_C α e, hlift_aeval]
      dsimp only [Dpoly]
      rw [polyCoeffDer_C, Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_mul, add_zero]⟩

noncomputable def extDerivation {C E L : Type*} [Field C] [Field E] [Field L]
    [Algebra C E] [Algebra C L] [Algebra E L] [IsScalarTower C E L]
    [FiniteDimensional E L] [Algebra.IsSeparable E L]
    (D : Derivation C E E) : Derivation C L L :=
  (extDerivationSpec (L := L) D).1

lemma extDerivation_algebraMap {C E L : Type*} [Field C] [Field E] [Field L]
    [Algebra C E] [Algebra C L] [Algebra E L] [IsScalarTower C E L]
    [FiniteDimensional E L] [Algebra.IsSeparable E L]
    (D : Derivation C E E) (e : E) :
    extDerivation (L := L) D (algebraMap E L e) = algebraMap E L (D e) :=
  (extDerivationSpec (L := L) D).2 e

/-- On a 1D separable function field `L / RatFunc C`, every `C`-derivation `D : Derivation C L L`
is a scalar multiple of `extDerivation (derRatFuncX C)`: `D = D(t) • d_t`. -/
theorem derivation_eq_smul_derRatFuncX {C L : Type*} [Field C] [Field L]
    [Algebra C L] [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    (D : Derivation C L L) :
    D = D (algebraMap (RatFunc C) L RatFunc.X) • extDerivation (L := L) (derRatFuncX C) := by
  let dt : Derivation C L L := extDerivation (L := L) (derRatFuncX C)
  let c : L := D (algebraMap (RatFunc C) L RatFunc.X)
  apply derivation_ext_unique (E := RatFunc C)
  have hpoly : ∀ p : C[X],
      D (algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) p)) =
        (c • dt) (algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) p)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      have hmon : algebraMap C[X] (RatFunc C) (Polynomial.monomial n a) =
          algebraMap C (RatFunc C) a * (RatFunc.X : RatFunc C) ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmon, map_mul, map_pow, ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
      rw [D.leibniz, (c • dt).leibniz]
      simp only [smul_eq_mul, D.map_algebraMap, (c • dt).map_algebraMap, mul_zero, add_zero]
      rw [D.leibniz_pow, (c • dt).leibniz_pow]
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
      have hdtX : dt (algebraMap (RatFunc C) L RatFunc.X) = 1 := by
        dsimp only [dt]
        rw [extDerivation_algebraMap, derRatFuncX_X, map_one]
      rw [hdtX, mul_one]
  intro r
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) r
  rw [map_div₀, D.leibniz_div, (c • dt).leibniz_div, hpoly p, hpoly q]

/-- Partial derivations `∂/∂X` and `∂/∂z` on any finite separable extension `K / K0Field C`. -/
noncomputable def derX (C K : Type*) [Field C] [Field K] [Algebra C K]
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] :
    Derivation C K K :=
  extDerivation (C := C) (E := K0Field C) (L := K) (derX0 C)

noncomputable def derZ (C K : Type*) [Field C] [Field K] [Algebra C K]
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] :
    Derivation C K K :=
  extDerivation (C := C) (E := K0Field C) (L := K) (derZ0 C)

/-- The Jacobian `J(u, v) = ∂_X u · ∂_z v - ∂_z u · ∂_X v` on `K / K0Field C`. -/
noncomputable def jac {C K : Type*} [Field C] [Field K] [Algebra C K]
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
    (u v : K) : K :=
  derX C K u * derZ C K v - derZ C K u * derX C K v

section JacIdentities

variable {C K : Type*} [Field C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

lemma derX_X0 : derX C K (algebraMap (K0Field C) K (K0Field.X0 C)) = 1 := by
  unfold derX; rw [extDerivation_algebraMap, derX0_X0, map_one]

lemma derX_z0 : derX C K (algebraMap (K0Field C) K (K0Field.z0 C)) = 0 := by
  unfold derX; rw [extDerivation_algebraMap, derX0_z0, map_zero]

lemma derZ_X0 : derZ C K (algebraMap (K0Field C) K (K0Field.X0 C)) = 0 := by
  unfold derZ; rw [extDerivation_algebraMap, derZ0_X0, map_zero]

lemma derZ_z0 : derZ C K (algebraMap (K0Field C) K (K0Field.z0 C)) = 1 := by
  unfold derZ; rw [extDerivation_algebraMap, derZ0_z0, map_one]

lemma jac_self (u : K) : jac (C := C) u u = 0 := by unfold jac; ring

lemma jac_skew (u v : K) : jac (C := C) u v = - jac (C := C) v u := by unfold jac; ring

lemma jac_add_left (u₁ u₂ v : K) : jac (C := C) (u₁ + u₂) v = jac (C := C) u₁ v + jac (C := C) u₂ v := by
  unfold jac; simp only [map_add]; ring

lemma jac_add_right (u v₁ v₂ : K) : jac (C := C) u (v₁ + v₂) = jac (C := C) u v₁ + jac (C := C) u v₂ := by
  unfold jac; simp only [map_add]; ring

lemma jac_sub_left (u₁ u₂ v : K) : jac (C := C) (u₁ - u₂) v = jac (C := C) u₁ v - jac (C := C) u₂ v := by
  unfold jac; simp only [map_sub]; ring

lemma jac_sub_right (u v₁ v₂ : K) : jac (C := C) u (v₁ - v₂) = jac (C := C) u v₁ - jac (C := C) u v₂ := by
  unfold jac; simp only [map_sub]; ring

lemma jac_smul_left (c : C) (u v : K) : jac (C := C) (c • u) v = c • jac (C := C) u v := by
  unfold jac; rw [(derX C K).map_smul, (derZ C K).map_smul]; simp only [Algebra.smul_def]; ring

lemma jac_smul_right (c : C) (u v : K) : jac (C := C) u (c • v) = c • jac (C := C) u v := by
  unfold jac; rw [(derX C K).map_smul, (derZ C K).map_smul]; simp only [Algebra.smul_def]; ring

lemma jac_const_left (c : C) (v : K) : jac (C := C) (algebraMap C K c) v = 0 := by
  unfold jac; simp

lemma jac_const_right (u : K) (c : C) : jac (C := C) u (algebraMap C K c) = 0 := by
  unfold jac; simp

lemma jac_mul_left (a b v : K) :
    jac (C := C) (a * b) v = a * jac (C := C) b v + b * jac (C := C) a v := by
  unfold jac; simp only [Derivation.leibniz, smul_eq_mul]; ring

lemma jac_mul_right (u a b : K) :
    jac (C := C) u (a * b) = a * jac (C := C) u b + b * jac (C := C) u a := by
  unfold jac; simp only [Derivation.leibniz, smul_eq_mul]; ring

lemma jac_div_div (a₁ b₁ a₂ b₂ : K) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    b₁ ^ 2 * b₂ ^ 2 * jac (C := C) (a₁ / b₁) (a₂ / b₂) =
      b₁ * b₂ * jac (C := C) a₁ a₂ - b₁ * a₂ * jac (C := C) a₁ b₂ -
      a₁ * b₂ * jac (C := C) b₁ a₂ + a₁ * a₂ * jac (C := C) b₁ b₂ := by
  unfold jac
  simp only [Derivation.leibniz_div, smul_eq_mul]
  field_simp [hb₁, hb₂]
  ring

lemma jac_blowup_right (u v : K) (hv : v ≠ 0) :
    jac (C := C) v (u / v) = - jac (C := C) u v / v := by
  unfold jac
  simp only [Derivation.leibniz_div, smul_eq_mul]
  field_simp [hv]
  ring

lemma jac_X0_z0 :
    jac (C := C) (algebraMap (K0Field C) K (K0Field.X0 C))
      (algebraMap (K0Field C) K (K0Field.z0 C)) = 1 := by
  unfold jac; rw [derX_X0, derZ_z0, derZ_X0, derX_z0]; ring

lemma jac_inv_X0_z0 :
    jac (C := C) (algebraMap (K0Field C) K (K0Field.X0 C))⁻¹
      (algebraMap (K0Field C) K (K0Field.z0 C)) =
      - (algebraMap (K0Field C) K (K0Field.X0 C))⁻¹ ^ 2 := by
  unfold jac
  rw [Derivation.leibniz_inv, Derivation.leibniz_inv, derX_X0, derZ_X0, derZ_z0, derX_z0]
  simp only [smul_eq_mul]; ring

lemma jac_X0_inv_z0 :
    jac (C := C) (algebraMap (K0Field C) K (K0Field.X0 C))
      (algebraMap (K0Field C) K (K0Field.z0 C))⁻¹ =
      - (algebraMap (K0Field C) K (K0Field.z0 C))⁻¹ ^ 2 := by
  unfold jac
  rw [Derivation.leibniz_inv, Derivation.leibniz_inv, derX_X0, derZ_X0, derZ_z0, derX_z0]
  simp only [smul_eq_mul]; ring

lemma jac_inv_X0_inv_z0 :
    jac (C := C) (algebraMap (K0Field C) K (K0Field.X0 C))⁻¹
      (algebraMap (K0Field C) K (K0Field.z0 C))⁻¹ =
      (algebraMap (K0Field C) K (K0Field.X0 C))⁻¹ ^ 2 *
        (algebraMap (K0Field C) K (K0Field.z0 C))⁻¹ ^ 2 := by
  unfold jac
  rw [Derivation.leibniz_inv, Derivation.leibniz_inv, Derivation.leibniz_inv, Derivation.leibniz_inv,
    derX_X0, derZ_X0, derZ_z0, derX_z0]
  simp only [smul_eq_mul]; ring

end JacIdentities

end FieldDerivations

/-! ### Section 2: Surface Jacobian, Canonical Divisor, Blowup Formula, and Effective Different -/

section OrdValHelpers

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

lemma ordVal_one (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    S.ordVal D 1 = 0 := dvrOrd_one D.1

lemma ordVal_mul (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv)
    {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    S.ordVal D (f * g) = S.ordVal D f + S.ordVal D g := dvrOrd_mul D.1 hf hg

lemma ordVal_inv (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv)
    {f : K} (_ : f ≠ 0) :
    S.ordVal D f⁻¹ = - S.ordVal D f := dvrOrd_inv D.1 f

lemma ordVal_div (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv)
    {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    S.ordVal D (f / g) = S.ordVal D f - S.ordVal D g := dvrOrd_div D.1 hf hg

lemma ordVal_pow (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv)
    {f : K} (hf : f ≠ 0) : ∀ n : ℕ, S.ordVal D (f ^ n) = (n : ℤ) * S.ordVal D f
  | 0 => by simp [ordVal_one]
  | n + 1 => by
      rw [pow_succ, ordVal_mul S D (pow_ne_zero n hf) hf, ordVal_pow S D hf n, Nat.cast_add, Nat.cast_one]
      ring

lemma ordVal_neg (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) (f : K) :
    S.ordVal D (-f) = S.ordVal D f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hm1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have h1 : S.ordVal D (-1) = 0 := by
      have hsq : (-1 : K) * (-1) = 1 := by ring
      have h := ordVal_mul S D hm1 hm1
      rw [hsq, ordVal_one] at h
      omega
    rw [show -f = (-1) * f by ring, ordVal_mul S D hm1 hf, h1, zero_add]

/-- On any finitely generated `C`-subalgebra `A ≤ K` with `IsFractionRing A K` and any two
`C`-derivations `D₁, D₂` of `K`, there exists a nonzero `s ∈ A` such that `s • D₁` and `s • D₂`
map `A` into `A`. -/
lemma exists_chart_der_denom (A : Subalgebra C K) [Algebra.FiniteType C A] [IsFractionRing A K]
    (D₁ D₂ : Derivation C K K) :
    ∃ s : A, s ≠ 0 ∧ (∀ a : A, s.1 * D₁ a.1 ∈ A) ∧ (∀ a : A, s.1 * D₂ a.1 ∈ A) := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := C) (A := A)
  have hden : ∀ g : A, ∃ t : A, t ≠ 0 ∧ t.1 * D₁ g.1 ∈ A ∧ t.1 * D₂ g.1 ∈ A := by
    intro g
    obtain ⟨a₁, b₁, hb₁', h1⟩ := IsFractionRing.div_surjective (A := A) (D₁ g.1)
    obtain ⟨a₂, b₂, hb₂', h2⟩ := IsFractionRing.div_surjective (A := A) (D₂ g.1)
    have hb₁ : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁'
    have hb₂ : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂'
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_, ?_⟩
    · have hb₁0 : b₁.1 ≠ 0 := fun h0 => hb₁ (Subtype.ext h0)
      have heq : (b₁ * b₂).1 * D₁ g.1 = (a₁ * b₂).1 := by
        change b₁.1 * b₂.1 * D₁ g.1 = a₁.1 * b₂.1
        rw [← h1]; change b₁.1 * b₂.1 * (a₁.1 / b₁.1) = a₁.1 * b₂.1; field_simp [hb₁0]
      rw [heq]; exact (a₁ * b₂).2
    · have hb₂0 : b₂.1 ≠ 0 := fun h0 => hb₂ (Subtype.ext h0)
      have heq : (b₁ * b₂).1 * D₂ g.1 = (b₁ * a₂).1 := by
        change b₁.1 * b₂.1 * D₂ g.1 = b₁.1 * a₂.1
        rw [← h2]; change b₁.1 * b₂.1 * (a₂.1 / b₂.1) = b₁.1 * a₂.1; field_simp [hb₂0]
      rw [heq]; exact (b₁ * a₂).2
  let t : A → A := fun g => (hden g).choose
  let s : A := ∏ g ∈ S, t g
  have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => (hden g).choose_spec.1
  let M : Subalgebra C A :=
    { carrier := { a : A | s.1 * D₁ a.1 ∈ A ∧ s.1 * D₂ a.1 ∈ A }
      mul_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · have h1 : s.1 * D₁ (a * b).1 = a.1 * (s.1 * D₁ b.1) + b.1 * (s.1 * D₁ a.1) := by
            change s.1 * D₁ (a.1 * b.1) = _
            rw [D₁.leibniz, smul_eq_mul, smul_eq_mul]; ring
          rw [h1]; exact A.add_mem (A.mul_mem a.2 hb.1) (A.mul_mem b.2 ha.1)
        · have h2 : s.1 * D₂ (a * b).1 = a.1 * (s.1 * D₂ b.1) + b.1 * (s.1 * D₂ a.1) := by
            change s.1 * D₂ (a.1 * b.1) = _
            rw [D₂.leibniz, smul_eq_mul, smul_eq_mul]; ring
          rw [h2]; exact A.add_mem (A.mul_mem a.2 hb.2) (A.mul_mem b.2 ha.2)
      one_mem' := by simp [A.zero_mem]
      add_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · change s.1 * D₁ (a.1 + b.1) ∈ A
          rw [map_add, mul_add]; exact A.add_mem ha.1 hb.1
        · change s.1 * D₂ (a.1 + b.1) ∈ A
          rw [map_add, mul_add]; exact A.add_mem ha.2 hb.2
      zero_mem' := by simp [A.zero_mem]
      algebraMap_mem' := fun c => by
        have h1 : (algebraMap C A c).1 = algebraMap C K c := rfl
        simp [h1, A.zero_mem] }
  have hS_sub : (S : Set A) ⊆ M := by
    intro g hg
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem t hg
    have hq' : s.1 = (t g).1 * q.1 := congr_arg Subtype.val hq
    refine ⟨?_, ?_⟩
    · rw [hq', mul_comm (t g).1 q.1, mul_assoc]
      exact A.mul_mem q.2 (hden g).choose_spec.2.1
    · rw [hq', mul_comm (t g).1 q.1, mul_assoc]
      exact A.mul_mem q.2 (hden g).choose_spec.2.2
  have hM_top : M = ⊤ := eq_top_iff.mpr (hS ▸ Algebra.adjoin_le hS_sub)
  refine ⟨s, hs0, fun a => ?_, fun a => ?_⟩
  · exact (show a ∈ M from hM_top ▸ trivial).1
  · exact (show a ∈ M from hM_top ▸ trivial).2

/-- If `s • D` preserves an affine chart `A ≤ K`, then it also preserves every localization
`locSubalgebra A p` of `A` at a prime ideal `p`. -/
lemma mul_der_mem_locSubalgebra {A : Subalgebra C K} {p : Ideal A} [p.IsPrime]
    {D : Derivation C K K} {s : A} (hA : ∀ a : A, s.1 * D a.1 ∈ A)
    {x : K} (hx : x ∈ locSubalgebra A p) :
    s.1 * D x ∈ locSubalgebra A p := by
  obtain ⟨a, t, ht, rfl⟩ := hx
  have ht0 : t.1 ≠ 0 := fun h0 => ht (by have : t = 0 := Subtype.ext h0; rw [this]; exact p.zero_mem)
  let da : A := ⟨s.1 * D a.1, hA a⟩
  let dt : A := ⟨s.1 * D t.1, hA t⟩
  refine ⟨da * t - a * dt, t * t, Ideal.IsPrime.mul_notMem ‹p.IsPrime› ht ht, ?_⟩
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  change s.1 * ((t.1)⁻¹ ^ 2 * (t.1 * D a.1 - a.1 * D t.1)) =
    (da.1 * t.1 - a.1 * dt.1) / (t.1 * t.1)
  dsimp only [da, dt]
  field_simp [ht0]

/-- Polynomial approximation modulo `m_P^n` at any closed point `P` with regular parameters `(u, v)`.
Evaluates `F ∈ C[U][V]` at `U = u, V = v` (`eval2UV F u v`). -/
noncomputable def eval2UV {R : Type*} [CommRing R] [Algebra C R]
    (F : C[X][X]) (u v : R) : R :=
  Polynomial.eval₂ (Polynomial.aeval u).toRingHom v F

lemma eval2UV_add {R : Type*} [CommRing R] [Algebra C R] (F G : C[X][X]) (u v : R) :
    eval2UV (C := C) (F + G) u v = eval2UV (C := C) F u v + eval2UV (C := C) G u v := by
  unfold eval2UV; exact Polynomial.eval₂_add _ _

lemma eval2UV_monomial {R : Type*} [CommRing R] [Algebra C R] (i j : ℕ) (c : C) (u v : R) :
    eval2UV (C := C) (Polynomial.monomial j (Polynomial.monomial i c)) u v =
      algebraMap C R c * u ^ i * v ^ j := by
  unfold eval2UV
  rw [Polynomial.eval₂_monomial]
  change Polynomial.aeval u (Polynomial.monomial i c) * v ^ j = _
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

lemma exists_poly_mod_pow_2D [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1}
    (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    ∀ (n : ℕ) (x : P.1), ∃ F : C[X][X], x - eval2UV (C := C) F u v ∈ maximalIdeal P.1 ^ n := by
  classical
  intro n
  induction n with
  | zero =>
    intro x; exact ⟨0, by simp [eval2UV]⟩
  | succ n ih =>
    intro x
    obtain ⟨F, hF⟩ := ih x
    set r : P.1 := x - eval2UV (C := C) F u v
    have hpow_le : maximalIdeal P.1 ^ n ≤
        Ideal.span ((Finset.range (n + 1)).image (fun i => u ^ i * v ^ (n - i)) : Set P.1) := by
      clear ih hF r F x
      induction n with
      | zero =>
        simp
      | succ k ihk =>
        rw [pow_succ]
        refine Ideal.mul_le.mpr fun a ha b hb => ?_
        have ha' : a ∈ Ideal.span ((Finset.range (k + 1)).image (fun i => u ^ i * v ^ (k - i)) : Set P.1) := ihk ha
        rw [hmax, Ideal.mem_span_pair] at hb
        obtain ⟨c₁, c₂, rfl⟩ := hb
        rw [mul_add]
        have hmul_u : ∀ z ∈ Ideal.span ((Finset.range (k + 1)).image (fun i => u ^ i * v ^ (k - i)) : Set P.1),
            z * u ∈ Ideal.span ((Finset.range (k + 2)).image (fun i => u ^ i * v ^ (k + 1 - i)) : Set P.1) := by
          intro z hz
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact Ideal.add_mem _ h1 h2)
            (fun r _ _ h1 => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h1) hz
          intro y hy
          rw [Finset.mem_coe, Finset.mem_image] at hy
          rcases hy with ⟨i, hi, rfl⟩
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hmem : u ^ (i + 1) * v ^ (k + 1 - (i + 1)) ∈
              ((Finset.range (k + 2)).image (fun j => u ^ j * v ^ (k + 1 - j)) : Set P.1) :=
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩)
          have heq : u ^ i * v ^ (k - i) * u = u ^ (i + 1) * v ^ (k + 1 - (i + 1)) := by
            rw [Nat.add_sub_add_right, pow_succ]; ring
          rw [heq]; exact Ideal.subset_span hmem
        have hmul_v : ∀ z ∈ Ideal.span ((Finset.range (k + 1)).image (fun i => u ^ i * v ^ (k - i)) : Set P.1),
            z * v ∈ Ideal.span ((Finset.range (k + 2)).image (fun i => u ^ i * v ^ (k + 1 - i)) : Set P.1) := by
          intro z hz
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact Ideal.add_mem _ h1 h2)
            (fun r _ _ h1 => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h1) hz
          intro y hy
          rw [Finset.mem_coe, Finset.mem_image] at hy
          rcases hy with ⟨i, hi, rfl⟩
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hmem : u ^ i * v ^ (k + 1 - i) ∈
              ((Finset.range (k + 2)).image (fun j => u ^ j * v ^ (k + 1 - j)) : Set P.1) :=
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
          have heq : u ^ i * v ^ (k - i) * v = u ^ i * v ^ (k + 1 - i) := by
            rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring
          rw [heq]; exact Ideal.subset_span hmem
        refine Ideal.add_mem _ ?_ ?_
        · rw [show a * (c₁ * u) = c₁ * (a * u) by ring]
          exact Ideal.mul_mem_left _ c₁ (hmul_u a ha')
        · rw [show a * (c₂ * v) = c₂ * (a * v) by ring]
          exact Ideal.mul_mem_left _ c₂ (hmul_v a ha')
    have hr_span := hpow_le hF
    have hstep : ∀ z ∈ Ideal.span ((Finset.range (n + 1)).image (fun i => u ^ i * v ^ (n - i)) : Set P.1),
        ∃ G : C[X][X], z - eval2UV (C := C) G u v ∈ maximalIdeal P.1 ^ (n + 1) := by
      intro z hz
      refine Submodule.span_induction ?_ ⟨0, by simp [eval2UV]⟩ ?_ ?_ hz
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_image] at hy
        rcases hy with ⟨i, _, rfl⟩
        refine ⟨Polynomial.monomial (n - i) (Polynomial.monomial i (1 : C)), ?_⟩
        rw [eval2UV_monomial, map_one, one_mul, sub_self]
        exact Ideal.zero_mem _
      · rintro z₁ z₂ _ _ ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩
        refine ⟨G₁ + G₂, ?_⟩
        rw [eval2UV_add, show z₁ + z₂ - (eval2UV (C := C) G₁ u v + eval2UV (C := C) G₂ u v) =
          (z₁ - eval2UV (C := C) G₁ u v) + (z₂ - eval2UV (C := C) G₂ u v) by ring]
        exact Ideal.add_mem _ hG₁ hG₂
      · rintro c z₁ hz₁ ⟨G₁, hG₁⟩
        let c₀ : C := P.ev c
        have hc_m : c - algebraMap C P.1 c₀ ∈ maximalIdeal P.1 :=
          (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp (by simp [c₀, map_sub, P.ev.commutes])
        have hz₁_m : z₁ ∈ maximalIdeal P.1 ^ n := by
          refine Submodule.span_induction ?_ (Ideal.zero_mem _)
            (fun _ _ _ _ h1 h2 => Ideal.add_mem _ h1 h2)
            (fun r _ _ h1 => Ideal.mul_mem_left _ r h1) hz₁
          intro y hy
          rw [Finset.mem_coe, Finset.mem_image] at hy
          rcases hy with ⟨i, hi, rfl⟩
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hu_m : u ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
          have hv_m : v ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
          have hpow : u ^ i * v ^ (n - i) ∈ maximalIdeal P.1 ^ i * maximalIdeal P.1 ^ (n - i) :=
            Ideal.mul_mem_mul (Ideal.pow_mem_pow hu_m i) (Ideal.pow_mem_pow hv_m (n - i))
          rwa [← pow_add, Nat.add_sub_of_le hi_le] at hpow
        refine ⟨Polynomial.C (Polynomial.C c₀) * G₁, ?_⟩
        have hev_smul : eval2UV (C := C) (Polynomial.C (Polynomial.C c₀) * G₁) u v =
            algebraMap C P.1 c₀ * eval2UV (C := C) G₁ u v := by
          unfold eval2UV
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
          simp
        rw [smul_eq_mul, hev_smul]
        have hdecomp : c * z₁ - algebraMap C P.1 c₀ * eval2UV (C := C) G₁ u v =
            (c - algebraMap C P.1 c₀) * z₁ + algebraMap C P.1 c₀ * (z₁ - eval2UV (C := C) G₁ u v) := by ring
        rw [hdecomp]
        refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hG₁)
        have hmul := Ideal.mul_mem_mul hc_m hz₁_m
        rwa [pow_succ']
    obtain ⟨G, hG⟩ := hstep r hr_span
    refine ⟨F + G, ?_⟩
    rw [eval2UV_add, show x - (eval2UV (C := C) F u v + eval2UV (C := C) G u v) =
      r - eval2UV (C := C) G u v by dsimp only [r]; ring]
    exact hG

/-- Partial derivatives of a bivariate polynomial `F ∈ C[X][X]` evaluated at `(u, v)`. -/
noncomputable def eval2UV_dU {R : Type*} [CommRing R] [Algebra C R]
    (F : C[X][X]) (u v : R) : R :=
  eval2UV (C := C) (polyCoeffDer (polyDerivDer (C := C) (A := C)) F) u v

noncomputable def eval2UV_dV {R : Type*} [CommRing R] [Algebra C R]
    (F : C[X][X]) (u v : R) : R :=
  eval2UV (C := C) F.derivative u v

/-- Chain rule for any `C`-derivation `D : Derivation C R R` evaluated on `eval2UV F u v`. -/
lemma derivation_eval2UV {R : Type*} [CommRing R] [Algebra C R]
    (D : Derivation C R R) (F : C[X][X]) (u v : R) :
    D (eval2UV (C := C) F u v) = eval2UV_dU (C := C) F u v * D u + eval2UV_dV (C := C) F u v * D v := by
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂ =>
    rw [eval2UV_add, map_add, h₁, h₂]
    unfold eval2UV_dU eval2UV_dV
    rw [map_add, Polynomial.derivative_add, eval2UV_add, eval2UV_add]
    ring
  | monomial j p =>
    unfold eval2UV_dU eval2UV_dV
    have hcoeff : polyCoeffDer (polyDerivDer (C := C) (A := C)) (Polynomial.monomial j p) =
        Polynomial.monomial j p.derivative := by
      ext k
      rw [coeff_polyCoeffDer, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases h : j = k
      · subst h; simp [polyDerivDer]
      · simp [h]
    rw [hcoeff, Polynomial.derivative_monomial]
    unfold eval2UV
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    have hDp : D (Polynomial.aeval u p) = Polynomial.aeval u p.derivative * D u := by
      have h := derivation_aeval_eq (0 : Derivation C C C) D (fun c => by simp) p u
      have h0 : polyCoeffDer (0 : Derivation C C C) p = 0 := by
        ext k; rw [coeff_polyCoeffDer]; simp
      rw [h0, map_zero, zero_add] at h
      exact h
    rw [hDp]
    cases j with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, map_mul, map_natCast]
      ring

/-- Any `C`-derivation `D : Derivation C R R` maps `I ^ (n + 1)` into `I ^ n`. -/
lemma derivation_mem_pow_of_mem_pow_succ {R : Type*} [CommRing R] [Algebra C R]
    (D : Derivation C R R) (I : Ideal R) :
    ∀ (n : ℕ) {r : R}, r ∈ I ^ (n + 1) → D r ∈ I ^ n := by
  intro n
  induction n with
  | zero => intro r _; simp
  | succ k ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro a ha b hb
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ ?_ ?_
      · have : a * D b ∈ I ^ (k + 1) * ⊤ := Ideal.mul_mem_mul ha trivial
        simpa using this
      · have hDa : D a ∈ I ^ k := ih ha
        have hmul := Ideal.mul_mem_mul hDa hb
        rw [← pow_succ] at hmul
        rw [mul_comm]
        exact hmul
    · intro x y hx hy
      rw [map_add]; exact Ideal.add_mem _ hx hy

end OrdValHelpers

section SurfaceJacobianCanonical

variable {C K : Type*} [Field C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

/-- **Local Jacobian Divisibility & Nonvanishing at Any Smooth Closed Point**:
at a closed point `P` with regular parameters `(u, v)`, `jac u v ≠ 0` and for EVERY `x, y ∈ P.1`,
`jac x y / jac u v ∈ P.1`! -/
theorem jac_params_ne_zero_and_div_mem [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1}
    (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    jac (C := C) u.1 v.1 ≠ 0 ∧
      ∀ x y : P.1, jac (C := C) x.1 y.1 / jac (C := C) u.1 v.1 ∈ P.1 := by
  obtain ⟨j, mj, hmj, hPj⟩ := P.2
  have : mj.IsPrime := hmj.isPrime
  have : Algebra.FiniteType C (S.affineChart j) := S.affineChart_finiteType j
  have : IsFractionRing (S.affineChart j) K := S.affineChart_isFractionRing j
  obtain ⟨s, hs0, hsX, hsZ⟩ := exists_chart_der_denom (S.affineChart j) (derX C K) (derZ C K)
  have hAj_le_P : S.affineChart j ≤ P.1 :=
    hPj.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime
  have hs_ne0 : s.1 ≠ 0 := fun h0 => hs0 (Subtype.ext h0)
  have hP_derX : ∀ x : P.1, s.1 * derX C K x.1 ∈ P.1 := fun x => by
    have hx : x.1 ∈ locSubalgebra (S.affineChart j) mj := (SetLike.ext_iff.mp hPj x.1).mp x.2
    exact (SetLike.ext_iff.mp hPj _).mpr (mul_der_mem_locSubalgebra (p := mj) (D := derX C K) hsX hx)
  have hP_derZ : ∀ x : P.1, s.1 * derZ C K x.1 ∈ P.1 := fun x => by
    have hx : x.1 ∈ locSubalgebra (S.affineChart j) mj := (SetLike.ext_iff.mp hPj x.1).mp x.2
    exact (SetLike.ext_iff.mp hPj _).mpr (mul_der_mem_locSubalgebra (p := mj) (D := derZ C K) hsZ hx)
  let D₁ : Derivation C P.1 P.1 :=
    { toFun := fun x => ⟨s.1 * derX C K x.1, hP_derX x⟩
      map_add' := fun x y => Subtype.ext (by
        change s.1 * derX C K (x.1 + y.1) = s.1 * derX C K x.1 + s.1 * derX C K y.1
        rw [map_add, mul_add])
      map_smul' := fun c x => Subtype.ext (by
        change s.1 * derX C K (c • x.1) = c • (s.1 * derX C K x.1)
        rw [(derX C K).map_smul, Algebra.smul_def, Algebra.smul_def]; ring)
      map_one_eq_zero' := Subtype.ext (by change s.1 * derX C K 1 = 0; simp)
      leibniz' := fun x y => Subtype.ext (by
        change s.1 * derX C K (x.1 * y.1) = x.1 * (s.1 * derX C K y.1) + y.1 * (s.1 * derX C K x.1)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring) }
  let D₂ : Derivation C P.1 P.1 :=
    { toFun := fun x => ⟨s.1 * derZ C K x.1, hP_derZ x⟩
      map_add' := fun x y => Subtype.ext (by
        change s.1 * derZ C K (x.1 + y.1) = s.1 * derZ C K x.1 + s.1 * derZ C K y.1
        rw [map_add, mul_add])
      map_smul' := fun c x => Subtype.ext (by
        change s.1 * derZ C K (c • x.1) = c • (s.1 * derZ C K x.1)
        rw [(derZ C K).map_smul, Algebra.smul_def, Algebra.smul_def]; ring)
      map_one_eq_zero' := Subtype.ext (by change s.1 * derZ C K 1 = 0; simp)
      leibniz' := fun x y => Subtype.ext (by
        change s.1 * derZ C K (x.1 * y.1) = x.1 * (s.1 * derZ C K y.1) + y.1 * (s.1 * derZ C K x.1)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring) }
  let J : P.1 → P.1 → P.1 := fun x y => D₁ x * D₂ y - D₂ x * D₁ y
  have hJ_val : ∀ x y : P.1, (J x y).1 = s.1 ^ 2 * jac (C := C) x.1 y.1 := fun x y => by
    change (s.1 * derX C K x.1) * (s.1 * derZ C K y.1) -
      (s.1 * derZ C K x.1) * (s.1 * derX C K y.1) = _
    unfold jac; ring
  have hJ_dvd : ∀ x y : P.1, ∃ h : P.1, J x y = h * J u v := by
    intro x y
    let I : Ideal P.1 := Ideal.span ({J u v} : Set P.1)
    suffices hmem : J x y ∈ I by
      obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp hmem
      exact ⟨h, by rw [hh, mul_comm]⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hkrull : (⨅ n : ℕ, (maximalIdeal P.1 ^ n) • (⊤ : Submodule P.1 (P.1 ⧸ I))) = ⊥ :=
      Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal P.1) (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top
    rw [← Submodule.mem_bot (R := P.1), ← hkrull, Submodule.mem_iInf]
    intro n
    obtain ⟨F, hF⟩ := exists_poly_mod_pow_2D S P hmax (n + 1) x
    obtain ⟨G, hG⟩ := exists_poly_mod_pow_2D S P hmax (n + 1) y
    set r₁ : P.1 := x - eval2UV (C := C) F u v
    set r₂ : P.1 := y - eval2UV (C := C) G u v
    have hx_eq : x = eval2UV (C := C) F u v + r₁ := by dsimp only [r₁]; ring
    have hy_eq : y = eval2UV (C := C) G u v + r₂ := by dsimp only [r₂]; ring
    have hDr₁1 : D₁ r₁ ∈ maximalIdeal P.1 ^ n := derivation_mem_pow_of_mem_pow_succ D₁ (maximalIdeal P.1) n hF
    have hDr₁2 : D₂ r₁ ∈ maximalIdeal P.1 ^ n := derivation_mem_pow_of_mem_pow_succ D₂ (maximalIdeal P.1) n hF
    have hDr₂1 : D₁ r₂ ∈ maximalIdeal P.1 ^ n := derivation_mem_pow_of_mem_pow_succ D₁ (maximalIdeal P.1) n hG
    have hDr₂2 : D₂ r₂ ∈ maximalIdeal P.1 ^ n := derivation_mem_pow_of_mem_pow_succ D₂ (maximalIdeal P.1) n hG
    have hJ_poly : J (eval2UV (C := C) F u v) (eval2UV (C := C) G u v) =
        (eval2UV_dU (C := C) F u v * eval2UV_dV (C := C) G u v -
          eval2UV_dV (C := C) F u v * eval2UV_dU (C := C) G u v) * J u v := by
      dsimp only [J]
      rw [derivation_eval2UV D₁ F u v, derivation_eval2UV D₂ F u v,
        derivation_eval2UV D₁ G u v, derivation_eval2UV D₂ G u v]
      ring
    have hJ_diff : J x y - J (eval2UV (C := C) F u v) (eval2UV (C := C) G u v) ∈ maximalIdeal P.1 ^ n := by
      have hsplit : J x y - J (eval2UV (C := C) F u v) (eval2UV (C := C) G u v) =
          (D₁ r₁ * D₂ y - D₂ r₁ * D₁ y) +
          (D₁ (eval2UV (C := C) F u v) * D₂ r₂ - D₂ (eval2UV (C := C) F u v) * D₁ r₂) := by
        dsimp only [J]
        rw [hx_eq, hy_eq, map_add, map_add, map_add, map_add]
        ring
      rw [hsplit]
      refine Ideal.add_mem _
        (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hDr₁1) (Ideal.mul_mem_right _ _ hDr₁2))
        (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hDr₂2) (Ideal.mul_mem_left _ _ hDr₂1))
    set d : P.1 := J x y - J (eval2UV (C := C) F u v) (eval2UV (C := C) G u v)
    have hmk_eq : Ideal.Quotient.mk I (J x y) = d • Ideal.Quotient.mk I (1 : P.1) := by
      have hI_mem : J (eval2UV (C := C) F u v) (eval2UV (C := C) G u v) ∈ I := by
        rw [hJ_poly]; exact Ideal.mul_mem_left I _ (Ideal.subset_span rfl)
      have h0 : Ideal.Quotient.mk I (J (eval2UV (C := C) F u v) (eval2UV (C := C) G u v)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hI_mem
      have h1 : J x y = d + J (eval2UV (C := C) F u v) (eval2UV (C := C) G u v) := by dsimp only [d]; ring
      rw [h1, map_add, h0, add_zero]
      change Ideal.Quotient.mk I d = Ideal.Quotient.mk I (d * 1)
      rw [mul_one]
    rw [hmk_eq]
    exact Submodule.smul_mem_smul hJ_diff trivial
  have hJuv_ne0 : J u v ≠ 0 := by
    intro h0
    have hJ0 : ∀ x y : P.1, jac (C := C) x.1 y.1 = 0 := fun x y => by
      obtain ⟨h, hh⟩ := hJ_dvd x y
      rw [h0, mul_zero] at hh
      have hv := congr_arg Subtype.val hh
      rw [hJ_val] at hv
      exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero 2 hs_ne0)
    obtain ⟨a₁, b₁, hb₁', hX0⟩ := IsFractionRing.div_surjective (A := P.1) (algebraMap (K0Field C) K (K0Field.X0 C))
    obtain ⟨a₂, b₂, hb₂', hz0⟩ := IsFractionRing.div_surjective (A := P.1) (algebraMap (K0Field C) K (K0Field.z0 C))
    have hb₁0 : b₁.1 ≠ 0 := fun h => nonZeroDivisors.ne_zero hb₁' (Subtype.ext h)
    have hb₂0 : b₂.1 ≠ 0 := fun h => nonZeroDivisors.ne_zero hb₂' (Subtype.ext h)
    have h1 := jac_div_div (C := C) a₁.1 b₁.1 a₂.1 b₂.1 hb₁0 hb₂0
    have hX0' : a₁.1 / b₁.1 = algebraMap (K0Field C) K (K0Field.X0 C) := hX0
    have hz0' : a₂.1 / b₂.1 = algebraMap (K0Field C) K (K0Field.z0 C) := hz0
    rw [hX0', hz0', jac_X0_z0, mul_one, hJ0 a₁ a₂, hJ0 a₁ b₂, hJ0 b₁ a₂, hJ0 b₁ b₂] at h1
    simp only [mul_zero, sub_zero, add_zero] at h1
    exact mul_ne_zero (pow_ne_zero 2 hb₁0) (pow_ne_zero 2 hb₂0) h1
  have hjac_ne0 : jac (C := C) u.1 v.1 ≠ 0 := fun h0 => hJuv_ne0 (Subtype.ext (by
    rw [hJ_val, h0, mul_zero]; rfl))
  refine ⟨hjac_ne0, fun x y => ?_⟩
  obtain ⟨h, hh⟩ := hJ_dvd x y
  have hv := congr_arg Subtype.val hh
  change (J x y).1 = h.1 * (J u v).1 at hv
  rw [hJ_val, hJ_val] at hv
  have hdiv : jac (C := C) x.1 y.1 / jac (C := C) u.1 v.1 = h.1 := by
    rw [div_eq_iff hjac_ne0]
    apply mul_left_cancel₀ (pow_ne_zero 2 hs_ne0)
    linear_combination hv
  rw [hdiv]
  exact h.2

/-- **Global DVR Minimality of `jac u v`**: for any closed point `P` on a prime divisor `D` with
regular parameters `(u, v)` at `P`, `jac x y / jac u v ∈ D.1` for EVERY `x, y ∈ D.1`! -/
theorem jac_div_jac_params_mem_primeDiv [IsAlgClosed C] (S : SmoothProjSurface C K)
    {P : S.toProjModel.ClosedPt} {D : S.toProjModel.PrimeDiv} (hPD : P.onDiv D)
    {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (x y : D.1) :
    jac (C := C) x.1 y.1 / jac (C := C) u.1 v.1 ∈ D.1 := by
  have ⟨hjac_ne0, hP_mem⟩ := jac_params_ne_zero_and_div_mem S P hmax
  obtain ⟨j, mj, hmj, hPj⟩ := P.2
  have hAj_le_P : S.affineChart j ≤ P.1 :=
    hPj.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime
  have hAj_le_D : S.affineChart j ≤ D.1 := hAj_le_P.trans hPD
  obtain ⟨hp, _, _, hD_loc⟩ := D.eq_locSubalgebra_of_le j hAj_le_D
  set p := (maximalIdeal D.1).comap (Subalgebra.inclusion hAj_le_D).toRingHom
  have : p.IsPrime := hp
  have hx_loc : x.1 ∈ locSubalgebra (S.affineChart j) p := hD_loc ▸ x.2
  have hy_loc : y.1 ∈ locSubalgebra (S.affineChart j) p := hD_loc ▸ y.2
  obtain ⟨a₁, b₁, hb₁, hx_eq⟩ := hx_loc
  obtain ⟨a₂, b₂, hb₂, hy_eq⟩ := hy_loc
  have hb₁0 : b₁.1 ≠ 0 := fun h0 => hb₁ (by have : b₁ = 0 := Subtype.ext h0; rw [this]; exact p.zero_mem)
  have hb₂0 : b₂.1 ≠ 0 := fun h0 => hb₂ (by have : b₂ = 0 := Subtype.ext h0; rw [this]; exact p.zero_mem)
  have hb₁_inv : b₁.1⁻¹ ∈ D.1 := hD_loc.symm ▸ ⟨1, b₁, hb₁, by simp [one_div]⟩
  have hb₂_inv : b₂.1⁻¹ ∈ D.1 := hD_loc.symm ▸ ⟨1, b₂, hb₂, by simp [one_div]⟩
  have hquot := jac_div_div (C := C) a₁.1 b₁.1 a₂.1 b₂.1 hb₁0 hb₂0
  have hdiv_eq : jac (C := C) x.1 y.1 / jac (C := C) u.1 v.1 =
      (b₁.1⁻¹) ^ 2 * (b₂.1⁻¹) ^ 2 *
        (b₁.1 * b₂.1 * (jac (C := C) a₁.1 a₂.1 / jac (C := C) u.1 v.1) -
         b₁.1 * a₂.1 * (jac (C := C) a₁.1 b₂.1 / jac (C := C) u.1 v.1) -
         a₁.1 * b₂.1 * (jac (C := C) b₁.1 a₂.1 / jac (C := C) u.1 v.1) +
         a₁.1 * a₂.1 * (jac (C := C) b₁.1 b₂.1 / jac (C := C) u.1 v.1)) := by
    rw [hx_eq, hy_eq]
    have h1 := congr_arg (· / (b₁.1 ^ 2 * b₂.1 ^ 2 * jac (C := C) u.1 v.1)) hquot
    field_simp [hb₁0, hb₂0, hjac_ne0] at h1 ⊢
    linear_combination h1
  rw [hdiv_eq]
  refine D.1.mul_mem (D.1.mul_mem (D.1.pow_mem hb₁_inv 2) (D.1.pow_mem hb₂_inv 2)) ?_
  refine D.1.add_mem (D.1.sub_mem (D.1.sub_mem ?_ ?_) ?_) ?_
  · exact D.1.mul_mem (D.1.mul_mem (hAj_le_D b₁.2) (hAj_le_D b₂.2))
      (hPD (hP_mem ⟨a₁.1, hAj_le_P a₁.2⟩ ⟨a₂.1, hAj_le_P a₂.2⟩))
  · exact D.1.mul_mem (D.1.mul_mem (hAj_le_D b₁.2) (hAj_le_D a₂.2))
      (hPD (hP_mem ⟨a₁.1, hAj_le_P a₁.2⟩ ⟨b₂.1, hAj_le_P b₂.2⟩))
  · exact D.1.mul_mem (D.1.mul_mem (hAj_le_D a₁.2) (hAj_le_D b₂.2))
      (hPD (hP_mem ⟨b₁.1, hAj_le_P b₁.2⟩ ⟨a₂.1, hAj_le_P a₂.2⟩))
  · exact D.1.mul_mem (D.1.mul_mem (hAj_le_D a₁.2) (hAj_le_D a₂.2))
      (hPD (hP_mem ⟨b₁.1, hAj_le_P b₁.2⟩ ⟨b₂.1, hAj_le_P b₂.2⟩))

/-- `S.ordVal D (jac u v)` is independent of the choice of closed point `P ∈ D` and regular
parameters `(u, v)` at `P`, and is minimal among all `x, y ∈ D.1` with `jac x y ≠ 0`. -/
theorem ordVal_jac_params_le [IsAlgClosed C] (S : SmoothProjSurface C K)
    {P : S.toProjModel.ClosedPt} {D : S.toProjModel.PrimeDiv} (hPD : P.onDiv D)
    {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    {x y : D.1} (hxy : jac (C := C) x.1 y.1 ≠ 0) :
    S.ordVal D (jac (C := C) u.1 v.1) ≤ S.ordVal D (jac (C := C) x.1 y.1) := by
  have hjac_ne0 := (jac_params_ne_zero_and_div_mem S P hmax).1
  have hmem := jac_div_jac_params_mem_primeDiv S hPD hmax x y
  have hnn : 0 ≤ S.ordVal D (jac (C := C) x.1 y.1 / jac (C := C) u.1 v.1) :=
    (dvrOrd_nonneg_iff D.1 (div_ne_zero hxy hjac_ne0)).mpr hmem
  rw [ordVal_div S D hxy hjac_ne0] at hnn
  omega

theorem ordVal_jac_params_indep [IsAlgClosed C] (S : SmoothProjSurface C K)
    {D : S.toProjModel.PrimeDiv}
    {P₁ P₂ : S.toProjModel.ClosedPt} (hP₁ : P₁.onDiv D) (hP₂ : P₂.onDiv D)
    {u₁ v₁ : P₁.1} (hmax₁ : maximalIdeal P₁.1 = Ideal.span ({u₁, v₁} : Set P₁.1))
    {u₂ v₂ : P₂.1} (hmax₂ : maximalIdeal P₂.1 = Ideal.span ({u₂, v₂} : Set P₂.1)) :
    S.ordVal D (jac (C := C) u₁.1 v₁.1) = S.ordVal D (jac (C := C) u₂.1 v₂.1) := by
  have h1 := (jac_params_ne_zero_and_div_mem S P₁ hmax₁).1
  have h2 := (jac_params_ne_zero_and_div_mem S P₂ hmax₂).1
  exact le_antisymm
    (ordVal_jac_params_le S hP₁ hmax₁ (x := ⟨u₂.1, hP₂ u₂.2⟩) (y := ⟨v₂.1, hP₂ v₂.2⟩) h2)
    (ordVal_jac_params_le S hP₂ hmax₂ (x := ⟨u₁.1, hP₁ u₁.2⟩) (y := ⟨v₁.1, hP₁ v₁.2⟩) h1)

/-- The canonical coefficient `ord_D(dX ∧ dz) = - ord_D(jac u v)` along a prime divisor `D`. -/
noncomputable def canonicalCoeff [IsAlgClosed C] (S : SmoothProjSurface C K)
    (D : S.toProjModel.PrimeDiv) : ℤ :=
  - S.ordVal D (jac (C := C)
      (IsSmoothLocal2D.exists_regular_params (R := D.exists_closedPt_onDiv.choose.1)).choose.1
      (IsSmoothLocal2D.exists_regular_params (R := D.exists_closedPt_onDiv.choose.1)).choose_spec.choose.1)

lemma canonicalCoeff_eq_neg_ordVal_jac [IsAlgClosed C] (S : SmoothProjSurface C K)
    {P : S.toProjModel.ClosedPt} {D : S.toProjModel.PrimeDiv} (hPD : P.onDiv D)
    {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    canonicalCoeff S D = - S.ordVal D (jac (C := C) u.1 v.1) := by
  unfold canonicalCoeff
  have hP0 := D.exists_closedPt_onDiv.choose_spec
  have hmax0 :=
    (IsSmoothLocal2D.exists_regular_params (R := D.exists_closedPt_onDiv.choose.1)).choose_spec.choose_spec.2.1
  rw [ordVal_jac_params_indep S hP0 hPD hmax0 hmax]

lemma canonicalCoeff_congr_subalg [IsAlgClosed C] {S₁ S₂ : SmoothProjSurface C K}
    {D₁ : S₁.toProjModel.PrimeDiv} {D₂ : S₂.toProjModel.PrimeDiv}
    (hD : D₁.1 = D₂.1) :
    canonicalCoeff S₁ D₁ = canonicalCoeff S₂ D₂ := by
  obtain ⟨P₁, hP₁⟩ := D₁.exists_closedPt_onDiv
  obtain ⟨P₂, hP₂⟩ := D₂.exists_closedPt_onDiv
  obtain ⟨u₁, v₁, _, hmax₁, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P₁.1)
  obtain ⟨u₂, v₂, _, hmax₂, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P₂.1)
  rw [canonicalCoeff_eq_neg_ordVal_jac S₁ hP₁ hmax₁,
    canonicalCoeff_eq_neg_ordVal_jac S₂ hP₂ hmax₂]
  have h1 := (jac_params_ne_zero_and_div_mem S₁ P₁ hmax₁).1
  have h2 := (jac_params_ne_zero_and_div_mem S₂ P₂ hmax₂).1
  have hle1 : S₁.ordVal D₁ (jac (C := C) u₁.1 v₁.1) ≤ S₁.ordVal D₁ (jac (C := C) u₂.1 v₂.1) :=
    ordVal_jac_params_le S₁ hP₁ hmax₁ (x := ⟨u₂.1, hD.symm ▸ hP₂ u₂.2⟩) (y := ⟨v₂.1, hD.symm ▸ hP₂ v₂.2⟩) h2
  have hle2 : S₂.ordVal D₂ (jac (C := C) u₂.1 v₂.1) ≤ S₂.ordVal D₂ (jac (C := C) u₁.1 v₁.1) :=
    ordVal_jac_params_le S₂ hP₂ hmax₂ (x := ⟨u₁.1, hD ▸ hP₁ u₁.2⟩) (y := ⟨v₁.1, hD ▸ hP₁ v₁.2⟩) h1
  have h1eq : S₁.ordVal D₁ (jac (C := C) u₁.1 v₁.1) = S₂.ordVal D₂ (jac (C := C) u₁.1 v₁.1) :=
    ordVal_congr_subalg hD _
  have h2eq : S₁.ordVal D₁ (jac (C := C) u₂.1 v₂.1) = S₂.ordVal D₂ (jac (C := C) u₂.1 v₂.1) :=
    ordVal_congr_subalg hD _
  omega

/-- Only finitely many prime divisors on `S` have `canonicalCoeff S D ≠ 0`. -/
lemma finite_support_canonicalCoeff [IsAlgClosed C] (S : SmoothProjSurface C K) :
    { D : S.toProjModel.PrimeDiv | canonicalCoeff S D ≠ 0 }.Finite := by
  classical
  have hchart : ∀ j : Fin (S.numCoords + 1),
      ∃ F : Finset S.toProjModel.PrimeDiv,
        ∀ D : S.toProjModel.PrimeDiv, S.affineChart j ≤ D.1 → D ∉ F → canonicalCoeff S D = 0 := by
    intro j
    have : Algebra.FiniteType C (S.affineChart j) := S.affineChart_finiteType j
    have : IsFractionRing (S.affineChart j) K := S.affineChart_isFractionRing j
    obtain ⟨s, hs0, hsX, hsZ⟩ := exists_chart_der_denom (S.affineChart j) (derX C K) (derZ C K)
    obtain ⟨a₁, b₁, hb₁', hX0⟩ := IsFractionRing.div_surjective (A := S.affineChart j)
      (algebraMap (K0Field C) K (K0Field.X0 C))
    obtain ⟨a₂, b₂, hb₂', hz0⟩ := IsFractionRing.div_surjective (A := S.affineChart j)
      (algebraMap (K0Field C) K (K0Field.z0 C))
    have hs_ne0 : s.1 ≠ 0 := fun h => hs0 (Subtype.ext h)
    have hb₁_ne0 : b₁.1 ≠ 0 := fun h => nonZeroDivisors.ne_zero hb₁' (Subtype.ext h)
    have hb₂_ne0 : b₂.1 ≠ 0 := fun h => nonZeroDivisors.ne_zero hb₂' (Subtype.ext h)
    refine ⟨(S.principalDiv s.1).support ∪ (S.principalDiv b₁.1).support ∪ (S.principalDiv b₂.1).support, ?_⟩
    intro D hAj_le_D hnotF
    have hs_ord : S.ordVal D s.1 = 0 := by
      by_contra hne
      exact hnotF (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finsupp.mem_support_iff.mpr (by rw [S.principalDiv_apply hs_ne0]; exact hne))))
    have hb₁_ord : S.ordVal D b₁.1 = 0 := by
      by_contra hne
      exact hnotF (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finsupp.mem_support_iff.mpr (by rw [S.principalDiv_apply hb₁_ne0]; exact hne))))
    have hb₂_ord : S.ordVal D b₂.1 = 0 := by
      by_contra hne
      exact hnotF (Finset.mem_union_right _
        (Finsupp.mem_support_iff.mpr (by rw [S.principalDiv_apply hb₂_ne0]; exact hne)))
    obtain ⟨hp, _, _, hD_loc⟩ := D.eq_locSubalgebra_of_le j hAj_le_D
    set p := (maximalIdeal D.1).comap (Subalgebra.inclusion hAj_le_D).toRingHom
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
    have : m.IsPrime := hm.isPrime
    let P : S.toProjModel.ClosedPt := ⟨locSubalgebra (S.affineChart j) m, j, m, hm, rfl⟩
    have : IsSmoothLocal2D P.1 := S.smooth_at P
    have hPD : P.onDiv D := by
      change locSubalgebra (S.affineChart j) m ≤ D.1
      rw [hD_loc]
      rintro x ⟨a, t, ht, rfl⟩
      exact ⟨a, t, fun htp => ht (hpm htp), rfl⟩
    obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
    rw [canonicalCoeff_eq_neg_ordVal_jac S hPD hmax]
    have hX0_in : algebraMap (K0Field C) K (K0Field.X0 C) ∈ D.1 := by
      have hX0_ne : algebraMap (K0Field C) K (K0Field.X0 C) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.X0_ne_zero C)
      have ha₁_ne : a₁.1 ≠ 0 := fun h0 => hX0_ne (by rw [← hX0]; change a₁.1 / b₁.1 = 0; rw [h0, zero_div])
      refine (dvrOrd_nonneg_iff D.1 hX0_ne).mp ?_
      rw [← hX0]; change 0 ≤ S.ordVal D (a₁.1 / b₁.1)
      rw [ordVal_div S D ha₁_ne hb₁_ne0, hb₁_ord, sub_zero]
      exact (dvrOrd_nonneg_iff D.1 ha₁_ne).mpr (hAj_le_D a₁.2)
    have hz0_in : algebraMap (K0Field C) K (K0Field.z0 C) ∈ D.1 := by
      have hz0_ne : algebraMap (K0Field C) K (K0Field.z0 C) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.z0_ne_zero C)
      have ha₂_ne : a₂.1 ≠ 0 := fun h0 => hz0_ne (by rw [← hz0]; change a₂.1 / b₂.1 = 0; rw [h0, zero_div])
      refine (dvrOrd_nonneg_iff D.1 hz0_ne).mp ?_
      rw [← hz0]; change 0 ≤ S.ordVal D (a₂.1 / b₂.1)
      rw [ordVal_div S D ha₂_ne hb₂_ne0, hb₂_ord, sub_zero]
      exact (dvrOrd_nonneg_iff D.1 ha₂_ne).mpr (hAj_le_D a₂.2)
    have hle0 : S.ordVal D (jac (C := C) u.1 v.1) ≤ 0 := by
      have h := ordVal_jac_params_le S hPD hmax (x := ⟨_, hX0_in⟩) (y := ⟨_, hz0_in⟩)
        (by rw [jac_X0_z0]; exact one_ne_zero)
      rw [jac_X0_z0, ordVal_one] at h
      exact h
    have hs2_jac_in : s.1 ^ 2 * jac (C := C) u.1 v.1 ∈ D.1 := by
      have h1 : s.1 * derX C K u.1 ∈ P.1 := mul_der_mem_locSubalgebra (p := m) (D := derX C K) hsX u.2
      have h2 : s.1 * derZ C K v.1 ∈ P.1 := mul_der_mem_locSubalgebra (p := m) (D := derZ C K) hsZ v.2
      have h3 : s.1 * derZ C K u.1 ∈ P.1 := mul_der_mem_locSubalgebra (p := m) (D := derZ C K) hsZ u.2
      have h4 : s.1 * derX C K v.1 ∈ P.1 := mul_der_mem_locSubalgebra (p := m) (D := derX C K) hsX v.2
      have heq : s.1 ^ 2 * jac (C := C) u.1 v.1 =
          (s.1 * derX C K u.1) * (s.1 * derZ C K v.1) - (s.1 * derZ C K u.1) * (s.1 * derX C K v.1) := by
        unfold jac; ring
      rw [heq]
      exact hPD (P.1.sub_mem (P.1.mul_mem h1 h2) (P.1.mul_mem h3 h4))
    have hjac_ne0 := (jac_params_ne_zero_and_div_mem S P hmax).1
    have hge0 : 0 ≤ S.ordVal D (jac (C := C) u.1 v.1) := by
      have h := (dvrOrd_nonneg_iff D.1 (mul_ne_zero (pow_ne_zero 2 hs_ne0) hjac_ne0)).mpr hs2_jac_in
      change 0 ≤ S.ordVal D (s.1 ^ 2 * jac (C := C) u.1 v.1) at h
      rw [ordVal_mul S D (pow_ne_zero 2 hs_ne0) hjac_ne0, ordVal_pow S D hs_ne0 2, hs_ord] at h
      omega
    omega
  let F_all : Finset S.toProjModel.PrimeDiv := Finset.univ.biUnion fun j => (hchart j).choose
  refine F_all.finite_toSet.subset fun D hD => ?_
  obtain ⟨j, p, hp, _, _, hD_eq⟩ := D.2
  have hAj_le_D : S.affineChart j ≤ D.1 :=
    hD_eq.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) p hp
  by_contra hnot
  apply hD
  exact (hchart j).choose_spec D hAj_le_D fun hmem =>
    hnot (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩))

/-- The **canonical divisor `K_S = div(dX ∧ dz)`** on any smooth projective surface `S` over
`K / K0Field C`. -/
noncomputable def canonicalDiv [IsAlgClosed C] (S : SmoothProjSurface C K) : S.Div :=
  open scoped Classical in
  Finsupp.onFinset (finite_support_canonicalCoeff S).toFinset (canonicalCoeff S)
    (fun _ h => (Set.Finite.mem_toFinset _).mpr h)

lemma canonicalDiv_apply [IsAlgClosed C] (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    canonicalDiv S D = canonicalCoeff S D := rfl

lemma canonicalDiv_eq_neg_ordVal_jac [IsAlgClosed C] (S : SmoothProjSurface C K)
    {P : S.toProjModel.ClosedPt} {D : S.toProjModel.PrimeDiv} (hPD : P.onDiv D)
    {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    canonicalDiv S D = - S.ordVal D (jac (C := C) u.1 v.1) :=
  canonicalCoeff_eq_neg_ordVal_jac S hPD hmax

end SurfaceJacobianCanonical

section PoleDivs

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K] [Algebra (K0Field C) K]

/-- **Pole divisors `A_S = (X0)_∞` and `B_S = (z0)_∞`** on any smooth projective surface `S`. -/
noncomputable def poleDivX (S : SmoothProjSurface C K) : S.Div :=
  let f : K := algebraMap (K0Field C) K (K0Field.X0 C)
  open scoped Classical in
  Finsupp.onFinset (S.principalDiv f).support (fun D => max 0 (- S.ordVal D f))
    (fun D h => by
      have hf0 : f ≠ 0 := (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.X0_ne_zero C)
      rw [Finsupp.mem_support_iff, S.principalDiv_apply hf0]
      intro h0; exact h (by simp [h0]))

noncomputable def poleDivZ (S : SmoothProjSurface C K) : S.Div :=
  let f : K := algebraMap (K0Field C) K (K0Field.z0 C)
  open scoped Classical in
  Finsupp.onFinset (S.principalDiv f).support (fun D => max 0 (- S.ordVal D f))
    (fun D h => by
      have hf0 : f ≠ 0 := (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.z0_ne_zero C)
      rw [Finsupp.mem_support_iff, S.principalDiv_apply hf0]
      intro h0; exact h (by simp [h0]))

lemma poleDivX_apply (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    poleDivX S D = max 0 (- S.ordVal D (algebraMap (K0Field C) K (K0Field.X0 C))) := rfl

lemma poleDivZ_apply (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    poleDivZ S D = max 0 (- S.ordVal D (algebraMap (K0Field C) K (K0Field.z0 C))) := rfl

lemma poleDivX_nonneg (S : SmoothProjSurface C K) : 0 ≤ poleDivX S :=
  fun D => by rw [Finsupp.zero_apply, poleDivX_apply]; exact le_max_left 0 _

lemma poleDivZ_nonneg (S : SmoothProjSurface C K) : 0 ≤ poleDivZ S :=
  fun D => by rw [Finsupp.zero_apply, poleDivZ_apply]; exact le_max_left 0 _

end PoleDivs

section SurfaceCanonicalTheorems

variable {C K : Type*} [Field C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

/-- **Effectiveness of the Surface Different `R = K_S + 2 A_S + 2 B_S ≥ 0`**:
holds unconditionally on EVERY smooth projective surface `S` over `K / K0Field C` in ANY
characteristic! -/
theorem effective_different_nonneg [IsAlgClosed C] (S : SmoothProjSurface C K) :
    0 ≤ canonicalDiv S + (2 : ℤ) • poleDivX S + (2 : ℤ) • poleDivZ S := by
  intro D
  rw [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, poleDivX_apply, poleDivZ_apply]
  obtain ⟨P, hPD⟩ := D.exists_closedPt_onDiv
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  rw [canonicalDiv_eq_neg_ordVal_jac S hPD hmax]
  let Xk : K := algebraMap (K0Field C) K (K0Field.X0 C)
  let zk : K := algebraMap (K0Field C) K (K0Field.z0 C)
  have hXk0 : Xk ≠ 0 := (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.X0_ne_zero C)
  have hzk0 : zk ≠ 0 := (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.z0_ne_zero C)
  by_cases hX : 0 ≤ S.ordVal D Xk
  · have hX_in : Xk ∈ D.1 := (dvrOrd_nonneg_iff D.1 hXk0).mp hX
    by_cases hz : 0 ≤ S.ordVal D zk
    · have hz_in : zk ∈ D.1 := (dvrOrd_nonneg_iff D.1 hzk0).mp hz
      have hle := ordVal_jac_params_le S hPD hmax (x := ⟨Xk, hX_in⟩) (y := ⟨zk, hz_in⟩)
        (by rw [jac_X0_z0]; exact one_ne_zero)
      rw [jac_X0_z0, ordVal_one] at hle
      have hmX : max 0 (- S.ordVal D Xk) = 0 := max_eq_left (by omega)
      have hmz : max 0 (- S.ordVal D zk) = 0 := max_eq_left (by omega)
      rw [hmX, hmz]; omega
    · have hz_inv_in : zk⁻¹ ∈ D.1 :=
        (dvrOrd_nonneg_iff D.1 (inv_ne_zero hzk0)).mp (by change 0 ≤ S.ordVal D zk⁻¹; rw [ordVal_inv S D hzk0]; omega)
      have hne : jac (C := C) Xk zk⁻¹ ≠ 0 := by rw [jac_X0_inv_z0]; exact neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hzk0))
      have hle := ordVal_jac_params_le S hPD hmax (x := ⟨Xk, hX_in⟩) (y := ⟨zk⁻¹, hz_inv_in⟩) hne
      rw [jac_X0_inv_z0, ordVal_neg, ordVal_pow S D (inv_ne_zero hzk0) 2, ordVal_inv S D hzk0] at hle
      have hmX : max 0 (- S.ordVal D Xk) = 0 := max_eq_left (by omega)
      have hmz : max 0 (- S.ordVal D zk) = - S.ordVal D zk := max_eq_right (by omega)
      rw [hmX, hmz]; omega
  · have hX_inv_in : Xk⁻¹ ∈ D.1 :=
      (dvrOrd_nonneg_iff D.1 (inv_ne_zero hXk0)).mp (by change 0 ≤ S.ordVal D Xk⁻¹; rw [ordVal_inv S D hXk0]; omega)
    by_cases hz : 0 ≤ S.ordVal D zk
    · have hz_in : zk ∈ D.1 := (dvrOrd_nonneg_iff D.1 hzk0).mp hz
      have hne : jac (C := C) Xk⁻¹ zk ≠ 0 := by rw [jac_inv_X0_z0]; exact neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hXk0))
      have hle := ordVal_jac_params_le S hPD hmax (x := ⟨Xk⁻¹, hX_inv_in⟩) (y := ⟨zk, hz_in⟩) hne
      rw [jac_inv_X0_z0, ordVal_neg, ordVal_pow S D (inv_ne_zero hXk0) 2, ordVal_inv S D hXk0] at hle
      have hmX : max 0 (- S.ordVal D Xk) = - S.ordVal D Xk := max_eq_right (by omega)
      have hmz : max 0 (- S.ordVal D zk) = 0 := max_eq_left (by omega)
      rw [hmX, hmz]; omega
    · have hz_inv_in : zk⁻¹ ∈ D.1 :=
        (dvrOrd_nonneg_iff D.1 (inv_ne_zero hzk0)).mp (by change 0 ≤ S.ordVal D zk⁻¹; rw [ordVal_inv S D hzk0]; omega)
      have hne : jac (C := C) Xk⁻¹ zk⁻¹ ≠ 0 := by
        rw [jac_inv_X0_inv_z0]; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hXk0)) (pow_ne_zero 2 (inv_ne_zero hzk0))
      have hle := ordVal_jac_params_le S hPD hmax (x := ⟨Xk⁻¹, hX_inv_in⟩) (y := ⟨zk⁻¹, hz_inv_in⟩) hne
      rw [jac_inv_X0_inv_z0, ordVal_mul S D (pow_ne_zero 2 (inv_ne_zero hXk0)) (pow_ne_zero 2 (inv_ne_zero hzk0)),
        ordVal_pow S D (inv_ne_zero hXk0) 2, ordVal_pow S D (inv_ne_zero hzk0) 2,
        ordVal_inv S D hXk0, ordVal_inv S D hzk0] at hle
      have hmX : max 0 (- S.ordVal D Xk) = - S.ordVal D Xk := max_eq_right (by omega)
      have hmz : max 0 (- S.ordVal D zk) = - S.ordVal D zk := max_eq_right (by omega)
      rw [hmX, hmz]; omega

/-- **Canonical Divisor of `P¹ × P¹`**: `K_{P¹ × P¹} = -2 A_∞ - 2 B_∞`! -/
theorem canonicalDiv_P1xP1 (C : Type*) [Field C] [IsAlgClosed C] :
    canonicalDiv (P1xP1 C) =
      (-2 : ℤ) • Finsupp.single (A_inf_P1xP1 C) 1 + (-2 : ℤ) • Finsupp.single (B_inf_P1xP1 C) 1 := by
  have hAX : poleDivX (P1xP1 C) = Finsupp.single (A_inf_P1xP1 C) 1 := by
    ext D
    rw [poleDivX_apply]
    have hX := congr_arg (fun E : (P1xP1 C).Div => E D) (principalDiv_X0_P1xP1 C)
    rw [(P1xP1 C).principalDiv_apply (K0Field.X0_ne_zero C), Finsupp.sub_apply] at hX
    have hne : A_fiber_P1xP1 C 0 ≠ A_inf_P1xP1 C := fun h => by
      obtain ⟨P, hP⟩ := (A_inf_P1xP1 C).exists_closedPt_onDiv
      exact A_fiber_zero_A_inf_disjoint C P ⟨h.symm ▸ hP, hP⟩
    change max 0 (- (P1xP1 C).ordVal D (K0Field.X0 C)) = (Finsupp.single (A_inf_P1xP1 C) 1) D
    rw [hX]
    by_cases hDA : D = A_inf_P1xP1 C
    · subst hDA; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]; simp
    · rw [Finsupp.single_eq_of_ne hDA, sub_zero]
      by_cases hD0 : D = A_fiber_P1xP1 C 0
      · subst hD0; rw [Finsupp.single_eq_same]; simp
      · rw [Finsupp.single_eq_of_ne hD0]; simp
  have hBZ : poleDivZ (P1xP1 C) = Finsupp.single (B_inf_P1xP1 C) 1 := by
    ext D
    rw [poleDivZ_apply]
    have hz := congr_arg (fun E : (P1xP1 C).Div => E D) (principalDiv_z0_P1xP1 C)
    rw [(P1xP1 C).principalDiv_apply (K0Field.z0_ne_zero C), Finsupp.sub_apply] at hz
    have hne : B_fiber_P1xP1 C 0 ≠ B_inf_P1xP1 C := fun h => by
      obtain ⟨P, hP⟩ := (B_inf_P1xP1 C).exists_closedPt_onDiv
      exact B_fiber_zero_B_inf_disjoint C P ⟨h.symm ▸ hP, hP⟩
    change max 0 (- (P1xP1 C).ordVal D (K0Field.z0 C)) = (Finsupp.single (B_inf_P1xP1 C) 1) D
    rw [hz]
    by_cases hDB : D = B_inf_P1xP1 C
    · subst hDB; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]; simp
    · rw [Finsupp.single_eq_of_ne hDB, sub_zero]
      by_cases hD0 : D = B_fiber_P1xP1 C 0
      · subst hD0; rw [Finsupp.single_eq_same]; simp
      · rw [Finsupp.single_eq_of_ne hD0]; simp
  suffices hzero : canonicalDiv (P1xP1 C) + (2 : ℤ) • poleDivX (P1xP1 C) + (2 : ℤ) • poleDivZ (P1xP1 C) = 0 by
    rw [hAX, hBZ] at hzero
    ext D
    have hD := congr_arg (fun E : (P1xP1 C).Div => E D) hzero
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at hD ⊢
    linarith
  have hge := effective_different_nonneg (P1xP1 C)
  ext D
  apply le_antisymm _ (hge D)
  rw [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, poleDivX_apply, poleDivZ_apply]
  obtain ⟨P, hPD⟩ := D.exists_closedPt_onDiv
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  rw [canonicalDiv_eq_neg_ordVal_jac (P1xP1 C) hPD hmax]
  have hX0 := K0Field.X0_ne_zero C
  have hz0 := K0Field.z0_ne_zero C
  have hX_sign : (0 ≤ (P1xP1 C).ordVal D (K0Field.X0 C) → K0Field.X0 C ∈ D.1) ∧
      (¬ 0 ≤ (P1xP1 C).ordVal D (K0Field.X0 C) → (K0Field.X0 C)⁻¹ ∈ D.1) :=
    ⟨fun h => (dvrOrd_nonneg_iff D.1 hX0).mp h,
     fun h => (dvrOrd_nonneg_iff D.1 (inv_ne_zero hX0)).mp (by
       change 0 ≤ (P1xP1 C).ordVal D (K0Field.X0 C)⁻¹; rw [ordVal_inv (P1xP1 C) D hX0]; omega)⟩
  have hz_sign : (0 ≤ (P1xP1 C).ordVal D (K0Field.z0 C) → K0Field.z0 C ∈ D.1) ∧
      (¬ 0 ≤ (P1xP1 C).ordVal D (K0Field.z0 C) → (K0Field.z0 C)⁻¹ ∈ D.1) :=
    ⟨fun h => (dvrOrd_nonneg_iff D.1 hz0).mp h,
     fun h => (dvrOrd_nonneg_iff D.1 (inv_ne_zero hz0)).mp (by
       change 0 ≤ (P1xP1 C).ordVal D (K0Field.z0 C)⁻¹; rw [ordVal_inv (P1xP1 C) D hz0]; omega)⟩
  have hbound : ∀ (j : Fin 4) (hAj : (P1xP1 C).affineChart j ≤ D.1) (cX cZ : K0Field C),
      cX ≠ 0 → cZ ≠ 0 →
      (∀ i : Fin 4, cX * derX C (K0Field C) ((P1xP1 C).coords i / (P1xP1 C).coords j) ∈ (P1xP1 C).affineChart j) →
      (∀ i : Fin 4, cZ * derZ C (K0Field C) ((P1xP1 C).coords i / (P1xP1 C).coords j) ∈ (P1xP1 C).affineChart j) →
      0 ≤ (P1xP1 C).ordVal D cX + (P1xP1 C).ordVal D cZ + (P1xP1 C).ordVal D (jac (C := C) u.1 v.1) := by
    intro j hAj cX cZ hcX hcZ hXgen hZgen
    have hpres : ∀ (D_op : Derivation C (K0Field C) (K0Field C)) (c : K0Field C),
        (∀ i : Fin 4, c * D_op ((P1xP1 C).coords i / (P1xP1 C).coords j) ∈ (P1xP1 C).affineChart j) →
        ∀ x : K0Field C, x ∈ D.1 → c * D_op x ∈ D.1 := by
      intro D_op c hgen
      have hA : ∀ a : (P1xP1 C).affineChart j, c * D_op a.1 ∈ (P1xP1 C).affineChart j := by
        let M : Subalgebra C (K0Field C) :=
          { carrier := { x | x ∈ (P1xP1 C).affineChart j ∧ c * D_op x ∈ (P1xP1 C).affineChart j }
            mul_mem' := fun {a b} ha hb => ⟨((P1xP1 C).affineChart j).mul_mem ha.1 hb.1, by
              have h1 : c * D_op (a * b) = a * (c * D_op b) + b * (c * D_op a) := by
                rw [D_op.leibniz, smul_eq_mul, smul_eq_mul]; ring
              rw [h1]
              exact ((P1xP1 C).affineChart j).add_mem
                (((P1xP1 C).affineChart j).mul_mem ha.1 hb.2)
                (((P1xP1 C).affineChart j).mul_mem hb.1 ha.2)⟩
            one_mem' := ⟨((P1xP1 C).affineChart j).one_mem, by simp [((P1xP1 C).affineChart j).zero_mem]⟩
            add_mem' := fun {a b} ha hb => ⟨((P1xP1 C).affineChart j).add_mem ha.1 hb.1, by
              rw [map_add, mul_add]; exact ((P1xP1 C).affineChart j).add_mem ha.2 hb.2⟩
            zero_mem' := ⟨((P1xP1 C).affineChart j).zero_mem, by simp [((P1xP1 C).affineChart j).zero_mem]⟩
            algebraMap_mem' := fun r => ⟨((P1xP1 C).affineChart j).algebraMap_mem r, by
              simp [((P1xP1 C).affineChart j).zero_mem]⟩ }
        have hle : (P1xP1 C).affineChart j ≤ M := by
          unfold ProjModel.affineChart
          refine Algebra.adjoin_le ?_
          rintro _ ⟨i, rfl⟩
          exact ⟨Algebra.subset_adjoin ⟨i, rfl⟩, hgen i⟩
        intro a; exact (hle a.2).2
      obtain ⟨hp, _, _, hD_loc⟩ := D.eq_locSubalgebra_of_le j hAj
      set p := (maximalIdeal D.1).comap (Subalgebra.inclusion hAj).toRingHom
      have : p.IsPrime := hp
      intro x hx
      have hx_loc : x ∈ locSubalgebra ((P1xP1 C).affineChart j) p := hD_loc ▸ hx
      obtain ⟨a, t, ht, rfl⟩ := hx_loc
      have ht0 : t.1 ≠ 0 := fun h0 => ht (by have : t = 0 := Subtype.ext h0; rw [this]; exact p.zero_mem)
      let da : (P1xP1 C).affineChart j := ⟨c * D_op a.1, hA a⟩
      let dt : (P1xP1 C).affineChart j := ⟨c * D_op t.1, hA t⟩
      have hres : c * D_op (a.1 / t.1) ∈ locSubalgebra ((P1xP1 C).affineChart j) p := by
        refine ⟨da * t - a * dt, t * t, Ideal.IsPrime.mul_notMem ‹p.IsPrime› ht ht, ?_⟩
        rw [D_op.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        change c * ((t.1)⁻¹ ^ 2 * (t.1 * D_op a.1 - a.1 * D_op t.1)) =
          (da.1 * t.1 - a.1 * dt.1) / (t.1 * t.1)
        dsimp only [da, dt]; field_simp [ht0]
      exact hD_loc.symm ▸ hres
    have h1 := hpres (derX C (K0Field C)) cX hXgen u.1 (hPD u.2)
    have h2 := hpres (derZ C (K0Field C)) cZ hZgen v.1 (hPD v.2)
    have h3 := hpres (derZ C (K0Field C)) cZ hZgen u.1 (hPD u.2)
    have h4 := hpres (derX C (K0Field C)) cX hXgen v.1 (hPD v.2)
    have hmem : cX * cZ * jac (C := C) u.1 v.1 ∈ D.1 := by
      have heq : cX * cZ * jac (C := C) u.1 v.1 =
          (cX * derX C (K0Field C) u.1) * (cZ * derZ C (K0Field C) v.1) -
          (cZ * derZ C (K0Field C) u.1) * (cX * derX C (K0Field C) v.1) := by unfold jac; ring
      rw [heq]; exact D.1.sub_mem (D.1.mul_mem h1 h2) (D.1.mul_mem h3 h4)
    have hjac_ne0 := (jac_params_ne_zero_and_div_mem (P1xP1 C) P hmax).1
    have hnn := (dvrOrd_nonneg_iff D.1 (mul_ne_zero (mul_ne_zero hcX hcZ) hjac_ne0)).mpr hmem
    change 0 ≤ (P1xP1 C).ordVal D (cX * cZ * jac (C := C) u.1 v.1) at hnn
    rw [ordVal_mul (P1xP1 C) D (mul_ne_zero hcX hcZ) hjac_ne0, ordVal_mul (P1xP1 C) D hcX hcZ] at hnn
    exact hnn
  have hX_der : derX C (K0Field C) (K0Field.X0 C) = 1 := derX_X0
  have hX_derZ : derZ C (K0Field C) (K0Field.X0 C) = 0 := derZ_X0
  have hz_derX : derX C (K0Field C) (K0Field.z0 C) = 0 := derX_z0
  have hz_der : derZ C (K0Field C) (K0Field.z0 C) = 1 := derZ_z0
  have hc0 : (P1xP1 C).coords 0 = 1 := rfl
  have hc1 : (P1xP1 C).coords 1 = K0Field.X0 C := rfl
  have hc2 : (P1xP1 C).coords 2 = K0Field.z0 C := rfl
  have hc3 : (P1xP1 C).coords 3 = K0Field.X0 C * K0Field.z0 C := rfl
  have hgen_mem : ∀ (j i : Fin 4), (P1xP1 C).coords i / (P1xP1 C).coords j ∈ (P1xP1 C).affineChart j :=
    fun j i => Algebra.subset_adjoin ⟨i, rfl⟩
  by_cases hX : 0 ≤ (P1xP1 C).ordVal D (K0Field.X0 C)
  · have hXin := hX_sign.1 hX
    by_cases hz : 0 ≤ (P1xP1 C).ordVal D (K0Field.z0 C)
    · have hzin := hz_sign.1 hz
      have hAj : (P1xP1 C).affineChart 0 ≤ D.1 := by
        unfold ProjModel.affineChart
        refine Algebra.adjoin_le ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · change (P1xP1 C).coords 0 / (P1xP1 C).coords 0 ∈ D.1; rw [hc0, div_one]; exact D.1.one_mem
        · change (P1xP1 C).coords 1 / (P1xP1 C).coords 0 ∈ D.1; rw [hc1, hc0, div_one]; exact hXin
        · change (P1xP1 C).coords 2 / (P1xP1 C).coords 0 ∈ D.1; rw [hc2, hc0, div_one]; exact hzin
        · change (P1xP1 C).coords 3 / (P1xP1 C).coords 0 ∈ D.1; rw [hc3, hc0, div_one]; exact D.1.mul_mem hXin hzin
      have hb := hbound 0 hAj 1 1 one_ne_zero one_ne_zero
        (fun i => by
          fin_cases i
          · change 1 * derX C (K0Field C) ((P1xP1 C).coords 0 / (P1xP1 C).coords 0) ∈ _
            rw [hc0, div_one, Derivation.map_one_eq_zero, mul_zero]; exact ((P1xP1 C).affineChart 0).zero_mem
          · change 1 * derX C (K0Field C) ((P1xP1 C).coords 1 / (P1xP1 C).coords 0) ∈ _
            rw [hc1, hc0, div_one, hX_der, mul_one]; exact ((P1xP1 C).affineChart 0).one_mem
          · change 1 * derX C (K0Field C) ((P1xP1 C).coords 2 / (P1xP1 C).coords 0) ∈ _
            rw [hc2, hc0, div_one, hz_derX, mul_zero]; exact ((P1xP1 C).affineChart 0).zero_mem
          · change 1 * derX C (K0Field C) ((P1xP1 C).coords 3 / (P1xP1 C).coords 0) ∈ _
            rw [hc3, hc0, div_one, one_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hX_der, hz_derX,
              mul_zero, mul_one, zero_add]
            rw [show K0Field.z0 C = (P1xP1 C).coords 2 / (P1xP1 C).coords 0 by rw [hc2, hc0, div_one]]
            exact hgen_mem 0 2)
        (fun i => by
          fin_cases i
          · change 1 * derZ C (K0Field C) ((P1xP1 C).coords 0 / (P1xP1 C).coords 0) ∈ _
            rw [hc0, div_one, Derivation.map_one_eq_zero, mul_zero]; exact ((P1xP1 C).affineChart 0).zero_mem
          · change 1 * derZ C (K0Field C) ((P1xP1 C).coords 1 / (P1xP1 C).coords 0) ∈ _
            rw [hc1, hc0, div_one, hX_derZ, mul_zero]; exact ((P1xP1 C).affineChart 0).zero_mem
          · change 1 * derZ C (K0Field C) ((P1xP1 C).coords 2 / (P1xP1 C).coords 0) ∈ _
            rw [hc2, hc0, div_one, hz_der, mul_one]; exact ((P1xP1 C).affineChart 0).one_mem
          · change 1 * derZ C (K0Field C) ((P1xP1 C).coords 3 / (P1xP1 C).coords 0) ∈ _
            rw [hc3, hc0, div_one, one_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hX_derZ, hz_der,
              mul_zero, mul_one, add_zero]
            rw [show K0Field.X0 C = (P1xP1 C).coords 1 / (P1xP1 C).coords 0 by rw [hc1, hc0, div_one]]
            exact hgen_mem 0 1)
      rw [ordVal_one] at hb
      have hmX : max 0 (- (P1xP1 C).ordVal D (K0Field.X0 C)) = 0 := max_eq_left (by omega)
      have hmz : max 0 (- (P1xP1 C).ordVal D (K0Field.z0 C)) = 0 := max_eq_left (by omega)
      change - (P1xP1 C).ordVal D (jac (C := C) u.1 v.1) +
        2 * max 0 (- (P1xP1 C).ordVal D (K0Field.X0 C)) +
        2 * max 0 (- (P1xP1 C).ordVal D (K0Field.z0 C)) ≤ 0
      rw [hmX, hmz]; omega
    · have hzinv := hz_sign.2 hz
      have hAj : (P1xP1 C).affineChart 2 ≤ D.1 := by
        unfold ProjModel.affineChart
        refine Algebra.adjoin_le ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · change (P1xP1 C).coords 0 / (P1xP1 C).coords 2 ∈ D.1; rw [hc0, hc2, one_div]; exact hzinv
        · change (P1xP1 C).coords 1 / (P1xP1 C).coords 2 ∈ D.1; rw [hc1, hc2, div_eq_mul_inv]; exact D.1.mul_mem hXin hzinv
        · change (P1xP1 C).coords 2 / (P1xP1 C).coords 2 ∈ D.1; rw [hc2, div_self hz0]; exact D.1.one_mem
        · change (P1xP1 C).coords 3 / (P1xP1 C).coords 2 ∈ D.1; rw [hc3, hc2, mul_div_cancel_right₀ _ hz0]; exact hXin
      have hb := hbound 2 hAj 1 (K0Field.z0 C ^ 2) one_ne_zero (pow_ne_zero 2 hz0)
        (fun i => by
          fin_cases i
          · change 1 * derX C (K0Field C) ((P1xP1 C).coords 0 / (P1xP1 C).coords 2) ∈ _
            rw [hc0, hc2, Derivation.leibniz_div, Derivation.map_one_eq_zero, hz_derX]
            simp
          · change 1 * derX C (K0Field C) ((P1xP1 C).coords 1 / (P1xP1 C).coords 2) ∈ _
            rw [hc1, hc2, one_mul, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, hX_der, hz_derX]
            have heq : (K0Field.z0 C)⁻¹ ^ 2 * (K0Field.z0 C * 1 - K0Field.X0 C * 0) =
                (P1xP1 C).coords 0 / (P1xP1 C).coords 2 := by rw [hc0, hc2]; field_simp [hz0]; ring
            rw [heq]; exact hgen_mem 2 0
          · change 1 * derX C (K0Field C) ((P1xP1 C).coords 2 / (P1xP1 C).coords 2) ∈ _
            rw [hc2, div_self hz0, Derivation.map_one_eq_zero, mul_zero]; exact ((P1xP1 C).affineChart 2).zero_mem
          · change 1 * derX C (K0Field C) ((P1xP1 C).coords 3 / (P1xP1 C).coords 2) ∈ _
            rw [hc3, hc2, mul_div_cancel_right₀ _ hz0, hX_der, mul_one]; exact ((P1xP1 C).affineChart 2).one_mem)
        (fun i => by
          fin_cases i
          · change K0Field.z0 C ^ 2 * derZ C (K0Field C) ((P1xP1 C).coords 0 / (P1xP1 C).coords 2) ∈ _
            rw [hc0, hc2, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul,
              Derivation.map_one_eq_zero, hz_der]
            have heq : K0Field.z0 C ^ 2 * ((K0Field.z0 C)⁻¹ ^ 2 * (K0Field.z0 C * 0 - 1 * 1)) = -1 := by
              field_simp [hz0]; ring
            rw [heq]; exact ((P1xP1 C).affineChart 2).neg_mem ((P1xP1 C).affineChart 2).one_mem
          · change K0Field.z0 C ^ 2 * derZ C (K0Field C) ((P1xP1 C).coords 1 / (P1xP1 C).coords 2) ∈ _
            rw [hc1, hc2, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, hX_derZ, hz_der]
            have heq : K0Field.z0 C ^ 2 * ((K0Field.z0 C)⁻¹ ^ 2 * (K0Field.z0 C * 0 - K0Field.X0 C * 1)) =
                - ((P1xP1 C).coords 3 / (P1xP1 C).coords 2) := by rw [hc3, hc2]; field_simp [hz0]; ring
            rw [heq]; exact ((P1xP1 C).affineChart 2).neg_mem (hgen_mem 2 3)
          · change K0Field.z0 C ^ 2 * derZ C (K0Field C) ((P1xP1 C).coords 2 / (P1xP1 C).coords 2) ∈ _
            rw [hc2, div_self hz0, Derivation.map_one_eq_zero, mul_zero]; exact ((P1xP1 C).affineChart 2).zero_mem
          · change K0Field.z0 C ^ 2 * derZ C (K0Field C) ((P1xP1 C).coords 3 / (P1xP1 C).coords 2) ∈ _
            rw [hc3, hc2, mul_div_cancel_right₀ _ hz0, hX_derZ, mul_zero]; exact ((P1xP1 C).affineChart 2).zero_mem)
      rw [ordVal_one, ordVal_pow (P1xP1 C) D hz0 2] at hb
      have hmX : max 0 (- (P1xP1 C).ordVal D (K0Field.X0 C)) = 0 := max_eq_left (by omega)
      have hmz : max 0 (- (P1xP1 C).ordVal D (K0Field.z0 C)) = - (P1xP1 C).ordVal D (K0Field.z0 C) := max_eq_right (by omega)
      change - (P1xP1 C).ordVal D (jac (C := C) u.1 v.1) +
        2 * max 0 (- (P1xP1 C).ordVal D (K0Field.X0 C)) +
        2 * max 0 (- (P1xP1 C).ordVal D (K0Field.z0 C)) ≤ 0
      rw [hmX, hmz]; omega
  · have hXinv := hX_sign.2 hX
    by_cases hz : 0 ≤ (P1xP1 C).ordVal D (K0Field.z0 C)
    · have hzin := hz_sign.1 hz
      have hAj : (P1xP1 C).affineChart 1 ≤ D.1 := by
        unfold ProjModel.affineChart
        refine Algebra.adjoin_le ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · change (P1xP1 C).coords 0 / (P1xP1 C).coords 1 ∈ D.1; rw [hc0, hc1, one_div]; exact hXinv
        · change (P1xP1 C).coords 1 / (P1xP1 C).coords 1 ∈ D.1; rw [hc1, div_self hX0]; exact D.1.one_mem
        · change (P1xP1 C).coords 2 / (P1xP1 C).coords 1 ∈ D.1; rw [hc2, hc1, div_eq_mul_inv]; exact D.1.mul_mem hzin hXinv
        · change (P1xP1 C).coords 3 / (P1xP1 C).coords 1 ∈ D.1; rw [hc3, hc1, mul_div_cancel_left₀ _ hX0]; exact hzin
      have hb := hbound 1 hAj (K0Field.X0 C ^ 2) 1 (pow_ne_zero 2 hX0) one_ne_zero
        (fun i => by
          fin_cases i
          · change K0Field.X0 C ^ 2 * derX C (K0Field C) ((P1xP1 C).coords 0 / (P1xP1 C).coords 1) ∈ _
            rw [hc0, hc1, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul,
              Derivation.map_one_eq_zero, hX_der]
            have heq : K0Field.X0 C ^ 2 * ((K0Field.X0 C)⁻¹ ^ 2 * (K0Field.X0 C * 0 - 1 * 1)) = -1 := by
              field_simp [hX0]; ring
            rw [heq]; exact ((P1xP1 C).affineChart 1).neg_mem ((P1xP1 C).affineChart 1).one_mem
          · change K0Field.X0 C ^ 2 * derX C (K0Field C) ((P1xP1 C).coords 1 / (P1xP1 C).coords 1) ∈ _
            rw [hc1, div_self hX0, Derivation.map_one_eq_zero, mul_zero]; exact ((P1xP1 C).affineChart 1).zero_mem
          · change K0Field.X0 C ^ 2 * derX C (K0Field C) ((P1xP1 C).coords 2 / (P1xP1 C).coords 1) ∈ _
            rw [hc2, hc1, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, hz_derX, hX_der]
            have heq : K0Field.X0 C ^ 2 * ((K0Field.X0 C)⁻¹ ^ 2 * (K0Field.X0 C * 0 - K0Field.z0 C * 1)) =
                - ((P1xP1 C).coords 3 / (P1xP1 C).coords 1) := by rw [hc3, hc1]; field_simp [hX0]; ring
            rw [heq]; exact ((P1xP1 C).affineChart 1).neg_mem (hgen_mem 1 3)
          · change K0Field.X0 C ^ 2 * derX C (K0Field C) ((P1xP1 C).coords 3 / (P1xP1 C).coords 1) ∈ _
            rw [hc3, hc1, mul_div_cancel_left₀ _ hX0, hz_derX, mul_zero]; exact ((P1xP1 C).affineChart 1).zero_mem)
        (fun i => by
          fin_cases i
          · change 1 * derZ C (K0Field C) ((P1xP1 C).coords 0 / (P1xP1 C).coords 1) ∈ _
            rw [hc0, hc1, Derivation.leibniz_div, Derivation.map_one_eq_zero, hX_derZ]
            simp
          · change 1 * derZ C (K0Field C) ((P1xP1 C).coords 1 / (P1xP1 C).coords 1) ∈ _
            rw [hc1, div_self hX0, Derivation.map_one_eq_zero, mul_zero]; exact ((P1xP1 C).affineChart 1).zero_mem
          · change 1 * derZ C (K0Field C) ((P1xP1 C).coords 2 / (P1xP1 C).coords 1) ∈ _
            rw [hc2, hc1, one_mul, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, hz_der, hX_derZ]
            have heq : (K0Field.X0 C)⁻¹ ^ 2 * (K0Field.X0 C * 1 - K0Field.z0 C * 0) =
                (P1xP1 C).coords 0 / (P1xP1 C).coords 1 := by rw [hc0, hc1]; field_simp [hX0]; ring
            rw [heq]; exact hgen_mem 1 0
          · change 1 * derZ C (K0Field C) ((P1xP1 C).coords 3 / (P1xP1 C).coords 1) ∈ _
            rw [hc3, hc1, mul_div_cancel_left₀ _ hX0, hz_der, mul_one]; exact ((P1xP1 C).affineChart 1).one_mem)
      rw [ordVal_one, ordVal_pow (P1xP1 C) D hX0 2] at hb
      have hmX : max 0 (- (P1xP1 C).ordVal D (K0Field.X0 C)) = - (P1xP1 C).ordVal D (K0Field.X0 C) := max_eq_right (by omega)
      have hmz : max 0 (- (P1xP1 C).ordVal D (K0Field.z0 C)) = 0 := max_eq_left (by omega)
      change - (P1xP1 C).ordVal D (jac (C := C) u.1 v.1) +
        2 * max 0 (- (P1xP1 C).ordVal D (K0Field.X0 C)) +
        2 * max 0 (- (P1xP1 C).ordVal D (K0Field.z0 C)) ≤ 0
      rw [hmX, hmz]; omega
    · have hzinv := hz_sign.2 hz
      have hAj : (P1xP1 C).affineChart 3 ≤ D.1 := by
        unfold ProjModel.affineChart
        refine Algebra.adjoin_le ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · change (P1xP1 C).coords 0 / (P1xP1 C).coords 3 ∈ D.1
          rw [hc0, hc3, show (1 : K0Field C) / (K0Field.X0 C * K0Field.z0 C) = (K0Field.X0 C)⁻¹ * (K0Field.z0 C)⁻¹ by
            field_simp [hX0, hz0]]
          exact D.1.mul_mem hXinv hzinv
        · change (P1xP1 C).coords 1 / (P1xP1 C).coords 3 ∈ D.1
          rw [hc1, hc3, show K0Field.X0 C / (K0Field.X0 C * K0Field.z0 C) = (K0Field.z0 C)⁻¹ by field_simp [hX0, hz0]]
          exact hzinv
        · change (P1xP1 C).coords 2 / (P1xP1 C).coords 3 ∈ D.1
          rw [hc2, hc3, show K0Field.z0 C / (K0Field.X0 C * K0Field.z0 C) = (K0Field.X0 C)⁻¹ by field_simp [hX0, hz0]]
          exact hXinv
        · change (P1xP1 C).coords 3 / (P1xP1 C).coords 3 ∈ D.1
          rw [hc3, div_self (mul_ne_zero hX0 hz0)]; exact D.1.one_mem
      have hb := hbound 3 hAj (K0Field.X0 C ^ 2) (K0Field.z0 C ^ 2) (pow_ne_zero 2 hX0) (pow_ne_zero 2 hz0)
        (fun i => by
          fin_cases i
          · change K0Field.X0 C ^ 2 * derX C (K0Field C) ((P1xP1 C).coords 0 / (P1xP1 C).coords 3) ∈ _
            rw [hc0, hc3, show (1 : K0Field C) / (K0Field.X0 C * K0Field.z0 C) = (K0Field.X0 C)⁻¹ * (K0Field.z0 C)⁻¹ by
              field_simp [hX0, hz0], Derivation.leibniz, smul_eq_mul, smul_eq_mul,
              Derivation.leibniz_inv, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, hX_der, hz_derX]
            have heq2 : K0Field.X0 C ^ 2 * ((K0Field.X0 C)⁻¹ * (-((K0Field.z0 C)⁻¹ ^ 2) * 0) +
                (K0Field.z0 C)⁻¹ * (-((K0Field.X0 C)⁻¹ ^ 2) * 1)) =
                - ((P1xP1 C).coords 1 / (P1xP1 C).coords 3) := by rw [hc1, hc3]; field_simp [hX0, hz0]; ring
            rw [heq2]; exact ((P1xP1 C).affineChart 3).neg_mem (hgen_mem 3 1)
          · change K0Field.X0 C ^ 2 * derX C (K0Field C) ((P1xP1 C).coords 1 / (P1xP1 C).coords 3) ∈ _
            rw [hc1, hc3, show K0Field.X0 C / (K0Field.X0 C * K0Field.z0 C) = (K0Field.z0 C)⁻¹ by field_simp [hX0, hz0],
              Derivation.leibniz_inv, hz_derX]
            simp
          · change K0Field.X0 C ^ 2 * derX C (K0Field C) ((P1xP1 C).coords 2 / (P1xP1 C).coords 3) ∈ _
            rw [hc2, hc3, show K0Field.z0 C / (K0Field.X0 C * K0Field.z0 C) = (K0Field.X0 C)⁻¹ by field_simp [hX0, hz0],
              Derivation.leibniz_inv, smul_eq_mul, hX_der]
            have heq2 : K0Field.X0 C ^ 2 * (-((K0Field.X0 C)⁻¹ ^ 2) * 1) = -1 := by field_simp [hX0]
            rw [heq2]; exact ((P1xP1 C).affineChart 3).neg_mem ((P1xP1 C).affineChart 3).one_mem
          · change K0Field.X0 C ^ 2 * derX C (K0Field C) ((P1xP1 C).coords 3 / (P1xP1 C).coords 3) ∈ _
            rw [hc3, div_self (mul_ne_zero hX0 hz0), Derivation.map_one_eq_zero, mul_zero]
            exact ((P1xP1 C).affineChart 3).zero_mem)
        (fun i => by
          fin_cases i
          · change K0Field.z0 C ^ 2 * derZ C (K0Field C) ((P1xP1 C).coords 0 / (P1xP1 C).coords 3) ∈ _
            rw [hc0, hc3, show (1 : K0Field C) / (K0Field.X0 C * K0Field.z0 C) = (K0Field.X0 C)⁻¹ * (K0Field.z0 C)⁻¹ by
              field_simp [hX0, hz0], Derivation.leibniz, smul_eq_mul, smul_eq_mul,
              Derivation.leibniz_inv, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, hX_derZ, hz_der]
            have heq2 : K0Field.z0 C ^ 2 * ((K0Field.X0 C)⁻¹ * (-((K0Field.z0 C)⁻¹ ^ 2) * 1) +
                (K0Field.z0 C)⁻¹ * (-((K0Field.X0 C)⁻¹ ^ 2) * 0)) =
                - ((P1xP1 C).coords 2 / (P1xP1 C).coords 3) := by rw [hc2, hc3]; field_simp [hX0, hz0]; ring
            rw [heq2]; exact ((P1xP1 C).affineChart 3).neg_mem (hgen_mem 3 2)
          · change K0Field.z0 C ^ 2 * derZ C (K0Field C) ((P1xP1 C).coords 1 / (P1xP1 C).coords 3) ∈ _
            rw [hc1, hc3, show K0Field.X0 C / (K0Field.X0 C * K0Field.z0 C) = (K0Field.z0 C)⁻¹ by field_simp [hX0, hz0],
              Derivation.leibniz_inv, smul_eq_mul, hz_der]
            have heq2 : K0Field.z0 C ^ 2 * (-((K0Field.z0 C)⁻¹ ^ 2) * 1) = -1 := by field_simp [hz0]
            rw [heq2]; exact ((P1xP1 C).affineChart 3).neg_mem ((P1xP1 C).affineChart 3).one_mem
          · change K0Field.z0 C ^ 2 * derZ C (K0Field C) ((P1xP1 C).coords 2 / (P1xP1 C).coords 3) ∈ _
            rw [hc2, hc3, show K0Field.z0 C / (K0Field.X0 C * K0Field.z0 C) = (K0Field.X0 C)⁻¹ by field_simp [hX0, hz0],
              Derivation.leibniz_inv, hX_derZ]
            simp
          · change K0Field.z0 C ^ 2 * derZ C (K0Field C) ((P1xP1 C).coords 3 / (P1xP1 C).coords 3) ∈ _
            rw [hc3, div_self (mul_ne_zero hX0 hz0), Derivation.map_one_eq_zero, mul_zero]
            exact ((P1xP1 C).affineChart 3).zero_mem)
      rw [ordVal_pow (P1xP1 C) D hX0 2, ordVal_pow (P1xP1 C) D hz0 2] at hb
      have hmX : max 0 (- (P1xP1 C).ordVal D (K0Field.X0 C)) = - (P1xP1 C).ordVal D (K0Field.X0 C) := max_eq_right (by omega)
      have hmz : max 0 (- (P1xP1 C).ordVal D (K0Field.z0 C)) = - (P1xP1 C).ordVal D (K0Field.z0 C) := max_eq_right (by omega)
      change - (P1xP1 C).ordVal D (jac (C := C) u.1 v.1) +
        2 * max 0 (- (P1xP1 C).ordVal D (K0Field.X0 C)) +
        2 * max 0 (- (P1xP1 C).ordVal D (K0Field.z0 C)) ≤ 0
      rw [hmX, hmz]; omega

-- Pulling back a divisor under `blowupPoint S P` preserves coefficients on strict transforms.
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
  [Algebra.IsSeparable (K0Field C) K] in
lemma pullbackDiv_apply_strictTransform [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (E : S.Div) (D : S.toProjModel.PrimeDiv) :
    pullbackDiv (blowupPoint S P) S E
      (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D) = E D := by
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let Ds := strictTransform S' S hdom
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E₁ E₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single D₀ n =>
    rw [show Finsupp.single D₀ n = n • Finsupp.single D₀ 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_smul, Finsupp.smul_apply, Finsupp.smul_apply, blowupPoint_pullback_prime S P D₀,
      Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S P D), smul_zero, add_zero]
    by_cases hEq : D = D₀
    · subst hEq; simp
    · rw [Finsupp.single_eq_of_ne (fun h => hEq (strictTransform_injective S' S hdom h)),
        Finsupp.single_eq_of_ne hEq]

/-- **Canonical Divisor under Point Blowup (`K_{Bl_P(S)} = π^* K_S + E`)**! -/
theorem canonicalDiv_blowupPoint [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    canonicalDiv (blowupPoint S P) =
      pullbackDiv (blowupPoint S P) S (canonicalDiv S) + Finsupp.single (excDiv S P) 1 := by
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let Ds := strictTransform S' S hdom
  let E := excDiv S P
  ext D'
  rw [Finsupp.add_apply]
  by_cases hD'E : D' = E
  · subst hD'E
    rw [Finsupp.single_eq_same]
    obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
    have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rw [hmax, Set.pair_comm]
    have ⟨hv0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax'
    have hv0K : v.1 ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
    have hjac_ne0 := (jac_params_ne_zero_and_div_mem S P hmax).1
    let g : K := (jac (C := C) u.1 v.1)⁻¹
    have hg0 : g ≠ 0 := inv_ne_zero hjac_ne0
    let K_away : S.Div := canonicalDiv S - S.principalDiv g
    have haway_not : ∀ D ∈ K_away.support, ¬ P.onDiv D := by
      intro D hD hPD
      apply Finsupp.mem_support_iff.mp hD
      dsimp only [K_away]
      rw [Finsupp.sub_apply, S.principalDiv_apply hg0, ordVal_inv S D hjac_ne0,
        canonicalDiv_eq_neg_ordVal_jac S hPD hmax, sub_self]
    have hpull_away : pullbackDiv S' S K_away E = 0 := by
      have hsum : K_away = ∑ D ∈ K_away.support, (K_away D) • Finsupp.single D 1 := by
        conv_lhs => rw [← Finsupp.sum_single K_away]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hsum_apply : ∀ (s : Finset S.toProjModel.PrimeDiv) (f : S.toProjModel.PrimeDiv → S'.Div),
          (∑ D ∈ s, f D) E = ∑ D ∈ s, f D E := fun s f => by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp
      rw [hsum, map_sum, hsum_apply]
      refine Finset.sum_eq_zero fun D hD => ?_
      rw [map_smul, Finsupp.smul_apply, pullbackDiv_single_of_not_onDiv S P (haway_not D hD),
        Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S P D).symm, smul_zero]
    have hpull_E : pullbackDiv S' S (canonicalDiv S) E = - S'.ordVal E (jac (C := C) u.1 v.1) := by
      have hsplit : canonicalDiv S = S.principalDiv g + K_away := by dsimp only [K_away]; abel
      rw [hsplit, map_add, Finsupp.add_apply, hpull_away, add_zero, pullbackDiv_principalDiv S' S g,
        S'.principalDiv_apply hg0, ordVal_inv S' E hjac_ne0]
    obtain ⟨P₀, hP₀_le, ht_in, hP₀_E, hmax₀⟩ := excDiv_exists_closedPt_params S P hmax
    rw [canonicalDiv_eq_neg_ordVal_jac S' hP₀_E hmax₀, hpull_E]
    change - S'.ordVal E (jac (C := C) v.1 (u.1 / v.1)) = - S'.ordVal E (jac (C := C) u.1 v.1) + 1
    rw [jac_blowup_right u.1 v.1 hv0K, ordVal_div S' E (neg_ne_zero.mpr hjac_ne0) hv0K,
      ordVal_neg, ordVal_excDiv_eq_multAt S P hv0]
    have hv_mult : multAt P.1 v = 1 := by
      have hv_in : v ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hv_not2 : v ∉ maximalIdeal P.1 ^ 2 := by
        intro hv2
        have hsf : (maximalIdeal P.1).spanFinrank = 2 := by
          have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := P.1)
          rw [IsSmoothLocal2D.ringKrullDim_eq_two (R := P.1)] at h
          exact_mod_cast h
        have hle_m : maximalIdeal P.1 ≤ Ideal.span ({u} : Set P.1) ⊔ maximalIdeal P.1 ^ 2 := by
          conv_lhs => rw [hmax]
          rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
          exact ⟨Ideal.mem_sup_left (Ideal.subset_span rfl), Ideal.mem_sup_right hv2⟩
        have heq_u : maximalIdeal P.1 = Ideal.span ({u} : Set P.1) := by
          have hle_u : Ideal.span ({u} : Set P.1) ≤ maximalIdeal P.1 :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)))
          have htop : (maximalIdeal P.1 : Submodule P.1 P.1) ≤
              Ideal.span ({u} : Set P.1) ⊔ maximalIdeal P.1 • (maximalIdeal P.1 : Submodule P.1 P.1) := by
            rwa [smul_eq_mul, ← sq]
          have hfg : (maximalIdeal P.1).FG := IsNoetherian.noetherian _
          have hle2 := Submodule.le_of_le_smul_of_le_jacobson hfg (IsLocalRing.ringJacobson_eq_maximalIdeal P.1).ge htop
          exact le_antisymm hle2 hle_u
        have hsf1 : (maximalIdeal P.1).spanFinrank ≤ 1 := by
          rw [heq_u]
          calc (Ideal.span ({u} : Set P.1)).spanFinrank
              ≤ ({u} : Set P.1).ncard := Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton u)
            _ = 1 := Set.ncard_singleton u
        omega
      have hge1 : 1 ≤ multAt P.1 v := (le_multAt_iff hv0 1).mpr (by simpa using hv_in)
      have hlt2 : multAt P.1 v < 2 := by
        by_contra hge2; push Not at hge2
        exact hv_not2 ((le_multAt_iff hv0 2).mp hge2)
      omega
    rw [hv_mult, Nat.cast_one]
    ring
  · rw [Finsupp.single_eq_of_ne hD'E, add_zero]
    obtain ⟨D, rfl⟩ := exists_strictTransform_preimage_of_ne_excDiv S P hD'E
    rw [pullbackDiv_apply_strictTransform S P (canonicalDiv S) D]
    exact canonicalCoeff_congr_subalg (strictTransform_val S' S hdom D)

/-- **Blowup Adjunction Drop**:
`(K_S + C) · C = (K_{Bl_P(S)} + C̃) · C̃ + m (m - 1)` where `m = mult_P(C)`! -/
theorem blowup_adjunction_drop [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (D : S.toProjModel.PrimeDiv) :
    let S' := blowupPoint S P
    let Ds := strictTransform S' S (blowupPoint_dominates S P)
    let m : ℤ := (multAt P.1 (localEq S P D) : ℤ)
    inter S (canonicalDiv S + Finsupp.single D 1) (Finsupp.single D 1) =
      inter S' (canonicalDiv S' + Finsupp.single (Ds D) 1) (Finsupp.single (Ds D) 1) +
        m * (m - 1) := by
  dsimp only
  let S' := blowupPoint S P
  let hdom := blowupPoint_dominates S P
  let Ds := strictTransform S' S hdom
  let E := excDiv S P
  let m : ℤ := (multAt P.1 (localEq S P D) : ℤ)
  have hDs : Finsupp.single (Ds D) 1 = pullbackDiv S' S (Finsupp.single D 1) - m • Finsupp.single E 1 := by
    rw [blowupPoint_pullback_prime S P D]; abel
  rw [canonicalDiv_blowupPoint S P, hDs]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [inter_pullback S P, inter_pullback S P, inter_pullback_excDiv S P, inter_pullback_excDiv S P,
    inter_comm S' (Finsupp.single E 1) (pullbackDiv S' S (Finsupp.single D 1)),
    inter_pullback_excDiv S P, inter_excDiv_self S P]
  ring

/-- **Exceptional Divisor Adjunction**: `(K_{Bl_P(S)} + E) · E = -2`! -/
theorem excDiv_adjunction [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    inter (blowupPoint S P)
      (canonicalDiv (blowupPoint S P) + Finsupp.single (excDiv S P) 1)
      (Finsupp.single (excDiv S P) 1) = -2 := by
  rw [canonicalDiv_blowupPoint S P]
  simp only [map_add, LinearMap.add_apply, inter_pullback_excDiv S P, inter_excDiv_self S P]
  ring

end SurfaceCanonicalTheorems

end SurfaceCanonical7000
