import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import ProximityPrize.SubmissionLower.IsolatedJet22JSpec
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.CurveRRConst7000
import ProximityPrize.SubmissionLower.CurveFiberDeg7000
import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.TameJung7000
import ProximityPrize.SubmissionLower.Bezoutian3Cap7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Zero Vertical Different (`G = 0`) Regime for Theorem 22.J (`ZeroVertDiff7000.lean`)

Proves the `G = 0` (`deg_{z-fiber}(diffDiv) = 0`) case of Theorem 22.J for ALL tame degrees
`1 ≤ d < p7000` (including `d > 1`, where `K = F'(X)` for a finite separable function field
`F' / L(z)` of degree `d` over the algebraically closed field `L`):

1. **Constant-Field Rationalization (`ratFuncConstZEquivFX`):**
   When `G = deg_{RatFunc L}(diffDiv (RatFunc L) (FiberZ L K)) = 0`,
   `CurveRRConst7000.finrank_constFiber_eq_one_of_deg_diffDiv_eq_zero` gives `[K : F'(X)] = 1`,
   yielding a ring isomorphism `φ : RatFunc F' ≃+* FiberX L K` mapping `RatFunc.X ↦ X` and
   `RatFunc.C (algebraMap (RatFunc L) F' RatFunc.X) ↦ z`.
2. **Gauss Valuation & Place Classification (`gaussPlace`, `deg_gaussPlace_eq_one`):**
   Every place `w : Place L F'` induces a Gauss valuation `gaussValFX w` on `FiberX L K` matching a
   unique place `v_w : Place (RatFunc L) (FiberX L K)` of degree `1`; conversely, every place of
   `FiberX L K` nontrivial on `F'` equals `v_w` for a unique `w : Place L F'`.
3. **Coprime Representation & Per-Node Dichotomy (`zero_vert_diff_node_dichotomy`):**
   Writing `φ⁻¹ Y = P / Q` with `IsCoprime P Q` in `F'[X]` and `m(w) = min (ord_w P) (ord_w Q)`
   gives `deg_{FiberX}(poleDivElem Y) = -deg_{F'}(m) =: D₀`, and for every `(x₀, w₀) ∈ L × L`
   either `#{γ ∈ Γ_C | s_γ(x₀) = w₀} ≤ D₀` or `#{γ ∈ Γ_C | s_γ(x₀) ≠ w₀} ≤ D₀`.
4. **Combinatorial Double Counting (`card_le_scaled_deg_poleDiv3Cap_of_G_eq_zero`):**
   Double-counting agreeing/disagreeing pairs on the `2^18 = 262144` KoalaBear evaluation nodes
   with agreement `≥ 179332` and degree `≤ 134424` forces `Γ_C.card < 7 * a ≤ (49 / 5) * a`.
-/

namespace ZeroVertDiff7000

noncomputable section

open scoped BigOperators Classical Polynomial
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 CurveFiberDeg7000 SurfaceInter7000 TameJung7000
open Bezoutian3Cap7000 Koala7000.IsolatedJet22J

/-! ## Section 1: Generic `G = 0` Structure, Gauss Places & Per-Node Dichotomy -/

section ZeroVertDiffStructure

variable {L K : Type*} [Field L] [IsAlgClosed L] [Field K] [Algebra L K]
  [Algebra (K0Field L) K] [IsScalarTower L (K0Field L) K]
  [FiniteDimensional (K0Field L) K] [Algebra.IsSeparable (K0Field L) K]

/-- Diamond-free wrapper around `constField (RatFunc L) (FiberZ L K)` equipping it with the
exact `CurveRR7000` 1D function-field algebra tower over `L` (with `RatFunc.X` mapping to `z`). -/
def ConstZField (L K : Type*) [Field L] [Field K] [Algebra L K] [Algebra (K0Field L) K] : Type _ :=
  constField (RatFunc L) (FiberZ L K)

namespace ConstZField

variable (L K : Type*) [Field L] [Field K] [Algebra L K] [Algebra (K0Field L) K]

instance instField : Field (ConstZField L K) :=
  inferInstanceAs (Field (constField (RatFunc L) (FiberZ L K)))

instance instAlgebraRatFunc : Algebra (RatFunc L) (ConstZField L K) :=
  inferInstanceAs (Algebra (RatFunc L) (constField (RatFunc L) (FiberZ L K)))

instance instAlgebraL : Algebra L (ConstZField L K) :=
  ((algebraMap (RatFunc L) (ConstZField L K)).comp (algebraMap L (RatFunc L))).toAlgebra

instance instIsScalarTowerLRatFunc : IsScalarTower L (RatFunc L) (ConstZField L K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instAlgebraPoly : Algebra L[X] (ConstZField L K) :=
  ((algebraMap (RatFunc L) (ConstZField L K)).comp (algebraMap L[X] (RatFunc L))).toAlgebra

instance instIsScalarTowerPolyRatFunc : IsScalarTower L[X] (RatFunc L) (ConstZField L K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instIsScalarTowerLPoly : IsScalarTower L L[X] (ConstZField L K) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap (RatFunc L) (ConstZField L K) (algebraMap L (RatFunc L) c) =
      algebraMap (RatFunc L) (ConstZField L K) (algebraMap L[X] (RatFunc L) (algebraMap L L[X] c))
    rw [← IsScalarTower.algebraMap_apply L L[X] (RatFunc L)]

instance instAlgebraInfty : Algebra (InftyRing L) (ConstZField L K) :=
  ((algebraMap (RatFunc L) (ConstZField L K)).comp (algebraMap (InftyRing L) (RatFunc L))).toAlgebra

instance instIsScalarTowerInftyRatFunc : IsScalarTower (InftyRing L) (RatFunc L) (ConstZField L K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instIsScalarTowerLInfty : IsScalarTower L (InftyRing L) (ConstZField L K) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap (RatFunc L) (ConstZField L K) (algebraMap L (RatFunc L) c) =
      algebraMap (RatFunc L) (ConstZField L K) (algebraMap (InftyRing L) (RatFunc L) (algebraMap L (InftyRing L) c))
    rw [← IsScalarTower.algebraMap_apply L (InftyRing L) (RatFunc L)]

/-- Ring equivalence between `ConstZField L K` and `constField (RatFunc L) (FiberZ L K)`. -/
def toRaw : ConstZField L K ≃+* constField (RatFunc L) (FiberZ L K) :=
  RingEquiv.refl _

instance instFiniteDimensional [FiniteDimensional (K0Field L) K] :
    FiniteDimensional (RatFunc L) (ConstZField L K) :=
  ConstFiber.finiteDimensional_constField (RatFunc L) (FiberZ L K)

lemma finrank_le_K0 [FiniteDimensional (K0Field L) K] [Algebra.IsSeparable (K0Field L) K] :
    Module.finrank (RatFunc L) (ConstZField L K) ≤ Module.finrank (K0Field L) K := by
  have hmul := ConstFiber.finrank_constField_mul_constFiber (RatFunc L) (FiberZ L K)
  have hpos : 1 ≤ Module.finrank (RatFunc (constField (RatFunc L) (FiberZ L K)))
      (ConstFiber (RatFunc L) (FiberZ L K)) := Module.finrank_pos
  have hfz : Module.finrank (RatFunc (RatFunc L)) (FiberZ L K) = Module.finrank (K0Field L) K := by
    change Module.finrank (K0Field L) (SwapK L K) = Module.finrank (K0Field L) K
    exact (SwapK.finrank_eq L K).2
  change Module.finrank (RatFunc L) (constField (RatFunc L) (FiberZ L K)) ≤ _
  nlinarith

lemma isSeparable_of_tame [FiniteDimensional (K0Field L) K] [Algebra.IsSeparable (K0Field L) K]
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L) :
    Algebra.IsSeparable (RatFunc L) (ConstZField L K) := by
  have hchar : ringChar (RatFunc L) = ringChar L := FiberX.ringChar_ratFunc L
  refine TameJung7000.isSeparable_of_finrank_lt_char ?_
  rw [hchar]
  rcases htame with h0 | hlt
  · exact Or.inl h0
  · exact Or.inr (lt_of_le_of_lt (finrank_le_K0 L K) hlt)

end ConstZField

/-- Helper: identity ring isomorphism `FiberZ L K ≃+* FiberX L K`. -/
private def fiberZEquivFX : FiberZ L K ≃+* FiberX L K :=
  RingEquiv.refl K

/-- When `G = deg_{z-fiber}(diffDiv) = 0` under tame degree, `ratFuncConstToK` induces a ring
isomorphism `φ : RatFunc (ConstZField L K) ≃+* FiberX L K`! -/
private def ratFuncConstZEquivFX
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0) :
    RatFunc (ConstZField L K) ≃+* FiberX L K := by
  have htameZ : ringChar (RatFunc L) = 0 ∨
      Module.finrank (RatFunc (RatFunc L)) (FiberZ L K) < ringChar (RatFunc L) := by
    rw [FiberX.ringChar_ratFunc L]
    change ringChar L = 0 ∨ Module.finrank (K0Field L) (SwapK L K) < ringChar L
    rwa [(SwapK.finrank_eq L K).2]
  have hfin1 : Module.finrank (RatFunc (constField (RatFunc L) (FiberZ L K)))
      (ConstFiber (RatFunc L) (FiberZ L K)) = 1 :=
    ConstFiber.finrank_constFiber_eq_one_of_deg_diffDiv_eq_zero (RatFunc L) (FiberZ L K) htameZ hG0
  let f : RatFunc (ConstZField L K) →+* FiberX L K :=
    (fiberZEquivFX (L := L) (K := K)).toRingHom.comp
      (ratFuncConstToK (RatFunc L) (FiberZ L K)).toRingHom
  have hf_inj : Function.Injective f := f.injective
  have hf_surj : Function.Surjective f := by
    intro y
    let ψ := Algebra.linearMap (RatFunc (constField (RatFunc L) (FiberZ L K)))
      (ConstFiber (RatFunc L) (FiberZ L K))
    have hψ_inj : Function.Injective ψ :=
      (algebraMap (RatFunc (constField (RatFunc L) (FiberZ L K)))
        (ConstFiber (RatFunc L) (FiberZ L K))).injective
    have hψ_surj : Function.Surjective ψ := by
      have h := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.ker_eq_bot.mpr hψ_inj, finrank_bot, add_zero, Module.finrank_self] at h
      have htop : LinearMap.range ψ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [h, hfin1])
      exact LinearMap.range_eq_top.mp htop
    obtain ⟨r, hr⟩ := hψ_surj (y : ConstFiber (RatFunc L) (FiberZ L K))
    exact ⟨r, hr⟩
  exact RingEquiv.ofBijective f ⟨hf_inj, hf_surj⟩

omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma ratFuncConstZEquivFX_X
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0) :
    ratFuncConstZEquivFX htame hG0 RatFunc.X =
      algebraMap (RatFunc L) (FiberX L K) (RatFunc.X : RatFunc L) := by
  change (ratFuncConstToK (RatFunc L) (FiberZ L K) RatFunc.X : K) =
    algebraMap (K0Field L) K (K0Field.X0 L)
  rw [ratFuncConstToK_X]
  change algebraMap (K0Field L) (SwapK L K) (K0Field.z0 L) = algebraMap (K0Field L) K (K0Field.X0 L)
  exact SwapK.algebraMap_z0 L K

omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma ratFuncConstZEquivFX_C_ratFunc
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (r : RatFunc L) :
    ratFuncConstZEquivFX htame hG0 (RatFunc.C (algebraMap (RatFunc L) (ConstZField L K) r)) =
      algebraMap (RatFunc L) (FiberZ L K) r := by
  change (ratFuncConstToK (RatFunc L) (FiberZ L K)
    (algebraMap (constField (RatFunc L) (FiberZ L K))
      (RatFunc (constField (RatFunc L) (FiberZ L K)))
      (algebraMap (RatFunc L) (constField (RatFunc L) (FiberZ L K)) r)) : K) = _
  rw [(ratFuncConstToK (RatFunc L) (FiberZ L K)).commutes]
  rfl

omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma ratFuncConstZEquivFX_C_z
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0) :
    ratFuncConstZEquivFX htame hG0
        (RatFunc.C (algebraMap (RatFunc L) (ConstZField L K) (RatFunc.X : RatFunc L))) =
      algebraMap (RatFunc (RatFunc L)) (FiberX L K) (RatFunc.X : RatFunc (RatFunc L)) := by
  rw [ratFuncConstZEquivFX_C_ratFunc]
  change algebraMap (K0Field L) (SwapK L K) (K0Field.X0 L) = algebraMap (K0Field L) K (K0Field.z0 L)
  exact SwapK.algebraMap_X0 L K

omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma ratFuncConstZEquivFX_C_L
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (c : L) :
    ratFuncConstZEquivFX htame hG0 (RatFunc.C (algebraMap L (ConstZField L K) c)) =
      algebraMap (RatFunc L) (FiberX L K) (RatFunc.C c) := by
  have h1 : algebraMap L (ConstZField L K) c =
      algebraMap (RatFunc L) (ConstZField L K) (RatFunc.C c) := rfl
  rw [h1, ratFuncConstZEquivFX_C_ratFunc]
  change algebraMap (K0Field L) (SwapK L K) (algebraMap L (K0Field L) c) =
    algebraMap (K0Field L) K (algebraMap L (K0Field L) c)
  change algebraMap (K0Field L) K ((swapK0 L) (algebraMap L (K0Field L) c)) = _
  rw [(swapK0 L).commutes c]

omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma ratFuncConstZEquivFX_mapPoly_L
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (p : L[X]) :
    ratFuncConstZEquivFX htame hG0
        (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
          (p.map (algebraMap L (ConstZField L K)))) =
      algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) p) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.map_add, map_add, hf, hg]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
      map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      ratFuncConstZEquivFX_C_L, ratFuncConstZEquivFX_X]

/-! ### Elementary `WithZero (Multiplicative ℤ)` & Valuation Sum Helpers -/

private lemma val_sum_le_sup {R ι : Type*} [Ring R]
    (v : Valuation R (WithZero (Multiplicative ℤ))) (s : Finset ι) (f : ι → R) :
    v (∑ i ∈ s, f i) ≤ s.sup fun i => v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (v.map_add _ _).trans (max_le_max le_rfl ih)

private lemma withZero_inv_gt_one_of_lt_one {a : WithZero (Multiplicative ℤ)}
    (ha0 : a ≠ 0) (ha : a < 1) : 1 < a⁻¹ := by
  rw [← WithZero.exp_log ha0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  rw [← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

private lemma withZero_div_le_one_iff {a b : WithZero (Multiplicative ℤ)} (hb0 : b ≠ 0) :
    a / b ≤ 1 ↔ a ≤ b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · rw [← WithZero.exp_log ha0, ← WithZero.exp_log hb0, div_eq_mul_inv,
      ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_zero,
      WithZero.exp_le_exp, WithZero.exp_le_exp]
    omega

private lemma withZero_div_lt_one_iff {a b : WithZero (Multiplicative ℤ)} (hb0 : b ≠ 0) :
    a / b < 1 ↔ a < b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [WithZero.pos_iff_ne_zero.mpr hb0]
  · rw [← WithZero.exp_log ha0, ← WithZero.exp_log hb0, div_eq_mul_inv,
      ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_zero,
      WithZero.exp_lt_exp, WithZero.exp_lt_exp]
    omega

private lemma withZero_mul_lt_mul_of_lt_of_le {a b c d : WithZero (Multiplicative ℤ)}
    (hab : a < b) (hcd : c ≤ d) (hd0 : d ≠ 0) : a * c < b * d := by
  have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt bot_le hab)
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact mul_pos (WithZero.pos_iff_ne_zero.mpr hb0) (WithZero.pos_iff_ne_zero.mpr hd0)
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [mul_zero]; exact mul_pos (WithZero.pos_iff_ne_zero.mpr hb0) (WithZero.pos_iff_ne_zero.mpr hd0)
  rw [← WithZero.exp_log ha0, ← WithZero.exp_log hb0, WithZero.exp_lt_exp] at hab
  rw [← WithZero.exp_log hc0, ← WithZero.exp_log hd0, WithZero.exp_le_exp] at hcd
  rw [← WithZero.exp_log ha0, ← WithZero.exp_log hb0, ← WithZero.exp_log hc0, ← WithZero.exp_log hd0,
    ← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_lt_exp]
  omega

private lemma ratFunc_C_ne_zero {E : Type*} [Field E] {c : E} (hc : c ≠ 0) :
    (RatFunc.C c : RatFunc E) ≠ 0 := by
  rw [← RatFunc.algebraMap_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective E[X] (RatFunc E))).mpr
    (Polynomial.C_ne_zero.mpr hc)

/-! ### Gauss Valuation on `F'[X]` and `RatFunc F'` -/

section GaussValuation

variable {F' : Type*} [Field F'] [Algebra L F']
  [Algebra (RatFunc L) F'] [IsScalarTower L (RatFunc L) F']
  [Algebra L[X] F'] [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F']
  [Algebra (InftyRing L) F'] [IsScalarTower (InftyRing L) (RatFunc L) F']
  [IsScalarTower L (InftyRing L) F']
  [FiniteDimensional (RatFunc L) F'] [Algebra.IsSeparable (RatFunc L) F']

/-- Gauss valuation of a polynomial `f : Polynomial F'` at a place `w : Place L F'`:
`max_j |f_j|_w ∈ WithZero (Multiplicative ℤ)`. -/
def gaussVal (w : Place L F') (f : Polynomial F') : WithZero (Multiplicative ℤ) :=
  f.support.sup fun j => Place.val L F' w (f.coeff j)

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_zero (w : Place L F') : gaussVal w 0 = 0 := by
  simp [gaussVal]

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma coeff_le_gaussVal (w : Place L F') (f : Polynomial F') (j : ℕ) :
    Place.val L F' w (f.coeff j) ≤ gaussVal w f := by
  by_cases hj : j ∈ f.support
  · exact Finset.le_sup (f := fun i => Place.val L F' w (f.coeff i)) hj
  · rw [Polynomial.notMem_support_iff.mp hj, map_zero]; exact bot_le

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_le_iff (w : Place L F') (f : Polynomial F') (γ : WithZero (Multiplicative ℤ)) :
    gaussVal w f ≤ γ ↔ ∀ j : ℕ, Place.val L F' w (f.coeff j) ≤ γ := by
  constructor
  · intro h j; exact le_trans (coeff_le_gaussVal w f j) h
  · intro h; exact Finset.sup_le fun j _ => h j

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_eq_zero_iff (w : Place L F') (f : Polynomial F') :
    gaussVal w f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext j
    have hle : Place.val L F' w (f.coeff j) ≤ 0 := h ▸ coeff_le_gaussVal w f j
    exact (Valuation.zero_iff _).mp (le_antisymm hle bot_le)
  · rintro rfl; exact gaussVal_zero w

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_C (w : Place L F') (c : F') :
    gaussVal w (Polynomial.C c) = Place.val L F' w c := by
  apply le_antisymm
  · rw [gaussVal_le_iff]
    intro j
    rw [Polynomial.coeff_C]
    split_ifs with h
    · exact le_rfl
    · rw [map_zero]; exact bot_le
  · simpa using coeff_le_gaussVal w (Polynomial.C c) 0

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_one (w : Place L F') : gaussVal w 1 = 1 := by
  rw [← Polynomial.C_1, gaussVal_C, map_one]

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_add_le (w : Place L F') (f g : Polynomial F') :
    gaussVal w (f + g) ≤ max (gaussVal w f) (gaussVal w g) := by
  rw [gaussVal_le_iff]
  intro j
  rw [Polynomial.coeff_add]
  exact (Valuation.map_add (Place.val L F' w) _ _).trans
    (max_le_max (coeff_le_gaussVal w f j) (coeff_le_gaussVal w g j))

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_neg (w : Place L F') (f : Polynomial F') :
    gaussVal w (-f) = gaussVal w f := by
  apply le_antisymm <;> (rw [gaussVal_le_iff]; intro j)
  · rw [Polynomial.coeff_neg, Valuation.map_neg]; exact coeff_le_gaussVal w f j
  · have h := coeff_le_gaussVal w (-f) j
    rwa [Polynomial.coeff_neg, Valuation.map_neg] at h

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_sub_le (w : Place L F') (f g : Polynomial F') :
    gaussVal w (f - g) ≤ max (gaussVal w f) (gaussVal w g) := by
  rw [sub_eq_add_neg, ← gaussVal_neg w g]; exact gaussVal_add_le w f (-g)

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma gaussVal_exists_min_argmax (w : Place L F') {f : Polynomial F'} (hf : f ≠ 0) :
    ∃ i₀ : ℕ, Place.val L F' w (f.coeff i₀) = gaussVal w f ∧
      ∀ i < i₀, Place.val L F' w (f.coeff i) < gaussVal w f := by
  have hne : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup f.support hne
    (fun j => Place.val L F' w (f.coeff j))
  have hex : ∃ n : ℕ, Place.val L F' w (f.coeff n) = gaussVal w f := ⟨j₀, hj₀_eq.symm⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_⟩
  exact lt_of_le_of_ne (coeff_le_gaussVal w f i) (Nat.find_min hex hi)

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
/-- **Gauss's Lemma**: `gaussVal w (f * g) = gaussVal w f * gaussVal w g`! -/
private lemma gaussVal_mul (w : Place L F') (f g : Polynomial F') :
    gaussVal w (f * g) = gaussVal w f * gaussVal w g := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp [gaussVal_zero]
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [gaussVal_zero]
  apply le_antisymm
  · rw [gaussVal_le_iff]
    intro k
    rw [Polynomial.coeff_mul]
    refine (val_sum_le_sup (Place.val L F' w) _ _).trans ?_
    refine Finset.sup_le fun ab _ => ?_
    rw [map_mul]
    exact mul_le_mul' (coeff_le_gaussVal w f ab.1) (coeff_le_gaussVal w g ab.2)
  · obtain ⟨i₀, hi₀_eq, hi₀_min⟩ := gaussVal_exists_min_argmax w hf0
    obtain ⟨j₀, hj₀_eq, hj₀_min⟩ := gaussVal_exists_min_argmax w hg0
    let S := Finset.antidiagonal (i₀ + j₀)
    have hmem : (i₀, j₀) ∈ S := Finset.mem_antidiagonal.mpr rfl
    have hsplit : (f * g).coeff (i₀ + j₀) =
        f.coeff i₀ * g.coeff j₀ + ∑ ab ∈ S.erase (i₀, j₀), f.coeff ab.1 * g.coeff ab.2 := by
      rw [Polynomial.coeff_mul, Finset.add_sum_erase S (fun ab => f.coeff ab.1 * g.coeff ab.2) hmem]
    have hmain_pos : 0 < Place.val L F' w (f.coeff i₀ * g.coeff j₀) := by
      rw [map_mul, hi₀_eq, hj₀_eq]
      exact mul_pos (WithZero.pos_iff_ne_zero.mpr (mt (gaussVal_eq_zero_iff w f).mp hf0))
        (WithZero.pos_iff_ne_zero.mpr (mt (gaussVal_eq_zero_iff w g).mp hg0))
    have hrest_lt : Place.val L F' w (∑ ab ∈ S.erase (i₀, j₀), f.coeff ab.1 * g.coeff ab.2) <
        Place.val L F' w (f.coeff i₀ * g.coeff j₀) := by
      refine lt_of_le_of_lt (val_sum_le_sup (Place.val L F' w) _ _) ?_
      rw [Finset.sup_lt_iff hmain_pos]
      intro ab hab
      obtain ⟨hne, hsum⟩ := Finset.mem_erase.mp hab
      rw [Finset.mem_antidiagonal] at hsum
      rw [map_mul, map_mul, hi₀_eq, hj₀_eq]
      have hgt : ab.1 < i₀ ∨ ab.2 < j₀ := by
        by_contra hnot; push Not at hnot
        exact hne (Prod.ext (by omega) (by omega))
      rcases hgt with hlt | hlt
      · exact withZero_mul_lt_mul_of_lt_of_le (hi₀_min ab.1 hlt) (coeff_le_gaussVal w g ab.2)
          (mt (gaussVal_eq_zero_iff w g).mp hg0)
      · rw [mul_comm (Place.val L F' w (f.coeff ab.1)), mul_comm (gaussVal w f)]
        exact withZero_mul_lt_mul_of_lt_of_le (hj₀_min ab.2 hlt) (coeff_le_gaussVal w f ab.1)
          (mt (gaussVal_eq_zero_iff w f).mp hf0)
    have hcoeff_eq : Place.val L F' w ((f * g).coeff (i₀ + j₀)) = gaussVal w f * gaussVal w g := by
      rw [hsplit, Valuation.map_add_of_distinct_val (Place.val L F' w) (ne_of_gt hrest_lt),
        max_eq_left (le_of_lt hrest_lt), map_mul, hi₀_eq, hj₀_eq]
    rw [← hcoeff_eq]
    exact coeff_le_gaussVal w (f * g) (i₀ + j₀)

/-- Gauss valuation on `Polynomial F'`. -/
def gaussValuationPoly (w : Place L F') : Valuation (Polynomial F') (WithZero (Multiplicative ℤ)) where
  toFun := gaussVal w
  map_zero' := gaussVal_zero w
  map_one' := gaussVal_one w
  map_mul' := gaussVal_mul w
  map_add_le_max' := gaussVal_add_le w

/-- Gauss valuation extended to `RatFunc F'`. -/
def gaussValuationRatFunc (w : Place L F') : Valuation (RatFunc F') (WithZero (Multiplicative ℤ)) :=
  (gaussValuationPoly w).extendToLocalization
    (fun s hs => by
      change gaussVal w s ≠ 0
      exact mt (gaussVal_eq_zero_iff w s).mp (nonZeroDivisors.ne_zero hs))
    (RatFunc F')

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma gaussValuationRatFunc_algebraMap (w : Place L F') (f : Polynomial F') :
    gaussValuationRatFunc w (algebraMap (Polynomial F') (RatFunc F') f) = gaussVal w f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ f

omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
  [IsScalarTower L L[X] F'] [IsScalarTower L (InftyRing L) F'] in
private lemma gaussValuationRatFunc_C (w : Place L F') (c : F') :
    gaussValuationRatFunc w (RatFunc.C c) = Place.val L F' w c := by
  rw [← RatFunc.algebraMap_C, gaussValuationRatFunc_algebraMap, gaussVal_C]

omit [IsAlgClosed L] in
private lemma gaussVal_map_L (w : Place L F') {p : L[X]} (hp : p ≠ 0) :
    gaussVal w (p.map (algebraMap L F')) = 1 := by
  apply le_antisymm
  · rw [gaussVal_le_iff]
    intro j
    rw [Polynomial.coeff_map]
    rcases eq_or_ne (p.coeff j) 0 with h0 | hne
    · rw [h0, map_zero, map_zero]; exact bot_le
    · rw [Place.val_algebraMap_F L F' w hne]
  · obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hp
    have hcoeff_ne : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hle := coeff_le_gaussVal w (p.map (algebraMap L F')) j
    rwa [Polynomial.coeff_map, Place.val_algebraMap_F L F' w hcoeff_ne] at hle

omit [IsAlgClosed L] in
private lemma gaussVal_eval_L_le (w : Place L F') (f : Polynomial F') (x₀ : L) :
    Place.val L F' w (f.eval (algebraMap L F' x₀)) ≤ gaussVal w f := by
  rw [Polynomial.eval_eq_sum_range]
  refine (val_sum_le_sup (Place.val L F' w) _ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  rw [map_mul, map_pow]
  have hx_le : Place.val L F' w (algebraMap L F' x₀) ≤ 1 := by
    rcases eq_or_ne x₀ 0 with rfl | hx0
    · rw [map_zero, map_zero]; exact bot_le
    · rw [Place.val_algebraMap_F L F' w hx0]
  have hpow_le : Place.val L F' w (algebraMap L F' x₀) ^ j ≤ 1 := pow_le_one' hx_le j
  exact (mul_le_mul' (coeff_le_gaussVal w f j) hpow_le).trans (by rw [mul_one])

/-- Since `L` is algebraically closed, every element `c ∈ F'` with `|c|_w ≤ 1` has a constant
residue `a ∈ L` with `|c - a|_w < 1`. -/
private lemma exists_L_sub_lt_one (w : Place L F') {c : F'} (hc : Place.val L F' w c ≤ 1) :
    ∃ a : L, Place.val L F' w (c - algebraMap L F' a) < 1 := by
  cases w with
  | inl v =>
    have hdeg1 : Place.deg L F' (Sum.inl v) = 1 := Place.deg_eq_one_of_isAlgClosed L F' (Sum.inl v)
    have : v.asIdeal.IsMaximal := v.isMaximal
    let : Field (O_fin L F' ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : FiniteDimensional L (O_fin L F' ⧸ v.asIdeal) := Place.finiteDimensional_residue L F' (Sum.inl v)
    have hsurj : Function.Surjective (algebraMap L (O_fin L F' ⧸ v.asIdeal)) := by
      have h := LinearMap.finrank_range_add_finrank_ker (Algebra.linearMap L (O_fin L F' ⧸ v.asIdeal))
      rw [LinearMap.ker_eq_bot.mpr (algebraMap L _).injective, finrank_bot, add_zero, Module.finrank_self] at h
      have htop : LinearMap.range (Algebra.linearMap L (O_fin L F' ⧸ v.asIdeal)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by change _ = Place.deg L F' (Sum.inl v); rw [h, hdeg1])
      exact LinearMap.range_eq_top.mp htop
    obtain ⟨num, den, hden_not, hc_eq⟩ := TameJung7000.dedekind_local_quotient_surj v hc
    have hden_q0 : Ideal.Quotient.mk v.asIdeal den ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hden_not
    obtain ⟨a, ha⟩ := hsurj (Ideal.Quotient.mk v.asIdeal num / Ideal.Quotient.mk v.asIdeal den)
    refine ⟨a, ?_⟩
    have hmul_eq : Ideal.Quotient.mk v.asIdeal (num - algebraMap L (O_fin L F') a * den) = 0 := by
      rw [map_sub, map_mul]
      have ha' : Ideal.Quotient.mk v.asIdeal (algebraMap L (O_fin L F') a) =
          Ideal.Quotient.mk v.asIdeal num / Ideal.Quotient.mk v.asIdeal den := ha
      rw [ha', div_mul_cancel₀ _ hden_q0, sub_self]
    have hmem : num - algebraMap L (O_fin L F') a * den ∈ v.asIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp hmul_eq
    have hden0 : algebraMap (O_fin L F') F' den ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (O_fin L F') F')).mpr
        (fun h0 => hden_not (by rw [h0]; exact v.asIdeal.zero_mem))
    have hden_val : v.valuation F' (algebraMap (O_fin L F') F' den) = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      apply le_antisymm (v.intValuation_le_one den)
      by_contra hlt; push Not at hlt
      exact hden_not ((v.intValuation_lt_one_iff_mem den).mp hlt)
    have hrew : c - algebraMap L F' a =
        algebraMap (O_fin L F') F' (num - algebraMap L (O_fin L F') a * den) /
          algebraMap (O_fin L F') F' den := by
      rw [hc_eq, map_sub, map_mul, ← IsScalarTower.algebraMap_apply L (O_fin L F') F']
      field_simp [hden0]
    change v.valuation F' (c - algebraMap L F' a) < 1
    rw [hrew, map_div₀, hden_val, div_one, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact hmem
  | inr v =>
    have hdeg1 : Place.deg L F' (Sum.inr v) = 1 := Place.deg_eq_one_of_isAlgClosed L F' (Sum.inr v)
    have : v.asIdeal.IsMaximal := v.isMaximal
    let : Field (O_inf L F' ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : FiniteDimensional L (O_inf L F' ⧸ v.asIdeal) := Place.finiteDimensional_residue L F' (Sum.inr v)
    have hsurj : Function.Surjective (algebraMap L (O_inf L F' ⧸ v.asIdeal)) := by
      have h := LinearMap.finrank_range_add_finrank_ker (Algebra.linearMap L (O_inf L F' ⧸ v.asIdeal))
      rw [LinearMap.ker_eq_bot.mpr (algebraMap L _).injective, finrank_bot, add_zero, Module.finrank_self] at h
      have htop : LinearMap.range (Algebra.linearMap L (O_inf L F' ⧸ v.asIdeal)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by change _ = Place.deg L F' (Sum.inr v); rw [h, hdeg1])
      exact LinearMap.range_eq_top.mp htop
    obtain ⟨num, den, hden_not, hc_eq⟩ := TameJung7000.dedekind_local_quotient_surj v hc
    have hden_q0 : Ideal.Quotient.mk v.asIdeal den ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hden_not
    obtain ⟨a, ha⟩ := hsurj (Ideal.Quotient.mk v.asIdeal num / Ideal.Quotient.mk v.asIdeal den)
    refine ⟨a, ?_⟩
    have hmul_eq : Ideal.Quotient.mk v.asIdeal (num - algebraMap L (O_inf L F') a * den) = 0 := by
      rw [map_sub, map_mul]
      have ha' : Ideal.Quotient.mk v.asIdeal (algebraMap L (O_inf L F') a) =
          Ideal.Quotient.mk v.asIdeal num / Ideal.Quotient.mk v.asIdeal den := ha
      rw [ha', div_mul_cancel₀ _ hden_q0, sub_self]
    have hmem : num - algebraMap L (O_inf L F') a * den ∈ v.asIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp hmul_eq
    have hden0 : algebraMap (O_inf L F') F' den ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (O_inf L F') F')).mpr
        (fun h0 => hden_not (by rw [h0]; exact v.asIdeal.zero_mem))
    have hden_val : v.valuation F' (algebraMap (O_inf L F') F' den) = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      apply le_antisymm (v.intValuation_le_one den)
      by_contra hlt; push Not at hlt
      exact hden_not ((v.intValuation_lt_one_iff_mem den).mp hlt)
    have hrew : c - algebraMap L F' a =
        algebraMap (O_inf L F') F' (num - algebraMap L (O_inf L F') a * den) /
          algebraMap (O_inf L F') F' den := by
      rw [hc_eq, map_sub, map_mul, ← IsScalarTower.algebraMap_apply L (O_inf L F') F']
      field_simp [hden0]
    change v.valuation F' (c - algebraMap L F' a) < 1
    rw [hrew, map_div₀, hden_val, div_one, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact hmem

private lemma exists_poly_L_sub_gaussVal_lt_one (w : Place L F') {f : Polynomial F'}
    (hf : gaussVal w f ≤ 1) :
    ∃ p : L[X], gaussVal w (f - p.map (algebraMap L F')) < 1 := by
  have hcoeff : ∀ j : ℕ, ∃ a : L, Place.val L F' w (f.coeff j - algebraMap L F' a) < 1 := fun j =>
    exists_L_sub_lt_one w (le_trans (coeff_le_gaussVal w f j) hf)
  choose a ha using hcoeff
  let p : L[X] := ∑ j ∈ f.support, Polynomial.monomial j (a j)
  refine ⟨p, ?_⟩
  have hlt_all : ∀ j : ℕ, Place.val L F' w ((f - p.map (algebraMap L F')).coeff j) < 1 := fun j => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_map]
    by_cases hj : j ∈ f.support
    · have hpj : p.coeff j = a j := by
        dsimp only [p]
        rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single j]
        · simp [Polynomial.lcoeff_apply]
        · intro i _ hij; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hij]
        · intro hnot; exact absurd hj hnot
      rw [hpj]; exact ha j
    · have hpj : p.coeff j = 0 := by
        dsimp only [p]
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hij]
      rw [Polynomial.notMem_support_iff.mp hj, hpj, map_zero, sub_self, map_zero]
      exact zero_lt_one
  refine Finset.sup_lt_iff zero_lt_one |>.mpr fun j _ => hlt_all j

end GaussValuation

/-- Two `WithZero (Multiplicative ℤ)` valuations on a field with the same valuation subring that
both take the value `WithZero.exp (-1)` are equal everywhere. -/
private lemma valuation_eq_of_valuationSubring_eq_of_uniformizer {E : Type*} [Field E]
    (v₁ v₂ : Valuation E (WithZero (Multiplicative ℤ)))
    (hsub : v₁.valuationSubring = v₂.valuationSubring)
    {π₁ π₂ : E} (hπ₁ : v₁ π₁ = WithZero.exp (-1)) (hπ₂ : v₂ π₂ = WithZero.exp (-1)) :
    ∀ x : E, v₁ x = v₂ x := by
  have hle_iff : ∀ x : E, v₁ x ≤ 1 ↔ v₂ x ≤ 1 := fun x => by
    have := SetLike.ext_iff.mp hsub x
    simpa only [Valuation.mem_valuationSubring_iff] using this
  have hlt_iff : ∀ x : E, v₁ x < 1 ↔ v₂ x < 1 := fun x => by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · constructor
      · intro hlt
        have hle := (hle_iff x).mp (le_of_lt hlt)
        refine lt_of_le_of_ne hle fun heq => ?_
        have hinv : v₂ x⁻¹ ≤ 1 := by rw [map_inv₀, heq, inv_one]
        have hinv1 := (hle_iff x⁻¹).mpr hinv
        rw [map_inv₀] at hinv1
        have hgt := withZero_inv_gt_one_of_lt_one ((Valuation.ne_zero_iff v₁).mpr hx0) hlt
        exact not_lt_of_ge hinv1 hgt
      · intro hlt
        have hle := (hle_iff x).mpr (le_of_lt hlt)
        refine lt_of_le_of_ne hle fun heq => ?_
        have hinv : v₁ x⁻¹ ≤ 1 := by rw [map_inv₀, heq, inv_one]
        have hinv2 := (hle_iff x⁻¹).mp hinv
        rw [map_inv₀] at hinv2
        have hgt := withZero_inv_gt_one_of_lt_one ((Valuation.ne_zero_iff v₂).mpr hx0) hlt
        exact not_lt_of_ge hinv2 hgt
  have hlt_one_le_exp : ∀ {a : WithZero (Multiplicative ℤ)}, a < 1 → a ≤ WithZero.exp (-1) := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · exact bot_le
    · rw [← WithZero.exp_log ha0] at ha ⊢
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
      rw [WithZero.exp_le_exp]; omega
  have hπ₁0 : π₁ ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ₁; exact WithZero.zero_ne_coe hπ₁
  have hπ₂0 : π₂ ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ₂; exact WithZero.zero_ne_coe hπ₂
  have hv₂_π₁ : v₂ π₁ = WithZero.exp (-1) := by
    have hlt2 : v₂ π₁ < 1 := (hlt_iff π₁).mp (by rw [hπ₁, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hle1 : v₂ π₁ ≤ WithZero.exp (-1) := hlt_one_le_exp hlt2
    have hlt1 : v₁ π₂ < 1 := (hlt_iff π₂).mpr (by rw [hπ₂, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hle2 : v₁ π₂ ≤ WithZero.exp (-1) := hlt_one_le_exp hlt1
    have hdiv1 : v₁ (π₂ / π₁) ≤ 1 := by
      rw [map_div₀, hπ₁]
      exact (withZero_div_le_one_iff WithZero.coe_ne_zero).mpr hle2
    have hdiv2 : v₂ (π₂ / π₁) ≤ 1 := (hle_iff _).mp hdiv1
    rw [map_div₀, hπ₂, withZero_div_le_one_iff ((Valuation.ne_zero_iff v₂).mpr hπ₁0)] at hdiv2
    exact le_antisymm hle1 hdiv2
  intro x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hv₁x0 : v₁ x ≠ 0 := (Valuation.ne_zero_iff v₁).mpr hx0
    let n : ℤ := - WithZero.log (v₁ x)
    have hunit1 : v₁ (x * π₁ ^ (-n)) = 1 := by
      rw [map_mul, map_zpow₀, hπ₁, ← WithZero.exp_log hv₁x0, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      change WithZero.exp (WithZero.log (v₁ x) + (-n) * (-1)) = 1
      rw [show WithZero.log (v₁ x) + (-n) * (-1) = 0 by dsimp only [n]; ring, WithZero.exp_zero]
    have hunit2 : v₂ (x * π₁ ^ (-n)) = 1 := by
      apply le_antisymm
      · exact (hle_iff _).mp (le_of_eq hunit1)
      · have hinv : v₂ (x * π₁ ^ (-n))⁻¹ ≤ 1 := (hle_iff _).mp (by rw [map_inv₀, hunit1, inv_one])
        rw [map_inv₀] at hinv
        by_contra hlt; push Not at hlt
        have hgt := withZero_inv_gt_one_of_lt_one
          ((Valuation.ne_zero_iff v₂).mpr (mul_ne_zero hx0 (zpow_ne_zero _ hπ₁0))) hlt
        exact not_lt_of_ge hinv hgt
    rw [map_mul, map_zpow₀, hv₂_π₁, ← WithZero.exp_zsmul] at hunit2
    have hv₂_eq : v₂ x = WithZero.exp (-n) := by
      have hmul : v₂ x * WithZero.exp n = 1 := by
        change v₂ x * WithZero.exp ((-n) * (-1)) = 1 at hunit2
        rwa [show (-n) * (-1 : ℤ) = n by ring] at hunit2
      calc v₂ x = v₂ x * (WithZero.exp n * WithZero.exp (-n)) := by
            rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one]
        _ = (v₂ x * WithZero.exp n) * WithZero.exp (-n) := (mul_assoc _ _ _).symm
        _ = WithZero.exp (-n) := by rw [hmul, one_mul]
    rw [hv₂_eq, show -n = WithZero.log (v₁ x) by dsimp only [n]; ring, WithZero.exp_log hv₁x0]

section GaussPlaces

variable [Algebra.IsSeparable (RatFunc L) (ConstZField L K)]

private def gaussValFX
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (w : Place L (ConstZField L K)) : Valuation (FiberX L K) (WithZero (Multiplicative ℤ)) :=
  (gaussValuationRatFunc w).comap (ratFuncConstZEquivFX htame hG0).symm.toRingHom

omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma gaussValFX_map_L_poly
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (w : Place L (ConstZField L K)) (p : L[X]) (hp : p ≠ 0) :
    gaussValFX htame hG0 w (algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) p)) = 1 := by
  change gaussValuationRatFunc w ((ratFuncConstZEquivFX htame hG0).symm
    (algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) p))) = 1
  rw [← ratFuncConstZEquivFX_mapPoly_L htame hG0 p, (ratFuncConstZEquivFX htame hG0).symm_apply_apply,
    gaussValuationRatFunc_algebraMap, gaussVal_map_L w hp]

omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma gaussValFX_ratFunc_L
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (w : Place L (ConstZField L K)) (r : RatFunc L) (hr : r ≠ 0) :
    gaussValFX htame hG0 w (algebraMap (RatFunc L) (FiberX L K) r) = 1 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := L[X]) r
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hp0 : p ≠ 0 := fun h0 => hr (by rw [h0, map_zero, zero_div])
  rw [map_div₀, map_div₀, gaussValFX_map_L_poly htame hG0 w p hp0,
    gaussValFX_map_L_poly htame hG0 w q hq0, div_one]

omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma exists_unique_gaussPlace
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (w : Place L (ConstZField L K)) :
    ∃! v : Place (RatFunc L) (FiberX L K),
      (Place.val (RatFunc L) (FiberX L K) v).valuationSubring =
        (gaussValFX htame hG0 w).valuationSubring := by
  refine SurfaceInter7000.exists_unique_place_of_valuationSubring (C := RatFunc L) (L := FiberX L K)
    (gaussValFX htame hG0 w).valuationSubring (fun r => ?_) ?_
  · rw [Valuation.mem_valuationSubring_iff]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [map_zero, map_zero]; exact bot_le
    · rw [gaussValFX_ratFunc_L htame hG0 w r hr0]
  · obtain ⟨π, _, hπ_val⟩ := Place.exists_uniformizer L (ConstZField L K) w
    intro htop
    have hmem : ratFuncConstZEquivFX htame hG0 (RatFunc.C π⁻¹) ∈
        (gaussValFX htame hG0 w).valuationSubring := by rw [htop]; trivial
    rw [Valuation.mem_valuationSubring_iff] at hmem
    change gaussValuationRatFunc w ((ratFuncConstZEquivFX htame hG0).symm
      (ratFuncConstZEquivFX htame hG0 (RatFunc.C π⁻¹))) ≤ 1 at hmem
    rw [(ratFuncConstZEquivFX htame hG0).symm_apply_apply, gaussValuationRatFunc_C, map_inv₀,
      hπ_val, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at hmem
    omega

private def gaussPlace
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (w : Place L (ConstZField L K)) : Place (RatFunc L) (FiberX L K) :=
  (exists_unique_gaussPlace htame hG0 w).choose

omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma gaussPlace_subring
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (w : Place L (ConstZField L K)) :
    (Place.val (RatFunc L) (FiberX L K) (gaussPlace htame hG0 w)).valuationSubring =
      (gaussValFX htame hG0 w).valuationSubring :=
  (exists_unique_gaussPlace htame hG0 w).choose_spec.1

omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma gaussPlace_val
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (w : Place L (ConstZField L K)) (x : FiberX L K) :
    Place.val (RatFunc L) (FiberX L K) (gaussPlace htame hG0 w) x = gaussValFX htame hG0 w x := by
  obtain ⟨π₁, _, hπ₁⟩ := Place.exists_uniformizer (RatFunc L) (FiberX L K) (gaussPlace htame hG0 w)
  obtain ⟨π₂, _, hπ₂⟩ := Place.exists_uniformizer L (ConstZField L K) w
  have hπ₂' : gaussValFX htame hG0 w (ratFuncConstZEquivFX htame hG0 (RatFunc.C π₂)) = WithZero.exp (-1) := by
    change gaussValuationRatFunc w ((ratFuncConstZEquivFX htame hG0).symm
      (ratFuncConstZEquivFX htame hG0 (RatFunc.C π₂))) = WithZero.exp (-1)
    rw [(ratFuncConstZEquivFX htame hG0).symm_apply_apply, gaussValuationRatFunc_C, hπ₂]
  exact valuation_eq_of_valuationSubring_eq_of_uniformizer _ _ (gaussPlace_subring htame hG0 w) hπ₁ hπ₂' x

omit [IsAlgClosed L] [IsScalarTower L (K0Field L) K] in
private lemma gaussPlace_injective
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0) :
    Function.Injective (gaussPlace htame hG0) := fun w₁ w₂ h => by
  have hsub : (Place.val L (ConstZField L K) w₁).valuationSubring =
      (Place.val L (ConstZField L K) w₂).valuationSubring := by
    ext c
    simp only [Valuation.mem_valuationSubring_iff]
    have h1 := gaussPlace_val htame hG0 w₁ (ratFuncConstZEquivFX htame hG0 (RatFunc.C c))
    have h2 := gaussPlace_val htame hG0 w₂ (ratFuncConstZEquivFX htame hG0 (RatFunc.C c))
    rw [h] at h1
    have hEq := h1.symm.trans h2
    change gaussValuationRatFunc w₁ ((ratFuncConstZEquivFX htame hG0).symm
        (ratFuncConstZEquivFX htame hG0 (RatFunc.C c))) =
      gaussValuationRatFunc w₂ ((ratFuncConstZEquivFX htame hG0).symm
        (ratFuncConstZEquivFX htame hG0 (RatFunc.C c))) at hEq
    simp only [(ratFuncConstZEquivFX htame hG0).symm_apply_apply, gaussValuationRatFunc_C] at hEq
    rw [hEq]
  have huniq := SurfaceInter7000.exists_unique_place_of_valuationSubring (C := L) (L := ConstZField L K)
    (Place.val L (ConstZField L K) w₁).valuationSubring
    (fun a => by
      rw [Valuation.mem_valuationSubring_iff]
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [map_zero, map_zero]; exact bot_le
      · rw [Place.val_algebraMap_F L (ConstZField L K) w₁ ha0])
    (fun htop => by
      obtain ⟨π, _, hπ⟩ := Place.exists_uniformizer L (ConstZField L K) w₁
      have hmem : π⁻¹ ∈ (Place.val L (ConstZField L K) w₁).valuationSubring := by rw [htop]; trivial
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
        ← WithZero.exp_zero, WithZero.exp_le_exp] at hmem
      omega)
  exact huniq.unique rfl hsub.symm

omit [IsScalarTower L (K0Field L) K] in
private lemma gaussPlace_res_approx
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (w : Place L (ConstZField L K)) (x : FiberX L K) (hx : gaussValFX htame hG0 w x ≤ 1) :
    ∃ r : RatFunc L, gaussValFX htame hG0 w (x - algebraMap (RatFunc L) (FiberX L K) r) < 1 := by
  let φ := ratFuncConstZEquivFX htame hG0
  obtain ⟨f₀, g₀, hg₀_mem, hfg⟩ := IsFractionRing.div_surjective (A := Polynomial (ConstZField L K)) (φ.symm x)
  have hg₀_ne : g₀ ≠ 0 := nonZeroDivisors.ne_zero hg₀_mem
  obtain ⟨j₀, hj₀_eq, _⟩ := gaussVal_exists_min_argmax w hg₀_ne
  let c₀ : ConstZField L K := g₀.coeff j₀
  have hc₀_ne : c₀ ≠ 0 := fun h0 => by
    have : gaussVal w g₀ = 0 := by rw [← hj₀_eq, show g₀.coeff j₀ = 0 from h0, map_zero]
    exact hg₀_ne ((gaussVal_eq_zero_iff w g₀).mp this)
  let f₁ : Polynomial (ConstZField L K) := Polynomial.C c₀⁻¹ * f₀
  let g₁ : Polynomial (ConstZField L K) := Polynomial.C c₀⁻¹ * g₀
  have hg₁_val : gaussVal w g₁ = 1 := by
    dsimp only [g₁]
    rw [gaussVal_mul, gaussVal_C, map_inv₀, ← hj₀_eq,
      inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc₀_ne)]
  have hfg₁ : φ.symm x = algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) f₁ /
      algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) g₁ := by
    have hc₀R : algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (Polynomial.C c₀⁻¹) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Polynomial.C_ne_zero.mpr (inv_ne_zero hc₀_ne))
    have hg₀R : algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) g₀ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₀_ne
    change φ.symm x =
      algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (Polynomial.C c₀⁻¹ * f₀) /
        algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (Polynomial.C c₀⁻¹ * g₀)
    rw [map_mul, map_mul, mul_div_mul_left _ _ hc₀R, hfg]
  have hf₁_le : gaussVal w f₁ ≤ 1 := by
    have hx' : gaussValuationRatFunc w (φ.symm x) ≤ 1 := hx
    rw [hfg₁, map_div₀, gaussValuationRatFunc_algebraMap, gaussValuationRatFunc_algebraMap,
      hg₁_val, div_one] at hx'
    exact hx'
  obtain ⟨p, hp⟩ := exists_poly_L_sub_gaussVal_lt_one w hf₁_le
  obtain ⟨q, hq⟩ := exists_poly_L_sub_gaussVal_lt_one w (le_of_eq hg₁_val)
  have hq_ne : q ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero, sub_zero, hg₁_val] at hq; exact lt_irrefl 1 hq
  have hq_val : gaussVal w (q.map (algebraMap L (ConstZField L K))) = 1 := gaussVal_map_L w hq_ne
  have hp_le : gaussVal w (p.map (algebraMap L (ConstZField L K))) ≤ 1 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [Polynomial.map_zero, gaussVal_zero]; exact bot_le
    · rw [gaussVal_map_L w hp0]
  let r : RatFunc L := algebraMap L[X] (RatFunc L) p / algebraMap L[X] (RatFunc L) q
  refine ⟨r, ?_⟩
  change gaussValuationRatFunc w (φ.symm (x - algebraMap (RatFunc L) (FiberX L K) r)) < 1
  rw [map_sub]
  have hr_symm : φ.symm (algebraMap (RatFunc L) (FiberX L K) r) =
      algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (p.map (algebraMap L (ConstZField L K))) /
        algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (q.map (algebraMap L (ConstZField L K))) := by
    dsimp only [r]
    rw [map_div₀, map_div₀, ← ratFuncConstZEquivFX_mapPoly_L htame hG0 p,
      ← ratFuncConstZEquivFX_mapPoly_L htame hG0 q]
    change φ.symm (φ _) / φ.symm (φ _) = _
    rw [φ.symm_apply_apply, φ.symm_apply_apply]
  rw [hfg₁, hr_symm]
  have hg₁R : algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) g₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (fun h0 => by
      rw [h0, gaussVal_zero] at hg₁_val; exact zero_ne_one hg₁_val)
  have hqR : algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
      (q.map (algebraMap L (ConstZField L K))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (fun h0 => by
      rw [h0, gaussVal_zero] at hq_val; exact zero_ne_one hq_val)
  let ι := algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
  let pm := p.map (algebraMap L (ConstZField L K))
  let qm := q.map (algebraMap L (ConstZField L K))
  have hsub_eq : ι f₁ / ι g₁ - ι pm / ι qm =
      ι ((f₁ - pm) * qm - pm * (g₁ - qm)) / ι (g₁ * qm) := by
    have hnum : ι ((f₁ - pm) * qm - pm * (g₁ - qm)) =
        (ι f₁ - ι pm) * ι qm - ι pm * (ι g₁ - ι qm) := by
      rw [map_sub, map_mul, map_mul, map_sub, map_sub]
    have hden : ι (g₁ * qm) = ι g₁ * ι qm := map_mul ι g₁ qm
    have hg₁R' : ι g₁ ≠ 0 := hg₁R
    have hqR' : ι qm ≠ 0 := hqR
    rw [hnum, hden, div_sub_div _ _ hg₁R' hqR']
    congr 1; ring
  change gaussValuationRatFunc w (ι f₁ / ι g₁ - ι pm / ι qm) < 1
  rw [hsub_eq, map_div₀]
  dsimp only [ι]
  rw [gaussValuationRatFunc_algebraMap, gaussValuationRatFunc_algebraMap,
    gaussVal_mul, hg₁_val, hq_val, mul_one, div_one]
  refine (gaussVal_sub_le w _ _).trans_lt (max_lt ?_ ?_)
  · rw [gaussVal_mul, hq_val, mul_one]; exact hp
  · rw [gaussVal_mul]
    exact (mul_le_mul' hp_le le_rfl).trans_lt (by rw [one_mul]; exact hq)

omit [IsScalarTower L (K0Field L) K] in
private lemma gaussPlace_deg_eq_one
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (w : Place L (ConstZField L K)) :
    Place.deg (RatFunc L) (FiberX L K) (gaussPlace htame hG0 w) = 1 := by
  have hfd := Place.finiteDimensional_residue (RatFunc L) (FiberX L K) (gaussPlace htame hG0 w)
  cases hv : gaussPlace htame hG0 w with
  | inl v =>
    change Module.finrank (RatFunc L) (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal) = 1
    have : v.asIdeal.IsMaximal := v.isMaximal
    let : Field (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : FiniteDimensional (RatFunc L) (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal) := by
      simpa [hv] using hfd
    have hsurj : Function.Surjective (algebraMap (RatFunc L) (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal)) := by
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have ha_le : gaussValFX htame hG0 w (algebraMap (O_fin (RatFunc L) (FiberX L K)) (FiberX L K) a) ≤ 1 := by
        rw [← gaussPlace_val htame hG0 w, hv]; exact v.valuation_le_one a
      obtain ⟨r, hr⟩ := gaussPlace_res_approx htame hG0 w _ ha_le
      refine ⟨r, ?_⟩
      rw [← sub_eq_zero]
      change Ideal.Quotient.mk v.asIdeal (algebraMap (RatFunc L) (O_fin (RatFunc L) (FiberX L K)) r) -
        Ideal.Quotient.mk v.asIdeal a = 0
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← v.intValuation_lt_one_iff_mem,
        ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := FiberX L K)]
      change v.valuation (FiberX L K) (algebraMap (O_fin (RatFunc L) (FiberX L K)) (FiberX L K)
        (algebraMap (RatFunc L) (O_fin (RatFunc L) (FiberX L K)) r - a)) < 1
      rw [map_sub, ← IsScalarTower.algebraMap_apply (RatFunc L) (O_fin (RatFunc L) (FiberX L K)) (FiberX L K)]
      have hlt : v.valuation (FiberX L K)
          (algebraMap (O_fin (RatFunc L) (FiberX L K)) (FiberX L K) a -
            algebraMap (RatFunc L) (FiberX L K) r) < 1 := by
        change Place.val (RatFunc L) (FiberX L K) (Sum.inl v) _ < 1
        rw [← hv, gaussPlace_val htame hG0 w]; exact hr
      rwa [← Valuation.map_neg, neg_sub] at hlt
    have hinj : Function.Injective (Algebra.ofId (RatFunc L) (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal)) :=
      (algebraMap (RatFunc L) (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal)).injective
    let e : RatFunc L ≃ₗ[RatFunc L] (O_fin (RatFunc L) (FiberX L K) ⧸ v.asIdeal) :=
      (AlgEquiv.ofBijective (Algebra.ofId (RatFunc L) _) ⟨hinj, hsurj⟩).toLinearEquiv
    exact e.finrank_eq.symm.trans (Module.finrank_self _)
  | inr v =>
    change Module.finrank (RatFunc L) (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal) = 1
    have : v.asIdeal.IsMaximal := v.isMaximal
    let : Field (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : FiniteDimensional (RatFunc L) (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal) := by
      simpa [hv] using hfd
    have hsurj : Function.Surjective (algebraMap (RatFunc L) (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal)) := by
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have ha_le : gaussValFX htame hG0 w (algebraMap (O_inf (RatFunc L) (FiberX L K)) (FiberX L K) a) ≤ 1 := by
        rw [← gaussPlace_val htame hG0 w, hv]; exact v.valuation_le_one a
      obtain ⟨r, hr⟩ := gaussPlace_res_approx htame hG0 w _ ha_le
      refine ⟨r, ?_⟩
      rw [← sub_eq_zero]
      change Ideal.Quotient.mk v.asIdeal (algebraMap (RatFunc L) (O_inf (RatFunc L) (FiberX L K)) r) -
        Ideal.Quotient.mk v.asIdeal a = 0
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← v.intValuation_lt_one_iff_mem,
        ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := FiberX L K)]
      change v.valuation (FiberX L K) (algebraMap (O_inf (RatFunc L) (FiberX L K)) (FiberX L K)
        (algebraMap (RatFunc L) (O_inf (RatFunc L) (FiberX L K)) r - a)) < 1
      rw [map_sub, ← IsScalarTower.algebraMap_apply (RatFunc L) (O_inf (RatFunc L) (FiberX L K)) (FiberX L K)]
      have hlt : v.valuation (FiberX L K)
          (algebraMap (O_inf (RatFunc L) (FiberX L K)) (FiberX L K) a -
            algebraMap (RatFunc L) (FiberX L K) r) < 1 := by
        change Place.val (RatFunc L) (FiberX L K) (Sum.inr v) _ < 1
        rw [← hv, gaussPlace_val htame hG0 w]; exact hr
      rwa [← Valuation.map_neg, neg_sub] at hlt
    have hinj : Function.Injective (Algebra.ofId (RatFunc L) (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal)) :=
      (algebraMap (RatFunc L) (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal)).injective
    let e : RatFunc L ≃ₗ[RatFunc L] (O_inf (RatFunc L) (FiberX L K) ⧸ v.asIdeal) :=
      (AlgEquiv.ofBijective (Algebra.ofId (RatFunc L) _) ⟨hinj, hsurj⟩).toLinearEquiv
    exact e.finrank_eq.symm.trans (Module.finrank_self _)

omit [IsScalarTower L (K0Field L) K] in
private lemma eq_gaussPlace_of_nontriv
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (v : Place (RatFunc L) (FiberX L K))
    (hnontriv : ∃ c : ConstZField L K, c ≠ 0 ∧
      Place.val (RatFunc L) (FiberX L K) v (ratFuncConstZEquivFX htame hG0 (RatFunc.C c)) ≠ 1) :
    ∃ w : Place L (ConstZField L K), v = gaussPlace htame hG0 w := by
  let φ := ratFuncConstZEquivFX htame hG0
  obtain ⟨c₀, hc₀, hv_c₀⟩ := hnontriv
  let ιF' : ConstZField L K →+* FiberX L K := φ.toRingHom.comp RatFunc.C
  let V_FX := (Place.val (RatFunc L) (FiberX L K) v).valuationSubring
  let W : ValuationSubring (ConstZField L K) := V_FX.comap ιF'
  have hL_W : ∀ a : L, algebraMap L (ConstZField L K) a ∈ W := fun a => by
    change Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C (algebraMap L (ConstZField L K) a))) ≤ 1
    rw [ratFuncConstZEquivFX_C_L]
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [map_zero, map_zero, map_zero]; exact bot_le
    · rw [Place.val_algebraMap_F (RatFunc L) (FiberX L K) v (ratFunc_C_ne_zero ha0)]
  have hW_ne_top : W ≠ ⊤ := fun htop => by
    have h1 : Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C c₀)) ≤ 1 := by
      have hm : c₀ ∈ W := by rw [htop]; trivial
      exact hm
    have h2 : Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C c₀⁻¹)) ≤ 1 := by
      have hm : c₀⁻¹ ∈ W := by rw [htop]; trivial
      exact hm
    rw [map_inv₀, map_inv₀, map_inv₀] at h2
    have hge1 : 1 ≤ Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C c₀)) := by
      by_contra hlt; push Not at hlt
      have hgt := withZero_inv_gt_one_of_lt_one
        ((Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff φ φ.injective).mpr (ratFunc_C_ne_zero hc₀))) hlt
      exact not_lt_of_ge h2 hgt
    exact hv_c₀ (le_antisymm h1 hge1)
  obtain ⟨w, hw_eq, _⟩ := SurfaceInter7000.exists_unique_place_of_valuationSubring (C := L)
    (L := ConstZField L K) W hL_W hW_ne_top
  refine ⟨w, ?_⟩
  have hval_poly_unit : ∀ f : Polynomial (ConstZField L K), gaussVal w f = 1 →
      Place.val (RatFunc L) (FiberX L K) v
        (φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) f)) = 1 := by
    intro f hf1
    obtain ⟨p, hp⟩ := exists_poly_L_sub_gaussVal_lt_one w (le_of_eq hf1)
    have hp_ne : p ≠ 0 := fun h0 => by
      rw [h0, Polynomial.map_zero, sub_zero, hf1] at hp; exact lt_irrefl 1 hp
    have hp_val1 : Place.val (RatFunc L) (FiberX L K) v
        (φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
          (p.map (algebraMap L (ConstZField L K))))) = 1 := by
      rw [ratFuncConstZEquivFX_mapPoly_L]
      exact Place.val_algebraMap_F (RatFunc L) (FiberX L K) v
        ((map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hp_ne)
    let diff := f - p.map (algebraMap L (ConstZField L K))
    have hdiff_lt : Place.val (RatFunc L) (FiberX L K) v
        (φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) diff)) < 1 := by
      have hsum : φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) diff) =
          ∑ j ∈ diff.support, φ (RatFunc.C (diff.coeff j)) *
            (algebraMap (RatFunc L) (FiberX L K) (RatFunc.X : RatFunc L)) ^ j := by
        conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow diff]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          ratFuncConstZEquivFX_X]
      rw [hsum]
      refine lt_of_le_of_lt (val_sum_le_sup _ _ _) ?_
      rw [Finset.sup_lt_iff zero_lt_one]
      intro j _
      rw [map_mul, map_pow, Place.val_algebraMap_F (RatFunc L) (FiberX L K) v RatFunc.X_ne_zero,
        one_pow, mul_one]
      have hj_lt : Place.val L (ConstZField L K) w (diff.coeff j) < 1 :=
        lt_of_le_of_lt (coeff_le_gaussVal w diff j) hp
      rcases eq_or_ne (diff.coeff j) 0 with h0 | hj0
      · rw [h0, map_zero, map_zero, map_zero]; exact zero_lt_one
      · have hleW : diff.coeff j ∈ W := by
          rw [← hw_eq, Valuation.mem_valuationSubring_iff]; exact le_of_lt hj_lt
        have hnot_inv : (diff.coeff j)⁻¹ ∉ W := by
          rw [← hw_eq, Valuation.mem_valuationSubring_iff, map_inv₀]
          exact not_le_of_gt (withZero_inv_gt_one_of_lt_one ((Valuation.ne_zero_iff _).mpr hj0) hj_lt)
        refine lt_of_le_of_ne hleW fun heq => hnot_inv ?_
        change Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C (diff.coeff j)⁻¹)) ≤ 1
        rw [map_inv₀, map_inv₀, map_inv₀, heq, inv_one]
    have hrew : φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) f) =
        φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
          (p.map (algebraMap L (ConstZField L K)))) +
        φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) diff) := by
      rw [← map_add, ← map_add, show p.map (algebraMap L (ConstZField L K)) + diff = f by dsimp only [diff]; ring]
    rw [hrew, Valuation.map_add_of_distinct_val _ (ne_of_gt (by rw [hp_val1]; exact hdiff_lt)),
      max_eq_left (le_of_lt (by rw [hp_val1]; exact hdiff_lt)), hp_val1]
  have hsub_eq : V_FX = (gaussValFX htame hG0 w).valuationSubring := by
    ext x
    simp only [V_FX, Valuation.mem_valuationSubring_iff]
    obtain ⟨f₀, g₀, hg₀_mem, hfg⟩ := IsFractionRing.div_surjective (A := Polynomial (ConstZField L K)) (φ.symm x)
    have hg₀_ne : g₀ ≠ 0 := nonZeroDivisors.ne_zero hg₀_mem
    rcases eq_or_ne f₀ 0 with rfl | hf₀_ne
    · have hx0 : x = 0 := φ.symm.injective (by rw [map_zero, ← hfg, map_zero, zero_div])
      rw [hx0, map_zero, map_zero]
    · obtain ⟨i₀, hi₀_eq, _⟩ := gaussVal_exists_min_argmax w hf₀_ne
      obtain ⟨j₀, hj₀_eq, _⟩ := gaussVal_exists_min_argmax w hg₀_ne
      let cf : ConstZField L K := f₀.coeff i₀
      let cg : ConstZField L K := g₀.coeff j₀
      have hcf0 : cf ≠ 0 := fun h0 => hf₀_ne ((gaussVal_eq_zero_iff w f₀).mp (by
        rw [← hi₀_eq, show f₀.coeff i₀ = 0 from h0, map_zero]))
      have hcg0 : cg ≠ 0 := fun h0 => hg₀_ne ((gaussVal_eq_zero_iff w g₀).mp (by
        rw [← hj₀_eq, show g₀.coeff j₀ = 0 from h0, map_zero]))
      have hf₁_u : gaussVal w (Polynomial.C cf⁻¹ * f₀) = 1 := by
        rw [gaussVal_mul, gaussVal_C, map_inv₀, ← hi₀_eq,
          inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hcf0)]
      have hg₁_u : gaussVal w (Polynomial.C cg⁻¹ * g₀) = 1 := by
        rw [gaussVal_mul, gaussVal_C, map_inv₀, ← hj₀_eq,
          inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hcg0)]
      have hx_decomp : x = φ (RatFunc.C (cf / cg)) *
          (φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (Polynomial.C cf⁻¹ * f₀)) /
            φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) (Polynomial.C cg⁻¹ * g₀))) := by
        apply φ.symm.injective
        rw [map_mul φ.symm, map_div₀ φ.symm, φ.symm_apply_apply, φ.symm_apply_apply, φ.symm_apply_apply, ← hfg]
        rw [map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_div₀, map_inv₀, map_inv₀]
        have hcfR : RatFunc.C cf ≠ 0 := ratFunc_C_ne_zero hcf0
        have hcgR : RatFunc.C cg ≠ 0 := ratFunc_C_ne_zero hcg0
        have hg₀R : algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) g₀ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₀_ne
        field_simp [hcfR, hcgR, hg₀R]
      have hLHS : Place.val (RatFunc L) (FiberX L K) v x =
          Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C (cf / cg))) := by
        conv_lhs => rw [hx_decomp]
        rw [map_mul (Place.val (RatFunc L) (FiberX L K) v),
          map_div₀ (Place.val (RatFunc L) (FiberX L K) v),
          hval_poly_unit _ hf₁_u, hval_poly_unit _ hg₁_u, div_one, mul_one]
      have hRHS : gaussValFX htame hG0 w x = Place.val L (ConstZField L K) w (cf / cg) := by
        change gaussValuationRatFunc w (φ.symm x) = _
        rw [← hfg, map_div₀, gaussValuationRatFunc_algebraMap, gaussValuationRatFunc_algebraMap,
          ← hi₀_eq, ← hj₀_eq, map_div₀]
      rw [hLHS, hRHS]
      exact (SetLike.ext_iff.mp hw_eq (cf / cg)).symm
  exact (exists_unique_gaussPlace htame hG0 w).unique hsub_eq (gaussPlace_subring htame hG0 w)

end GaussPlaces

omit [IsScalarTower L (K0Field L) K] in
/-- **Per-Node Dichotomy in the `G = 0` Regime (All Tame Degrees `1 ≤ d < p`):**
When `G = deg_{z-fiber}(diffDiv) = 0`, for any nonzero `yVal : FiberX L K`, any finite family `Γ_C`
with distinct shifts `z_of γ ∈ L`, polynomial values `s_of γ ∈ L[X]`, and places `v_of γ` of
`FiberX L K` satisfying `|z - z_of γ|_{v_of γ} < 1` and `|yVal - s_of γ(X)|_{v_of γ} < 1`,
at EVERY `(x₀, w₀) ∈ L × L` EITHER at most `D₀ := deg_{FiberX}(poleDivElem yVal)` elements satisfy
`(s_of γ).eval x₀ = w₀`, OR at most `D₀` elements satisfy `(s_of γ).eval x₀ ≠ w₀`! -/
theorem zero_vert_diff_node_dichotomy
    (htame : ringChar L = 0 ∨ Module.finrank (K0Field L) K < ringChar L)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L K) (diffDiv (RatFunc L) (FiberZ L K)) = 0)
    (yVal : FiberX L K) (hY0 : yVal ≠ 0)
    {ι : Type*} (Γ_C : Finset ι) (z_of : ι → L) (hz_inj : Set.InjOn z_of Γ_C)
    (s_of : ι → L[X]) (v_of : ι → Place (RatFunc L) (FiberX L K))
    (hv_z : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L K) (v_of γ)
        (algebraMap (RatFunc (RatFunc L)) (FiberX L K) RatFunc.X -
          algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ))) < 1)
    (hv_Y : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L K) (v_of γ)
        (yVal - algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) (s_of γ))) < 1)
    (x₀ w₀ : L) :
    ((Γ_C.filter fun γ => (s_of γ).eval x₀ = w₀).card : ℤ) ≤
        Divisor.deg (RatFunc L) (FiberX L K) (poleDivElem (RatFunc L) (FiberX L K) yVal) ∨
    ((Γ_C.filter fun γ => (s_of γ).eval x₀ ≠ w₀).card : ℤ) ≤
        Divisor.deg (RatFunc L) (FiberX L K) (poleDivElem (RatFunc L) (FiberX L K) yVal) := by
  let : Algebra.IsSeparable (RatFunc L) (ConstZField L K) := ConstZField.isSeparable_of_tame L K htame
  let φ := ratFuncConstZEquivFX htame hG0
  let gp := gaussPlace htame hG0
  have hgp_inj : Function.Injective gp := gaussPlace_injective htame hG0
  -- Coprime representation `φ.symm yVal = P / Q` in `Polynomial (ConstZField L K)`!
  obtain ⟨P₀, Q₀, hQ₀_mem, hPQ₀⟩ :=
    IsFractionRing.div_surjective (A := Polynomial (ConstZField L K)) (φ.symm yVal)
  have hQ₀_ne : Q₀ ≠ 0 := nonZeroDivisors.ne_zero hQ₀_mem
  let g_gcd : Polynomial (ConstZField L K) := EuclideanDomain.gcd P₀ Q₀
  have hg_ne : g_gcd ≠ 0 := fun h0 => hQ₀_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right P₀ Q₀))
  obtain ⟨P, hP_eq⟩ := EuclideanDomain.gcd_dvd_left P₀ Q₀
  obtain ⟨Q, hQ_eq⟩ := EuclideanDomain.gcd_dvd_right P₀ Q₀
  have hQ_ne : Q ≠ 0 := fun h0 => hQ₀_ne (by rw [hQ_eq, h0, mul_zero])
  have hP_ne : P ≠ 0 := fun h0 => hY0 (φ.symm.injective (by
    rw [map_zero, ← hPQ₀, hP_eq, h0, mul_zero, map_zero, zero_div]))
  have hcop : IsCoprime P Q := by
    refine ⟨EuclideanDomain.gcdA P₀ Q₀, EuclideanDomain.gcdB P₀ Q₀, ?_⟩
    apply mul_left_cancel₀ hg_ne
    have hbez := EuclideanDomain.gcd_eq_gcd_ab P₀ Q₀
    calc g_gcd * (EuclideanDomain.gcdA P₀ Q₀ * P + EuclideanDomain.gcdB P₀ Q₀ * Q)
        = (g_gcd * P) * EuclideanDomain.gcdA P₀ Q₀ + (g_gcd * Q) * EuclideanDomain.gcdB P₀ Q₀ := by ring
      _ = P₀ * EuclideanDomain.gcdA P₀ Q₀ + Q₀ * EuclideanDomain.gcdB P₀ Q₀ := by rw [← hP_eq, ← hQ_eq]
      _ = g_gcd := hbez.symm
      _ = g_gcd * 1 := (mul_one _).symm
  have hY_eq : yVal = φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) P) /
      φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) Q) := by
    apply φ.symm.injective
    have hgR : algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) g_gcd ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg_ne
    have hP_eq' : P₀ = g_gcd * P := hP_eq
    have hQ_eq' : Q₀ = g_gcd * Q := hQ_eq
    rw [map_div₀ φ.symm, φ.symm_apply_apply, φ.symm_apply_apply, ← hPQ₀]
    conv_lhs => rw [hP_eq', hQ_eq']
    rw [map_mul, map_mul, mul_div_mul_left _ _ hgR]
  let φP : FiberX L K := φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) P)
  let φQ : FiberX L K := φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) Q)
  have hφP_ne : φP ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hP_ne)
  have hφQ_ne : φQ ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne)
  -- Content divisor `mDiv : Divisor L (ConstZField L K)` with `mDiv w = min (ord_{gp w} φP) (ord_{gp w} φQ)`:
  have hm_supp_fin : {w : Place L (ConstZField L K) |
      min (Place.ord (RatFunc L) (FiberX L K) (gp w) φP)
        (Place.ord (RatFunc L) (FiberX L K) (gp w) φQ) ≠ 0}.Finite := by
    have h1 := Place.finite_support (RatFunc L) (FiberX L K) φP hφP_ne
    have h2 := Place.finite_support (RatFunc L) (FiberX L K) φQ hφQ_ne
    refine Set.Finite.of_finite_image (f := gp) ((h1.union h2).subset ?_)
      (fun _ _ _ _ h => hgp_inj h)
    rintro _ ⟨w, hw, rfl⟩
    by_contra hnot
    rw [Set.mem_union] at hnot; push Not at hnot
    have hp0 : Place.ord (RatFunc L) (FiberX L K) (gp w) φP = 0 := by simpa using hnot.1
    have hq0 : Place.ord (RatFunc L) (FiberX L K) (gp w) φQ = 0 := by simpa using hnot.2
    exact hw (by rw [hp0, hq0, min_self])
  let mDiv : Divisor L (ConstZField L K) :=
    Finsupp.onFinset hm_supp_fin.toFinset
      (fun w => min (Place.ord (RatFunc L) (FiberX L K) (gp w) φP)
        (Place.ord (RatFunc L) (FiberX L K) (gp w) φQ))
      (fun w hw => hm_supp_fin.mem_toFinset.mpr hw)
  have hmDiv_apply : ∀ w : Place L (ConstZField L K), mDiv w =
      min (Place.ord (RatFunc L) (FiberX L K) (gp w) φP)
        (Place.ord (RatFunc L) (FiberX L K) (gp w) φQ) := fun _ => rfl
  have hmDiv_exp : ∀ w : Place L (ConstZField L K),
      WithZero.exp (-mDiv w) = max (gaussVal w P) (gaussVal w Q) := fun w => by
    have hvalP : Place.val (RatFunc L) (FiberX L K) (gp w) φP = gaussVal w P := by
      rw [gaussPlace_val htame hG0 w]; change gaussValuationRatFunc w (φ.symm (φ _)) = _
      rw [φ.symm_apply_apply, gaussValuationRatFunc_algebraMap]
    have hvalQ : Place.val (RatFunc L) (FiberX L K) (gp w) φQ = gaussVal w Q := by
      rw [gaussPlace_val htame hG0 w]; change gaussValuationRatFunc w (φ.symm (φ _)) = _
      rw [φ.symm_apply_apply, gaussValuationRatFunc_algebraMap]
    rw [← hvalP, ← hvalQ, Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) (gp w) hφP_ne,
      Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) (gp w) hφQ_ne, hmDiv_apply w]
    rcases le_total (Place.ord (RatFunc L) (FiberX L K) (gp w) φP)
        (Place.ord (RatFunc L) (FiberX L K) (gp w) φQ) with hle | hle
    · rw [min_eq_left hle, max_eq_left (WithZero.exp_le_exp.mpr (by omega))]
    · rw [min_eq_right hle, max_eq_right (WithZero.exp_le_exp.mpr (by omega))]
  -- Exact degree identity: `Divisor.deg (poleDivElem yVal) = - Divisor.deg mDiv`!
  have hdeg_Y_eq : Divisor.deg (RatFunc L) (FiberX L K) (poleDivElem (RatFunc L) (FiberX L K) yVal) =
      - Divisor.deg L (ConstZField L K) mDiv := by
    let mPush : Divisor (RatFunc L) (FiberX L K) := mDiv.mapDomain gp
    have hdeg_mPush : Divisor.deg (RatFunc L) (FiberX L K) mPush = Divisor.deg L (ConstZField L K) mDiv := by
      unfold Divisor.deg
      rw [Finsupp.sum_mapDomain_index_inj hgp_inj, Finsupp.sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [gaussPlace_deg_eq_one htame hG0 w, Place.deg_eq_one_of_isAlgClosed L (ConstZField L K) w]
    have hdiv_eq : poleDivElem (RatFunc L) (FiberX L K) yVal =
        principalDiv (RatFunc L) (FiberX L K) φQ - mPush := by
      ext v
      rw [Finsupp.sub_apply, poleDivElem_apply hY0 v, principalDiv_apply (RatFunc L) (FiberX L K) hφQ_ne v,
        hY_eq, Place.ord_div (RatFunc L) (FiberX L K) v hφP_ne hφQ_ne]
      by_cases hex : ∃ w : Place L (ConstZField L K), v = gp w
      · obtain ⟨w, rfl⟩ := hex
        have hmPush_w : mPush (gp w) = mDiv w := Finsupp.mapDomain_apply_of_injective hgp_inj mDiv w
        rw [hmPush_w, hmDiv_apply w]
        omega
      · have hmPush_0 : mPush v = 0 := by
          by_contra hne
          have hmem : v ∈ mPush.support := Finsupp.mem_support_iff.mpr hne
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
          exact hex ⟨w, rfl⟩
        rw [hmPush_0, sub_zero]
        have hv_triv : ∀ c : ConstZField L K, c ≠ 0 →
            Place.val (RatFunc L) (FiberX L K) v (φ (RatFunc.C c)) = 1 := by
          intro c hc
          by_contra hne
          exact hex (eq_gaussPlace_of_nontriv htame hG0 v ⟨c, hc, hne⟩)
        have hv_poly_le : ∀ f : Polynomial (ConstZField L K),
            Place.val (RatFunc L) (FiberX L K) v
              (φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) f)) ≤ 1 := fun f => by
          have hsum : φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) f) =
              ∑ j ∈ f.support, φ (RatFunc.C (f.coeff j)) *
                (algebraMap (RatFunc L) (FiberX L K) (RatFunc.X : RatFunc L)) ^ j := by
            conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
              ratFuncConstZEquivFX_X]
          rw [hsum]
          refine (val_sum_le_sup _ _ _).trans (Finset.sup_le fun j _ => ?_)
          rw [map_mul, map_pow, Place.val_algebraMap_F (RatFunc L) (FiberX L K) v RatFunc.X_ne_zero,
            one_pow, mul_one]
          rcases eq_or_ne (f.coeff j) 0 with h0 | hj0
          · rw [h0, map_zero, map_zero, map_zero]; exact bot_le
          · rw [hv_triv _ hj0]
        have hordP_nn : 0 ≤ Place.ord (RatFunc L) (FiberX L K) v φP := by
          have h1 := hv_poly_le P
          rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) v hφP_ne,
            ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
          omega
        have hordQ_nn : 0 ≤ Place.ord (RatFunc L) (FiberX L K) v φQ := by
          have h1 := hv_poly_le Q
          rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) v hφQ_ne,
            ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
          omega
        have hnot_both : ¬ (0 < Place.ord (RatFunc L) (FiberX L K) v φP ∧
            0 < Place.ord (RatFunc L) (FiberX L K) v φQ) := by
          rintro ⟨hp_pos, hq_pos⟩
          obtain ⟨A, B, hAB⟩ := hcop
          have h1_eq : (1 : FiberX L K) =
              φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) A) * φP +
                φ (algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) B) * φQ := by
            dsimp only [φP, φQ]
            rw [← map_mul φ, ← map_mul φ, ← map_add φ, ← map_mul, ← map_mul, ← map_add, hAB, map_one, map_one]
          have hvP_lt : Place.val (RatFunc L) (FiberX L K) v φP < 1 := by
            rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) v hφP_ne,
              ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
          have hvQ_lt : Place.val (RatFunc L) (FiberX L K) v φQ < 1 := by
            rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K) v hφQ_ne,
              ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
          have hlt1 : Place.val (RatFunc L) (FiberX L K) v 1 < 1 := by
            rw [h1_eq]
            refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
            · rw [map_mul]
              exact (mul_le_mul' (hv_poly_le A) le_rfl).trans_lt (by rw [one_mul]; exact hvP_lt)
            · rw [map_mul]
              exact (mul_le_mul' (hv_poly_le B) le_rfl).trans_lt (by rw [one_mul]; exact hvQ_lt)
          rw [map_one] at hlt1; exact lt_irrefl 1 hlt1
        omega
    rw [hdiv_eq, Divisor.deg_sub, deg_principalDiv (RatFunc L) (FiberX L K) hφQ_ne, zero_sub, hdeg_mPush]
  -- Every `γ ∈ Γ_C` has `v_of γ = gp (w_sub γ)` with `w_sub` injective!
  have hex_w : ∀ γ ∈ Γ_C, ∃ w : Place L (ConstZField L K), v_of γ = gp w := fun γ hγ => by
    refine eq_gaussPlace_of_nontriv htame hG0 (v_of γ)
      ⟨algebraMap (RatFunc L) (ConstZField L K) (RatFunc.X - RatFunc.C (z_of γ)), ?_, ?_⟩
    · refine (map_ne_zero_iff _ (algebraMap (RatFunc L) (ConstZField L K)).injective).mpr ?_
      rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
      exact (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr
        (Polynomial.X_sub_C_ne_zero (z_of γ))
    · have hrew : φ (RatFunc.C (algebraMap (RatFunc L) (ConstZField L K) (RatFunc.X - RatFunc.C (z_of γ)))) =
          algebraMap (RatFunc (RatFunc L)) (FiberX L K) RatFunc.X -
            algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ)) := by
        rw [map_sub, map_sub, map_sub, ratFuncConstZEquivFX_C_z]
        congr 1
        exact ratFuncConstZEquivFX_C_L htame hG0 (z_of γ)
      rw [hrew]
      exact ne_of_lt (hv_z γ hγ)
  let w_sub : {γ // γ ∈ Γ_C} → Place L (ConstZField L K) := fun γ => (hex_w γ.1 γ.2).choose
  have hw_sub_eq : ∀ γ : {γ // γ ∈ Γ_C}, v_of γ.1 = gp (w_sub γ) :=
    fun γ => (hex_w γ.1 γ.2).choose_spec
  have hw_sub_inj : Function.Injective w_sub := fun γ₁ γ₂ hEq => by
    apply Subtype.ext
    refine hz_inj γ₁.2 γ₂.2 ?_
    have hv_eq : v_of γ₁.1 = v_of γ₂.1 := by rw [hw_sub_eq γ₁, hw_sub_eq γ₂, hEq]
    have h1 := hv_z γ₁.1 γ₁.2
    have h2 := hv_z γ₂.1 γ₂.2
    rw [← hv_eq] at h2
    have hdiff : Place.val (RatFunc L) (FiberX L K) (v_of γ₁.1)
        (algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ₂.1 - z_of γ₁.1))) < 1 := by
      have hrew : algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ₂.1 - z_of γ₁.1)) =
          (algebraMap (RatFunc (RatFunc L)) (FiberX L K) RatFunc.X -
            algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ₁.1))) -
          (algebraMap (RatFunc (RatFunc L)) (FiberX L K) RatFunc.X -
            algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ₂.1))) := by
        rw [map_sub, map_sub]; ring
      rw [hrew, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 (by rw [Valuation.map_neg]; exact h2))
    by_contra hne
    have h1' : Place.val (RatFunc L) (FiberX L K) (v_of γ₁.1)
        (algebraMap (RatFunc L) (FiberX L K) (RatFunc.C (z_of γ₂.1 - z_of γ₁.1))) = 1 :=
      Place.val_algebraMap_F (RatFunc L) (FiberX L K) (v_of γ₁.1)
        (ratFunc_C_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
    rw [h1'] at hdiff; exact lt_irrefl 1 hdiff
  have hgauss_lt : ∀ γ : {γ // γ ∈ Γ_C},
      gaussVal (w_sub γ) (P - (s_of γ.1).map (algebraMap L (ConstZField L K)) * Q) <
        WithZero.exp (-mDiv (w_sub γ)) := by
    intro γ
    have hY_lt := hv_Y γ.1 γ.2
    rw [hw_sub_eq γ, gaussPlace_val htame hG0 (w_sub γ)] at hY_lt
    change gaussValuationRatFunc (w_sub γ)
        (φ.symm (yVal - algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) (s_of γ.1)))) < 1 at hY_lt
    have hrew : φ.symm (yVal - algebraMap (RatFunc L) (FiberX L K) (algebraMap L[X] (RatFunc L) (s_of γ.1))) =
        algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K))
            (P - (s_of γ.1).map (algebraMap L (ConstZField L K)) * Q) /
          algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) Q := by
      rw [map_sub, hY_eq, map_div₀, φ.symm_apply_apply, φ.symm_apply_apply,
        ← ratFuncConstZEquivFX_mapPoly_L htame hG0 (s_of γ.1), φ.symm_apply_apply,
        map_sub, map_mul]
      have hQR : algebraMap (Polynomial (ConstZField L K)) (RatFunc (ConstZField L K)) Q ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne
      field_simp [hQR]
    rw [hrew, map_div₀, gaussValuationRatFunc_algebraMap, gaussValuationRatFunc_algebraMap] at hY_lt
    have hQg_ne : gaussVal (w_sub γ) Q ≠ 0 :=
      mt (gaussVal_eq_zero_iff (w_sub γ) Q).mp hQ_ne
    have hltQ : gaussVal (w_sub γ) (P - (s_of γ.1).map (algebraMap L (ConstZField L K)) * Q) <
        gaussVal (w_sub γ) Q := (withZero_div_lt_one_iff hQg_ne).mp hY_lt
    rw [hmDiv_exp (w_sub γ)]
    exact lt_of_lt_of_le hltQ (le_max_right _ _)
  have hcount_from_elem : ∀ (e : ConstZField L K) (_he0 : e ≠ 0)
      (_hle_all : ∀ w : Place L (ConstZField L K),
        Place.val L (ConstZField L K) w e ≤ WithZero.exp (-mDiv w))
      (T : Finset {γ // γ ∈ Γ_C})
      (_hlt_T : ∀ γ ∈ T, Place.val L (ConstZField L K) (w_sub γ) e < WithZero.exp (-mDiv (w_sub γ))),
      (T.card : ℤ) ≤ -Divisor.deg L (ConstZField L K) mDiv := by
    intro e he0 hle_all T hlt_T
    let E_div : Divisor L (ConstZField L K) := principalDiv L (ConstZField L K) e - mDiv
    have hE_nn : ∀ w : Place L (ConstZField L K), 0 ≤ E_div w := fun w => by
      dsimp only [E_div]
      rw [Finsupp.sub_apply, principalDiv_apply L (ConstZField L K) he0 w]
      have h1 := hle_all w
      rw [Place.val_eq_exp_neg_ord L (ConstZField L K) w he0, WithZero.exp_le_exp] at h1
      omega
    have hE_ge1 : ∀ γ ∈ T, 1 ≤ E_div (w_sub γ) := fun γ hγ => by
      dsimp only [E_div]
      rw [Finsupp.sub_apply, principalDiv_apply L (ConstZField L K) he0 (w_sub γ)]
      have h1 := hlt_T γ hγ
      rw [Place.val_eq_exp_neg_ord L (ConstZField L K) (w_sub γ) he0, WithZero.exp_lt_exp] at h1
      omega
    have hdeg_E : Divisor.deg L (ConstZField L K) E_div = -Divisor.deg L (ConstZField L K) mDiv := by
      dsimp only [E_div]
      rw [Divisor.deg_sub, deg_principalDiv L (ConstZField L K) he0, zero_sub]
    rw [← hdeg_E]
    unfold Divisor.deg
    rw [Finsupp.sum]
    have hsub_supp : T.image w_sub ⊆ E_div.support := by
      intro w hw
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hw
      exact Finsupp.mem_support_iff.mpr (by have := hE_ge1 γ hγ; omega)
    calc (T.card : ℤ)
        = ((T.image w_sub).card : ℤ) := by rw [Finset.card_image_of_injective T hw_sub_inj]
      _ = ∑ _ ∈ T.image w_sub, (1 : ℤ) := by simp
      _ ≤ ∑ w ∈ T.image w_sub, E_div w * (Place.deg L (ConstZField L K) w : ℤ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hw
          rw [Place.deg_eq_one_of_isAlgClosed L (ConstZField L K) (w_sub γ), Nat.cast_one, mul_one]
          exact hE_ge1 γ hγ
      _ ≤ ∑ w ∈ E_div.support, E_div w * (Place.deg L (ConstZField L K) w : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun w _ _ =>
            mul_nonneg (hE_nn w) (Nat.cast_nonneg _)
  rw [hdeg_Y_eq]
  let val_R : ConstZField L K :=
    P.eval (algebraMap L (ConstZField L K) x₀) -
      algebraMap L (ConstZField L K) w₀ * Q.eval (algebraMap L (ConstZField L K) x₀)
  by_cases hR0 : val_R ≠ 0
  · left
    let T : Finset {γ // γ ∈ Γ_C} := Finset.univ.filter fun γ => (s_of γ.1).eval x₀ = w₀
    have hcard_eq : (Γ_C.filter fun γ => (s_of γ).eval x₀ = w₀).card = T.card := by
      refine Finset.card_bij (fun γ hγ => ⟨γ, (Finset.mem_filter.mp hγ).1⟩) ?_ ?_ ?_
      · intro γ hγ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2⟩
      · intro _ _ _ _ h; exact congr_arg Subtype.val h
      · intro γ hγ; exact ⟨γ.1, Finset.mem_filter.mpr ⟨γ.2, (Finset.mem_filter.mp hγ).2⟩, rfl⟩
    rw [hcard_eq]
    refine hcount_from_elem val_R hR0 ?_ T ?_
    · intro w
      rw [hmDiv_exp w]
      have h1 : Place.val L (ConstZField L K) w (P.eval (algebraMap L (ConstZField L K) x₀)) ≤ gaussVal w P :=
        gaussVal_eval_L_le w P x₀
      have h2 : Place.val L (ConstZField L K) w
          (algebraMap L (ConstZField L K) w₀ * Q.eval (algebraMap L (ConstZField L K) x₀)) ≤ gaussVal w Q := by
        rw [map_mul]
        have hw₀_le : Place.val L (ConstZField L K) w (algebraMap L (ConstZField L K) w₀) ≤ 1 := by
          rcases eq_or_ne w₀ 0 with rfl | hw0
          · rw [map_zero, map_zero]; exact bot_le
          · rw [Place.val_algebraMap_F L (ConstZField L K) w hw0]
        exact (mul_le_mul' hw₀_le (gaussVal_eval_L_le w Q x₀)).trans (by rw [one_mul])
      change Place.val L (ConstZField L K) w (P.eval (algebraMap L (ConstZField L K) x₀) -
        algebraMap L (ConstZField L K) w₀ * Q.eval (algebraMap L (ConstZField L K) x₀)) ≤ _
      rw [sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans
        (max_le (le_trans h1 (le_max_left _ _)) (by rw [Valuation.map_neg]; exact le_trans h2 (le_max_right _ _)))
    · intro γ hγ
      have hev_eq : (s_of γ.1).eval x₀ = w₀ := (Finset.mem_filter.mp hγ).2
      have hR_eq : val_R =
          (P - (s_of γ.1).map (algebraMap L (ConstZField L K)) * Q).eval (algebraMap L (ConstZField L K) x₀) := by
        dsimp only [val_R]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_map_apply, hev_eq]
      rw [hR_eq]
      exact lt_of_le_of_lt (gaussVal_eval_L_le (w_sub γ) _ x₀) (hgauss_lt γ)
  · right
    push Not at hR0
    have hP_eval : P.eval (algebraMap L (ConstZField L K) x₀) =
        algebraMap L (ConstZField L K) w₀ * Q.eval (algebraMap L (ConstZField L K) x₀) :=
      sub_eq_zero.mp hR0
    have hQ_eval_ne : Q.eval (algebraMap L (ConstZField L K) x₀) ≠ 0 := by
      intro hQ0
      obtain ⟨A, B, hAB⟩ := hcop
      have hev := congr_arg (Polynomial.eval (algebraMap L (ConstZField L K) x₀)) hAB
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one,
        hP_eval, hQ0, mul_zero, mul_zero, mul_zero, add_zero] at hev
      exact zero_ne_one hev
    let T : Finset {γ // γ ∈ Γ_C} := Finset.univ.filter fun γ => (s_of γ.1).eval x₀ ≠ w₀
    have hcard_eq : (Γ_C.filter fun γ => (s_of γ).eval x₀ ≠ w₀).card = T.card := by
      refine Finset.card_bij (fun γ hγ => ⟨γ, (Finset.mem_filter.mp hγ).1⟩) ?_ ?_ ?_
      · intro γ hγ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2⟩
      · intro _ _ _ _ h; exact congr_arg Subtype.val h
      · intro γ hγ; exact ⟨γ.1, Finset.mem_filter.mpr ⟨γ.2, (Finset.mem_filter.mp hγ).2⟩, rfl⟩
    rw [hcard_eq]
    refine hcount_from_elem (Q.eval (algebraMap L (ConstZField L K) x₀)) hQ_eval_ne ?_ T ?_
    · intro w
      rw [hmDiv_exp w]
      exact le_trans (gaussVal_eval_L_le w Q x₀) (le_max_right _ _)
    · intro γ hγ
      have hne_w₀ : (s_of γ.1).eval x₀ ≠ w₀ := (Finset.mem_filter.mp hγ).2
      have hev_diff : (P - (s_of γ.1).map (algebraMap L (ConstZField L K)) * Q).eval
            (algebraMap L (ConstZField L K) x₀) =
          algebraMap L (ConstZField L K) (w₀ - (s_of γ.1).eval x₀) *
            Q.eval (algebraMap L (ConstZField L K) x₀) := by
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_map_apply, hP_eval, map_sub]; ring
      have hval_eq : Place.val L (ConstZField L K) (w_sub γ) (Q.eval (algebraMap L (ConstZField L K) x₀)) =
          Place.val L (ConstZField L K) (w_sub γ)
            ((P - (s_of γ.1).map (algebraMap L (ConstZField L K)) * Q).eval
              (algebraMap L (ConstZField L K) x₀)) := by
        rw [hev_diff, map_mul,
          Place.val_algebraMap_F L (ConstZField L K) (w_sub γ) (sub_ne_zero.mpr (Ne.symm hne_w₀)), one_mul]
      rw [hval_eq]
      exact lt_of_le_of_lt (gaussVal_eval_L_le (w_sub γ) _ x₀) (hgauss_lt γ)

end ZeroVertDiffStructure

/-! ## Section 2: Combinatorial Double Counting & Application to `IsolatedCurve22J` -/

section ZeroVertDiffCounting

open K1 (K)
open K1_14 (L liftPoly)

/-- Pure combinatorial double-counting lemma on `P1.I` (`|P1.I| = 2^18 = 262144`):
if each `γ ∈ Γ_C` has a distinct polynomial `s_γ : L[X]` of degree `≤ 134424` matching `wordL` on
at least `179332` of the `262144` distinct nodes, and at every node `i` either `c_i ≤ a` or
`Γ_C.card - c_i ≤ a` (`1 ≤ a`), then `Γ_C.card < 7 * a`. -/
lemma double_count_lt_seven_mul {ι : Type*} (Γ_C : Finset ι) (s_of : ι → L[X])
    (hs_inj : Set.InjOn s_of Γ_C)
    (hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 134424)
    (nodeL : P1.I → L) (hnode_inj : Function.Injective nodeL)
    (wordL : P1.I → L)
    (hagree : ∀ γ ∈ Γ_C, 179332 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card)
    (a : ℕ) (ha_pos : 1 ≤ a)
    (hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a) :
    Γ_C.card < 7 * a := by
  by_contra hge; push Not at hge
  let N : ℕ := Γ_C.card
  let A : ι → Finset P1.I := fun γ => Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i
  let S : P1.I → Finset ι := fun i => Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i
  -- For any distinct `γ₁, γ₂ ∈ Γ_C`, `|(A γ₁) \ (A γ₂)| ≥ 179332 - 134424 = 44908`!
  have hdiff_ge : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C, γ₁ ≠ γ₂ → 44908 ≤ (A γ₁ \ A γ₂).card := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    let dPoly : L[X] := s_of γ₁ - s_of γ₂
    have hd_ne : dPoly ≠ 0 := sub_ne_zero.mpr fun h => hne (hs_inj hγ₁ hγ₂ h)
    have hd_deg : dPoly.natDegree ≤ 134424 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hs_deg γ₁ hγ₁) (hs_deg γ₂ hγ₂))
    have hinter_le : (A γ₁ ∩ A γ₂).card ≤ 134424 := by
      have hroots_sub : (A γ₁ ∩ A γ₂).image nodeL ⊆ dPoly.roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
        have h1 : (s_of γ₁).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₁).2
        have h2 : (s_of γ₂).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₂).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hd_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, h1, h2, sub_self]
      calc (A γ₁ ∩ A γ₂).card
          = ((A γ₁ ∩ A γ₂).image nodeL).card := (Finset.card_image_of_injective _ hnode_inj).symm
        _ ≤ dPoly.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ dPoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ dPoly.natDegree := Polynomial.card_roots' dPoly
        _ ≤ 134424 := hd_deg
    have hsplit : (A γ₁ \ A γ₂).card + (A γ₁ ∩ A γ₂).card = (A γ₁).card :=
      Finset.card_sdiff_add_card_inter (A γ₁) (A γ₂)
    have hA1 : 179332 ≤ (A γ₁).card := hagree γ₁ hγ₁
    omega
  -- Double count triples `(i, γ₁, γ₂)` with `γ₁ ∈ S i` and `γ₂ ∈ Γ_C \ S i`:
  have hdouble : ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card =
      ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
    have hLHS : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C.erase γ₁,
        (A γ₁ \ A γ₂).card = ∑ i : P1.I,
          if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 := by
      intro γ₁ _ γ₂ _
      rw [← Finset.card_filter]
      exact congr_arg Finset.card (by
        ext i; simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and])
    calc ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card
        = ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, ∑ i : P1.I,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun γ₁ hγ₁ => Finset.sum_congr rfl fun γ₂ hγ₂ => hLHS γ₁ hγ₁ γ₂ hγ₂
      _ = ∑ γ₁ ∈ Γ_C, ∑ i : P1.I, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : P1.I, ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hinner : ∀ γ₁ ∈ Γ_C,
              (∑ γ₂ ∈ Γ_C.erase γ₁,
                if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0) =
              if (s_of γ₁).eval (nodeL i) = wordL i then
                (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card else 0 := by
            intro γ₁ _
            split_ifs with h1
            · simp only [h1, true_and, ← Finset.card_filter]
              congr 1; ext γ₂
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hmem⟩, hne⟩; exact ⟨hmem, hne⟩
              · rintro ⟨hmem, hne⟩
                refine ⟨⟨fun hEq => hne (hEq ▸ h1), hmem⟩, hne⟩
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
  -- Lower bound: `44908 * N * (N - 1) ≤ LHS`!
  have hlo : 44908 * (N * (N - 1)) ≤
      ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card := by
    calc 44908 * (N * (N - 1))
        = ∑ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 44908 := by
          have h1 : ∀ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 44908 = (N - 1) * 44908 := fun γ₁ hγ₁ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem hγ₁, smul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card :=
          Finset.sum_le_sum fun γ₁ hγ₁ => Finset.sum_le_sum fun γ₂ hγ₂ =>
            hdiff_ge γ₁ hγ₁ γ₂ (Finset.mem_erase.mp hγ₂).2 (Finset.mem_erase.mp hγ₂).1.symm
  -- Upper bound: `RHS ≤ 262144 * (a * (N - a))`!
  have hhi : ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤
      262144 * (a * (N - a)) := by
    have hcard_I : Fintype.card P1.I = 262144 := by
      rw [show Fintype.card P1.I = Fintype.card (Fin (2 ^ 18)) from rfl, Fintype.card_fin]
      norm_num
    have hterm : ∀ i : P1.I,
        (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a * (N - a) := by
      intro i
      let c := (S i).card
      let c' := (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
      have hsum : c + c' = N := Finset.card_filter_add_card_filter_not _
      have hquad : ∀ x y : ℕ, x + y = N → x ≤ a → x * y ≤ a * (N - a) := fun x y hxy hxa => by
        have hy : y = N - x := by omega
        rw [hy]
        zify [show x ≤ N by omega, show a ≤ N by omega]
        nlinarith
      rcases hdich i with h1 | h2
      · exact hquad c c' hsum h1
      · rw [mul_comm]; exact hquad c' c (by omega) h2
    calc ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
        ≤ ∑ _i : P1.I, a * (N - a) := Finset.sum_le_sum fun i _ => hterm i
      _ = Fintype.card P1.I * (a * (N - a)) := by simp
      _ = 262144 * (a * (N - a)) := by rw [hcard_I]
  -- Contradiction: `44908 * (7 * a * (N - a)) ≤ 44908 * N * (N - 1) ≤ 262144 * a * (N - a)`!
  have hcmp : 7 * a * (N - a) ≤ N * (N - 1) :=
    Nat.mul_le_mul hge (by omega)
  have hpos_prod : 1 ≤ a * (N - a) := by
    have : 1 ≤ N - a := by omega
    nlinarith
  have hfinal : 44908 * (7 * a * (N - a)) ≤ 262144 * (a * (N - a)) :=
    (Nat.mul_le_mul_left 44908 hcmp).trans (hlo.trans (hdouble.le.trans hhi))
  have hrew : 44908 * (7 * a * (N - a)) = 314356 * (a * (N - a)) := by ring
  rw [hrew] at hfinal
  nlinarith

/-- **Main `G = 0` Bound for `IsolatedJet22J`:**
When `G = deg_{z-fiber}(diffDiv) = 0`, `(Γ_C.card : ℚ) ≤ (49 / 5) * (Divisor.deg (poleDiv3Cap hC) : ℚ)`! -/
theorem card_le_scaled_deg_poleDiv3Cap_of_G_eq_zero
    {u del} (M : P1.ModelAt 34551 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179332 M Γ)
    (hoh_lo : 1641 ≤ M.overhead) (hoh_hi : M.overhead ≤ 3353)
    {L0 : ℕ × ℕ × ℕ} {C : Ideal Poly4}
    (hC : IsolatedCurve22J (131071 + M.overhead.toNat) L0 C)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK C hC))) = 0)
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (v_of : K → Place (RatFunc L) (FiberX L (CurveK C hC)))
    (hv_z : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK C hC)) (v_of γ)
        (evalFX hC (MvPolynomial.X (3 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C (algebraMap K L (M.label γ)))) < 1)
    (hv_Y : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK C hC)) (v_of γ)
        (evalFX hC (MvPolynomial.X (0 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK C hC))
            (algebraMap (Polynomial L) (RatFunc L) (liftPoly (F.scalar γ)))) < 1) :
    (Γ_C.card : ℚ) ≤
      (49 / 5) * (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) : ℚ) := by
  let Yk : FiberX L (CurveK C hC) := evalFX hC (MvPolynomial.X (0 : Fin 4))
  have hYk_ne : Yk ≠ 0 := fun h0 =>
    hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
      rw [← ker_evalFX hC, RingHom.mem_ker, Polynomial.aeval_X]; exact h0)
  have hY_in_S : Finsupp.single (0 : Fin 4) 1 ∈ Support3Cap L0.1 L0.2.1 L0.2.2 0 := by
    have := hC.cap_pos; simp [Support3Cap]; omega
  have hpoleY_le : poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk ≤ poleDiv3Cap hC := fun v => by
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
  have ha_pos_z : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) :=
    one_le_deg_poleDiv3Cap hC
  let a : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC)).toNat
  have ha_cast : (a : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK C hC)) (poleDiv3Cap hC) :=
    Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  have hdegY_le_a : Divisor.deg (RatFunc L) (FiberX L (CurveK C hC))
      (poleDivElem (RatFunc L) (FiberX L (CurveK C hC)) Yk) ≤ (a : ℤ) := by
    rw [ha_cast]; exact Divisor.deg_mono _ _ hpoleY_le
  let z_of : K → L := fun γ => algebraMap K L (M.label γ)
  have hz_inj : Set.InjOn z_of Γ_C := fun γ₁ _ γ₂ _ h => by
    have hlbl : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective h
    unfold P1.ModelAt.label at hlbl
    exact sub_left_inj.mp hlbl
  let s_of : K → L[X] := fun γ => liftPoly (F.scalar γ)
  have hs_inj : Set.InjOn s_of Γ_C := fun γ₁ hγ₁ γ₂ hγ₂ h =>
    F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
      (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
  have hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 134424 := fun γ hγ => by
    dsimp only [s_of, liftPoly]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
    · rw [h0, Polynomial.natDegree_zero]; omega
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      omega
  let nodeL : P1.I → L := fun i => algebraMap K L (P1.node i)
  have hnode_inj : Function.Injective nodeL :=
    (algebraMap K L).injective.comp P1.node.injective
  let wordL : P1.I → L := fun i => algebraMap K L (M.word i)
  have hagree : ∀ γ ∈ Γ_C,
      179332 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card := by
    intro γ hγ
    let B := (F.mark γ (hΓ_sub hγ)).bad
    have hsub : B.support ⊆ Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      dsimp only [s_of, liftPoly, nodeL, wordL]
      rw [Polynomial.eval_map_apply, (F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
    exact le_trans B.agreement (Finset.card_le_card hsub)
  have hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a := by
    intro i
    have hv_z' : ∀ γ ∈ Γ_C,
        Place.val (RatFunc L) (FiberX L (CurveK C hC)) (v_of γ)
          (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK C hC)) RatFunc.X -
            algebraMap (RatFunc L) (FiberX L (CurveK C hC)) (RatFunc.C (z_of γ))) < 1 := fun γ hγ => by
      rw [← evalFX_X3 hC]; exact hv_z γ hγ
    rcases zero_vert_diff_node_dichotomy (CurveK.tame_K0 C hC) hG0 Yk hYk_ne
        Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (nodeL i) (wordL i) with h1 | h2
    · left; have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h1 hdegY_le_a
      omega
    · right; have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h2 hdegY_le_a
      omega
  have hlt : Γ_C.card < 7 * a :=
    double_count_lt_seven_mul Γ_C s_of hs_inj hs_deg nodeL hnode_inj wordL hagree a ha_pos hdich
  rw [← ha_cast]
  have hnat : Γ_C.card ≤ 7 * a := by omega
  have hq : (Γ_C.card : ℚ) ≤ ((7 * a : ℕ) : ℚ) := Nat.cast_le.mpr hnat
  push_cast at hq ⊢
  linarith [Nat.cast_nonneg (α := ℚ) a]

end ZeroVertDiffCounting

end
end ZeroVertDiff7000
