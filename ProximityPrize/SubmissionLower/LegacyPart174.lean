import ProximityPrize.SubmissionLower.LegacyPart062
import ProximityPrize.SubmissionLower.LegacyPart110
import ProximityPrize.SubmissionLower.LegacyPart173
import Mathlib.Algebra.EuclideanDomain.Basic
import ProximityPrize.SubmissionLower.Sky008
import ProximityPrize.SubmissionLower.Query7108
import ProximityPrize.SubmissionLower.OverlapBasis
import ProximityPrize.SubmissionLower.LegacyPart175

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart174
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace ZeroVertDiff7000
noncomputable section
open scoped BigOperators Classical Polynomial
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 CurveFiberDeg7000 SurfaceInter7000 TameJung7000
open Bezoutian3Cap7000 Koala7000.IsolatedJet22J
section ZeroVertDiffStructure
variable {L K : Type*} [Field L] [IsAlgClosed L] [Field K] [Algebra L K]
  [Algebra (K0Field L) K] [IsScalarTower L (K0Field L) K]
  [FiniteDimensional (K0Field L) K] [Algebra.IsSeparable (K0Field L) K]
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
private def fiberZEquivFX : FiberZ L K ≃+* FiberX L K :=
  RingEquiv.refl K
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
section GaussValuation
variable {F' : Type*} [Field F'] [Algebra L F']
  [Algebra (RatFunc L) F'] [IsScalarTower L (RatFunc L) F']
  [Algebra L[X] F'] [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F']
  [Algebra (InftyRing L) F'] [IsScalarTower (InftyRing L) (RatFunc L) F']
  [IsScalarTower L (InftyRing L) F']
  [FiniteDimensional (RatFunc L) F'] [Algebra.IsSeparable (RatFunc L) F']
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
def gaussValuationPoly (w : Place L F') : Valuation (Polynomial F') (WithZero (Multiplicative ℤ)) where
  toFun := gaussVal w
  map_zero' := gaussVal_zero w
  map_one' := gaussVal_one w
  map_mul' := gaussVal_mul w
  map_add_le_max' := gaussVal_add_le w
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
end
end ZeroVertDiff7000
end
end UnitLegacyPart174

section UnitSkyQuartz
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- QuartzBase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
abbrev XField := RatFunc L
abbrev Law := MvPolynomial (Fin 4) XField
def jetDegree : Law → ℕ := weightedTotalDegree ![1,1,0,0]
def physical (H : Polynomial K) : XField := algebraMap (Polynomial L) XField (liftPoly H)
def seed (z : K) : XField := RatFunc.C (algebraMap K L z)
def point (g : Decoders) (z : K) : Fin 4 → XField :=
  ![physical (g z), physical (Polynomial.derivative (g z)), seed z, seed (σ z)]
theorem physical_injective : Function.Injective physical := by
  intro f g h
  apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  exact RatFunc.algebraMap_injective L h
theorem seed_injective : Function.Injective seed := by
  intro x y h
  exact (algebraMap K L).injective (RatFunc.C.injective h)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
structure Input (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K)
    (F : Decoders) (a : ℕ) (w : K) : Prop extends Chord r g t B V F a w where
  hits : ∀ z ∈ t, 178363 ≤ (marks r (g z)).card
  lower : a + 980 ≤ B.natDegree
  upper : B.natDegree ≤ a + 5433
theorem Input.degree71 (h : Input r g t B V F a w) {z : K} (hz : z ∈ t) :
    (g z).natDegree ≤ 136504 := by
  have h₀ := h.degree z hz
  have h₁ := h.upper
  omega
theorem Input.fixedL (h : Input r g t B V F a w) {z : K} (hz : z ∈ t) :
    (liftPoly (g z)).map (frobenius L K1.p) = liftPoly (g z) := by
  rw [← K1_14.twist_lift]
  exact congrArg liftPoly (h.fixed z hz)
theorem Input.value_inj (h : Input r g t B V F a w) :
    Set.InjOn (fun z => point g z 0) t := by
  intro x hx y hy he
  exact h.inj hx hy (physical_injective he)
def properCost (x b : ℕ) := (6*(9*b+1)*(2*x-1)+b-1)/b + 4
def unbalanced (x A b : ℕ) : ℕ :=
  properCost x b ^ 3 * b * A * (A+b) + 2130706433*(A+b)*(2*b+1) +
    10^12 + 8 * 200200^2 * x * b
inductive Fee : ℕ → ℕ → ℕ → ℕ → Prop
| cubic {x a b : ℕ} (hx : x ≤ 3) (ha : a ≤ 500) (hb : b ≤ 18) :
    Fee x a b (397*10^12)
| cubic20 {x a b : ℕ} (hx : x ≤ 3) (ha : a ≤ 500) (hb : b ≤ 20) :
    Fee x a b (401*10^12)
| cubic30 {x a b : ℕ} (hx : x ≤ 3) (ha : a ≤ 750) (hb : b ≤ 30) :
    Fee x a b (1055*10^12)
| quartic {a b : ℕ} (ha : a ≤ 500) (hb : b ≤ 5) :
    Fee 4 a b (1476*10^12)
| quartic20 {a b : ℕ} (ha : a ≤ 500) (hb : b ≤ 20) :
    Fee 4 a b (9737*10^12)
| quartic30 {a b : ℕ} (ha : a ≤ 750) (hb : b ≤ 30) :
    Fee 4 a b (23663*10^12)
| uneven {x a b A B : ℕ} (hx : 3 ≤ x) (hX : x ≤ 6) (ha : a ≤ A)
    (hA : A ≤ 30000) (hb : b ≤ B) (hB : B ≤ 30) (hne : B < a) :
    Fee x a b (unbalanced x A B)
def Counts (g : Decoders) (Γ : Finset K) (H : Law) : Prop :=
  ∀ z ∈ Γ, eval (point g z) H = 0
def Direct : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K} {F : Decoders}
    {a : ℕ} {w : K} {Γ : Finset K} {H : Law} {N : ℕ},
    Input r g t B V F a w → Γ ⊆ t → Irreducible H → degreeOf 1 H = 1 →
    0 < degreeOf 2 H → 0 < degreeOf 3 H →
    Fee (jetDegree H) (degreeOf 2 H) (degreeOf 3 H) N → Counts g Γ H → Γ.card ≤ N
end Quartz71
end
end

/- QuartzNodes -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def SplitAt (r : I → K) (g : Decoders) (Γ : Finset K) (e : ℕ) : Prop :=
  ∀ i : I, (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card ≤ e ∨
    (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card ≤ e
theorem Input.mark_difference (h : Input r g t B V F a w)
    {z y : K} (hz : z ∈ t) (hy : y ∈ t) (hne : z ≠ y) :
    41859 ≤ (marks r (g z) \ marks r (g y)).card := by
  have hp : (marks r (g z) ∩ marks r (g y)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (fun he => hne (h.inj hz hy he))) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  have hdeg := hp.trans ((Polynomial.natDegree_sub_le ..).trans
    (max_le (h.degree71 hz) (h.degree71 hy)))
  have ha := h.hits z hz
  have hs := card_sdiff_add_card_inter (marks r (g z)) (marks r (g y))
  omega
theorem disagreement_sum (r : I → K) (g : Decoders) (Γ : Finset K) :
    ∑ z ∈ Γ, ∑ y ∈ Γ, (marks r (g z) \ marks r (g y)).card =
      ∑ i : I, (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card *
        (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card := by
  let s (i : I) (z : K) : Prop := Polynomial.eval (P1.node i) (g z) = r i
  have hs (z y : K) : (marks r (g z) \ marks r (g y)).card =
      ∑ i : I, if s i z ∧ ¬ s i y then 1 else 0 := by
    rw [← card_filter]
    exact congrArg Finset.card (by ext i; simp only [marks,mem_sdiff,mem_filter,mem_univ,true_and,s])
  simp_rw [hs]
  conv_lhs =>
    enter [2,z]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hm (z : K) : (∑ y ∈ Γ, if s i z ∧ ¬ s i y then 1 else 0) =
      if s i z then (Γ.filter fun y => ¬ s i y).card else 0 := by
    by_cases h : s i z
    · simp only [h,true_and,↓reduceIte,← card_filter]
    · simp [h]
  simp_rw [hm]
  rw [sum_ite,sum_const_zero,add_zero,sum_const,smul_eq_mul]
theorem Input.dichotomy_compare (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) {e : ℕ}
    (he : 2 * e ≤ Γ.card) (hd : SplitAt r g Γ e) :
    41859 * (Γ.card * (Γ.card - 1)) ≤ 262144 * (e * (Γ.card - e)) := by
  have hlo : 41859 * (Γ.card * (Γ.card - 1)) ≤
      ∑ z ∈ Γ, ∑ y ∈ Γ, (marks r (g z) \ marks r (g y)).card := by
    calc
      _ = ∑ z ∈ Γ, ∑ _y ∈ Γ.erase z, 41859 := by
        have h1 : ∀ z ∈ Γ, ∑ _y ∈ Γ.erase z, 41859 = (Γ.card - 1) * 41859 := by
          intro z hz
          rw [sum_const,card_erase_of_mem hz,smul_eq_mul]
        rw [sum_congr rfl h1,sum_const,smul_eq_mul]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun z hz => ?_
        refine le_trans ?_ (sum_le_sum_of_subset (erase_subset z Γ))
        refine sum_le_sum fun y hy => ?_
        exact h.mark_difference (hΓ hz) (hΓ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
  rw [disagreement_sum] at hlo
  have hhi : ∑ i : I, (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card *
      (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card ≤
      262144 * (e * (Γ.card - e)) := by
    calc
      _ ≤ ∑ _ : I, e * (Γ.card - e) := by
        refine sum_le_sum fun i _ => ?_
        let c := (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card
        let d := (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card
        have hsum : c + d = Γ.card := card_filter_add_card_filter_not _
        have hquad : ∀ x y : ℕ, x + y = Γ.card → x ≤ e → x * y ≤ e * (Γ.card - e) := by
          intro x y hxy hxe
          have hy : y = Γ.card - x := by omega
          rw [hy]
          zify [show x ≤ Γ.card by omega,show e ≤ Γ.card by omega]
          nlinarith
        rcases hd i with h1|h2
        · exact hquad c d hsum h1
        · rw [mul_comm]
          exact hquad d c (by omega) h2
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  exact hlo.trans hhi
theorem Input.lt_seven (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) {e : ℕ} (he : 1 ≤ e)
    (hd : SplitAt r g Γ e) : Γ.card < 7 * e := by
  by_contra! hlarge
  have hcmp : 7 * e * (Γ.card - e) ≤ Γ.card * (Γ.card - 1) := Nat.mul_le_mul hlarge (by omega)
  have hpos : 0 < e * (Γ.card - e) := Nat.mul_pos he (by omega)
  have hval := (Nat.mul_le_mul_left 41859 hcmp).trans (h.dichotomy_compare hΓ (by omega) hd)
  rw [mul_assoc 7] at hval
  omega
end Quartz71
end
end

/- QuartzPacket -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
namespace Curve
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala6971.Order2 (hasse2)
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.ShiftedBasis (shiftedGen)
structure Model where
  word : I → K
  overhead : ℤ
  shift : K
def Model.label (M : Model) (z : K) := z - M.shift
structure Agrees where
  support : Finset I
  agreement : 178363 ≤ support.card
structure Mark (M : Model) (S : Polynomial K) where
  bad : Agrees
  scalar_degree : S = 0 ∨ (S.natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead
  scalar_hits : ∀ i ∈ bad.support, S.eval (P1.node i) = M.word i
structure Family (M : Model) (Γ : Finset K) where
  scalar : Decoders
  mark : ∀ z ∈ Γ, Mark M (scalar z)
  distinct : Set.InjOn scalar Γ
def model (r : I → K) (h : ℕ) : Model := ⟨r,h,0⟩
def fromInput (h : Input r g t B V F a w) : Family (model r (B.natDegree-a)) t where
  scalar := g
  mark z hz :=
    { bad := ⟨marks r (g z),h.hits z hz⟩
      scalar_degree := by
        right
        have h₀ := h.degree z hz
        have h₁ := h.lower
        simp only [model]
        omega
      scalar_hits := fun i hi => (Finset.mem_filter.mp hi).2 }
  distinct := h.inj
structure Keep where
  first : Bool
  second : Bool
def full : Keep := ⟨true,true⟩
def first : Keep := ⟨true,false⟩
def value : Keep := ⟨false,false⟩
def Admissible (keep : Keep) (L0 : Cap4) : Prop :=
  (keep.first = true ∨ L0.2.1 = 0) ∧ (keep.second = true ∨ L0.2.2.1 = 0)
def selectedJet (keep : Keep) (M : Model) {Γ : Finset K}
    (F : Family M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, if keep.first then ι sL.derivative else 0, if keep.second then ι (hasse2 sL) else 0,
    ι (Polynomial.C (algebraMap K L (M.label γ)))]
def jetPoint (M : Model) {Γ : Finset K} (F : Family M Γ) (γ : K) :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), ι (Polynomial.C (algebraMap K L (M.label γ)))]
theorem eval_shift_selected (keep : Keep) (M : Model)
    {Γ : Finset K} (F : Family M Γ) (γ : K) (a b : L[X] × L[X]) (d t : ℕ)
    (idx : ℕ × ℕ × ℕ × ℕ) (hc : (keep.first = true ∨ idx.2.2.1 = 0) ∧
      (keep.second = true ∨ idx.2.2.2 = 0)) :
    MvPolynomial.aeval (selectedJet keep M F γ) (shiftedGen a b d t idx) =
      MvPolynomial.aeval (jetPoint M F γ) (shiftedGen a b d t idx) := by
  rcases hc with ⟨h₁|h₁,h₂|h₂⟩ <;>
    simp [selectedJet,jetPoint,shiftedGen,Koala7014.ShiftedBasis.linFormY,h₁,h₂]
end Curve
end Quartz71
end
end

/- QuartzZero -/
section
/- Adapted from ZeroVertDiff7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Quartz71.Curve
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000
open ZeroVertDiff7000 (zero_vert_diff_node_dichotomy)
open Bezoutian4Cap7014
open Koala7000.IsolatedJet22J (Poly4 BaseField)
open Koala7014.Bezout4Cap (Cap4 Support4Cap Support4Cap_finite)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)
lemma double_count_lt_seven_mul_7014 {ι : Type*} (Γ_C : Finset ι) (s_of : ι → L[X])
    (hs_inj : Set.InjOn s_of Γ_C)
    (hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 136504)
    (nodeL : P1.I → L) (hnode_inj : Function.Injective nodeL)
    (wordL : P1.I → L)
    (hagree : ∀ γ ∈ Γ_C,
      178363 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card)
    (a : ℕ) (ha_pos : 1 ≤ a)
    (hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a) :
    Γ_C.card < 7 * a := by
  by_contra hge; push Not at hge
  let N : ℕ := Γ_C.card
  let A : ι → Finset P1.I := fun γ =>
    Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i
  let S : P1.I → Finset ι := fun i =>
    Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i
  have hdiff_ge : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C, γ₁ ≠ γ₂ → 41859 ≤ (A γ₁ \ A γ₂).card := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    let dPoly : L[X] := s_of γ₁ - s_of γ₂
    have hd_ne : dPoly ≠ 0 := sub_ne_zero.mpr fun h => hne (hs_inj hγ₁ hγ₂ h)
    have hd_deg : dPoly.natDegree ≤ 136504 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hs_deg γ₁ hγ₁) (hs_deg γ₂ hγ₂))
    have hinter_le : (A γ₁ ∩ A γ₂).card ≤ 136504 := by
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
        _ ≤ 136504 := hd_deg
    have hsplit : (A γ₁ \ A γ₂).card + (A γ₁ ∩ A γ₂).card = (A γ₁).card :=
      Finset.card_sdiff_add_card_inter (A γ₁) (A γ₂)
    have hA1 : 178363 ≤ (A γ₁).card := hagree γ₁ hγ₁
    omega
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
      _ = ∑ i : P1.I, (S i).card *
            (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hinner : ∀ γ₁ ∈ Γ_C,
              (∑ γ₂ ∈ Γ_C.erase γ₁,
                if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i
                then 1 else 0) =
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
  have hlo : 41859 * (N * (N - 1)) ≤
      ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card := by
    calc 41859 * (N * (N - 1))
        = ∑ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41859 := by
          have h1 : ∀ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41859 = (N - 1) * 41859 := fun γ₁ hγ₁ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem hγ₁, smul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card :=
          Finset.sum_le_sum fun γ₁ hγ₁ => Finset.sum_le_sum fun γ₂ hγ₂ =>
            hdiff_ge γ₁ hγ₁ γ₂ (Finset.mem_erase.mp hγ₂).2 (Finset.mem_erase.mp hγ₂).1.symm
  have hhi : ∑ i : P1.I, (S i).card *
        (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤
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
  have hcmp : 7 * a * (N - a) ≤ N * (N - 1) :=
    Nat.mul_le_mul hge (by omega)
  have hpos_prod : 1 ≤ a * (N - a) := by
    have : 1 ≤ N - a := by omega
    nlinarith
  have hfinal : 41859 * (7 * a * (N - a)) ≤ 262144 * (a * (N - a)) :=
    (Nat.mul_le_mul_left 41859 hcmp).trans (hlo.trans (hdouble.le.trans hhi))
  have hrew : 41859 * (7 * a * (N - a)) = 293013 * (a * (N - a)) := by ring
  rw [hrew] at hfinal
  nlinarith
theorem card_le_mode1_mul_deg_poleDiv4Cap_of_G_eq_zero
    (M : Model) {Γ : Finset K}
    (F : Family M Γ)
    (hoh_lo : 0 ≤ M.overhead) (hoh_hi : M.overhead ≤ 5433)
    {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 178363 (131071 + M.overhead.toNat) L0 C)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) = 0)
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (v_of : K → Place (RatFunc L) (FiberX L (CurveK4 C hC)))
    (hv_z : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
        (evalFX hC (MvPolynomial.X (3 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (RatFunc.C (algebraMap K L (M.label γ)))) < 1)
    (hv_Y : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
        (evalFX hC (MvPolynomial.X (0 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (algebraMap (Polynomial L) (RatFunc L) (liftPoly (F.scalar γ)))) < 1) :
    (Γ_C.card : ℚ) ≤
      (89 / 10 : ℚ) * (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) := by
  let Yk : FiberX L (CurveK4 C hC) := evalFX hC (MvPolynomial.X (0 : Fin 4))
  have hYk_ne : Yk ≠ 0 := fun h0 =>
    hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
      rw [← ker_evalFX hC, RingHom.mem_ker, Polynomial.aeval_X]; exact h0)
  have hY_in_S : Finsupp.single (0 : Fin 4) 1 ∈ Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 := by
    have := hC.cap_pos; simp [Support4Cap]; omega
  have hpoleY_le : poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk ≤ poleDiv4Cap hC := fun v => by
    rw [poleDivElem_apply hYk_ne v, poleDiv4Cap, poleDivOfSet_apply]
    have hm := (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr hY_in_S
    have hsup := Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
    have hX0 : MvPolynomial.monomial (Finsupp.single (0 : Fin 4) 1) (1 : BaseField) =
        MvPolynomial.X 0 := rfl
    rw [hX0] at hsup
    have hsupZ : (((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat : ℕ) : ℤ) ≤
        _ := Int.ofNat_le.mpr hsup
    omega
  have ha_pos_z : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :=
    one_le_deg_poleDiv4Cap hC
  let a : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC)).toNat
  have ha_cast : (a : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :=
    Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  have hdegY_le_a : Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
      (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk) ≤ (a : ℤ) := by
    rw [ha_cast]; exact Divisor.deg_mono _ _ hpoleY_le
  let z_of : K → L := fun γ => algebraMap K L (M.label γ)
  have hz_inj : Set.InjOn z_of Γ_C := fun γ₁ _ γ₂ _ h => by
    have hlbl : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective h
    unfold Model.label at hlbl
    exact sub_left_inj.mp hlbl
  let s_of : K → L[X] := fun γ => liftPoly (F.scalar γ)
  have hs_inj : Set.InjOn s_of Γ_C := fun γ₁ hγ₁ γ₂ hγ₂ h =>
    F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
      (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
  have hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 136504 := fun γ hγ => by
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
      178363 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card := by
    intro γ hγ
    let B := (F.mark γ (hΓ_sub hγ)).bad
    have hsub : B.support ⊆
        Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i := by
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
        Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
          (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ))) < 1 :=
      fun γ hγ => by rw [← evalFX_X3 hC]; exact hv_z γ hγ
    rcases zero_vert_diff_node_dichotomy (CurveK4.tame_K0 C hC) hG0 Yk hYk_ne
        Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (nodeL i) (wordL i) with h1 | h2
    · left
      have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h1 hdegY_le_a
      omega
    · right
      have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h2 hdegY_le_a
      omega
  have hlt : Γ_C.card < 7 * a :=
    double_count_lt_seven_mul_7014 Γ_C s_of hs_inj hs_deg nodeL hnode_inj wordL hagree a ha_pos
      hdich
  rw [← ha_cast]
  have hq : (Γ_C.card : ℚ) ≤ 7 * (a : ℚ) := by
    have hnat : Γ_C.card ≤ 7 * a := le_of_lt hlt
    exact_mod_cast hnat
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  push_cast
  linarith
end
end Quartz71.Curve
end
end UnitSkyQuartz

section UnitSky010
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzLifts -/
section
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Quartz71.Curve
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1 scaled_max_le_Kcost1)
lemma fieldHom_injective {E₁ E₂ : Type*} [Field E₁] [Field E₂] (f : E₁ →+* E₂) :
    Function.Injective f := fun a b h => by
  by_contra hne
  have h1 := congr_arg f (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
  rw [map_mul, map_sub, map_one, h, sub_self, zero_mul] at h1
  exact zero_ne_one h1
lemma exists_finPlace_of_jetPoint {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C)
    (pt : Fin 4 → BaseField)
    (hpt_vanish : ∀ f ∈ C, MvPolynomial.aeval pt f = 0)
    (zL : L) (hpt3 : pt 3 = algebraMap (Polynomial L) BaseField (Polynomial.C zL)) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
      v.asIdeal.under (RatFunc L)[X] =
        Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X]) ∧
      (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1) ∧
      (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC))
        (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
          (baseFieldEquivRatFunc (MvPolynomial.aeval pt p))) < 1) := by
  let ev : Poly4 →+* BaseField := (MvPolynomial.aeval pt).toRingHom
  have hev_congr : ∀ p q : Poly4, evalFX hC p = evalFX hC q → ev p = ev q := fun p q hEq => by
    have hsub : p - q ∈ C := by
      rw [← ker_evalFX hC, RingHom.mem_ker, map_sub, hEq, sub_self]
    have h0 : ev (p - q) = 0 := hpt_vanish (p - q) hsub
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  let A : Subring (FiberX L (CurveK4 C hC)) := (evalFX hC).range
  let φ_pt : A →+* BaseField :=
    { toFun := fun x => ev x.2.choose
      map_one' := by
        have hEq : evalFX hC (1 : A).2.choose = evalFX hC 1 := by
          rw [(1 : A).2.choose_spec, map_one]; rfl
        rw [hev_congr _ 1 hEq, map_one]
      map_mul' := fun x y => by
        have hEq : evalFX hC (x * y).2.choose = evalFX hC (x.2.choose * y.2.choose) := by
          rw [(x * y).2.choose_spec, map_mul, x.2.choose_spec, y.2.choose_spec]; rfl
        rw [hev_congr _ _ hEq, map_mul]
      map_zero' := by
        have hEq : evalFX hC (0 : A).2.choose = evalFX hC 0 := by
          rw [(0 : A).2.choose_spec, map_zero]; rfl
        rw [hev_congr _ 0 hEq, map_zero]
      map_add' := fun x y => by
        have hEq : evalFX hC (x + y).2.choose = evalFX hC (x.2.choose + y.2.choose) := by
          rw [(x + y).2.choose_spec, map_add, x.2.choose_spec, y.2.choose_spec]; rfl
        rw [hev_congr _ _ hEq, map_add] }
  have hφ_eval : ∀ p : Poly4, φ_pt ⟨evalFX hC p, ⟨p, rfl⟩⟩ = ev p := fun p =>
    hev_congr _ p (⟨p, rfl⟩ : ∃ q, evalFX hC q = evalFX hC p).choose_spec
  let I : Ideal A := RingHom.ker φ_pt
  have hI_ne_top : I ≠ ⊤ := fun htop => by
    have h1 : (1 : A) ∈ I := by rw [htop]; trivial
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨V, hA_le_V, hI_nonunits⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (K := FiberX L (CurveK4 C hC)) I hI_ne_top
  have hPoly4_V : ∀ p : Poly4, evalFX hC p ∈ V := fun p => hA_le_V ⟨p, rfl⟩
  have hRF_V : ∀ r : RatFunc L, algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) r ∈ V :=
    fun r => by
      have hEq : algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) r =
          evalFX hC (MvPolynomial.C (baseFieldEquivRatFunc.symm r)) := by
        rw [evalFX_C, AlgEquiv.apply_symm_apply]
      rw [hEq]; exact hPoly4_V _
  have hsub_nonunits : ∀ p : Poly4,
      evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
          (baseFieldEquivRatFunc (MvPolynomial.aeval pt p)) ∈ V.nonunits := fun p => by
    let q : Poly4 := p - MvPolynomial.C (MvPolynomial.aeval pt p)
    have hq_eq : evalFX hC q =
        evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
          (baseFieldEquivRatFunc (MvPolynomial.aeval pt p)) := by
      dsimp only [q]; rw [map_sub, evalFX_C]
    rw [← hq_eq]
    refine hI_nonunits ⟨⟨evalFX hC q, ⟨q, rfl⟩⟩, ?_, rfl⟩
    show φ_pt ⟨evalFX hC q, ⟨q, rfl⟩⟩ = 0
    rw [hφ_eval q]
    change MvPolynomial.aeval pt (p - MvPolynomial.C (MvPolynomial.aeval pt p)) = 0
    rw [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hbase_zL : baseFieldEquivRatFunc (pt 3) = RatFunc.C zL := by
    rw [hpt3, baseFieldEquivRatFunc_algebraMap]; rfl
  have hz_nonunits :
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL) ∈ V.nonunits := by
    have h := hsub_nonunits (MvPolynomial.X (3 : Fin 4))
    rwa [evalFX_X3 hC, MvPolynomial.aeval_X, hbase_zL] at h
  have hz_diff_ne :
      algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X : RatFunc (RatFunc L)) -
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL) ≠ 0 := by
    have hrew :
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X : RatFunc (RatFunc L)) -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL) =
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
          (RatFunc.X - RatFunc.C (RatFunc.C zL)) := by
      rw [map_sub]; congr 1
    rw [hrew]
    refine (map_ne_zero_iff _
      (fieldHom_injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))))).mpr ?_
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
      (Polynomial.X_sub_C_ne_zero (RatFunc.C zL))
  have hV_ne_top : V ≠ ⊤ := fun htop => by
    have hlt1 : V.valuation (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL)) < 1 := hz_nonunits
    have hinvV : (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL))⁻¹ ∈ V := by
      rw [htop]; trivial
    have hinv_le1 : V.valuation
        (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
          algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL))⁻¹ ≤ 1 :=
      V.valuation_le_one ⟨_, hinvV⟩
    have hmul := mul_le_mul' (le_refl (V.valuation
      (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL)))) hinv_le1
    rw [← map_mul, mul_inv_cancel₀ hz_diff_ne, map_one, mul_one] at hmul
    exact not_le_of_gt hlt1 hmul
  obtain ⟨P, hP_eq, _⟩ :=
    SurfaceInter7000.exists_unique_place_of_valuationSubring (C := RatFunc L)
      (L := FiberX L (CurveK4 C hC)) V hRF_V hV_ne_top
  cases hP_case : P with
  | inr w =>
    exfalso
    have hz_in_V :
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
          (RatFunc.X : RatFunc (RatFunc L)) ∈ V := by
      rw [← evalFX_X3 hC]; exact hPoly4_V (MvPolynomial.X 3)
    rw [← hP_eq, hP_case, Valuation.mem_valuationSubring_iff] at hz_in_V
    have hX0 :
        algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
          (RatFunc.X : RatFunc (RatFunc L)) ≠ 0 :=
      (map_ne_zero_iff _
        (fieldHom_injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))))).mpr
        RatFunc.X_ne_zero
    have hp := congr_arg (fun D : Divisor (RatFunc L) (FiberX L (CurveK4 C hC)) => D (Sum.inr w))
      (poleDivElem_X (F := RatFunc L) (K := FiberX L (CurveK4 C hC)))
    rw [poleDivElem_apply hX0, poleDivX_inr] at hp
    have hram := Place.ramificationIdx_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w)
    change 1 ≤ w.asIdeal.ramificationIdx (InftyRing (RatFunc L)) at hram
    have hord_neg : Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w)
        (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X) < 0 := by omega
    rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inr w) hX0,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at hz_in_V
    omega
  | inl v =>
    rw [hP_case] at hP_eq
    have hval_le_iff :
        ∀ x : FiberX L (CurveK4 C hC), v.valuation (FiberX L (CurveK4 C hC)) x ≤ 1 ↔ x ∈ V :=
      fun x => by rw [← hP_eq]; exact (Valuation.mem_valuationSubring_iff _ x).symm
    have hval_lt_of_nonunits : ∀ x : FiberX L (CurveK4 C hC),
        x ∈ V.nonunits → v.valuation (FiberX L (CurveK4 C hC)) x < 1 := fun x hx => by
      have hxV : x ∈ V := V.nonunits_subset hx
      have hle : v.valuation (FiberX L (CurveK4 C hC)) x ≤ 1 := (hval_le_iff x).mpr hxV
      refine lt_of_le_of_ne hle fun heq => ?_
      have hx0 : x ≠ 0 := fun h0 => by rw [h0, map_zero] at heq; exact zero_ne_one heq
      have hinvV : x⁻¹ ∈ V := (hval_le_iff x⁻¹).mp (by rw [map_inv₀, heq, inv_one])
      have hlt1 : V.valuation x < 1 := hx
      have hinv_le1 : V.valuation x⁻¹ ≤ 1 := V.valuation_le_one ⟨x⁻¹, hinvV⟩
      have hmul := mul_le_mul' (le_refl (V.valuation x)) hinv_le1
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one, mul_one] at hmul
      exact not_le_of_gt hlt1 hmul
    have hunder : v.asIdeal.under (RatFunc L)[X] =
        Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X]) := by
      have hirr : Irreducible (Polynomial.X - Polynomial.C (RatFunc.C zL) : (RatFunc L)[X]) :=
        Polynomial.irreducible_X_sub_C (RatFunc.C zL)
      have hmax : (Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} :
          Set (RatFunc L)[X])).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hirr
      have hmem : Polynomial.X - Polynomial.C (RatFunc.C zL) ∈ v.asIdeal.under (RatFunc L)[X] := by
        rw [Ideal.mem_comap, ← v.intValuation_lt_one_iff_mem,
          ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap
            (K := FiberX L (CurveK4 C hC))]
        change v.valuation (FiberX L (CurveK4 C hC))
          (algebraMap (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) (FiberX L (CurveK4 C hC))
            (algebraMap (RatFunc L)[X] (O_fin (RatFunc L) (FiberX L (CurveK4 C hC)))
              (Polynomial.X - Polynomial.C (RatFunc.C zL)))) < 1
        rw [← IsScalarTower.algebraMap_apply (RatFunc L)[X]
          (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) (FiberX L (CurveK4 C hC)), map_sub]
        have hXeq : algebraMap (RatFunc L)[X] (FiberX L (CurveK4 C hC)) Polynomial.X =
            algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X := by
          rw [IsScalarTower.algebraMap_apply (RatFunc L)[X] (RatFunc (RatFunc L))
            (FiberX L (CurveK4 C hC))]
          rfl
        have hCeq :
            algebraMap (RatFunc L)[X] (FiberX L (CurveK4 C hC)) (Polynomial.C (RatFunc.C zL)) =
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C zL) :=
          (IsScalarTower.algebraMap_apply (RatFunc L) (RatFunc L)[X]
            (FiberX L (CurveK4 C hC)) (RatFunc.C zL)).symm
        rw [hXeq, hCeq]
        exact hval_lt_of_nonunits _ hz_nonunits
      have hle : Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C zL)} : Set (RatFunc L)[X]) ≤
          v.asIdeal.under (RatFunc L)[X] := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      have hne_top : v.asIdeal.under (RatFunc L)[X] ≠ ⊤ := fun htop =>
        v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal
          (show (1 : O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) ∈ v.asIdeal from by
            have h1 : (1 : (RatFunc L)[X]) ∈ v.asIdeal.under (RatFunc L)[X] := by
              rw [htop]; trivial
            simpa using h1) isUnit_one)
      exact (hmax.eq_of_le hne_top hle).symm
    exact ⟨v, hunder, fun p => (hval_le_iff _).mpr (hPoly4_V p),
      fun p => hval_lt_of_nonunits _ (hsub_nonunits p)⟩
lemma toFX_aeval_Xk {K' : Type*} [Field K'] [Algebra L K']
    [Algebra (K0Field L) K'] [IsScalarTower L (K0Field L) K'] (p : Polynomial L) :
    toFX L K' (Polynomial.aeval (R := L) (Xk L K') p) =
      algebraMap (RatFunc L) (FiberX L K') (algebraMap (Polynomial L) (RatFunc L) p) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    congr 1
    · rw [IsScalarTower.algebraMap_apply L (K0Field L) K']; rfl
lemma residue_eq_aeval_of_place_val_lt {K' : Type*} [Field K'] [Algebra L K']
    [Algebra (K0Field L) K'] [IsScalarTower L (K0Field L) K']
    [FiniteDimensional (K0Field L) K'] [Algebra.IsSeparable (K0Field L) K']
    (S : SmoothProjSurface L K') (hnoX : NoBasePt S (Xk L K'))
    (D : { D : S.toProjModel.PrimeDiv // IsHorizX S D })
    (x : K') (p : Polynomial L)
    (hx_le : Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D) (toFX L K' x) ≤ 1)
    (hlt : Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D)
      (toFX L K' x - algebraMap (RatFunc L) (FiberX L K') (algebraMap L[X] (RatFunc L) p)) < 1) :
    ∃ (hxD : x ∈ D.1.1) (hXD : Xk L K' ∈ D.1.1),
      IsLocalRing.residue D.1.1 ⟨x, hxD⟩ =
        Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K', hXD⟩) p := by
  have hxD : x ∈ D.1.1 := by
    have hsub := horizPrimeDivEquivPlace_subring S hnoX D
    have hm : x ∈ dvrValuationSubring D.1.1 := by rw [hsub]; exact hx_le
    exact hm
  have hXD : Xk L K' ∈ D.1.1 := by
    have h := D.2 (RatFunc.X : RatFunc L)
    rwa [baseHomX_X] at h
  refine ⟨hxD, hXD, ?_⟩
  let aX : D.1.1 := ⟨Xk L K', hXD⟩
  have haeval_val : (Polynomial.aeval (R := L) aX p).1 = Polynomial.aeval (R := L) (Xk L K') p :=
    (Polynomial.aeval_algHom_apply D.1.1.val aX p).symm
  have hdiff_in_D : x - Polynomial.aeval (R := L) (Xk L K') p ∈ D.1.1 := by
    rw [← haeval_val]; exact D.1.1.sub_mem hxD (Polynomial.aeval aX p).2
  have hdiff_max :
      (⟨x, hxD⟩ - Polynomial.aeval (R := L) aX p : D.1.1) ∈ IsLocalRing.maximalIdeal D.1.1 := by
    by_cases h0 : x - Polynomial.aeval (R := L) (Xk L K') p = 0
    · have hsub0 : (⟨x, hxD⟩ - Polynomial.aeval (R := L) aX p : D.1.1) = 0 :=
        Subtype.ext (by change x - (Polynomial.aeval (R := L) aX p).1 = 0; rw [haeval_val]; exact h0)
      rw [hsub0]; exact (IsLocalRing.maximalIdeal D.1.1).zero_mem
    · have hord_pos : 0 < S.ordVal D.1 (x - Polynomial.aeval (R := L) (Xk L K') p) := by
        rw [horizPrimeDivEquivPlace_ord S hnoX D]
        have hfx0 : toFX L K' (x - Polynomial.aeval (R := L) (Xk L K') p) ≠ 0 :=
          (map_ne_zero_iff (toFX L K') (toFX L K').injective).mpr h0
        have hlt' : Place.val (RatFunc L) (FiberX L K') (horizPrimeDivEquivPlace S hnoX D)
            (toFX L K' (x - Polynomial.aeval (R := L) (Xk L K') p)) < 1 := by
          rw [map_sub, toFX_aeval_Xk]; exact hlt
        rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L K') _ hfx0,
          ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt'
        omega
      have hmem_m := ((dvrOrd_pos_iff D.1.1 h0).mp hord_pos).2
      have hEq_sub : (⟨x, hxD⟩ - Polynomial.aeval (R := L) aX p : D.1.1) =
          ⟨x - Polynomial.aeval (R := L) (Xk L K') p, hdiff_in_D⟩ :=
        Subtype.ext (by change x - (Polynomial.aeval (R := L) aX p).1 = _; rw [haeval_val])
      rwa [hEq_sub]
  rw [← sub_eq_zero]
  have hres_aeval : ∀ q : Polynomial L,
      Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
        IsLocalRing.residue D.1.1 (Polynomial.aeval (R := L) aX q) := fun q => by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_X,
        map_mul, map_pow]
      rfl
  rw [hres_aeval p, ← map_sub]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr hdiff_max
lemma residue_aeval_ne_zero_of_ne_zero {K' : Type*} [Field K'] [Algebra L K']
    [Algebra (K0Field L) K'] [IsScalarTower L (K0Field L) K']
    [FiniteDimensional (K0Field L) K'] [Algebra.IsSeparable (K0Field L) K']
    (S : SmoothProjSurface L K')
    (D : { D : S.toProjModel.PrimeDiv // IsHorizX S D })
    (p : Polynomial L) (hp : p ≠ 0) (hXD : Xk L K' ∈ D.1.1) :
    Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K', hXD⟩) p ≠ 0 := by
  let r : RatFunc L := algebraMap L[X] (RatFunc L) p
  have hr0 : r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hp
  have hmem_r : baseHomX L K' r ∈ D.1.1 := D.2 r
  have hmem_rinv : baseHomX L K' r⁻¹ ∈ D.1.1 := D.2 r⁻¹
  have hprod : (⟨baseHomX L K' r, hmem_r⟩ : D.1.1) * ⟨baseHomX L K' r⁻¹, hmem_rinv⟩ = 1 := by
    apply Subtype.ext
    change baseHomX L K' r * baseHomX L K' r⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hr0, map_one]
  have hres_ne : IsLocalRing.residue D.1.1 ⟨baseHomX L K' r, hmem_r⟩ ≠ 0 := fun h0 => by
    have h1 := congr_arg (IsLocalRing.residue D.1.1) hprod
    rw [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  let aX : D.1.1 := ⟨Xk L K', hXD⟩
  have hres_aeval : ∀ q : Polynomial L,
      Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
        IsLocalRing.residue D.1.1 (Polynomial.aeval (R := L) aX q) := fun q => by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_X,
        map_mul, map_pow]
      rfl
  have haeval_eq : Polynomial.aeval (R := L) aX p = ⟨baseHomX L K' r, hmem_r⟩ := by
    apply Subtype.ext
    change D.1.1.val (Polynomial.aeval (R := L) aX p) = baseHomX L K' (algebraMap L[X] (RatFunc L) p)
    rw [← Polynomial.aeval_algHom_apply D.1.1.val aX p, baseHomX_poly]
    rfl
  rw [hres_aeval p, haeval_eq]
  exact hres_ne
def mobile4CapFinset {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) : Finset (CurveK4 C hC) :=
  (((Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset).image
    fun m => CurveK4.fromPoly4 C hC (MvPolynomial.monomial m (1 : BaseField))).filter (· ≠ 0)
lemma exists_exp_of_mem_mobile4CapFinset {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {x : CurveK4 C hC} (hx : x ∈ mobile4CapFinset hC) :
    ∃ e ∈ Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
      x = CurveK4.fromPoly4 C hC (MvPolynomial.monomial e (1 : BaseField)) := by
  obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  exact ⟨e, (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp he, hEq.symm⟩
lemma mobile4Cap_spans_FX {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) :
    Submodule.span (RatFunc (RatFunc L))
      (((mobile4CapFinset hC).image (toFX L (CurveK4 C hC)) : Finset (FiberX L (CurveK4 C hC))) :
        Set (FiberX L (CurveK4 C hC))) = ⊤ := by
  rw [eq_top_iff, ← support4Cap3_spans_curveK hC]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  by_cases hm0 : CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) (1 : BaseField)) = 0
  · rw [hm0, map_zero]
    exact Submodule.zero_mem _
  · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨embed3 m, ?_, rfl⟩, hm0⟩
    refine (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr ?_
    simpa [Support4Cap, Support4Cap3, embed3] using hm
lemma mobile4Cap_missing_lifts_bound (keep : Keep)
    (M : Model) {Γ : Finset K} (F : Family M Γ)
    {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4} (hC : IsolatedCurve22J_7014 T k L0 C)
    (Γ_C : Finset K)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p))) < 1) :
    let Γ_miss := Γ_C.filter fun γ =>
      Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1
    2 * (Γ_miss.card : ℤ) +
      Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
        (diffDiv (RatFunc L) (FiberX L (CurveK4 C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) := by
  dsimp only
  let S_fin := mobile4CapFinset hC
  have hS_rr_FX : ((S_fin.image (toFX L (CurveK4 C hC)) : Finset (FiberX L (CurveK4 C hC))) :
      Set (FiberX L (CurveK4 C hC))) ⊆
      (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :
        Set (FiberX L (CurveK4 C hC))) := by
    rintro _ hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_mobile4CapFinset hC hx
    exact monomial_mem_rrSpace_poleDivOfSet hC he
  have htame_FX : ringChar (RatFunc L) = 0 ∨
      Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) < ringChar (RatFunc L) := by
    rw [FiberX.ringChar_ratFunc L, FiberX.finrank_eq]
    exact CurveK4.tame_K0 C hC
  let Γ_miss := Γ_C.filter fun γ =>
    Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent (RatFunc (RatFunc L))
      ((S_fin.image (toFX L (CurveK4 C hC)) : Finset (FiberX L (CurveK4 C hC))) :
        Set (FiberX L (CurveK4 C hC)))
  let b_basis : Module.Basis b (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) :=
    Module.Basis.mk hb_li
      (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, mobile4Cap_spans_FX hC])
  have : Finite b := Module.Finite.finite_basis b_basis
  let : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) :=
    (Module.finrank_eq_card_basis b_basis).symm
  let e_b : Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) ≃ b :=
    (Fintype.equivFinOfCardEq hcard).symm
  let s : Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) →
      FiberX L (CurveK4 C hC) :=
    fun i => (e_b i : FiberX L (CurveK4 C hC))
  have hs_exp : ∀ i, ∃ e ∈ Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
      s i = evalFX hC (MvPolynomial.monomial e (1 : BaseField)) := fun i => by
    have hmem : s i ∈ S_fin.image (toFX L (CurveK4 C hC)) := Finset.mem_coe.mp (hb_sub (e_b i).2)
    obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hmem
    obtain ⟨e, he, rfl⟩ := exists_exp_of_mem_mobile4CapFinset hC hx
    exact ⟨e, he, hEq.symm⟩
  let mkZ : K → RatFunc L := fun γ => RatFunc.C (algebraMap K L (M.label γ))
  have hmkZ_inj : Function.Injective mkZ := fun γ₁ γ₂ h => by
    have h1 : Polynomial.C (algebraMap K L (M.label γ₁)) =
        Polynomial.C (algebraMap K L (M.label γ₂)) :=
      IsFractionRing.injective L[X] (RatFunc L) h
    have h2 : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective (Polynomial.C_injective h1)
    unfold Model.label at h2
    exact sub_left_inj.mp h2
  let T_miss : Finset (RatFunc L) := Γ_miss.image mkZ
  have hT_card : T_miss.card = Γ_miss.card := Finset.card_image_of_injective _ hmkZ_inj
  have hs_indep : LinearIndependent (RatFunc (RatFunc L)) s := hb_li.comp e_b e_b.injective
  have hbound := ConstFiber.missing_rational_lifts_bound_tame (RatFunc L) (FiberX L (CurveK4 C hC))
    htame_FX hs_indep (fun i => hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
      intro t₀ ht₀
      obtain ⟨γ, hγm, rfl⟩ := Finset.mem_image.mp ht₀
      have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγm).1
      have hdeg_ne1 : Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1 :=
        (Finset.mem_filter.mp hγm).2
      refine ⟨v_of γ, hv_under γ hγC, ?_⟩
      have hΔ_nn : 0 ≤ poleDiv4Cap hC (Sum.inl (v_of γ)) := poleDivOfSet_nonneg hC _ _
      by_cases hΔ0 : poleDiv4Cap hC (Sum.inl (v_of γ)) = 0
      · right
        refine ⟨hΔ0, ?_, fun i => ?_⟩
        · have := Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)); omega
        · obtain ⟨e, _, hs_eq⟩ := hs_exp i
          refine ⟨baseFieldEquivRatFunc
            (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.monomial e (1 : BaseField))), ?_⟩
          rw [hs_eq]; exact hv_lt γ hγC (MvPolynomial.monomial e 1)
      · left
        intro i
        obtain ⟨e, _, hs_eq⟩ := hs_exp i
        rw [hs_eq]
        exact (hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
          (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
  rwa [hT_card] at hbound
end
end Quartz71.Curve
end

/- QuartzMobile -/
section
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Quartz71.Curve
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1 scaled_max_le_Kcost1)



abbrev ShortFrame (L0 : Cap4) (Q : Finset Poly4) : Prop :=
  Submodule.span BaseField (Q : Set Poly4) =
    Submodule.span BaseField ((fun m => MvPolynomial.monomial m (1 : BaseField)) ''
      Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0)

lemma ShortFrame.one {L0 : Cap4} {Q : Finset Poly4} (h : ShortFrame L0 Q) :
    (1 : Poly4) ∈ Submodule.span BaseField (Q : Set Poly4) := by
  rw [h]
  refine Submodule.subset_span ⟨0, ?_, ?_⟩
  · simp [Koala7014.ShiftedBasis.Support4Cap]
  · exact (congr_fun (MvPolynomial.monomial_zero' (R := BaseField) (σ := Fin 4)) 1).trans
      (map_one MvPolynomial.C)

lemma ShortFrame.exists_nonzero {L0 : Cap4} {Q : Finset Poly4} (h : ShortFrame L0 Q)
    (x : Fin 4 → BaseField) :
    ∃ P ∈ Q, MvPolynomial.aeval x P ≠ 0 := by
  by_contra! h0
  have hh : MvPolynomial.aeval x (1 : Poly4) = 0 := by
    refine Submodule.span_induction (p := fun p _ => MvPolynomial.aeval x p = 0)
      (fun p hp => h0 p hp) (map_zero _)
      (fun _ _ _ _ hx hy => by rw [map_add,hx,hy,add_zero])
      (fun c p _ hp => by rw [map_smul,hp,smul_zero]) h.one
  exact one_ne_zero ((map_one _).symm.trans hh)

lemma ShortFrame.selected {L0 : Cap4} {Q : Finset Poly4} (h : ShortFrame L0 Q)
    (htd : L0.2.1 ≤ L0.1) {keep : Keep} (hk : Admissible keep L0)
    (M : Model) {Γ : Finset K} (F : Family M Γ) (γ : K)
    (P : Poly4) (hP : P ∈ Q) :
    MvPolynomial.aeval (selectedJet keep M F γ) P = MvPolynomial.aeval (jetPoint M F γ) P := by
  have hm : P ∈ Submodule.span BaseField (Q : Set Poly4) := Submodule.subset_span hP
  rw [h,←shiftedGen_span_eq_support4Cap_span (a:=((1,0) : L[X] × L[X]))
    (b:=(0,1)) (by simp) htd] at hm
  refine Submodule.span_induction (p := fun p _ => MvPolynomial.aeval (selectedJet keep M F γ) p =
    MvPolynomial.aeval (jetPoint M F γ) p) ?_ (by simp)
    (fun _ _ _ _ hx hy => by rw [map_add,map_add,hx,hy])
    (fun c p _ hp => by rw [map_smul,map_smul,hp]) hm
  intro p hp
  obtain ⟨idx,hidx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_,hjl,_,hl⟩ := mem_shiftedIndex.mp hidx
  exact eval_shift_selected keep M F γ _ _ _ _ _
    ⟨hk.1.imp_right (fun h => by omega), hk.2.imp_right (fun h => by omega)⟩

lemma ShortFrame.sup_val {L0 : Cap4} {Q : Finset Poly4}
    {E Γ₀ : Type*} [Field E] [Algebra BaseField E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (hv_const : ∀ c : BaseField, c ≠ 0 → v (algebraMap BaseField E c) = 1)
    (φ : Poly4 →ₐ[BaseField] E) (h : ShortFrame L0 Q) :
    Q.sup (fun p => v (φ p)) =
      ((Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
        (fun m => MvPolynomial.monomial m (1 : BaseField))).sup (fun p => v (φ p)) := by
  apply Koala7014.ShiftedBasis.sup_val_eq_of_span_eq v hv_const φ
  rw [h,Finset.coe_image,Set.Finite.coe_toFinset]

theorem short_frame {h : ℕ}
    {nodeL wordL : Fin (2^18) → L} (hnode : Function.Injective nodeL)
    {L0 : Cap4} (htd : L0.2.1 ≤ L0.1) {keep : Keep} (hk : Admissible keep L0)
    (M : Model) {Γ : Finset K} (F : Family M Γ) {Γ_C : Finset K} (hs : Γ_C ⊆ Γ)
    (hd : ∀ γ ∈ Γ_C, (liftPoly (F.scalar γ)).natDegree ≤ 131071+h)
    (he : ∀ (γ : K) (hγ : γ ∈ Γ_C),
      let S : Finset (Fin (2^18)) := (F.mark γ (hs hγ)).bad.support
      178363 ≤ S.card ∧ ∀ i ∈ S, (liftPoly (F.scalar γ)).eval (nodeL i) = wordL i) :
    ∃ Q : Finset Poly4, ShortFrame L0 Q ∧
      ∀ γ ∈ Γ_C, ∃ g : L[X], ∀ p ∈ Q, ∃ q : L[X],
        q.natDegree ≤ lamMode1 178363 (131071+h) L0 ∧
        MvPolynomial.aeval (selectedJet keep M F γ) p = algebraMap L[X] BaseField (g*q) := by
  let A (γ : K) : Finset (Fin 262144) :=
    if hγ : γ ∈ Γ_C then (F.mark γ (hs hγ)).bad.support else ∅
  have ha (γ : K) (hγ : γ ∈ Γ_C) : 178363 ≤ (A γ).card := by
    rw [show A γ = _ from dif_pos hγ]
    exact (he γ hγ).1
  have hv : Set.InjOn (fun γ => liftPoly (F.scalar γ)) Γ_C := by
    intro x hx y hy e
    exact F.distinct (hs hx) (hs hy) (Polynomial.map_injective (algebraMap K L)
      (algebraMap K L).injective e)
  have he' (γ : K) (hγ : γ ∈ Γ_C) :
      ∀ i ∈ A γ, (liftPoly (F.scalar γ)).eval (nodeL i) = wordL i := by
    rw [show A γ = _ from dif_pos hγ]
    exact (he γ hγ).2
  obtain ⟨Q,hQ,huse⟩ := Koala7014.ShiftedBasis.Compression.balanced
    (u:=L0.2.2.1) (w:=L0.2.2.2) htd hnode ha he' hv hd
  refine ⟨Q,hQ,fun γ hγ => ?_⟩
  obtain ⟨g,hg⟩ := huse γ hγ
    (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
  refine ⟨g,fun p hp => ?_⟩
  obtain ⟨q,hq,hq'⟩ := hg p hp
  refine ⟨q,hq',?_⟩
  rw [ShortFrame.selected (L0:=L0) hQ htd hk M F γ p hp]
  exact hq

def shiftedMobileFinset {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) (Q : Finset Poly4) : Finset (CurveK4 C hC) :=
  ((Q).image (CurveK4.fromPoly4 C hC)).filter (· ≠ 0)
lemma shiftedMobileFinset_ne_zero {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) (Q : Finset Poly4) {x : CurveK4 C hC}
    (hx : x ∈ shiftedMobileFinset hC Q) : x ≠ 0 :=
  (Finset.mem_filter.mp hx).2
lemma shiftedMobileFinset_nonempty {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {Q : Finset Poly4}
    (hdet : ShortFrame L0 Q) :
    (shiftedMobileFinset hC Q).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall0 : ∀ p ∈ Q, CurveK4.fromPoly4 C hC p = 0 := by
    intro p hp
    by_contra hne
    have hmem : CurveK4.fromPoly4 C hC p ∈ shiftedMobileFinset hC Q :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hne⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have h1_mem : (1 : Poly4) ∈ Submodule.span BaseField (Q : Set Poly4) :=
    ShortFrame.one hdet
  have h1_zero : CurveK4.fromPoly4 C hC (1 : Poly4) = 0 := by
    refine Submodule.span_induction
      (p := fun q _ => CurveK4.fromPoly4 C hC q = 0) ?_ (map_zero _)
      (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c q _ hq => by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, hq, mul_zero]) h1_mem
    intro q hq
    exact hall0 q (Finset.mem_coe.mp hq)
  rw [map_one] at h1_zero
  exact one_ne_zero h1_zero
lemma mobileDivCurve_shifted_eq_poleDiv4Cap {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {Q : Finset Poly4}
    (hdet : ShortFrame L0 Q) :
    let S_fin := shiftedMobileFinset hC Q
    let hne : (S_fin.image (toFX L (CurveK4 C hC))).Nonempty :=
      (shiftedMobileFinset_nonempty hC hdet).image _
    mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
      (S_fin.image (toFX L (CurveK4 C hC))) hne = poleDiv4Cap hC := by
  dsimp only
  let S_fin := shiftedMobileFinset hC Q
  have hneS : S_fin.Nonempty := shiftedMobileFinset_nonempty hC hdet
  let hne : (S_fin.image (toFX L (CurveK4 C hC))).Nonempty := hneS.image _
  let : Algebra BaseField (FiberX L (CurveK4 C hC)) :=
    ((algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))).comp baseFieldEquivRatFunc.toRingHom).toAlgebra
  let φ : Poly4 →ₐ[BaseField] FiberX L (CurveK4 C hC) :=
    { toRingHom := evalFX hC
      commutes' := fun r => evalFX_C hC r }
  ext v
  have hv_const : ∀ c : BaseField, c ≠ 0 →
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (algebraMap BaseField (FiberX L (CurveK4 C hC)) c) = 1 := fun c hc => by
    change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c)) = 1
    exact Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v
      ((map_ne_zero_iff baseFieldEquivRatFunc baseFieldEquivRatFunc.injective).mpr hc)
  have hsup_eq := ShortFrame.sup_val
    (Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v) hv_const φ hdet
  let dL : ℤ := mobileDivCurve (RatFunc L) (FiberX L (CurveK4 C hC))
    (S_fin.image (toFX L (CurveK4 C hC))) hne v
  let dR : ℤ := poleDiv4Cap hC v
  have hLHS : (Q).sup
      (fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
      WithZero.exp dL := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      by_cases hp0 : CurveK4.fromPoly4 C hC p = 0
      · have hev0 : evalFX hC p = 0 := by
          change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC p) = 0
          rw [hp0, map_zero]
        rw [hev0, map_zero]; exact zero_le
      · have hmem : evalFX hC p ∈ S_fin.image (toFX L (CurveK4 C hC)) :=
          Finset.mem_image.mpr ⟨CurveK4.fromPoly4 C hC p,
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hp0⟩, rfl⟩
        have hev_ne : evalFX hC p ≠ 0 :=
          (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hp0
        rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne,
          WithZero.exp_le_exp]
        exact Finset.le_sup' (f := fun y => -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
          hmem
    · obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup' hne
        (fun y => -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v y)
      obtain ⟨x, hx_S, rfl⟩ := Finset.mem_image.mp hy_mem
      have hx0 : x ≠ 0 := shiftedMobileFinset_ne_zero hC Q hx_S
      obtain ⟨p, hp_poly, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
      have hev_ne : evalFX hC p ≠ 0 :=
        (map_ne_zero_iff (toFX L (CurveK4 C hC)) (toFX L (CurveK4 C hC)).injective).mpr hx0
      have hdL_eq : dL = -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p) := hy_eq
      rw [hdL_eq, ← Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hev_ne]
      exact Finset.le_sup (f := fun q => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC q)) hp_poly
  have hRHS : ((Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
      (fun m => MvPolynomial.monomial m (1 : BaseField))).sup
      (fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (evalFX hC p)) =
      WithZero.exp dR := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      have hm_sh := (Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp hm
      have hm_bz : m ∈ Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 :=
        ⟨hm_sh.2.2.2.2, hm_sh.2.2.1, hm_sh.2.1, hm_sh.2.2.2.1, hm_sh.1⟩
      exact monomial_mem_rrSpace_poleDivOfSet hC hm_bz v
    · by_cases hd0 : dR = 0
      · rw [hd0, WithZero.exp_zero]
        have h0_mem : MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (1 : BaseField) ∈
            (Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
              (fun m => MvPolynomial.monomial m (1 : BaseField)) :=
          Finset.mem_image.mpr ⟨0,
            (Koala7014.ShiftedBasis.support4Cap_finite _ _ _ _ _).mem_toFinset.mpr
              (by simp [Koala7014.ShiftedBasis.Support4Cap]), rfl⟩
        have h1 : Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (1 : BaseField))) = 1 := by
          have : evalFX hC (MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (1 : BaseField)) = 1 := by simp
          rw [this, map_one]
        rw [← h1]
        exact Finset.le_sup (f := fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
          (evalFX hC p)) h0_mem
      · have hnn : 0 ≤ dR := poleDivOfSet_nonneg hC _ v
        have hpos : 0 < (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m =>
            (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
              (evalFX hC (MvPolynomial.monomial m 1)))).toNat) := by
          dsimp only [dR] at hd0 hnn; rw [poleDiv4Cap, poleDivOfSet_apply] at hd0 hnn; omega
        have hneM : (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.Nonempty :=
          ⟨0, (Support4Cap_finite _ _ _ _ _).mem_toFinset.mpr (zero_mem_Support4Cap _ _ _ _ _)⟩
        obtain ⟨m, hm_fin, hmax⟩ := Finset.exists_max_image
          (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset
          (fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hneM
        have hm_eq : (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
            (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m' =>
              (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
                (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) :=
          le_antisymm
            (Finset.le_sup (f := fun m' => (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
              (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
            (Finset.sup_le hmax)
        have hm_ne : evalFX hC (MvPolynomial.monomial m (1 : BaseField)) ≠ 0 := fun h0 => by
          have hord0 : Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v 0 = 0 := by simp [Place.ord]
          rw [h0, hord0] at hm_eq; simp at hm_eq; omega
        have hdR_eq : dR = -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
            (evalFX hC (MvPolynomial.monomial m 1)) := by
          dsimp only [dR]; rw [poleDiv4Cap, poleDivOfSet_apply, ← hm_eq]; omega
        have hm_bz := (Support4Cap_finite _ _ _ _ _).mem_toFinset.mp hm_fin
        have hm_sh : m ∈ Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 :=
          ⟨hm_bz.2.2.2.2, hm_bz.2.2.1, hm_bz.2.1, hm_bz.2.2.2.1, hm_bz.1⟩
        have hmem_img : MvPolynomial.monomial m (1 : BaseField) ∈
            (Koala7014.ShiftedBasis.support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
              (fun m' => MvPolynomial.monomial m' (1 : BaseField)) :=
          Finset.mem_image.mpr ⟨m,
            (Koala7014.ShiftedBasis.support4Cap_finite _ _ _ _ _).mem_toFinset.mpr hm_sh, rfl⟩
        rw [hdR_eq, ← Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) v hm_ne]
        exact Finset.le_sup (f := fun p => Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
          (evalFX hC p)) hmem_img
  have hexp_eq : WithZero.exp dL = WithZero.exp dR := by
    rw [← hLHS, ← hRHS]
    exact hsup_eq
  exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)
lemma shiftedMobile_spans_FX {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {Q : Finset Poly4}
    (hdet : ShortFrame L0 Q) :
    Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)) :
        Finset (FiberX L (CurveK4 C hC))) : Set (FiberX L (CurveK4 C hC))) = ⊤ := by
  rw [eq_top_iff, ← support4Cap3_spans_curveK hC]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm_sh : embed3 m ∈ Koala7014.ShiftedBasis.Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 := by
    have h1 := hm.1; have h2 := hm.2.1; have h3 := hm.2.2.1; have h4 := hm.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [embed3]
    · exact h4
    · exact h2
    · exact h1
    · exact h3
  have hmem_span : MvPolynomial.monomial (embed3 m) (1 : BaseField) ∈
      Submodule.span BaseField (Q : Set Poly4) := by
    rw [hdet]
    exact Submodule.subset_span ⟨embed3 m, hm_sh, rfl⟩
  change evalFX hC (MvPolynomial.monomial (embed3 m) (1 : BaseField)) ∈ _
  refine Submodule.span_induction
    (p := fun q _ => evalFX hC q ∈ Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)) :
        Finset (FiberX L (CurveK4 C hC))) : Set (FiberX L (CurveK4 C hC))))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c q _ hq => by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, evalFX_C]
      let cRF : RatFunc (RatFunc L) := algebraMap (RatFunc L) (RatFunc (RatFunc L))
        (baseFieldEquivRatFunc c)
      have hsm : algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc c) *
          evalFX hC q = cRF • evalFX hC q := by
        rw [Algebra.smul_def]
        congr 1
      rw [hsm]
      exact Submodule.smul_mem _ cRF hq) hmem_span
  intro q hq
  by_cases hq0 : CurveK4.fromPoly4 C hC q = 0
  · change toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC q) ∈ _
    rw [hq0, map_zero]; exact Submodule.zero_mem _
  · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨CurveK4.fromPoly4 C hC q,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq), hq0⟩, rfl⟩))
lemma shiftedMobile_spans_FZ {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {Q : Finset Poly4}
    (hdet : ShortFrame L0 Q) :
    let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC Q
    Submodule.span (RatFunc (RatFunc L))
      ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))) : Finset (FiberZ L (CurveK4 C hC))) :
        Set (FiberZ L (CurveK4 C hC))) = ⊤ := by
  dsimp only
  let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC Q
  let eXZ : FiberX L (CurveK4 C hC) ≃+* FiberZ L (CurveK4 C hC) := RingEquiv.refl (CurveK4 C hC)
  rw [eq_top_iff]
  intro y _
  have hy_mem : eXZ.symm y ∈ Submodule.span (RatFunc (RatFunc L))
      (((shiftedMobileFinset hC Q).image (toFX L (CurveK4 C hC)) :
        Finset (FiberX L (CurveK4 C hC))) : Set (FiberX L (CurveK4 C hC))) := by
    rw [shiftedMobile_spans_FX hC hdet]; trivial
  have hmem := Submodule.span_induction
    (p := fun z _ => eXZ z ∈ Submodule.span (RatFunc (RatFunc L))
      ((S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC))) : Finset (FiberZ L (CurveK4 C hC))) :
        Set (FiberZ L (CurveK4 C hC))))
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun (r : RatFunc (RatFunc L)) z _ hz => by
      let r' : RatFunc (RatFunc L) :=
        K0Field.equivRatFunc L (swapK0 L ((K0Field.equivRatFunc L).symm r))
      have hsmul : eXZ (r • z) = r' • eXZ z := by
        let zK : CurveK4 C hC := (toFX L (CurveK4 C hC)).symm z
        let r0 : K0Field L := (K0Field.equivRatFunc L).symm r
        have hr' : (K0Field.equivRatFunc L).symm r' = swapK0 L r0 := AlgEquiv.symm_apply_apply _ _
        change algebraMap (K0Field L) (CurveK4 C hC) r0 * zK =
          algebraMap (K0Field L) (CurveK4 C hC) (swapK0 L ((K0Field.equivRatFunc L).symm r')) * zK
        rw [hr', swapK0_swapK0]
      rw [hsmul]
      exact Submodule.smul_mem _ r' hz) hy_mem
  rwa [eXZ.apply_symm_apply] at hmem
lemma shiftedMobile_Z_bound {T k : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C) {Q : Finset Poly4}
    (hdet : ShortFrame L0 Q) :
    let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC Q
    let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty :=
      (shiftedMobileFinset_nonempty hC hdet).image _
    let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
      (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
    0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z ∧
    Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) ≤
      2 * Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z := by
  dsimp only
  let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := shiftedMobileFinset hC Q
  have hneS : (shiftedMobileFinset hC Q).Nonempty := shiftedMobileFinset_nonempty hC hdet
  let S_Z : Finset (FiberZ L (CurveK4 C hC)) := S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))
  have hneZ : S_Z.Nonempty := hneS.image _
  let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_Z hneZ
  obtain ⟨m₀, hm₀⟩ := hneS
  have hm₀_ne : m₀ ≠ 0 := shiftedMobileFinset_ne_zero hC Q hm₀
  let y₀ : FiberZ L (CurveK4 C hC) := toFX L (SwapK L (CurveK4 C hC)) m₀
  have hy₀_mem : y₀ ∈ S_Z := Finset.mem_image_of_mem _ hm₀
  have hy₀_ne : y₀ ≠ 0 :=
    (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
      (toFX L (SwapK L (CurveK4 C hC))).injective).mpr hm₀_ne
  have hS_Z_ne : ∀ y ∈ S_Z, y ≠ 0 := fun y hy => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    exact (map_ne_zero_iff (toFX L (SwapK L (CurveK4 C hC)))
      (toFX L (SwapK L (CurveK4 C hC))).injective).mpr (shiftedMobileFinset_ne_zero hC Q hm)
  let S_div : Finset (FiberZ L (CurveK4 C hC)) := S_Z.image (· / y₀)
  have h1_div : (1 : FiberZ L (CurveK4 C hC)) ∈ S_div :=
    Finset.mem_image.mpr ⟨y₀, hy₀_mem, div_self hy₀_ne⟩
  have hne_div : S_div.Nonempty := ⟨1, h1_div⟩
  let Δ_Z' := poleDivMobileCurve (RatFunc L) (FiberZ L (CurveK4 C hC)) S_div hne_div
  have hΔ_shift : Δ_Z + principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) y₀ = Δ_Z' := by
    ext v
    dsimp only [Δ_Z, Δ_Z']
    rw [Finsupp.add_apply, mobileDivCurve_apply, principalDiv_apply _ _ hy₀_ne v,
      poleDivMobileCurve_apply]
    have hord_div : ∀ y ∈ S_Z,
        -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y / y₀) =
          -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y +
          Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v y₀ := fun y hy => by
      rw [Place.ord_div (RatFunc L) (FiberZ L (CurveK4 C hC)) v (hS_Z_ne y hy) hy₀_ne]; ring
    apply le_antisymm
    · rw [← le_sub_iff_add_le]
      refine Finset.sup'_le _ _ fun y hy => ?_
      have hmem : y / y₀ ∈ S_div := Finset.mem_image_of_mem _ hy
      have hle := Finset.le_sup' (f := fun u =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v u)) hmem
      have hmax := le_max_right (0 : ℤ)
        (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v (y / y₀))
      have hd := hord_div y hy
      omega
    · refine Finset.sup'_le _ _ fun u hu => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      rw [hord_div y hy]
      refine max_le ?_ ?_
      · have hle := Finset.le_sup' (f := fun x =>
          -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy₀_mem
        omega
      · have hle := Finset.le_sup' (f := fun x =>
          -Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v x) hy
        omega
  have hdeg_eq : Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z =
      Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z' := by
    have h := congr_arg (Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))) hΔ_shift
    rw [Divisor.deg_add, deg_principalDiv (RatFunc L) (FiberZ L (CurveK4 C hC)) hy₀_ne,
      add_zero] at h
    exact h
  have hΔ_Z'_nn : 0 ≤ Δ_Z' := fun v => by
    dsimp only [Δ_Z']; rw [poleDivMobileCurve_apply]
    exact le_trans (le_max_left 0 _)
      (Finset.le_sup' (f := fun m =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v m)) h1_div)
  have hdeg_nn : 0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z := by
    rw [hdeg_eq]
    have h := Divisor.deg_mono (RatFunc L) (FiberZ L (CurveK4 C hC)) hΔ_Z'_nn
    rwa [Divisor.deg_zero] at h
  have hS_div_rr : (S_div : Set (FiberZ L (CurveK4 C hC))) ⊆
      (rrSpace (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z' : Set (FiberZ L (CurveK4 C hC))) := by
    intro u hu v
    have hu_fin : u ∈ S_div := Finset.mem_coe.mp hu
    by_cases hu0 : u = 0
    · rw [hu0, map_zero]; exact bot_le
    · rw [Place.val_le_exp_iff (RatFunc L) (FiberZ L (CurveK4 C hC)) v hu0]
      dsimp only [Δ_Z']; rw [poleDivMobileCurve_apply]
      have hle := Finset.le_sup' (f := fun z =>
        max 0 (-Place.ord (RatFunc L) (FiberZ L (CurveK4 C hC)) v z)) hu_fin
      omega
  have hS_div_spans : Submodule.span (RatFunc (RatFunc L))
      (S_div : Set (FiberZ L (CurveK4 C hC))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hzy₀ : z * y₀ ∈ Submodule.span (RatFunc (RatFunc L))
        (S_Z : Set (FiberZ L (CurveK4 C hC))) := by
      rw [shiftedMobile_spans_FZ hC hdet]; trivial
    have hdiv_mem : (z * y₀) / y₀ ∈ Submodule.span (RatFunc (RatFunc L))
        (S_div : Set (FiberZ L (CurveK4 C hC))) := by
      refine Submodule.span_induction
        (p := fun w _ => w / y₀ ∈ Submodule.span (RatFunc (RatFunc L))
          (S_div : Set (FiberZ L (CurveK4 C hC))))
        (fun w hw => Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))))
        (by rw [zero_div]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => by rw [add_div]; exact Submodule.add_mem _ ha hb)
        (fun r w _ hw => by
          rw [Algebra.smul_def, mul_div_assoc, ← Algebra.smul_def]
          exact Submodule.smul_mem _ r hw) hzy₀
    rwa [mul_div_cancel_right₀ z hy₀_ne] at hdiv_mem
  have htame_FZ : ringChar (RatFunc L) = 0 ∨
      Module.finrank (RatFunc (RatFunc L)) (FiberZ L (CurveK4 C hC)) < ringChar (RatFunc L) := by
    rw [FiberX.ringChar_ratFunc L]
    change ringChar L = 0 ∨ Module.finrank (K0Field L) (SwapK L (CurveK4 C hC)) < ringChar L
    rw [(SwapK.finrank_eq L (CurveK4 C hC)).2]
    exact CurveK4.tame_K0 C hC
  have hG_le := ConstFiber.different_deg_le_two_mul_deg_of_span_tame
    (RatFunc L) (FiberZ L (CurveK4 C hC)) htame_FZ hS_div_rr hS_div_spans
  rw [← hdeg_eq] at hG_le
  exact ⟨hdeg_nn, hG_le⟩
end
end Quartz71.Curve
end
end UnitSky010

section UnitSky011
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCurve -/
section
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Quartz71.Curve
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1 scaled_max_le_Kcost1)
lemma positive_different (keep : Keep)
    (M : Model) {Γ : Finset K} (F : Family M Γ)
    (hoh_lo : 0 ≤ M.overhead) (hoh_hi : M.overhead ≤ 5433)
    {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 178363 (131071 + M.overhead.toNat) L0 C)
    (hkeep : Admissible keep L0)
    (hG_pos : 0 < Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))))
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (hΓ_vanish : ∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (selectedJet keep M F γ) f = 0)
    (v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
    (hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]))
    (hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1)
    (hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p))) < 1) :
    let k_deg : ℕ := 131071 + M.overhead.toNat
    let ε : ℚ := 1 - (1000 * (lamMode1 178363 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
    (Γ_C.card : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) := by
  dsimp only
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let ε : ℚ := 1 - (1000 * (lamMode1 178363 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
  have ha_pos_z : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :=
    one_le_deg_poleDiv4Cap hC
  let a : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC)).toNat
  have ha_cast : (a : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :=
    Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  let nodeL : Fin (2 ^ 18) → L := fun i => algebraMap K L (P1.node i)
  have hnode_inj : Function.Injective nodeL :=
    (algebraMap K L).injective.comp P1.node.injective
  let wordL : Fin (2 ^ 18) → L := fun i => algebraMap K L (M.word i)
  have hsL_deg : ∀ γ ∈ Γ_C, (liftPoly (F.scalar γ)).natDegree ≤ k_deg := fun γ hγ => by
    dsimp only [liftPoly, k_deg]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
    · rw [h0, Polynomial.natDegree_zero]; omega
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      omega
  have hsL_match : ∀ (γ : K) (hγ : γ ∈ Γ_C),
      let S_γ : Finset (Fin (2 ^ 18)) := (F.mark γ (hΓ_sub hγ)).bad.support
      178363 ≤ S_γ.card ∧ ∀ i ∈ S_γ, (liftPoly (F.scalar γ)).eval (nodeL i) = wordL i := by
    intro γ hγ
    refine ⟨(F.mark γ (hΓ_sub hγ)).bad.agreement, fun i hi => ?_⟩
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
  · obtain ⟨Q,hdet,hB_factor⟩ := short_frame (h:=M.overhead.toNat)
      hnode_inj hC.chamber.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
    let S_fin := shiftedMobileFinset hC Q
    have hne_S : S_fin.Nonempty := shiftedMobileFinset_nonempty hC hdet
    have h0_S : ∀ m ∈ S_fin, m ≠ 0 := fun _ hm => shiftedMobileFinset_ne_zero hC Q hm
    have hmiss_bound := mobile4Cap_missing_lifts_bound keep M F hC Γ_C v_of hv_under hv_le hv_lt
    obtain ⟨hb0_nn, hG_le⟩ := shiftedMobile_Z_bound hC hdet
    let S_fin_sw : Finset (SwapK L (CurveK4 C hC)) := S_fin
    let hneZ : (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty := hne_S.image _
    let Δ_Z := mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
      (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
    let b_0 : ℕ := (Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z).toNat
    have hb0_cast : (b_0 : ℤ) = Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z :=
      Int.toNat_of_nonneg hb0_nn
    let Γ_rat : Finset K := Γ_C.filter fun γ =>
      Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) = 1
    let Γ_miss : Finset K := Γ_C.filter fun γ =>
      Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) ≠ 1
    have hcard_split : Γ_rat.card + Γ_miss.card = Γ_C.card :=
      Finset.card_filter_add_card_filter_not _
    obtain ⟨S, _, hnef, hAA, hBB, hAB_eq, _, _, hRA_eq, hRB_eq, hnoX, hnoZ⟩ :=
      exists_minimal_tame_jung_resolution (C := L) (K := CurveK4 C hC) (CurveK4.tame_K0 C hC)
    have hAB_pos : 0 < inter S (SurfaceCanonical7000.poleDivX S) (SurfaceCanonical7000.poleDivZ S) := by
      rw [hAB_eq, CurveK4.finrank_K0_eq C hC]; have := hC.deg_pos; omega
    have hG_S_pos : 0 < inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S) := by
      rw [hRB_eq]; exact hG_pos
    have hDA_le : inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivX S) ≤ (a : ℤ) := by
      rw [mobileDiv_inter_poleDivX S hnoX S_fin hne_S,
        mobileDivCurve_shifted_eq_poleDiv4Cap hC hdet, ha_cast]
    have hDB_eq : inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivZ S) = (b_0 : ℤ) := by
      rw [mobileDiv_inter_poleDivZ S hnoZ S_fin hne_S]; exact hb0_cast.symm
    have hG_S_le : inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S) ≤ 2 * (b_0 : ℤ) := by
      rw [hRB_eq, hb0_cast]; exact hG_le
    have hmiss_S : 2 * (Γ_miss.card : ℤ) +
        inter S (differentDiv S) (SurfaceCanonical7000.poleDivX S) ≤ 2 * (a : ℤ) := by
      rw [hRA_eq, ha_cast]; exact hmiss_bound
    let z_of : K → L := fun γ => algebraMap K L (M.label γ)
    have hz_inj : Set.InjOn z_of Γ_rat := fun γ₁ _ γ₂ _ h => by
      have hlbl : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective h
      unfold Model.label at hlbl
      exact sub_left_inj.mp hlbl
    let C_pair : K → { D : S.toProjModel.PrimeDiv // IsHorizX S D } := fun γ =>
      (horizPrimeDivEquivPlace S hnoX).symm (Sum.inl (v_of γ))
    let C_i : K → S.toProjModel.PrimeDiv := fun γ => (C_pair γ).1
    have hG_lift : ∀ γ ∈ Γ_rat, IsRatLiftGraph S (z_of γ) (C_i γ) := fun γ hγ => by
      have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγ).1
      have hdeg1 : Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) = 1 :=
        (Finset.mem_filter.mp hγ).2
      constructor
      · rw [horizPrimeDivEquivPlace_ord S hnoX (C_pair γ), Equiv.apply_symm_apply]
        have hfx_eq :
            toFX L (CurveK4 C hC) (zk L (CurveK4 C hC) - algebraMap L (CurveK4 C hC) (z_of γ)) =
            evalFX hC (MvPolynomial.X (3 : Fin 4)) -
              algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) := by
          rw [map_sub, evalFX_X3 hC]; rfl
        rw [hfx_eq]
        have hlt := hv_lt γ hγC (MvPolynomial.X (3 : Fin 4))
        have h3 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R := BaseField) (3 : Fin 4))) =
            RatFunc.C (z_of γ) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (Polynomial.C (z_of γ))) = RatFunc.C (z_of γ)
          rw [baseFieldEquivRatFunc_algebraMap]; rfl
        rw [h3] at hlt
        have hne : evalFX hC (MvPolynomial.X (3 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) ≠ 0 := by
          rw [evalFX_X3 hC]
          have hrew :
              algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
                (RatFunc.X : RatFunc (RatFunc L)) -
              algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) =
              algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
                (RatFunc.X - RatFunc.C (RatFunc.C (z_of γ))) := by
            rw [map_sub]; congr 1
          rw [hrew]
          refine (map_ne_zero_iff _
            (fieldHom_injective (algebraMap (RatFunc (RatFunc L))
              (FiberX L (CurveK4 C hC))))).mpr ?_
          rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
          exact (map_ne_zero_iff _
            (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
            (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
        change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) _ < 1 at hlt
        rw [Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) hne,
          ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
        omega
      · rw [inter_poleDivX_single_horiz_eq_place_deg S hnoX (C_i γ) (C_pair γ).2,
          Equiv.apply_symm_apply, hdeg1]; rfl
    have hpoly_lift : ∀ γ ∈ Γ_rat, ∃ g : L[X],
        (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i γ).1, IsLocalRing.residue (C_i γ).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
        (∀ m ∈ S_fin, ∃ (q : L[X]) (hmC : m ∈ (C_i γ).1) (hXC : Xk L (CurveK4 C hC) ∈ (C_i γ).1),
          q.natDegree ≤ lamMode1 178363 k_deg L0 ∧
          IsLocalRing.residue (C_i γ).1 ⟨m, hmC⟩ =
            Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (CurveK4 C hC), hXC⟩)
              (g * q)) := by
      intro γ hγ
      have hγC : γ ∈ Γ_C := (Finset.mem_filter.mp hγ).1
      obtain ⟨g,factors⟩ := hB_factor γ hγC
      refine ⟨g, ?_, ?_⟩
      · obtain ⟨P_idx,hidx,hp'⟩ := ShortFrame.exists_nonzero hdet (selectedJet keep M F γ)
        obtain ⟨q,_,hev_eq⟩ := factors P_idx hidx
        let p := g*q
        have hp_ne : p ≠ 0 := by
          intro h0
          apply hp'
          exact hev_eq.trans ((congrArg (algebraMap L[X] BaseField) h0).trans (map_zero _))
        let m₀ : CurveK4 C hC := CurveK4.fromPoly4 C hC P_idx
        have hm₀_ne : m₀ ≠ 0 := by
          intro h0
          have hmemC : P_idx ∈ C := by
            rw [← CurveK4.ker_fromPoly4 C hC, RingHom.mem_ker]; exact h0
          have hev0 : MvPolynomial.aeval (selectedJet keep M F γ) P_idx = 0 := hΓ_vanish γ hγC P_idx hmemC
          rw [hev_eq] at hev0
          exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] BaseField)).mp hev0)
        have hm₀_S : m₀ ∈ S_fin :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx, hm₀_ne⟩
        have hx_le : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ)) (toFX L (CurveK4 C hC) m₀) ≤ 1 := by
          rw [Equiv.apply_symm_apply]; exact hv_le γ hγC P_idx
        have hx_lt : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ))
            (toFX L (CurveK4 C hC) m₀ -
              algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (algebraMap L[X] (RatFunc L) p)) < 1 := by
          rw [Equiv.apply_symm_apply]
          have h := hv_lt γ hγC P_idx
          rw [hev_eq, baseFieldEquivRatFunc_algebraMap] at h
          exact h
        obtain ⟨hm₀C, hXC, hres⟩ := residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) m₀ p hx_le hx_lt
        refine ⟨m₀, hm₀_S, hm₀C, ?_⟩
        rw [hres]
        exact residue_aeval_ne_zero_of_ne_zero S (C_pair γ) p hp_ne hXC
      ·
        intro m hm
        obtain ⟨P_idx, hP_poly, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
        obtain ⟨q,hq_deg,hev_eq⟩ := factors P_idx hP_poly
        have hx_le : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ))
            (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx)) ≤ 1 := by
          rw [Equiv.apply_symm_apply]
          exact hv_le γ hγC P_idx
        have hx_lt : Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
            (horizPrimeDivEquivPlace S hnoX (C_pair γ))
            (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx) -
              algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
                (algebraMap L[X] (RatFunc L) (g * q))) < 1 := by
          rw [Equiv.apply_symm_apply]
          have h := hv_lt γ hγC P_idx
          rw [hev_eq, baseFieldEquivRatFunc_algebraMap] at h
          exact h
        obtain ⟨hmC, hXC, hres⟩ :=
          residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) _ (g * q) hx_le hx_lt
        exact ⟨q, hmC, hXC, hq_deg, hres⟩
    have hp_pos : 0 < ringChar L := by rw [ringChar_L]; decide
    have heps_char : 1000 * lamMode1 178363 k_deg L0 < 129 * ringChar L := by
      rw [ringChar_L]; exact hC.eps_pos
    have hcore := core_mode1_surface_bound hnoX hnoZ (CurveK4.tame_K0 C hC) hnef hAA hBB hAB_pos
      hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (lamMode1 178363 k_deg L0)
      heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
    rw [hcard_split, ringChar_L] at hcore
    rw [← ha_cast]
    dsimp only [k_deg, ε] at hcore ⊢
    simpa using hcore
theorem selected_jet (keep : Keep) :
  ∀ (M : Model) {Γ : Finset K}
    (F : Family M Γ),
    0 ≤ M.overhead → M.overhead ≤ 5433 →
    ∀ (L0 : Cap4) (C : Ideal Poly4),
      (Admissible keep L0) →
      IsolatedCurve22J_7014 178363 (131071 + M.overhead.toNat) L0 C →
      ∀ (Γ_C : Finset K),
        Γ_C ⊆ Γ →
        (∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (selectedJet keep M F γ) f = 0) →
        ((10000 * Γ_C.card : ℕ) : ℚ) ≤
          (Kcost1 178363 (131071 + M.overhead.toNat) L0 : ℚ) * deg4Cap C L0 := by
  intro M Γ F hoh_lo hoh_hi L0 C hkeep hC Γ_C hΓ_sub hΓ_vanish
  by_cases hΓ_empty : Γ_C = ∅
  · rw [hΓ_empty, Finset.card_empty, mul_zero, Nat.cast_zero]
    have hdeg_nn : (0 : ℚ) ≤ deg4Cap C L0 := by
      rw [deg4Cap_eq_poleDiv4Cap_deg hC]
      have := one_le_deg_poleDiv4Cap hC
      exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
    exact mul_nonneg (Nat.cast_nonneg _) hdeg_nn
  obtain ⟨γ_def, hγ_def⟩ := Finset.nonempty_iff_ne_empty.mpr hΓ_empty
  have hex_place : ∀ γ ∈ Γ_C,
      ∃ v : IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
        v.asIdeal.under (RatFunc L)[X] =
          Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
            Set (RatFunc L)[X]) ∧
        (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1) ∧
        (∀ p : Poly4, v.valuation (FiberX L (CurveK4 C hC))
          (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p))) < 1) :=
    fun γ hγ => exists_finPlace_of_jetPoint hC (selectedJet keep M F γ) (hΓ_vanish γ hγ)
      (algebraMap K L (M.label γ)) rfl
  let v_of : K → IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))) :=
    fun γ => if hγ : γ ∈ Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
  have hv_under : ∀ γ ∈ Γ_C, (v_of γ).asIdeal.under (RatFunc L)[X] =
      Ideal.span ({Polynomial.X - Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))} :
        Set (RatFunc L)[X]) :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.1
  have hv_le : ∀ γ ∈ Γ_C, ∀ p : Poly4,
      (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p) ≤ 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.1
  have hv_lt : ∀ γ ∈ Γ_C, ∀ p : Poly4, (v_of γ).valuation (FiberX L (CurveK4 C hC))
      (evalFX hC p - algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (baseFieldEquivRatFunc (MvPolynomial.aeval (selectedJet keep M F γ) p))) < 1 :=
    fun γ hγ => by dsimp only [v_of]; rw [dite_eq_left hγ]; exact (hex_place γ hγ).choose_spec.2.2
  let k_deg : ℕ := 131071 + M.overhead.toNat
  let ε : ℚ := 1 - (1000 * (lamMode1 178363 k_deg L0 : ℚ)) / (129 * (p7000 : ℚ))
  have hdeg_nn : (0 : ℚ) ≤
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) := by
    have := one_le_deg_poleDiv4Cap hC
    exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
  have hG_nn : 0 ≤ Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) := by
    unfold Divisor.deg; rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ =>
      mul_nonneg (diffDiv_nonneg (RatFunc L) (FiberZ L (CurveK4 C hC)) P) (Nat.cast_nonneg _)
  have hmain_bound : (Γ_C.card : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
      (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) := by
    by_cases hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
        (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) = 0
    · have hv_z : ∀ γ ∈ Γ_C, Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
          (evalFX hC (MvPolynomial.X (3 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
              (RatFunc.C (algebraMap K L (M.label γ)))) < 1 := fun γ hγ => by
        have h := hv_lt γ hγ (MvPolynomial.X (3 : Fin 4))
        have h3 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R := BaseField) (3 : Fin 4))) =
            RatFunc.C (algebraMap K L (M.label γ)) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) =
            RatFunc.C (algebraMap K L (M.label γ))
          rw [baseFieldEquivRatFunc_algebraMap]; rfl
        rw [h3] at h; exact h
      have hv_Y : ∀ γ ∈ Γ_C, Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
          (evalFX hC (MvPolynomial.X (0 : Fin 4)) -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
              (algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)))) < 1 := fun γ hγ => by
        have h := hv_lt γ hγ (MvPolynomial.X (0 : Fin 4))
        have h0 : baseFieldEquivRatFunc
            (MvPolynomial.aeval (selectedJet keep M F γ) (MvPolynomial.X (R := BaseField) (0 : Fin 4))) =
            algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)) := by
          rw [MvPolynomial.aeval_X]
          change baseFieldEquivRatFunc
            (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ))) = _
          exact baseFieldEquivRatFunc_algebraMap _
        rw [h0] at h; exact h
      have h89 := card_le_mode1_mul_deg_poleDiv4Cap_of_G_eq_zero M F hoh_lo hoh_hi hC hG0
        Γ_C hΓ_sub (fun γ => Sum.inl (v_of γ)) hv_z hv_Y
      exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
    · exact positive_different keep M F hoh_lo hoh_hi hC hkeep
        (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hΓ_sub hΓ_vanish v_of hv_under hv_le hv_lt
  rw [deg4Cap_eq_poleDiv4Cap_deg hC]
  have hK := scaled_max_le_Kcost1 178363 k_deg L0 hC.eps_pos
  calc ((10000 * Γ_C.card : ℕ) : ℚ)
      = (10000 : ℚ) * (Γ_C.card : ℚ) := by push_cast; ring
    _ ≤ (10000 : ℚ) * (max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ)) :=
        mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
    _ = ((10000 : ℚ) * max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2)) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) :=
        (mul_assoc _ _ _).symm
    _ ≤ (Kcost1 178363 k_deg L0 : ℚ) *
          (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) :=
        mul_le_mul_of_nonneg_right hK hdeg_nn
end
end Quartz71.Curve
end

/- QuartzBridge -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Koala7014.Bezout4Cap (Cap4 deg4Cap)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
namespace Curve
def point4 (keep : Keep) (g : Decoders) (z : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (g z)
  ![ι sL, if keep.first then ι sL.derivative else 0,
    if keep.second then ι (Polynomial.hasseDeriv 2 sL) else 0,
    ι (Polynomial.C (algebraMap K L z))]
theorem fromInput_jet (h : Input r g t B V F a w) (keep : Keep) (z : K) :
    selectedJet keep _ (fromInput h) z = point4 keep g z := by
  simp only [selectedJet,fromInput,model,Model.label,sub_zero]
  rfl
theorem label_inj (keep : Keep) (g : Decoders) :
    Function.Injective (fun z => point4 keep g z 3) := by
  intro x y h
  apply (algebraMap K L).injective
  apply Polynomial.C_injective
  exact IsFractionRing.injective (Polynomial L) BaseField h
theorem decoder_inj (h : Input r g t B V F a w) (keep : Keep) :
    Set.InjOn (fun z => point4 keep g z 0) t := by
  intro x hx y hy hxy
  apply h.inj hx hy
  apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  exact IsFractionRing.injective (Polynomial L) BaseField hxy
theorem retune {T k T' k' : ℕ} {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 T k L0 C)
    (heps : 1000 * lamMode1 T' k' L0 < 129 * p7000) :
    IsolatedCurve22J_7014 T' k' L0 C :=
  ⟨hC.isPrime,hC.chamber,hC.cap_pos,heps,hC.dom_z,hC.dom_Y,hC.fin_over_z,
    hC.deg_pos,hC.deg_lt_p,hC.isolated⟩
theorem eps_old {k : ℕ} {L0 : Cap4} (heps : 1000 * lamMode1 178363 k L0 < 129 * p7000) :
    1000 * lamMode1 179108 k L0 < 129 * p7000 := by
  exact heps
theorem lam_mono {T k k' : ℕ} {L0 : Cap4} (hk : k ≤ k') :
    lamMode1 T k L0 ≤ lamMode1 T k' L0 := by
  unfold lamMode1
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hk _)) _) (Nat.mul_le_mul_right _ hk)
theorem cost_low {T k : ℕ} {L0 : Cap4} (hlam : lamMode1 T k L0 ≤ 18720360) :
    1000 * lamMode1 T k L0 < 129 * p7000 ∧ Kcost1 T k L0 ≤ 89000 := by
  constructor
  · change _ < 274861129857
    omega
  unfold Kcost1
  dsimp only
  apply max_le le_rfl
  set a := 129 * p7000 - 1000 * lamMode1 T k L0
  have ha : 256140769857 ≤ a := by
    change 256140769857 ≤ 274861129857 - _
    omega
  have ha0 : 0 < a := by omega
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha0 ha0)]
  change 40000 * 274861129857 * (274861129857 + a) + a*a - 1 ≤ _
  have h2 : 40000 * 274861129857 * (274861129857 + a) ≤ 89000 * (a*a) := by
    nlinarith only [ha, sq_nonneg (a - 256140769857), Nat.sub_add_cancel ha]
  omega
theorem value_cost {d k : ℕ} (hd : d ≤ 700) (hk : k ≤ 136504) :
    1000 * lamMode1 178363 k (d,0,0,0) < 129 * p7000 ∧
    Kcost1 178363 k (d,0,0,0) ≤ 89000 := by
  apply cost_low
  apply (lam_mono hk).trans
  change 15146 * (d-0) + 235368 + 136504 * 0 ≤ 18720360
  omega
end Curve
open Curve
theorem Input.isolated (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (keep : Keep) {L0 : Cap4} {C : Ideal Poly4} (hk : Admissible keep L0)
    (hC : IsolatedCurve22J_7014 178363 (131071 + (B.natDegree - a)) L0 C)
    (hv : ∀ z ∈ Γ, ∀ f ∈ C, eval (point4 keep g z) f = 0) :
    ((10000 * Γ.card : ℕ) : ℚ) ≤
      (Kcost1 178363 (131071 + (B.natDegree-a)) L0 : ℚ) * deg4Cap C L0 := by
  have hm : (model r (B.natDegree-a)).overhead.toNat = B.natDegree-a := by simp [model]
  have hs : 0 ≤ (model r (B.natDegree-a)).overhead := by simp [model]
  have ht : (model r (B.natDegree-a)).overhead ≤ 5433 := by
    have := h.upper
    simp only [model]
    omega
  have hc := selected_jet keep _ (fromInput h) hs ht L0 C hk
  rw [hm] at hc
  refine hc hC Γ hΓ ?_
  intro z hz f hf
  rw [fromInput_jet]
  exact hv z hz f hf
end Quartz71
end
end

/- QuartzCensus -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
structure Core (C : Ideal Poly4) : Prop where
  isPrime : C.IsPrime
  dom_z : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) f ∉ C
  dom_Y : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) f ∉ C
  fin_over_z : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_pos : 1 ≤ Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_lt_p : Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) < p7000
def Spans (C : Ideal Poly4) (S : Set (Fin 3 →₀ ℕ)) : Prop :=
  Submodule.span RatZ ((fun m => Ideal.Quotient.mk (C.map toPoly3Z)
    (MvPolynomial.monomial m (1 : RatZ))) '' S) = ⊤
def Rectangle (d a : ℕ) : Set (Fin 3 →₀ ℕ) :=
  {m | m 0 ≤ d ∧ m 1 ≤ a ∧ m 2 = 0}
def Slice (s : Cap4) : Set (Fin 3 →₀ ℕ) :=
  Support4Cap3 s.1 s.2.1 s.2.2.1 s.2.2.2
abbrev Witness (C : Ideal Poly4) (D : ℕ) :=
  IsolatedCurve22J_7014 0 0 (D,D,D,2*D) C
def rectPoint (g : Decoders) (z : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  ![ι (liftPoly (g z)),ι (Polynomial.C (algebraMap K L (σ z))),0,
    ι (Polynomial.C (algebraMap K L z))]
def PoleBound (C : Ideal Poly4) (i : Fin 4) (n : ℕ) : Prop :=
  ∀ D (hC : Witness C D), Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (poleDivOfSet hC ({0,Finsupp.single i 1} : Set (Fin 4 →₀ ℕ))) ≤ (n : ℤ)
end
end Quartz71.Census
end

/- QuartzWitness -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Bezoutian3Cap7000 (poly4SubmonoidZ isLocalization_poly3Z)
variable {C : Ideal Poly4} {P J : Ideal Poly3Z}
lemma Core.prime (h : Core C) : (C.map toPoly3Z).IsPrime := by
  let : Algebra Poly4 Poly3Z := toPoly3Z.toAlgebra
  have hloc := isLocalization_poly3Z
  have hdisj : Disjoint (poly4SubmonoidZ : Set Poly4) (C : Set Poly4) := by
    rw [Set.disjoint_left]
    rintro _ ⟨f,hf,rfl⟩ hm
    exact h.dom_z f hf hm
  exact IsLocalization.isPrime_of_isPrime_disjoint poly4SubmonoidZ Poly3Z C h.isPrime hdisj
lemma integral_coordinates {R : Type} [Field R] {P : Ideal (MvPolynomial (Fin 3) R)} (h : P.IsPrime)
    (hi : ∀ i : Fin 3, IsIntegral R (Ideal.Quotient.mk P (MvPolynomial.X i))) :
    P.IsMaximal := by
  let _ : P.IsPrime := h
  let _ : IsDomain (MvPolynomial (Fin 3) R ⧸ P) := Ideal.Quotient.isDomain _
  have ha : Algebra.IsIntegral R (MvPolynomial (Fin 3) R ⧸ P) := by
    constructor
    intro x
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using MvPolynomial.induction_on with
    | C a =>
      change IsIntegral R (algebraMap R (MvPolynomial (Fin 3) R ⧸ P) a)
      exact isIntegral_algebraMap
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | mul_X f i hf => rw [map_mul]; exact hf.mul (hi i)
  have hinj : Function.Injective (algebraMap R (MvPolynomial (Fin 3) R ⧸ P)) := RingHom.injective _
  have hf : IsField (MvPolynomial (Fin 3) R ⧸ P) :=
    (Algebra.IsIntegral.isField_iff_isField (R := R) (S := MvPolynomial (Fin 3) R ⧸ P) hinj).mp
      (Field.toIsField R)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hf
lemma quotient_aeval (P : Ideal Poly3Z) (i : Fin 3) (f : Polynomial RatZ) :
    Polynomial.aeval (MvPolynomial.X i) f ∈ P ↔
      Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i)) f = 0 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.of_eq (congrArg (fun x => x = 0)
    (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ RatZ P) (MvPolynomial.X i) f).symm)
lemma Core.relations (h : Core C) :
    ∃ R : Fin 3 → Poly3Z, (Ideal.span {R 0,R 1,R 2}).IsMinimalPrime (C.map toPoly3Z) := by
  let I := C.map toPoly3Z
  have hi : I.IsPrime := h.prime
  let _ : Module.Finite RatZ (Poly3Z ⧸ I) := h.fin_over_z
  have ha : Algebra.IsIntegral RatZ (Poly3Z ⧸ I) := Algebra.IsIntegral.of_finite RatZ _
  have hc (i : Fin 3) : ∃ f : Polynomial RatZ, f.Monic ∧
      Polynomial.aeval (MvPolynomial.X i) f ∈ I := by
    obtain ⟨f,hf,he⟩ := ha.isIntegral (Ideal.Quotient.mk I (MvPolynomial.X i))
    exact ⟨f,hf,(quotient_aeval I i f).mpr he⟩
  choose f hf hmem using hc
  let R : Fin 3 → Poly3Z := fun i => Polynomial.aeval (MvPolynomial.X i) (f i)
  have hs : Ideal.span {R 0,R 1,R 2} ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|rfl|rfl)
    · exact hmem _
    · exact hmem _
    · exact hmem _
  refine ⟨R,⟨hi,hs⟩,?_⟩
  intro J hJ hJI
  have hm : J.IsMaximal := by
    refine integral_coordinates hJ.1 fun i => ⟨f i,hf i,(quotient_aeval J i _).mp ?_⟩
    apply hJ.2
    exact Ideal.subset_span (show R i ∈ ({R 0,R 1,R 2} : Set Poly3Z) by fin_cases i <;> simp)
  exact (hm.eq_of_le hi.ne_top hJI).ge
lemma Core.witness (h : Core C) : ∃ D, Witness C D := by
  obtain ⟨R,hr⟩ := h.relations
  let B := Finset.univ.sup fun i => (R i).support.sup fun d => d 0 + d 1 + d 2
  let D := 3*B+1
  let cap : Cap4 := (B,B,B,2*B)
  refine ⟨D,h.isPrime,?_,?_,?_,h.dom_z,h.dom_Y,h.fin_over_z,h.deg_pos,h.deg_lt_p,
    fun _ => cap,R,?_,?_,?_,?_,?_,?_,hr⟩
  · simp only [Chamber4]; omega
  · unfold D; omega
  · simp [lamMode1,p7000]
  · intro i; simp only [Chamber4,cap]; omega
  · dsimp [cap,D]; omega
  · dsimp [cap,D]; omega
  · dsimp [cap,D]; omega
  · dsimp [cap,D]; omega
  · intro i d hd
    have hb : d 0+d 1+d 2 ≤ B :=
      le_trans (Finset.le_sup (f := fun d : Fin 3 →₀ ℕ => d 0+d 1+d 2) hd)
        (Finset.le_sup (f := fun i => (R i).support.sup fun d => d 0+d 1+d 2) (Finset.mem_univ i))
    change d 2 ≤ B ∧ d 1+d 2 ≤ B ∧ d 1+2*d 2 ≤ 2*B ∧ d 0+d 1+d 2 ≤ B
    omega
end
end Quartz71.Census
end

/- QuartzAtlas -/
section
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Census
noncomputable section
open scoped BigOperators Classical Polynomial
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
  zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
  shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
  shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
  SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Soft.Twist (p σ)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Bezoutian3Cap7000 (toPoly3Z_monomial_embed3 ratZEquivRatFunc ratZEquivK0Field)
structure Window where
  support : Set (Fin 4 →₀ ℕ)
  finite : support.Finite
  zero : 0 ∈ support
  value : Finsupp.single 0 1 ∈ support
namespace Window
variable (W : Window) {C : Ideal Poly4} {D : ℕ}
instance : Finite W.support := W.finite.to_subtype
def front : Set (Fin 3 →₀ ℕ) := {m | embed3 m ∈ W.support}
def terms : Finset Poly4 := W.finite.toFinset.image
  (fun m => MvPolynomial.monomial m (1 : BaseField))
def generates (Q : Finset Poly4) : Prop :=
  Submodule.span BaseField (Q : Set Poly4) =
    Submodule.span BaseField (W.terms : Set Poly4)
theorem term_mem {m : Fin 4 →₀ ℕ} (hm : m ∈ W.support) :
    MvPolynomial.monomial m (1 : BaseField) ∈ W.terms :=
  Finset.mem_image_of_mem _ (W.finite.mem_toFinset.mpr hm)
theorem one_mem {Q : Finset Poly4} (he : W.generates Q) :
    (1 : Poly4) ∈ Submodule.span BaseField (Q : Set Poly4) := by
  rw [he]
  exact Submodule.subset_span (by simpa using W.term_mem W.zero)
theorem spans_curve (hC : Witness C D) (hspan_ratZ : Spans C W.front) :
    Submodule.span (RatFunc (RatFunc L))
      ((fun m => TameJung7000.toFX L (CurveK4 C hC)
        (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
          W.front) = ⊤ := by
  have : (C.map toPoly3Z).IsMaximal := isMaximal_map_toPoly3Z hC
  let : Field (Poly3Z ⧸ C.map toPoly3Z) := Ideal.Quotient.field (C.map toPoly3Z)
  have : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z) := hC.fin_over_z
  unfold Spans at hspan_ratZ
  rw [eq_top_iff]
  intro x _
  let xQ : Poly3Z ⧸ C.map toPoly3Z :=
    CurveK4.toQuotEquiv C hC ((TameJung7000.toFX L (CurveK4 C hC)).symm x)
  have hx_mem : xQ ∈ Submodule.span RatZ
      ((fun α => Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1 : RatZ))) ''
        W.front) := by
    rw [hspan_ratZ]; trivial
  have hmem := Submodule.span_induction
    (p := fun y _ =>
      TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y) ∈
        Submodule.span (RatFunc (RatFunc L))
          ((fun m => TameJung7000.toFX L (CurveK4 C hC)
            (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
              W.front))
    (by
      rintro _ ⟨α, hα, rfl⟩
      refine Submodule.subset_span ⟨α, hα, ?_⟩
      change TameJung7000.toFX L (CurveK4 C hC)
          (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 α) 1)) =
        TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm
          (Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1 : RatZ))))
      congr 1
      rw [CurveK4.fromPoly4_eq_mk_toPoly3Z, toPoly3Z_monomial_embed3]; rfl)
    (by rw [map_zero, map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add, map_add]; exact Submodule.add_mem _ ha hb)
    (fun r y _ hy => by
      have hsmul : TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm (r • y)) =
          (ratZEquivRatFunc r) •
            TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y) := by
        rw [map_smul]
        change TameJung7000.toFX L (CurveK4 C hC)
            (algebraMap RatZ (CurveK4 C hC) r * (CurveK4.toQuotEquiv C hC).symm y) =
          algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (ratZEquivRatFunc r) *
            TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y)
        rw [map_mul]
        congr 1
        change algebraMap RatZ (CurveK4 C hC) r =
          algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r))
        rw [AlgEquiv.symm_apply_apply]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hy) hx_mem
  simpa [xQ] using hmem
def pole (hC : Witness C D) : Divisor (RatFunc L) (FiberX L (CurveK4 C hC)) :=
  poleDivOfSet hC W.support
def weight (hC : Witness C D) : ℤ :=
  Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (W.pole hC)
end Window
end
end Quartz71.Census
end
end UnitSky011

section UnitLegacyPart178
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
def layer (q w : ℕ) : Finset (ℕ × ℕ) :=
  ((range (min q w + 1)) ×ˢ (range (w/2 + 1))).filter fun s =>
    s.2 ≤ s.1 ∧ s.1 + s.2 ≤ w
lemma layer_mem {i : ℕ × ℕ} :
    i ∈ layer q w ↔ i.2 ≤ i.1 ∧ i.1 ≤ q ∧ i.1 + i.2 ≤ w := by
  simp only [layer,mem_filter,mem_product,mem_range]; omega
def depth (s : ℕ × ℕ) := s.1+s.2
lemma colcount :
    cCount w w (w/2) (D+w) q k =
    ((layer q w).filter (fun s => w ≤ k + depth s ∧ k + depth s < w + (D+w))).card := by
  unfold cCount
  congr 1
  ext i
  simp only [layer,mem_filter,depth,add_assoc,and_assoc]
lemma row_ge (hs : w + (D+w) ≤ k + w + q) :
    rCount w (D+w) 0 q k =
    ((layer q w).filter (fun s => k+depth s+q < w + (D+w))).card := by
  unfold rCount
  refine Finset.card_bij (fun i _ => (i.1+i.2,i.2)) ?_ ?_ ?_
  · intro i hi
    rw [mem_filter,mem_product,mem_range,mem_range] at hi
    simp only [mem_filter,layer_mem,depth];omega
  · intro i hi j hj h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  · intro i hi
    simp only [mem_filter,layer_mem,depth] at hi
    exact ⟨(i.1-i.2,i.2),by simp only [mem_filter,mem_product,mem_range];omega,
      Prod.ext (by simp only;omega) rfl⟩
lemma row_small (hs : k + w + q < w + (D+w)) :
    cCount w w (w/2) (D+w) q k ≤ rCount w (D+w) 0 q k := by
  rw [colcount,rCount]
  refine Finset.card_le_card_of_injOn (fun i => (i.1-i.2,i.2)) ?_ ?_
  · intro i hi
    simp only [SetLike.mem_coe,mem_filter,layer_mem,depth] at hi
    simp only [SetLike.mem_coe,mem_filter,mem_product,mem_range]
    omega
  · intro i hi j hj h
    simp only [SetLike.mem_coe,mem_filter,layer_mem,depth] at hi hj
    simp only [Prod.mk.injEq] at h
    ext <;> omega
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 412000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
def saving (D w q k : ℕ) (i : ℕ × ℕ) : ℕ :=
  if k + depth i < w+(D+w) ∧ w+(D+w) ≤ k+depth i+q then 1 else 0
def activeCol (D w k : ℕ) (i : ℕ × ℕ) : ℕ :=
  if w ≤ k+depth i ∧ k+depth i < w+(D+w) then 1 else 0
lemma cols (D w q k : ℕ) :
    cCount w w (w/2) (D+w) q k = ∑ i ∈ layer q w, activeCol D w k i := by
  rw [colcount]
  simp [activeCol,←Finset.sum_filter]
lemma residual (hq : q ≤ D) :
    uCount w w (w/2) (D+w) 0 q k = ∑ i ∈ layer q w, saving D w q k i := by
  unfold uCount
  by_cases h : k + w + q < w + (D+w)
  · rw [Nat.sub_eq_zero_of_le (row_small h)]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [layer_mem] at hi
    unfold saving depth
    split <;> omega
  rw [row_ge (le_of_not_gt h),colcount]
  have he :
      ((layer q w).filter fun s => w ≤ k + depth s ∧ k + depth s < w + (D+w)).card =
      ((layer q w).filter fun s => k + depth s + q < w + (D+w)).card +
      ∑ i ∈ layer q w, saving D w q k i := by
    rw [Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_filter,
      ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold saving
    split_ifs <;> omega
  rw [he,Nat.add_sub_cancel_left]
lemma graded_savings {i : ℕ × ℕ} (hq : q ≤ D) (hi : i ∈ layer q w) :
    ∑ k ∈ range (w+(D+w)), saving D w q k i = q := by
  have hr : depth i ≤ w := (layer_mem.mp hi).2.2
  have he :
      ((range (w+(D+w))).filter (fun k => k + depth i < w+(D+w) ∧ w+(D+w) ≤ k+depth i+q)) =
        Ico (w+(D+w)-depth i-q) (w+(D+w)-depth i) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];omega
  simp only [saving,←Finset.sum_filter,he,Finset.sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
  omega
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
lemma layer_sum {R : Type} [AddCommMonoid R] (q w : ℕ) (f : ℕ × ℕ → R) :
    ∑ s ∈ layer q w, f s =
      ∑ i ∈ range (min (min q w) (min (w/2) (w/2))+1),
        ∑ j ∈ range (min (min q w-i) (w-2*i)+1), f (j+i,i) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun ij _ => (ij.2 + ij.1,ij.1)) ?_ ?_ ?_ ?_
  · intro ij hij
    rw [mem_sigma,mem_range,mem_range] at hij
    rw [layer_mem]
    dsimp only
    omega
  · intro x _ y _ h
    obtain ⟨i,j⟩ := x
    obtain ⟨a,b⟩ := y
    simp only [Prod.mk.injEq] at h
    have hi : i = a := h.2
    have hj : j = b := by omega
    rw [hi,hj]
  · intro x hx
    rw [layer_mem] at hx
    refine ⟨⟨x.2,x.1-x.2⟩,?_,?_⟩
    · simp only [mem_sigma,mem_range];omega
    · exact Prod.ext (by simp only;omega) rfl
  · intros; rfl
lemma layer_card (q w : ℕ) : (layer q w).card = triLayerCount q w w (w/2) := by
  rw [Finset.card_eq_sum_ones,layer_sum]
  simp [triLayerCount]
lemma layer_depth (q w : ℕ) :
    ∑ s ∈ layer q w, depth s = triLayerIndex q w w (w/2) := by
  rw [layer_sum,triLayerIndex]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  set v := min (min q w - i) (w-2*i)
  have hx : ∀ j, depth (j+i,i) = j + 2*i := by intro j;unfold depth;dsimp;omega
  simp only [hx,Finset.sum_add_distrib,Finset.sum_range_id,Finset.sum_const,card_range,
    smul_eq_mul,Nat.add_sub_cancel]
  ring_nf
lemma units (D w : ℕ) :
    pluckerU D w w (w/2) (D+w) 0 = triDegreeSum D w w (w/2) := by
  unfold pluckerU gradeU triDegreeSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hd := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
  simp only [residual hd]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun i hi => graded_savings hd hi)]
  rw [Finset.sum_const,layer_card,smul_eq_mul,mul_comm]
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
lemma greedy_lower (c : ℕ → ℕ) (s a q z : ℕ)
    (h : z ≤ ∑ i ∈ range s, c (q+i)) :
    a*z ≤ greedyFillGo c s q z + ∑ i ∈ range s, (a-(q+i))*c (q+i) := by
  induction s generalizing q z with
  | zero =>
    simp only [range_zero,sum_empty,Nat.le_zero] at h
    simp [h]
  | succ s ih =>
    rw [Finset.sum_range_succ'] at h ⊢
    simp only [Nat.add_zero] at h ⊢
    have he (f : ℕ → ℕ) : (∑ i ∈ range s, f (q+(i+1))) = (∑ i ∈ range s, f (q+1+i)) :=
      Finset.sum_congr rfl (fun i _ => by congr 1;omega)
    rw [he c] at h
    rw [he (fun z => (a-z)*c z)]
    rw [greedyFillGo]
    let y := min z (c q)
    have hy : y ≤ c q := min_le_right _ _
    have hz : y ≤ z := min_le_left _ _
    have hr := ih (q+1) (z-y) (by unfold y;omega)
    have hw : a*y ≤ q*y + (a-q)*c q := by
      calc
        _ ≤ (q+(a-q))*y := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by rw [add_mul];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hy) _
    have hsplit : a*z = a*y + a*(z-y) := by rw [←mul_add,Nat.add_sub_of_le hz]
    unfold y at *
    omega
lemma grade_dual (D w t u L g k a : ℕ) :
    gradeG D w t u L g k + a * gradeU D w t u L g k ≤
      gradeNum D w t u L g k + ∑ q ∈ range (D+1), (a-q) * cCount w t u L q k := by
  have h := greedy_lower (fun q => cCount w t u L q k) (D+1) a 0 (gradeU D w t u L g k)
    (by exact Finset.sum_le_sum fun i _ => by simp only [zero_add,uCount]; omega)
  simp only [zero_add] at h
  have he := greedyFill_le_gradeNum D w t u L g k
  unfold gradeG greedyFill at *
  omega
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
def charge (D w q k : ℕ) (i : ℕ × ℕ) : ℤ :=
    ((q:ℤ) - ((k-w:ℕ):ℤ)) * (saving D w q k i : ℤ) +
      ((k-w-q:ℕ):ℤ) * (activeCol D w k i : ℤ)
lemma grade_bound (D w k : ℕ) :
    (gradeG D w w (w/2) (D+w) 0 k : ℤ) ≤
      ∑ q ∈ range (D+1), ∑ i ∈ layer q w, charge D w q k i := by
  have h := Int.ofNat_le.mpr (grade_dual D w w (w/2) (D+w) 0 k (k-w))
  rw [gradeU,gradeNum] at h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at h
  apply le_trans (le_sub_iff_add_le.mpr h)
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro q hq
  rw [residual (Nat.le_of_lt_succ (mem_range.mp hq)),cols,Nat.cast_sum,Nat.cast_sum]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold charge
  exact le_of_eq (by ring)
lemma tail_sum (t a : ℕ) :
    2 * (∑ i ∈ range t, ((i-a:ℕ):ℤ)) =
      ((t-a:ℕ):ℤ) * (((t-a:ℕ):ℤ) - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,mul_add,ih]
    by_cases ha : a ≤ t
    · rw [show t+1-a = (t-a)+1 by omega,Nat.cast_add,Nat.cast_one]
      ring
    · rw [Nat.sub_eq_zero_of_le (by omega : t+1 ≤ a), Nat.sub_eq_zero_of_le (by omega : t ≤ a)]
      simp
lemma pay_first {i : ℕ × ℕ} (hq : q ≤ D) (hi : i ∈ layer q w) :
    ∑ k ∈ range (w+(D+w)), ((q:ℤ) - ((k-w:ℕ):ℤ)) * (saving D w q k i : ℤ) =
      (q:ℤ)*q - ((∑ k ∈ range (w+(D+w)-depth i), ((k-w:ℕ):ℤ)) -
        ∑ k ∈ range (w+(D+w)-depth i-q), ((k-w:ℕ):ℤ)) := by
  have hi' : depth i ≤ w := (layer_mem.mp hi).2.2
  have he :
      ((range (w+(D+w))).filter (fun k => k + depth i < w+(D+w) ∧ w+(D+w) ≤ k+depth i+q)) =
        Ico (w+(D+w)-depth i-q) (w+(D+w)-depth i) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];omega
  simp only [saving,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero,
    ←Finset.sum_filter,he]
  rw [Finset.sum_sub_distrib,sum_const,Finset.sum_Ico_eq_sub _ (by omega)]
  rw [Nat.card_Ico,show w+(D+w)-depth i - (w+(D+w)-depth i-q) = q by omega]
  simp [nsmul_eq_mul]
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 519000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
lemma pay_last {i : ℕ × ℕ} (hi : i ∈ layer q w) :
    ∑ k ∈ range (w+(D+w)), ((k-w-q:ℕ):ℤ) * (activeCol D w k i : ℤ) =
      ∑ k ∈ range (w+(D+w)-depth i), ((k-(w+q):ℕ):ℤ) := by
  have hr : depth i ≤ w := (layer_mem.mp hi).2.2
  have hx := Nat.sub_le (w+(D+w)) (depth i)
  rw [← Finset.sum_subset (Finset.range_mono hx)
    (f := fun k => ((k-w-q:ℕ):ℤ) * (activeCol D w k i : ℤ)) (by
      intro k hk he
      simp only [mem_range] at hk he
      rw [activeCol,if_neg (by omega),Nat.cast_zero,mul_zero])]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [activeCol]
  split
  · rw [Nat.cast_one,mul_one,Nat.sub_sub]
  · rw [Nat.cast_zero,mul_zero,Nat.sub_eq_zero_of_le (by omega : k ≤ w+q),Nat.cast_zero]
def price (D w q r : ℕ) : ℤ :=
  let z : ℤ := 2*q+r-D-w
  z*(z+1)
lemma charge_sum {i : ℕ × ℕ} (hq : q ≤ D) (hi : i ∈ layer q w) :
    2 * (∑ k ∈ range (w+(D+w)), charge D w q k i) = price D w q (depth i) := by
  have hr : depth i ≤ w := (layer_mem.mp hi).2.2
  unfold charge price
  rw [Finset.sum_add_distrib,pay_first hq hi,pay_last hi,mul_add,mul_sub,mul_sub,
    tail_sum,tail_sum,tail_sum]
  have h1 : ((w+(D+w)-depth i-w : ℕ):ℤ) = (D:ℤ)+w-depth i := by omega
  have h2 : ((w+(D+w)-depth i-q-w : ℕ):ℤ) = (D:ℤ)+w-depth i-q := by omega
  have h3 : ((w+(D+w)-depth i-(w+q) : ℕ):ℤ) = (D:ℤ)+w-depth i-q := by omega
  rw [h1,h2,h3]
  ring
lemma penalty (D w : ℕ) :
    2 * (pluckerG D w w (w/2) (D+w) 0 : ℤ) ≤
      ∑ q ∈ range (D+1), ∑ i ∈ layer q w, price D w q (depth i) := by
  unfold pluckerG
  rw [Nat.cast_sum]
  have ht := Finset.sum_le_sum (s:=range (w+(D+w))) (fun k _ => grade_bound D w k)
  refine (mul_le_mul_of_nonneg_left ht (by decide : (0:ℤ) ≤ 2)).trans_eq ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => charge_sum (Nat.le_of_lt_succ (mem_range.mp hq)) hi
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
def radius (w a : ℕ) := min a (w-a)
lemma layer_by_sum {R : Type} [AddCommMonoid R] (q w : ℕ) (f : ℕ × ℕ → R) :
    ∑ s ∈ layer q w, f s =
    ∑ a ∈ range (min q w+1), ∑ i ∈ range (radius w a+1), f (a,i) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.1,x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [layer_mem] at hx
    simp only [mem_sigma,mem_range,radius]
    omega
  · rintro ⟨i,j⟩ _ ⟨a,b⟩ _ h
    have hi : i = a := congrArg Sigma.fst h
    have hj : j = b := congrArg (fun t => t.2) h
    rw [hi,hj]
  · rintro ⟨a,i⟩ hx
    simp only [mem_sigma,mem_range,radius] at hx
    exact ⟨(a,i),by simp only [layer_mem];omega,rfl⟩
  · intros;rfl
lemma by_column {R : Type} [AddCommMonoid R] (D w : ℕ) (f : ℕ → ℕ → ℕ → R) :
    (∑ q ∈ range (D+1), ∑ a ∈ range (min q w+1), ∑ i ∈ range (radius w a+1), f q a i) =
    ∑ a ∈ range (w+1), ∑ i ∈ range (radius w a+1), ∑ q ∈ Ico a (D+1), f q a i := by
  have he (q : ℕ) : range (min q w+1) = (range (w+1)).filter (fun a => a ≤ q) := by
    ext a;simp only [mem_range,mem_filter];omega
  simp only [he,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [←Finset.sum_filter,Finset.sum_comm (s:=range (radius w a+1))]
  have hx : (range (D+1)).filter (fun q => a ≤ q) = Ico a (D+1) := by
    ext k;simp [and_comm]
  rw [hx]
lemma strip_sum {R : Type} [AddCommMonoid R] (D w : ℕ) (f : ℕ → ℕ × ℕ → R) :
    (∑ q ∈ range (D+1), ∑ s ∈ layer q w, f q s) =
    ∑ a ∈ range (w+1), ∑ i ∈ range (radius w a+1), ∑ q ∈ Ico a (D+1), f q (a,i) := by
  simp only [layer_by_sum]
  exact by_column D w (fun q a i => f q (a,i))
def atoms (D w a : ℕ) : ℕ := (radius w a + 1) * (D+1-a)
lemma support_count (D w : ℕ) :
    triCount D w w (w/2) = ∑ a ∈ range (w+1), atoms D w a := by
  unfold triCount
  simp only [←layer_card,Finset.card_eq_sum_ones]
  rw [strip_sum]
  simp [Finset.sum_const,Nat.card_Ico,atoms]
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
def quadratic (x y : ℤ) (n : ℕ) : ℤ :=
  let k := (n:ℤ)
  k * (6*x*(x+1)+3*y*(2*x+1)*(k-1)+y^2*(k-1)*(2*k-1))
lemma quadratic_sum (x y : ℤ) (n : ℕ) :
    6 * (∑ i ∈ range n, (x+y*i)*(x+y*i+1)) = quadratic x y n := by
  induction n with
  | zero => simp [quadratic]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold quadratic
    push_cast
    ring
lemma affine_sum (x y : ℤ) (n : ℕ) :
    2 * (∑ i ∈ range n, (x+y*i)) = n * (2*x + y*(n-1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,mul_add,ih];push_cast;ring
lemma interval_sum (ha : a ≤ D) :
    2 * (∑ q ∈ Ico a (D+1), (q:ℤ)) = ((D:ℤ)+1-a)*(D+a) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h := affine_sum a 1 (D+1-a)
  simp only [one_mul,Nat.cast_add] at h ⊢
  rw [h,Nat.cast_sub (by omega : a ≤ D+1)]
  push_cast
  ring
lemma as_columns (D w : ℕ) (f : ℕ → ℤ) :
    (∑ q ∈ range (D+1), f q * (triLayerCount q w w (w/2):ℤ)) =
      ∑ a ∈ range (w+1), ∑ i ∈ range (radius w a+1), ∑ q ∈ Ico a (D+1), f q := by
  rw [←strip_sum (f:=fun q _ => f q)]
  simp [layer_card,mul_comm]
lemma support_degree (h : w ≤ D) :
    2 * (triDegreeSum D w w (w/2):ℤ) =
      ∑ a ∈ range (w+1), (atoms D w a:ℤ)*(D+a) := by
  unfold triDegreeSum
  push_cast
  rw [as_columns D w (fun x => x),Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hx := (Nat.le_of_lt_succ (mem_range.mp ha)).trans h
  rw [Finset.mul_sum]
  simp only [interval_sum hx,Finset.sum_const,card_range,nsmul_eq_mul,atoms,
    Nat.cast_mul,Nat.cast_sub (by omega : a ≤ D+1)]
  push_cast
  ring
lemma support_index (D w : ℕ) :
    2 * (triIndexSum D w w (w/2):ℤ) =
      ∑ a ∈ range (w+1), (atoms D w a:ℤ)*(2*a+radius w a) := by
  unfold triIndexSum
  simp only [←layer_depth,Nat.cast_sum]
  rw [strip_sum (f:=fun _ x => (depth x:ℤ)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [depth,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_add,
    ←Finset.mul_sum]
  have h := affine_sum a 1 (radius w a+1)
  simp only [one_mul,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h
  unfold atoms
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  linear_combination ((D+1-a:ℕ):ℤ) * h
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
lemma price_interval (ha : a ≤ D) (w i : ℕ) :
    3 * (∑ q ∈ Ico a (D+1), price D w q (depth (a,i))) =
      ((D:ℤ)+1-a) * (((D:ℤ)-a)*(D-a+2) + 3*((2*(a:ℤ)+i-w)*(2*a+i-w+1))) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h := quadratic_sum (3*a+i-D-w) 2 (D+1-a)
  have H (j : ℕ) : price D w (a+j) (depth (a,i)) =
      (3*(a:ℤ)+i-D-w+2*j)*(3*(a:ℤ)+i-D-w+2*j+1) := by
    unfold depth price
    push_cast
    ring
  simp only [H]
  unfold quadratic at h
  rw [Nat.cast_sub (by omega : a ≤ D+1)] at h
  push_cast at h
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination h
def spread (D w a : ℕ) : ℤ :=
  let r : ℤ := radius w a
  let d : ℤ := (D:ℤ)-a
  let z : ℤ := 4*a+r-2*w
  (atoms D w a:ℤ) * (4*d*(d+2) + r*(r+2) + 3*z*(z+2))
lemma price_column (ha : a ≤ D) (w : ℕ) :
    12 * (∑ i ∈ range (radius w a+1), ∑ q ∈ Ico a (D+1), price D w q (depth (a,i))) =
      spread D w a := by
  rw [show (12:ℤ) = 4*3 by decide,mul_assoc,Finset.mul_sum]
  simp only [price_interval ha,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,card_range]
  have h := quadratic_sum (2*a-w) 1 (radius w a+1)
  simp only [one_mul,sub_add_eq_add_sub] at h ⊢
  unfold quadratic at h
  unfold spread atoms
  rw [Nat.cast_mul,Nat.cast_sub (by omega : a ≤ D+1)]
  push_cast at h ⊢
  linear_combination 2 * ((D:ℤ)+1-a) * h
lemma price_bound (h : w ≤ D) :
    24 * (pluckerG D w w (w/2) (D+w) 0 : ℤ) ≤
      ∑ a ∈ range (w+1), spread D w a := by
  have b := penalty D w
  rw [strip_sum] at b
  rw [show (24:ℤ) = 12*2 by decide,mul_assoc]
  apply (mul_le_mul_of_nonneg_left b (by decide : (0:ℤ) ≤ 12)).trans_eq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => price_column ((Nat.le_of_lt_succ (mem_range.mp ha)).trans h) w
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
def rowTop (S w a i : ℕ) : ℤ := (S:ℤ)+w-2*a+radius w a-2*i
def rowLow (w a i : ℕ) : ℤ := (w:ℤ)-radius w a+i
def rowRank (S w q a i : ℕ) : ℤ :=
  (((rowTop S w a i - q).toNat):ℤ) - ((rowLow w a i - q).toNat:ℤ)
lemma rank_part {S i : ℕ} (hs : 2*w ≤ S) (ha : a ≤ w) (hi : i ≤ radius w a) :
    ((((S:ℤ)-q+w-2*a+radius w a-2*i -
         max 0 ((w:ℤ)-min q w-radius w a+i)).toNat):ℤ) = rowRank S w q a i := by
  unfold rowRank rowTop rowLow radius
  unfold radius at hi
  omega
lemma rank_rows {S : ℕ} (hs : 2*w ≤ S) (q : ℕ) :
    (triLayerRank S q w w (w/2):ℤ) =
      ∑ a ∈ range (min q w+1), ∑ i ∈ range (radius w a+1), rowRank S w q a i := by
  have h (a : ℕ) : min a (min (w-a) (w/2)) = radius w a := by
    unfold radius;omega
  simp only [triLayerRank,min_assoc,min_self,h,Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at ha hi
  exact rank_part hs (by omega) (by omega)
lemma rank_columns {S : ℕ} (hs : 2*w ≤ S) (D : ℕ) :
    (triRank S D w w (w/2):ℤ) =
      ∑ a ∈ range (w+1), ∑ i ∈ range (radius w a+1),
        ∑ q ∈ Ico a (D+1), rowRank S w q a i := by
  simp only [triRank,Nat.cast_sum,rank_rows hs,by_column]
def sqPlus (x : ℤ) : ℤ := (x.toNat:ℤ)*(x.toNat+1:ℤ)
lemma sqPlus_step (x : ℤ) : sqPlus x - sqPlus (x-1) = 2*(x.toNat:ℤ) := by
  unfold sqPlus
  by_cases hx : x ≤ 0
  · rw [show x.toNat = 0 by omega,show (x-1).toNat = 0 by omega];simp
  rw [show ((x-1).toNat:ℤ) = x-1 by omega,show (x.toNat:ℤ) = x by omega]
  ring
lemma sqPlus_sum (x : ℤ) (ha : a ≤ D+1) :
    2 * (∑ q ∈ Ico a (D+1), ((x-q).toNat:ℤ)) = sqPlus (x-a) - sqPlus (x-D-1) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h (n : ℕ) :
      2 * (∑ i ∈ range n, ((x-(a+i:ℕ)).toNat:ℤ)) = sqPlus (x-a) - sqPlus (x-a-n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih,←sqPlus_step]
      push_cast
      rw [←sub_sub,←sub_sub]
      ring
  rw [h,Nat.cast_sub ha]
  push_cast
  rw [show x-a-((D:ℤ)+1-a)=x-D-1 by ring]
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
lemma sqPlus_eq {x : ℤ} (h : 0 ≤ x) : sqPlus x = x * (x+1) := by
  simp only [sqPlus,Int.toNat_of_nonneg h]
lemma sqPlus_zero {x : ℤ} (h : x ≤ 0) : sqPlus x = 0 := by
  simp [sqPlus,show x.toNat = 0 by omega]
lemma row_sum {i S : ℕ} (hi : i ≤ radius w a) (ha : a ≤ w) (hw : w ≤ D)
    (hs : 2*w ≤ S) :
    2 * (∑ q ∈ Ico a (D+1), rowRank S w q a i) =
      (rowTop S w a i-a)*(rowTop S w a i-a+1) -
      sqPlus (rowTop S w a i-D-1) -
      (rowLow w a i-a)*(rowLow w a i-a+1) := by
  have h : a ≤ D+1 := by omega
  unfold rowRank
  rw [Finset.sum_sub_distrib,mul_sub,sqPlus_sum _ h,sqPlus_sum _ h]
  unfold rowLow rowTop radius
  unfold radius at hi
  rw [sqPlus_eq (x:=(S:ℤ)+w-2*a+min a (w-a)-2*i-a) (by omega),
      sqPlus_eq (x:=(w:ℤ)-min a (w-a)+i-a) (by omega),
      sqPlus_zero (x:=(w:ℤ)-min a (w-a)+i-D-1) (by omega),sub_zero]
lemma clip_sum (x : ℤ) (m : ℕ) :
    6 * (∑ i ∈ range m, sqPlus (x-2*i)) =
      quadratic x (-2) (min m ((x+1).toNat/2)) := by
  let n := min m ((x+1).toNat/2)
  have h : range n ⊆ range m := range_mono (min_le_left _ _)
  have he : ∑ i ∈ range n, sqPlus (x-2*i) = ∑ i ∈ range m, sqPlus (x-2*i) := by
    apply Finset.sum_subset h
    intro i hi hi'
    simp only [mem_range,n] at hi hi'
    exact sqPlus_zero (by omega)
  rw [←he,←quadratic_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [n,mem_range] at hi
  rw [sqPlus_eq (by omega)]
  ring
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
def columnRank (S D w a : ℕ) : ℤ :=
  let r := radius w a
  let x : ℤ := (S:ℤ)+w-3*a+r
  let y : ℤ := (S:ℤ)+w-D-2*a+r-1
  let z : ℤ := (w:ℤ)-a-r
  quadratic x (-2) (r+1) - quadratic y (-2) (min (r+1) ((y+1).toNat/2)) -
    quadratic z 1 (r+1)
lemma rank_column {S : ℕ} (ha : a ≤ w) (hw : w ≤ D) (hs : 2*w ≤ S) :
    12 * (∑ i ∈ range (radius w a+1), ∑ q ∈ Ico a (D+1), rowRank S w q a i) =
      columnRank S D w a := by
  let r := radius w a
  let x : ℤ := (S:ℤ)+w-3*a+r
  let y : ℤ := (S:ℤ)+w-D-2*a+r-1
  let z : ℤ := (w:ℤ)-a-r
  have h (i : ℕ) (hi : i ∈ range (r+1)) :
      2 * (∑ q ∈ Ico a (D+1), rowRank S w q a i) =
        (x + -2*i)*(x + -2*i+1) - sqPlus (y-2*i) - (z+1*i)*(z+1*i+1) := by
    have ht : rowTop S w a i-a = x + -2*i := by unfold rowTop x r;ring
    have hp : rowTop S w a i-D-1 = y-2*i := by unfold rowTop y r;ring
    have hb : rowLow w a i-a = z+1*i := by unfold rowLow z r;ring
    rw [row_sum (Nat.le_of_lt_succ (mem_range.mp hi)) ha hw hs,ht,hp,hb]
  rw [show (12:ℤ) = 6*2 by decide,mul_assoc,Finset.mul_sum,Finset.sum_congr rfl h,
      Finset.sum_sub_distrib,Finset.sum_sub_distrib,mul_sub,mul_sub,quadratic_sum,clip_sum,
      quadratic_sum]
  rfl
lemma rank_formula {S : ℕ} (hw : w ≤ D) (hs : 2*w ≤ S) :
    12 * (triRank S D w w (w/2):ℤ) =
      ∑ a ∈ range (w+1), columnRank S D w a := by
  rw [rank_columns hs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => rank_column (Nat.le_of_lt_succ (mem_range.mp ha)) hw hs
end
end Koala7054.Columns
end

section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}
def tally (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => tally f n + f n
lemma tally_eq (f : ℕ → ℤ) (n : ℕ) :
    tally f n = ∑ a ∈ range n, f a := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]
structure Table where
  count : ℤ
  degree : ℤ
  income : ℤ
  loss : ℤ
deriving DecidableEq
def table (D w : ℕ) : Table :=
  let n := w+1
  { count := tally (fun a => atoms D w a) n
    degree := tally (fun a => (atoms D w a:ℤ)*(D+a)) n
    income := tally (fun a => (atoms D w a:ℤ)*(2*a+radius w a)) n
    loss := tally (spread D w) n }
def nodeFee (D w S : ℕ) := tally (columnRank S D w) (w+1)
lemma table_count (D w : ℕ) :
    (table D w).count = (triCount D w w (w/2):ℤ) := by
  simp [table,support_count,tally_eq]
lemma table_degree (hw : w ≤ D) :
    (table D w).degree = 2 * (triDegreeSum D w w (w/2):ℤ) := by
  simp only [table,tally_eq,support_degree hw]
lemma table_income (D w : ℕ) :
    (table D w).income = 2 * (triIndexSum D w w (w/2):ℤ) := by
  simp only [table,tally_eq,support_index]
lemma table_loss (hw : w ≤ D) :
    24 * (pluckerG D w w (w/2) (D+w) 0:ℤ) ≤ (table D w).loss := by
  simp only [table,tally_eq]
  exact price_bound hw
lemma table_rank {S : ℕ} (hw : w ≤ D) (hs : 2*w ≤ S) :
    nodeFee D w S = 12 * (triRank S D w w (w/2):ℤ) := by
  simp only [nodeFee,tally_eq,rank_formula hw hs]
end
end Koala7054.Columns
end
end UnitLegacyPart178
