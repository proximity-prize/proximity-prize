import ProximityPrize.SubmissionLower.StaticSurface7000
import ProximityPrize.SubmissionLower.IsolatedJet22JSpec7014
import ProximityPrize.SubmissionLower.Slice1D7000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Two-Pole Frobenius Algebra, Type I/II Selection, and 5-Slice Surface Bounds (`FloorBeforeFrob7000.lean`)

Provides the surface-level algebraic geometry powering the Two-Donor Decoupled Cascade (`Cascade26A`)
at `70.23b` (`Bezout4Cap7014`, `IsolatedJet22JSpec7014`, `T = 179215, H = 34785, [1058, 3600]`):
1. `Poly5 := Polynomial Poly4`, `sourceToPoly5`, `specFrob`, `hasseZ4`, `hasseZ5`, coefficient Frobenius `σB`,
   parameter-swap conjugation `swapZVConj`, and static content stripping `stripStaticContent5`.
2. Finite-subspace avoidance over infinite `L`, residual 2D prime classification (`IsResidualSurf`),
   Type I / Type II selection (`select_typeI_typeII`), and simultaneous `H0` isolation (`isolatedCurve22J_of_minimalPrime`).
3. Purely algebraic 5-slice instantiation of `Slice1D7000` on `{U, Y0, Z0, J0, K0}` inside `Frac(Poly4 / S)`,
   avoiding surface normalization and Weil divisors entirely.
4. Exported surface inequalities: properness (`surface_proper_cut`), cycle multiplicity (`surface_cycle_mult_gen`),
   exceptional-full bound (`surface_25V_exc_gen`), Floor-Before-Frobenius (`surface_26F_good_gen`), and non-full curve count.
-/

namespace Koala7000.FloorBeforeFrob

noncomputable section

open Polynomial MvPolynomial Finset
open scoped Pointwise WithZero

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) : (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b :=
  map_sum (Finsupp.applyAddHom b) f s
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly PoleData CRTLift MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_14_2_2_7_4_4 (Place Separating residueDegree zeroOrder poleOrder zeroDegree poleDegree)
open Koala6971.Order2 (Source2 hasse2 evalAt2 sourceHasse2 coeffAt2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z jetPoint)
open Koala7014.IsolatedJet22J (T7014 H7014 lamMode1 Kcost1 IsolatedCurve22J_7014 IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4
  zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 J0Class4 Y0Class4 ray1 ray2 ray3 ray4
  leCap4 leClass4 maxCap4 maxClass4 env4 J4 M4 I4 chamber4_zero chamber4_unit chamber4_U
  chamber4_J0 chamber4_Y0 chamber4_ray1 chamber4_ray2 chamber4_ray3 chamber4_ray4
  chamber4_add chamber4_scale chamber4_max chamber4_env4 M4_nonneg I4_nonneg
  Support4Cap Support4Cap3 Support4Cap5 support4Cap5_eq_image support4Cap5_mono
  support4Cap5_add support4Cap5_nsmul family4 zero_mem_family4 CoversCoords4 coversCoords4_of_unit
  mixedDeg4 HasCap4 hasCap4_mono hasCap4_zero hasCap4_C hasCap4_neg hasCap4_add hasCap4_sub
  hasCap4_sum hasCap4_C_mul hasCap4_mul hasCap4_pow hasCap4_X_0 hasCap4_X_1 hasCap4_X_2 hasCap4_X_3
  mixedDeg4_bot_eq_I4 mixedDeg4_nonneg properCut4_poly4 cycleComparison4_poly4 divisorBound4_poly4
  mixedDeg4_pointKer4 point_component4_poly4 curveDeg4 mixedDeg4_curve_eq_curveDeg4
  curveDeg4_add curveDeg4_zero curveDeg4_scale curveDeg4_mono deg4Cap deg4Cap_eq_curveDeg4
  cap4OfRow chamber4_cap4OfRow hasCap4_of_sourceToPoly4 hasCap4_of_sourceToPoly4_tight)
open Koala7000.Bezout3Cap (LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section
  one_le_lengthAt4 pointKer4 pointKer4_injective sourceToPoly4 aeval_jetPoint_sourceToPoly4 ext5)
open Koala7000.StaticDiff (T7000 n7000 b7000 Cstat csConst cpConst IsZFree isZFree_of_hasCap4
  isZFree_zero isZFree_C isZFree_add isZFree_neg isZFree_sub isZFree_mul isZFree_pow
  staticJetPoint eval_staticJetPoint_eq_jetPoint jetPoint_injOn infinite_L zCoeff isZFree_zCoeff
  hasCap4_zCoeff sum_zCoeff_eq exists_zCoeff_ne_zero IsProductZ zCoeff_mem_of_isProductZ
  mixedDeg4_comp_equiv mixedDeg4_curve_eq_curveDeg4_at dimLE4_pointKer4 dimLE4_iff_hilbert_le
  finrank_le_curveDeg4_var)
open Koala7000.StaticSurface (embedL4 isZFree_embedL4 TrueWeightLT exactCap4 chamber4_exactCap4
  hasCap4_exactCap4 leCap4_exactCap4_of_hasCap4 exactCap4_mul trueWeightLT_of_dvd zvCoeff4
  trueWeightLT_zvCoeff4 trueWeightLT_of_dvd_zvCoeff4 static_surface_product_count)
open Koala7000.Slice1D (one_le_residueDegree finite_places_val_ne_one exact_product_formula
  polyMaxVal polyLogMax polyMaxVal_le_iff polyMaxVal_ne_zero val_coeff_le_polyMaxVal IsFullAt
  IsGoodAt good_implies_zeroOrder_ge slice1D_cycle_mult slice1D_proper slice1D_26F slice1D_25V
  exists_place_centered_on_prime centered_integralClosure_of_centered
  zeroDegree_centered_le_finrank poleDegree_le_finrank_of_no_inf_zero)
open scoped Polynomial BigOperators

/-! ### Section 1: `Poly5`, Hasse Operators, Frobenius Conjugation, and Static Content Stripping -/

/-- Three-variable jet polynomial ring `K_X[Y, Z, E]` (`0 = Y, 1 = Z, 2 = E`). -/
abbrev Poly3 := MvPolynomial (Fin 3) BaseField

/-- Two-pole polynomial ring `Poly5 = (K_X[Y, Z, E, z])[v]`. -/
abbrev Poly5 := Polynomial Poly4

/-- The class `Z0 = [(1, 1, 0, 1), 0]` (`ray2`) corresponding to the `(Y, Z)`-simplex `{1, Y, Z}`. -/
def Z0Class4 : Class4 := (ray2, 0)

theorem chamber4_Z0 : Chamber4 Z0Class4.1 := chamber4_ray2

/-- The 5th extremal class `K0 = [(2, 2, 1, 2), 0]` (`ray4`), corresponding to
`{1, Y, Z, Y^2, Y Z, Z^2, E, Y E}`. -/
def K0Class4 : Class4 := (ray4, 0)

theorem chamber4_K0 : Chamber4 K0Class4.1 := chamber4_ray4

/-- Canonical coefficient formula for `zCoeff`. -/
lemma coeff_zCoeff (r : ℕ) (g : Poly4) (m : Fin 4 →₀ ℕ) :
    (zCoeff r g).coeff m = if m 3 = 0 then g.coeff (m + Finsupp.single (3 : Fin 4) r) else 0 := by
  classical
  unfold zCoeff
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm3 : m 3 = 0
  · rw [ite_eq_left hm3]
    by_cases hmem : m + Finsupp.single (3 : Fin 4) r ∈ g.support
    · have hflt : m + Finsupp.single (3 : Fin 4) r ∈ g.support.filter (fun k => k 3 = r) :=
        Finset.mem_filter.mpr ⟨hmem, by simp [hm3]⟩
      rw [Finset.sum_eq_single (m + Finsupp.single (3 : Fin 4) r)]
      · have hsub : m + Finsupp.single (3 : Fin 4) r - Finsupp.single (3 : Fin 4) r = m := by
          ext i; simp
        rw [hsub, ite_eq_left rfl]
      · intro b hb hne
        have hb3 : b 3 = r := (Finset.mem_filter.mp hb).2
        refine ite_eq_right fun heq => hne ?_
        ext i; by_cases hi : i = 3
        · subst hi; simp [hb3, hm3]
        · have := congrArg (fun s : Fin 4 →₀ ℕ => s i) heq; simpa [hi] using this
      · intro hnot; exact (hnot hflt).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb3 : b 3 = r := (Finset.mem_filter.mp hb).2
      refine ite_eq_right fun heq => hmem ?_
      have hb_eq : b = m + Finsupp.single (3 : Fin 4) r := by
        ext i; by_cases hi : i = 3
        · subst hi; simp [hb3, hm3]
        · have := congrArg (fun s : Fin 4 →₀ ℕ => s i) heq; simpa [hi] using this
      rw [← hb_eq]; exact (Finset.mem_filter.mp hb).1
  · rw [ite_eq_right hm3]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb3 : b 3 = r := (Finset.mem_filter.mp hb).2
    refine ite_eq_right fun heq => hm3 ?_
    have := congrArg (fun s : Fin 4 →₀ ℕ => s 3) heq
    simp [hb3] at this; exact this.symm

lemma coeff_zCoeff_self (g : Poly4) (m : Fin 4 →₀ ℕ) :
    (zCoeff (m 3) g).coeff (m - Finsupp.single (3 : Fin 4) (m 3)) = g.coeff m := by
  rw [coeff_zCoeff]
  have hm0 : (m - Finsupp.single (3 : Fin 4) (m 3)) 3 = 0 := by simp
  rw [ite_eq_left hm0]
  congr 1; ext i; by_cases hi : i = 3 <;> simp [hi]

/-- Canonical coefficient formula for `zvCoeff4`. -/
lemma coeff_zvCoeff4 (Q : Source2) (i0 j0 : ℕ) (m : Fin 4 →₀ ℕ) :
    (zvCoeff4 Q i0 j0).coeff m =
      coeffAt2 Q (Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)) (m 3)
        (Finsupp.single (0 : Fin 2) i0 + Finsupp.single (1 : Fin 2) j0) := by
  classical
  unfold zvCoeff4
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  let e0 : Fin 3 →₀ ℕ := Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)
  have hterm : ∀ e ∈ Q.support, ∑ a ∈ (Q.coeff e).support,
      (if Finsupp.single (0 : Fin 4) (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) +
          Finsupp.single 3 a = m then
        ((Q.coeff e).coeff a).coeff (Finsupp.single 0 i0 + Finsupp.single 1 j0) else 0) =
      if e = e0 then coeffAt2 Q e (m 3) (Finsupp.single 0 i0 + Finsupp.single 1 j0) else 0 := by
    intro e _
    by_cases he : e = e0
    · subst he; rw [ite_eq_left rfl]
      by_cases ha : m 3 ∈ (Q.coeff e0).support
      · rw [Finset.sum_eq_single (m 3)]
        · rw [ite_eq_left (by ext k; fin_cases k <;> simp [e0, Koala7000.Plucker.jetMon3])]; rfl
        · intro a _ hne; refine ite_eq_right fun h => hne ?_
          simpa using congrArg (fun s : Fin 4 →₀ ℕ => s 3) h
        · intro h; exact (h ha).elim
      · rw [Finset.sum_eq_zero fun a ha' => ite_eq_right fun h => ha (by
            have : a = m 3 := by simpa using congrArg (fun s : Fin 4 →₀ ℕ => s 3) h
            exact this ▸ ha')]
        simp [coeffAt2, Polynomial.notMem_support_iff.mp ha]
    · rw [ite_eq_right he]
      refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h => he ?_
      ext k; fin_cases k
      · simpa [e0, Koala7000.Plucker.jetMon3] using congrArg (fun s : Fin 4 →₀ ℕ => s 0) h
      · simpa [e0, Koala7000.Plucker.jetMon3] using congrArg (fun s : Fin 4 →₀ ℕ => s 1) h
      · simpa [e0, Koala7000.Plucker.jetMon3] using congrArg (fun s : Fin 4 →₀ ℕ => s 2) h
  rw [Finset.sum_congr rfl hterm]
  by_cases he : e0 ∈ Q.support
  · rw [Finset.sum_eq_single e0 (fun e _ hne => ite_eq_right hne) (fun h => (h he).elim), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun e he' => ite_eq_right fun h : e = e0 => he (h ▸ he')]
    unfold coeffAt2
    rw [show Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2) = e0 from rfl, MvPolynomial.notMem_support_iff.mp he]
    simp

/-- Helper for `embedL4` on a monomial. -/
lemma embedL4_monomial (w : Fin 4 →₀ ℕ) (c : L) :
    embedL4 (MvPolynomial.monomial w c) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 4) (w 0) + Finsupp.single 1 (w 1) + Finsupp.single 2 (w 2))
        (algebraMap (Polynomial L) BaseField (Polynomial.monomial (w 3) c)) := by
  rw [MvPolynomial.monomial_eq, map_mul, embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
    MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finsupp.add_apply,
    Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, pow_zero, mul_one,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, MvPolynomial.C_mul, MvPolynomial.C_pow]
  rw [show algebraMap (Polynomial L) BaseField (Polynomial.C c) = algebraMap L BaseField c from rfl]
  ring

/-- Canonical embedding `K_X[Y, Z, E] →ₐ[K_X] K_X[Y, Z, E, z]`. -/
def emb34 : Poly3 →ₐ[BaseField] Poly4 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

/-- Canonical projection `K_X[Y, Z, E, z] →ₐ[K_X] K_X[Y, Z, E]` setting `z = 0`. -/
def proj43 : Poly4 →ₐ[BaseField] Poly3 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]

lemma proj43_emb34 (p : Poly3) : proj43 (emb34 p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [emb34, proj43]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i <;> simp [emb34, proj43]

lemma emb34_injective : Function.Injective emb34 :=
  Function.LeftInverse.injective proj43_emb34

lemma isZFree_emb34 (p : Poly3) : IsZFree (emb34 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [emb34] using isZFree_C c
  | add p q hp hq => rw [map_add]; exact isZFree_add hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine isZFree_mul hp ?_
    fin_cases i <;> (intro m hm; simp [emb34, MvPolynomial.support_X] at hm; subst hm; simp)

lemma emb34_proj43_of_isZFree {f : Poly4} (hf : IsZFree f) : emb34 (proj43 f) = f := by
  conv_lhs => rw [f.as_sum, map_sum, map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm3 : m 3 = 0 := hf m hm
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ => pow_zero _), Fin.prod_univ_four, hm3, pow_zero, mul_one]
  simp [emb34, proj43]

/-- Algebra equivalence `K_X[Y, Z, E, z] ≃ₐ[K_X] (K_X[Y, Z, E])[z]`. -/
def poly4EquivPolyZ : Poly4 ≃ₐ[BaseField] Polynomial Poly3 :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
      Polynomial.C (MvPolynomial.X 2), Polynomial.X])
    (Polynomial.eval₂AlgHom emb34 (MvPolynomial.X 3) (fun _ => Commute.all _ _))
    (by
      apply Polynomial.algHom_ext'
      · apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [emb34]
      · simp)
    (by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [emb34])

lemma poly4EquivPolyZ_emb34 (p : Poly3) : poly4EquivPolyZ (emb34 p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [poly4EquivPolyZ, emb34]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp [poly4EquivPolyZ, emb34]

lemma poly4EquivPolyZ_X3 : poly4EquivPolyZ (MvPolynomial.X 3) = Polynomial.X := by
  simp [poly4EquivPolyZ]

lemma poly4EquivPolyZ_symm_C (p : Poly3) : poly4EquivPolyZ.symm (Polynomial.C p) = emb34 p := by
  simp [poly4EquivPolyZ]

lemma poly4EquivPolyZ_symm_X : poly4EquivPolyZ.symm Polynomial.X = MvPolynomial.X 3 := by
  simp [poly4EquivPolyZ]

lemma emb34_coeff_poly4EquivPolyZ (f : Poly4) (r : ℕ) :
    emb34 ((poly4EquivPolyZ f).coeff r) = zCoeff r f := by
  have h1 : f = ∑ j ∈ (poly4EquivPolyZ f).support, emb34 ((poly4EquivPolyZ f).coeff j) * (MvPolynomial.X 3) ^ j := by
    have hs := (poly4EquivPolyZ f).as_sum_support_C_mul_X_pow
    have h2 := congrArg poly4EquivPolyZ.symm hs
    simp only [AlgEquiv.symm_apply_apply, map_sum, map_mul, map_pow, poly4EquivPolyZ_symm_C,
      poly4EquivPolyZ_symm_X] at h2
    exact h2
  ext m
  rw [coeff_zCoeff]
  by_cases hm3 : m 3 = 0
  · rw [ite_eq_left hm3]
    conv_rhs => rw [h1]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ j ∈ (poly4EquivPolyZ f).support,
        (emb34 ((poly4EquivPolyZ f).coeff j) * (MvPolynomial.X 3) ^ j).coeff (m + Finsupp.single (3 : Fin 4) r) =
        if j = r then (emb34 ((poly4EquivPolyZ f).coeff j)).coeff m else 0 := by
      intro j _
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
      by_cases hjr : j = r
      · subst hjr
        have hle : Finsupp.single (3 : Fin 4) j ≤ m + Finsupp.single (3 : Fin 4) j := by
          intro i; by_cases hi : i = 3 <;> simp [hi]
        rw [ite_eq_left hle, ite_eq_left rfl, mul_one]
        congr 1; ext i; simp
      · rw [ite_eq_right hjr]
        split_ifs with hle
        · have hle3 : j ≤ r := by have := hle 3; simp [hm3] at this; exact this
          have hnz : (m + Finsupp.single (3 : Fin 4) r - Finsupp.single (3 : Fin 4) j) 3 ≠ 0 := by simp [hm3]; omega
          have hc0 : (emb34 ((poly4EquivPolyZ f).coeff j)).coeff
              (m + Finsupp.single (3 : Fin 4) r - Finsupp.single (3 : Fin 4) j) = 0 := by
            by_contra hc
            exact hnz (isZFree_emb34 _ _ (MvPolynomial.mem_support_iff.mpr hc))
          rw [hc0, zero_mul]
        · rfl
    rw [Finset.sum_congr rfl hterm]
    by_cases hr : r ∈ (poly4EquivPolyZ f).support
    · rw [Finset.sum_eq_single r (fun j _ hjr => ite_eq_right hjr) (fun h => (h hr).elim), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (fun h : j = r => hr (h ▸ hj))),
        Polynomial.notMem_support_iff.mp hr, map_zero]
      simp
  · rw [ite_eq_right hm3]
    by_contra hc
    exact hm3 (isZFree_emb34 _ _ (MvPolynomial.mem_support_iff.mpr hc))

/-- Hasse derivative of order `r` in the parameter `z = X 3` on `Poly4`. -/
def hasseZ4 (r : ℕ) : Poly4 →ₗ[BaseField] Poly4 :=
  poly4EquivPolyZ.symm.toLinearMap.comp
    (((Polynomial.hasseDeriv r).restrictScalars BaseField).comp poly4EquivPolyZ.toLinearMap)

lemma hasseZ4_zero (f : Poly4) : hasseZ4 0 f = f := by
  simp [hasseZ4]

lemma hasseZ4_mul (r : ℕ) (f g : Poly4) :
    hasseZ4 r (f * g) = ∑ k ∈ Finset.antidiagonal r, hasseZ4 k.1 f * hasseZ4 k.2 g := by
  simp only [hasseZ4, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.coe_restrictScalars,
    map_mul, Polynomial.hasseDeriv_mul, map_sum]

lemma hasseZ4_emb34 (r : ℕ) (p : Poly3) :
    hasseZ4 r (emb34 p) = if r = 0 then emb34 p else 0 := by
  simp only [hasseZ4, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.coe_restrictScalars,
    poly4EquivPolyZ_emb34]
  rcases r with _ | r
  · simp [poly4EquivPolyZ_symm_C]
  · simp [Polynomial.hasseDeriv_C]

lemma hasseZ4_mul_of_isZFree (r : ℕ) {g f : Poly4} (hg : IsZFree g) :
    hasseZ4 r (g * f) = g * hasseZ4 r f := by
  rw [← emb34_proj43_of_isZFree hg, hasseZ4_mul]
  rw [Finset.sum_eq_single (0, r)]
  · simp [hasseZ4_emb34]
  · intro k hk hne
    have hk0 : k.1 ≠ 0 := by
      intro h0; apply hne
      have hsum := Finset.mem_antidiagonal.mp hk
      exact Prod.ext h0 (by omega)
    simp [hasseZ4_emb34, hk0]
  · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr (zero_add r))).elim

lemma zCoeff_hasseZ4 (r i : ℕ) (f : Poly4) :
    zCoeff i (hasseZ4 r f) = (((i + r).choose r : ℕ) : BaseField) • zCoeff (i + r) f := by
  rw [← emb34_coeff_poly4EquivPolyZ, ← emb34_coeff_poly4EquivPolyZ]
  simp only [hasseZ4, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.coe_restrictScalars,
    AlgEquiv.apply_symm_apply, Polynomial.hasseDeriv_coeff, map_mul, map_natCast, Algebra.smul_def]

lemma coeff_hasseZ4 (r : ℕ) (f : Poly4) (m : Fin 4 →₀ ℕ) :
    (hasseZ4 r f).coeff m = (((m 3 + r).choose r : ℕ) : BaseField) * f.coeff (m + Finsupp.single (3 : Fin 4) r) := by
  have h1 := congrArg (fun g : Poly4 => g.coeff (m - Finsupp.single (3 : Fin 4) (m 3))) (zCoeff_hasseZ4 r (m 3) f)
  rw [MvPolynomial.coeff_smul, coeff_zCoeff_self, coeff_zCoeff] at h1
  have hm0 : (m - Finsupp.single (3 : Fin 4) (m 3)) 3 = 0 := by simp
  rw [ite_eq_left hm0] at h1
  have hm_eq2 : m - Finsupp.single (3 : Fin 4) (m 3) + Finsupp.single (3 : Fin 4) (m 3 + r) =
      m + Finsupp.single (3 : Fin 4) r := by
    ext i; by_cases hi : i = 3 <;> simp [hi]
  rw [hm_eq2] at h1
  simpa [smul_eq_mul] using h1

lemma hasCap4_hasseZ4 (r : ℕ) {c : Class4} {f : Poly4} (hf : HasCap4 f c) :
    HasCap4 (hasseZ4 r f) (c.1, c.2 - r) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_hasseZ4] at hm
  have hne : f.coeff (m + Finsupp.single (3 : Fin 4) r) ≠ 0 := right_ne_zero_of_mul hm
  have hmf := hf (m + Finsupp.single (3 : Fin 4) r) (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Support4Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply,
    Fin.reduceEq, ite_true, ite_false, add_zero] at hmf ⊢
  omega

/-- Hasse derivative of order `r` in `z = X 3` applied coefficientwise to `Poly5`. -/
def hasseZ5 (r : ℕ) (H : Poly5) : Poly5 :=
  ∑ j ∈ H.support, Polynomial.monomial j (hasseZ4 r (H.coeff j))

lemma coeff_hasseZ5 (r : ℕ) (H : Poly5) (j : ℕ) :
    (hasseZ5 r H).coeff j = hasseZ4 r (H.coeff j) := by
  unfold hasseZ5
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ H.support, (Polynomial.monomial k (hasseZ4 r (H.coeff k))).coeff j =
      if k = j then hasseZ4 r (H.coeff k) else 0 := fun k _ => Polynomial.coeff_monomial_apply
  rw [Finset.sum_congr rfl hterm]
  by_cases hj : j ∈ H.support
  · rw [Finset.sum_eq_single j (fun k _ hkj => ite_eq_right hkj) (fun h => (h hj).elim), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun k hk => ite_eq_right (fun h : k = j => hj (h ▸ hk)))]
    rw [Polynomial.notMem_support_iff.mp hj, map_zero]

lemma hasseZ5_add (r : ℕ) (H1 H2 : Poly5) :
    hasseZ5 r (H1 + H2) = hasseZ5 r H1 + hasseZ5 r H2 := by
  apply Polynomial.ext_iff.mpr; intro j; simp [coeff_hasseZ5]

lemma hasseZ5_smul (r : ℕ) (c : BaseField) (H : Poly5) :
    hasseZ5 r (Polynomial.C (MvPolynomial.C c) * H) = Polynomial.C (MvPolynomial.C c) * hasseZ5 r H := by
  apply Polynomial.ext_iff.mpr; intro j; simp only [coeff_hasseZ5, Polynomial.coeff_C_mul]
  exact hasseZ4_mul_of_isZFree r (isZFree_C c)

lemma hasseZ5_C_mul_of_isZFree (r : ℕ) {g : Poly4} (hg : IsZFree g) (H : Poly5) :
    hasseZ5 r (Polynomial.C g * H) = Polynomial.C g * hasseZ5 r H := by
  apply Polynomial.ext_iff.mpr; intro j; simp only [coeff_hasseZ5, Polynomial.coeff_C_mul]
  exact hasseZ4_mul_of_isZFree r hg

lemma hasseDeriv_C_mul_poly5 (r : ℕ) (g : Poly4) (H : Poly5) :
    Polynomial.hasseDeriv r (Polynomial.C g * H) = Polynomial.C g * Polynomial.hasseDeriv r H := by
  apply Polynomial.ext_iff.mpr; intro j
  simp only [Polynomial.hasseDeriv_coeff, Polynomial.coeff_C_mul]
  ring

lemma hasseDeriv_hasseZ5_comm (r1 r0 : ℕ) (H : Poly5) :
    Polynomial.hasseDeriv r1 (hasseZ5 r0 H) = hasseZ5 r0 (Polynomial.hasseDeriv r1 H) := by
  apply Polynomial.ext_iff.mpr; intro j
  simp only [Polynomial.hasseDeriv_coeff, coeff_hasseZ5]
  rw [show (((j + r1).choose r1 : ℕ) : Poly4) = MvPolynomial.C (((j + r1).choose r1 : ℕ) : BaseField) by
    simp]
  rw [hasseZ4_mul_of_isZFree r0 (isZFree_C _)]

/-- Embed `SeedPoly = L[z, v]` into `Poly5 = (K_X[Y, Z, E, z])[v]`. -/
def seedToPoly5 : SeedPoly →+* Poly5 :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp (MvPolynomial.C.comp ((algebraMap (Polynomial L) BaseField).comp Polynomial.C)))
    ![Polynomial.C (MvPolynomial.X 3), Polynomial.X]

/-- Embed `(SeedPoly)[X]` into `Poly5`. -/
def polySeedToPoly5 : Polynomial SeedPoly →+* Poly5 :=
  Polynomial.eval₂RingHom seedToPoly5
    (Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))

/-- Embed any two-pole `Source2` polynomial into `Poly5 = (K_X[Y, Z, E, z])[v]`. -/
def sourceToPoly5 : Source2 →+* Poly5 :=
  MvPolynomial.eval₂Hom polySeedToPoly5
    ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.C (MvPolynomial.X 2)]

lemma zCoeff_coeff_sourceToPoly5 (P : Source2) (i j : ℕ) :
    zCoeff i ((sourceToPoly5 P).coeff j) = embedL4 (zvCoeff4 P i j) := by
  classical
  ext m
  rw [coeff_zCoeff]
  by_cases hm3 : m 3 = 0
  · rw [ite_eq_left hm3]
    have hsrc : sourceToPoly5 P =
        ∑ e ∈ P.support, ∑ a ∈ (P.coeff e).support, ∑ u ∈ ((P.coeff e).coeff a).support,
          Polynomial.monomial (u 1)
            (MvPolynomial.monomial (Finsupp.single (0 : Fin 4) (e 0) + Finsupp.single 1 (e 1) +
              Finsupp.single 2 (e 2) + Finsupp.single 3 (u 0))
              (algebraMap (Polynomial L) BaseField
                (Polynomial.monomial a ((((P.coeff e).coeff a).coeff u))))) := by
      conv_lhs => rw [P.as_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
        (fun _ _ => pow_zero _), Fin.prod_univ_three]
      simp only [sourceToPoly5, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow]
      conv_lhs => rw [(P.coeff e).as_sum_support_C_mul_X_pow]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_pow, polySeedToPoly5, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
      conv_lhs => rw [((P.coeff e).coeff a).as_sum]
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
        (fun _ _ => pow_zero _), Fin.prod_univ_two]
      simp only [seedToPoly5, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
      rw [← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
        ← Polynomial.C_mul, ← Polynomial.C_mul]
      have hre : ∀ (p1 p2 p3 p4 q : Poly5), p1 * (p2 * q) * p3 * p4 = (p1 * p2 * p3 * p4) * q :=
        fun _ _ _ _ _ => by ring
      rw [hre, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      congr 1
      rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
        (fun _ _ => pow_zero _), Fin.prod_univ_four, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow, MvPolynomial.C_mul, MvPolynomial.C_pow]
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
        add_zero, zero_add]
      ring
    rw [hsrc, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    let e0 : Fin 3 →₀ ℕ := Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)
    let u0 : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
    have hlhs : ∑ e ∈ P.support,
          ((∑ a ∈ (P.coeff e).support, ∑ u ∈ ((P.coeff e).coeff a).support,
            Polynomial.monomial (u 1)
              (MvPolynomial.monomial (Finsupp.single (0 : Fin 4) (e 0) + Finsupp.single 1 (e 1) +
                Finsupp.single 2 (e 2) + Finsupp.single 3 (u 0))
                (algebraMap (Polynomial L) BaseField
                  (Polynomial.monomial a ((((P.coeff e).coeff a).coeff u)))))).coeff j).coeff
            (m + Finsupp.single (3 : Fin 4) i) =
        ∑ e ∈ P.support, ∑ a ∈ (P.coeff e).support,
          if e = e0 then algebraMap (Polynomial L) BaseField (Polynomial.monomial a (((P.coeff e).coeff a).coeff u0))
          else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
      have hinner : ∀ u ∈ ((P.coeff e).coeff a).support,
          ((Polynomial.monomial (u 1)
            (MvPolynomial.monomial (Finsupp.single (0 : Fin 4) (e 0) + Finsupp.single 1 (e 1) +
              Finsupp.single 2 (e 2) + Finsupp.single 3 (u 0))
              (algebraMap (Polynomial L) BaseField
                (Polynomial.monomial a (((P.coeff e).coeff a).coeff u))))).coeff j).coeff
            (m + Finsupp.single (3 : Fin 4) i) =
          if u = u0 ∧ e = e0 then
            algebraMap (Polynomial L) BaseField (Polynomial.monomial a (((P.coeff e).coeff a).coeff u))
          else 0 := by
        intro u _
        rw [Polynomial.coeff_monomial_apply]
        by_cases hu1 : u 1 = j
        · rw [ite_eq_left hu1, MvPolynomial.coeff_monomial]
          have hiff : (Finsupp.single (0 : Fin 4) (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) +
              Finsupp.single 3 (u 0) = m + Finsupp.single (3 : Fin 4) i) ↔ (u = u0 ∧ e = e0) := by
            constructor
            · intro heq
              have h0 := congrArg (fun s : Fin 4 →₀ ℕ => s 0) heq
              have h1 := congrArg (fun s : Fin 4 →₀ ℕ => s 1) heq
              have h2 := congrArg (fun s : Fin 4 →₀ ℕ => s 2) heq
              have h3 := congrArg (fun s : Fin 4 →₀ ℕ => s 3) heq
              simp [hm3] at h0 h1 h2 h3
              exact ⟨by ext t; fin_cases t <;> simp [u0, h3, hu1],
                by ext t; fin_cases t <;> simp [e0, Koala7000.Plucker.jetMon3, h0, h1, h2]⟩
            · rintro ⟨rfl, rfl⟩
              ext t; fin_cases t <;> simp [e0, u0, Koala7000.Plucker.jetMon3, hm3]
          by_cases hcond : u = u0 ∧ e = e0
          · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
          · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]
        · rw [ite_eq_right hu1]
          have hnot : ¬ (u = u0 ∧ e = e0) := fun h => hu1 (by rw [h.1]; simp [u0])
          rw [ite_eq_right hnot]; simp
      rw [Finset.sum_congr rfl hinner]
      by_cases he : e = e0
      · rw [ite_eq_left he]
        by_cases hu0 : u0 ∈ ((P.coeff e).coeff a).support
        · rw [Finset.sum_eq_single u0 (fun u _ hne => ite_eq_right (fun h : u = u0 ∧ e = e0 => hne h.1))
            (fun h => (h hu0).elim), ite_eq_left ⟨rfl, he⟩]
        · rw [Finset.sum_eq_zero (fun u hu => ite_eq_right (fun h : u = u0 ∧ e = e0 => hu0 (h.1 ▸ hu))),
            MvPolynomial.notMem_support_iff.mp hu0, Polynomial.monomial_zero_right, map_zero]
      · rw [ite_eq_right he]
        exact Finset.sum_eq_zero fun u _ => ite_eq_right (fun h : u = u0 ∧ e = e0 => he h.2)
    rw [hlhs]
    unfold zvCoeff4
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = u0 from rfl, embedL4_monomial]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
    rw [MvPolynomial.coeff_monomial]
    have hiff : (Finsupp.single (0 : Fin 4) (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) = m) ↔ e = e0 := by
      constructor
      · intro heq; ext t; fin_cases t
        · simpa [e0, Koala7000.Plucker.jetMon3] using congrArg (fun s : Fin 4 →₀ ℕ => s 0) heq
        · simpa [e0, Koala7000.Plucker.jetMon3] using congrArg (fun s : Fin 4 →₀ ℕ => s 1) heq
        · simpa [e0, Koala7000.Plucker.jetMon3] using congrArg (fun s : Fin 4 →₀ ℕ => s 2) heq
      · rintro rfl; ext t; fin_cases t <;> simp [e0, Koala7000.Plucker.jetMon3, hm3]
    by_cases he : e = e0
    · rw [ite_eq_left he, ite_eq_left (hiff.mpr he)]
    · rw [ite_eq_right he, ite_eq_right (mt hiff.mp he)]
  · rw [ite_eq_right hm3]
    by_contra hc
    exact hm3 (isZFree_embedL4 _ m (MvPolynomial.mem_support_iff.mpr (Ne.symm hc)))

lemma embedL4_injective : Function.Injective embedL4 := by
  classical
  intro f g hfg
  have hsub : embedL4 (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  suffices h0 : ∀ q : MvPolynomial (Fin 4) L, embedL4 q = 0 → q = 0 from sub_eq_zero.mp (h0 _ hsub)
  intro q hq
  by_contra hne
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
  let m3 : Fin 4 →₀ ℕ := Finsupp.single (0 : Fin 4) (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2)
  have hc0 : (embedL4 q).coeff m3 = 0 := by rw [hq]; simp
  let pX : Polynomial L :=
    ∑ w ∈ q.support.filter (fun w => w 0 = m 0 ∧ w 1 = m 1 ∧ w 2 = m 2),
      Polynomial.monomial (w 3) (q.coeff w)
  have hceq : (embedL4 q).coeff m3 = algebraMap (Polynomial L) BaseField pX := by
    conv_lhs => rw [q.as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [map_sum, ← Finset.sum_subset (Finset.filter_subset (fun w : Fin 4 →₀ ℕ => w 0 = m 0 ∧ w 1 = m 1 ∧ w 2 = m 2) q.support)]
    · refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨_, hw0, hw1, hw2⟩ := Finset.mem_filter.mp hw
      rw [embedL4_monomial, show Finsupp.single (0 : Fin 4) (w 0) + Finsupp.single 1 (w 1) + Finsupp.single 2 (w 2) = m3 by
        simp [m3, hw0, hw1, hw2], MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro w hw hnf
      have hnot : ¬ (w 0 = m 0 ∧ w 1 = m 1 ∧ w 2 = m 2) := fun h => hnf (Finset.mem_filter.mpr ⟨hw, h⟩)
      have hne' : Finsupp.single (0 : Fin 4) (w 0) + Finsupp.single 1 (w 1) + Finsupp.single 2 (w 2) ≠ m3 := fun h =>
        hnot ⟨by simpa [m3] using congrArg (fun s : Fin 4 →₀ ℕ => s 0) h,
          by simpa [m3] using congrArg (fun s : Fin 4 →₀ ℕ => s 1) h,
          by simpa [m3] using congrArg (fun s : Fin 4 →₀ ℕ => s 2) h⟩
      rw [embedL4_monomial, MvPolynomial.coeff_monomial, ite_eq_right hne']
  rw [hceq] at hc0
  have hp0 : pX = 0 := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp hc0
  have hcm := congrArg (fun s : Polynomial L => s.coeff (m 3)) hp0
  rw [Polynomial.coeff_zero] at hcm; dsimp only [pX] at hcm
  rw [Polynomial.finsetSum_coeff] at hcm
  have hterm : ∀ w ∈ q.support.filter (fun w => w 0 = m 0 ∧ w 1 = m 1 ∧ w 2 = m 2),
      (Polynomial.monomial (w 3) (q.coeff w)).coeff (m 3) = if w = m then q.coeff w else 0 := by
    intro w hw; obtain ⟨_, hw0, hw1, hw2⟩ := Finset.mem_filter.mp hw
    rw [Polynomial.coeff_monomial_apply]
    by_cases hwm : w = m
    · subst hwm; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hwm, ite_eq_right (fun h3 => hwm (by ext t; fin_cases t <;> assumption))]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_eq_single m (fun w _ hwm => ite_eq_right hwm)
      (fun hnm => (hnm (Finset.mem_filter.mpr ⟨hm, rfl, rfl, rfl⟩)).elim), ite_eq_left rfl] at hcm
  exact MvPolynomial.mem_support_iff.mp hm hcm

lemma sourceToPoly5_ne_zero {P : Source2} (hP : P ≠ 0) : sourceToPoly5 P ≠ 0 := by
  intro h0
  apply hP
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext_iff.mpr; intro a
  apply MvPolynomial.ext; intro u
  have hz : zCoeff (u 0) ((sourceToPoly5 P).coeff (u 1)) = 0 := by
    rw [h0, Polynomial.coeff_zero]; unfold zCoeff; simp
  rw [zCoeff_coeff_sourceToPoly5] at hz
  have hzv0 : zvCoeff4 P (u 0) (u 1) = 0 := embedL4_injective (hz.trans (map_zero _).symm)
  let m0 : Fin 4 →₀ ℕ := Finsupp.single (0 : Fin 4) (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) + Finsupp.single 3 a
  have hc := congrArg (fun g : MvPolynomial (Fin 4) L => g.coeff m0) hzv0
  rw [coeff_zvCoeff4] at hc
  have he_eq : Koala7000.Plucker.jetMon3 (m0 0) (m0 1) (m0 2) = e := by
    ext k; fin_cases k <;> simp [m0, Koala7000.Plucker.jetMon3]
  have hm3 : m0 3 = a := by simp [m0]
  have hu_eq : Finsupp.single (0 : Fin 2) (u 0) + Finsupp.single 1 (u 1) = u := by
    ext k; fin_cases k <;> simp
  rw [he_eq, hm3, hu_eq] at hc
  exact hc

lemma sourceToPoly5_caps {D w t u A B : ℕ} {P : Source2}
    (hP : P ∈ Koala7000.TriNodeRank.TriRectAmbient D w t u A B) :
    (sourceToPoly5 P).natDegree ≤ B ∧ ∀ j, HasCap4 ((sourceToPoly5 P).coeff j) (cap4OfRow D w t u, A) := by
  have hzero : ∀ j i, (B < j ∨ A < i) → zCoeff i ((sourceToPoly5 P).coeff j) = 0 := by
    intro j i hgt
    rw [zCoeff_coeff_sourceToPoly5]
    suffices hzv : zvCoeff4 P i j = 0 by rw [hzv, map_zero]
    ext m; rw [coeff_zvCoeff4]; simp only [coeffAt2]
    have h0 : coeffAt2 P (Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)) (m 3) (Finsupp.single 0 i + Finsupp.single 1 j) = 0 := by
      apply hP _ (m 3) _; rintro ⟨_, hA, hB⟩; simp at hA hB; omega
    simpa [coeffAt2] using h0
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [← sum_zCoeff_eq ((sourceToPoly5 P).coeff j)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hzero j i (Or.inl hj), zero_mul]
  · intro j m hm
    have hm_z : m - Finsupp.single (3 : Fin 4) (m 3) ∈ (zCoeff (m 3) ((sourceToPoly5 P).coeff j)).support := by
      rw [MvPolynomial.mem_support_iff, coeff_zCoeff_self]
      exact MvPolynomial.mem_support_iff.mp hm
    have hnz : zCoeff (m 3) ((sourceToPoly5 P).coeff j) ≠ 0 := MvPolynomial.support_nonempty.mp ⟨_, hm_z⟩
    have hm3_le : m 3 ≤ A := by
      by_contra hgt; exact hnz (hzero j (m 3) (Or.inr (by omega)))
    rw [zCoeff_coeff_sourceToPoly5] at hm_z
    have hsupp_zv : ∃ a, coeffAt2 P (Koala7000.Plucker.jetMon3 (m 0) (m 1) (m 2)) a
        (Finsupp.single (0 : Fin 2) (m 3) + Finsupp.single 1 j) ≠ 0 := by
      by_contra! hall
      apply MvPolynomial.mem_support_iff.mp hm_z
      conv_lhs => rw [(zvCoeff4 P (m 3) j).as_sum, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [embedL4_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · have hw0 : w 0 = m 0 := by simpa using congrArg (fun s : Fin 4 →₀ ℕ => s 0) heq
        have hw1 : w 1 = m 1 := by simpa using congrArg (fun s : Fin 4 →₀ ℕ => s 1) heq
        have hw2 : w 2 = m 2 := by simpa using congrArg (fun s : Fin 4 →₀ ℕ => s 2) heq
        rw [coeff_zvCoeff4, hw0, hw1, hw2, hall (w 3), Polynomial.monomial_zero_right, map_zero]
      · rfl
    obtain ⟨a, ha⟩ := hsupp_zv
    by_contra hnot
    apply ha; apply hP _ a _
    rintro ⟨⟨hD, ht, hu, hw⟩, _⟩
    apply hnot
    simp only [Support4Cap, cap4OfRow, Set.mem_ofPred_eq]
    have hD' : m 0 + m 1 + m 2 ≤ D := by simpa [Koala7000.Plucker.jetMon3] using hD
    have ht' : m 1 + m 2 ≤ t := by simpa [Koala7000.Plucker.jetMon3] using ht
    have hu' : m 2 ≤ u := by simpa [Koala7000.Plucker.jetMon3] using hu
    have hw' : m 1 + 2 * m 2 ≤ w := by simpa [Koala7000.Plucker.jetMon3] using hw
    omega

lemma sourceToPoly5_hasseZ (r : ℕ) (P : Source2) :
    sourceToPoly5 (sourceHasse2 0 r P) = hasseZ5 r (sourceToPoly5 P) := by
  apply Polynomial.ext_iff.mpr; intro j
  rw [coeff_hasseZ5]
  apply MvPolynomial.ext; intro m
  conv_lhs => rw [← coeff_zCoeff_self]
  conv_rhs => rw [← coeff_zCoeff_self]
  refine congrArg (fun q : Poly4 => q.coeff (m - Finsupp.single (3 : Fin 4) (m 3))) ?_
  rw [zCoeff_coeff_sourceToPoly5, zCoeff_hasseZ4, zCoeff_coeff_sourceToPoly5]
  have hzv : zvCoeff4 (sourceHasse2 0 r P) (m 3) j =
      (((m 3 + r).choose r : ℕ) : L) • zvCoeff4 P (m 3 + r) j := by
    apply MvPolynomial.ext; intro w
    rw [MvPolynomial.coeff_smul, coeff_zvCoeff4, coeff_zvCoeff4,
      Koala6971.Order2.coeffAt2_sourceHasse2, Koala6971.Order2.seedCoeff_coeff_eq]
    have hadd : Finsupp.single (0 : Fin 2) (m 3) + Finsupp.single 1 j + Finsupp.single 0 r =
        Finsupp.single 0 (m 3 + r) + Finsupp.single 1 j := by ext k; fin_cases k <;> simp
    have h0 : (Finsupp.single (0 : Fin 2) (m 3) + Finsupp.single (1 : Fin 2) j : Fin 2 →₀ ℕ) 0 = m 3 := by simp
    rw [h0, hadd, smul_eq_mul]; rfl
  rw [hzv, show (((m 3 + r).choose r : ℕ) : L) • zvCoeff4 P (m 3 + r) j =
      MvPolynomial.C (((m 3 + r).choose r : ℕ) : L) * zvCoeff4 P (m 3 + r) j by simp [Algebra.smul_def],
    map_mul, embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_natCast, map_natCast,
    Algebra.smul_def]
  simp

lemma sourceToPoly5_hasseV (r : ℕ) (P : Source2) :
    sourceToPoly5 (sourceHasse2 1 r P) = Polynomial.hasseDeriv r (sourceToPoly5 P) := by
  apply Polynomial.ext_iff.mpr; intro j
  rw [Polynomial.hasseDeriv_coeff]
  apply MvPolynomial.ext; intro m
  conv_lhs => rw [← coeff_zCoeff_self]
  conv_rhs => rw [← coeff_zCoeff_self]
  refine congrArg (fun q : Poly4 => q.coeff (m - Finsupp.single (3 : Fin 4) (m 3))) ?_
  rw [show (((j + r).choose r : ℕ) : Poly4) * (sourceToPoly5 P).coeff (j + r) =
      (((j + r).choose r : ℕ) : BaseField) • (sourceToPoly5 P).coeff (j + r) by
    simp [Algebra.smul_def]]
  conv_rhs => rw [← emb34_coeff_poly4EquivPolyZ, map_smul, Polynomial.coeff_smul, map_smul, emb34_coeff_poly4EquivPolyZ]
  rw [zCoeff_coeff_sourceToPoly5, zCoeff_coeff_sourceToPoly5]
  have hzv : zvCoeff4 (sourceHasse2 1 r P) (m 3) j =
      (((j + r).choose r : ℕ) : L) • zvCoeff4 P (m 3) (j + r) := by
    apply MvPolynomial.ext; intro w
    rw [MvPolynomial.coeff_smul, coeff_zvCoeff4, coeff_zvCoeff4,
      Koala6971.Order2.coeffAt2_sourceHasse2, Koala6971.Order2.seedCoeff_coeff_eq]
    have hadd : Finsupp.single (0 : Fin 2) (m 3) + Finsupp.single 1 j + Finsupp.single 1 r =
        Finsupp.single 0 (m 3) + Finsupp.single 1 (j + r) := by ext k; fin_cases k <;> simp
    have h1 : (Finsupp.single (0 : Fin 2) (m 3) + Finsupp.single (1 : Fin 2) j : Fin 2 →₀ ℕ) 1 = j := by simp
    rw [h1, hadd, smul_eq_mul]; rfl
  rw [hzv, show (((j + r).choose r : ℕ) : L) • zvCoeff4 P (m 3) (j + r) =
      MvPolynomial.C (((j + r).choose r : ℕ) : L) * zvCoeff4 P (m 3) (j + r) by simp [Algebra.smul_def],
    map_mul, embedL4, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_natCast, map_natCast,
    Algebra.smul_def]
  simp

/-- Graph specialization `v ↦ z^Q` from `Poly5` to `Poly4`. -/
def specFrob : Poly5 →+* Poly4 :=
  Polynomial.evalRingHom ((MvPolynomial.X (3 : Fin 4)) ^ p7000)

lemma specFrob_hasCap4 {C : Cap4} {A B : ℕ} {H : Poly5}
    (hdeg : H.natDegree ≤ B) (hcoeff : ∀ j, HasCap4 (H.coeff j) (C, A)) :
    HasCap4 (specFrob H) (C, A + B * p7000) := by
  rw [specFrob, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  refine hasCap4_sum _ _ fun j hj => ?_
  have hjle : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : HasCap4 (H.coeff j * ((MvPolynomial.X (3 : Fin 4)) ^ p7000) ^ j) (C, A + j * p7000) := by
    have hp : HasCap4 (((MvPolynomial.X (3 : Fin 4)) ^ p7000) ^ j) ((0, 0, 0, 0), j * p7000) := by
      rw [← pow_mul, mul_comm p7000 j]
      simpa [scaleClass4, scaleCap4, UClass4] using hasCap4_pow hasCap4_X_3 (j * p7000)
    simpa [addClass4, addCap4] using hasCap4_mul (hcoeff j) hp
  refine hasCap4_mono ?_ h1
  exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.add_le_add_left (Nat.mul_le_mul_right p7000 hjle) A⟩

lemma aeval_jetPoint_specFrob {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) (P : Source2) :
    MvPolynomial.aeval (jetPoint M F γ) (specFrob (sourceToPoly5 P)) =
      algebraMap (Polynomial L) BaseField (evalAt2 P (M.label γ) (F.scalar γ)) := by
  let ι := algebraMap (Polynomial L) BaseField
  let ev : Poly5 →+* BaseField := (MvPolynomial.aeval (jetPoint M F γ)).toRingHom.comp specFrob
  let rhs : Source2 →+* BaseField := ι.comp (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (Koala6971.Order2.evalSeedAt (M.label γ)))
    ![liftPoly (F.scalar γ), (liftPoly (F.scalar γ)).derivative, hasse2 (liftPoly (F.scalar γ))])
  change ev (sourceToPoly5 P) = rhs P
  have heq : ev.comp sourceToPoly5 = rhs := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext'
        · ext c
          simp [ev, rhs, sourceToPoly5, polySeedToPoly5, seedToPoly5, specFrob, ι, Koala6971.Order2.evalSeedAt]
        · intro i; fin_cases i
          · simp [ev, rhs, sourceToPoly5, polySeedToPoly5, seedToPoly5, specFrob, jetPoint, ι,
              Koala6971.Order2.evalSeedAt, K1_14_1.seedPair]
          · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, polySeedToPoly5,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, sourceToPoly5, seedToPoly5,
              MvPolynomial.eval₂Hom_X', ev, specFrob, Polynomial.coe_evalRingHom,
              AlgHom.coe_toRingHom, rhs, Polynomial.coe_mapRingHom, Polynomial.map_C,
              Koala6971.Order2.evalSeedAt, MvPolynomial.aeval_X, K1_14_1.seedPair, ι]
            have h1 : (![Polynomial.C (MvPolynomial.X 3), (Polynomial.X : Poly5)] ⟨1, by omega⟩) = Polynomial.X := rfl
            rw [h1, Polynomial.eval_X, map_pow]
            change (MvPolynomial.aeval (jetPoint M F γ)) (MvPolynomial.X 3) ^ p7000 =
              algebraMap (Polynomial L) BaseField (Polynomial.C (MvPolynomial.aeval
                ![(algebraMap K L (M.label γ)), (algebraMap K L (M.label γ)) ^ p] (MvPolynomial.X (1 : Fin 2))))
            rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
            change (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) ^ p7000 =
              algebraMap (Polynomial L) BaseField (Polynomial.C ((algebraMap K L (M.label γ)) ^ p))
            rw [← map_pow, ← Polynomial.C_pow]
      · simp [ev, rhs, sourceToPoly5, polySeedToPoly5, specFrob, ι]
    · intro i; fin_cases i <;>
        simp [ev, rhs, sourceToPoly5, specFrob, jetPoint, ι]
  exact RingHom.congr_fun heq P

/-- Coefficient Frobenius automorphism `x ↦ x^p7000` on the algebraically closed field `L`. -/
def σL : L ≃+* L :=
  RingEquiv.ofBijective (frobenius L p7000)
    ⟨frobenius_inj L p7000, fun y => by
      have hdeg : (Polynomial.X ^ p7000 - Polynomial.C y : Polynomial L).degree ≠ 0 := by
        rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < p7000)]
        decide
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
      refine ⟨x, ?_⟩
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hx
      exact hx⟩

/-- Coefficient Frobenius automorphism on `BaseField = Frac(L[X])` fixing `X` and raising constants to `p7000`. -/
def σB : BaseField ≃+* BaseField :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σL)

lemma σB_algebraMap (f : Polynomial L) :
    σB (algebraMap (Polynomial L) BaseField f) = algebraMap (Polynomial L) BaseField (f.map σL) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (Polynomial.mapEquiv σL) f

lemma σB_jetPoint_fixed {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {γ : K} (hγ : γ ∈ Γ) :
    σB (jetPoint M F γ 0) = jetPoint M F γ 0 ∧
    σB (jetPoint M F γ 1) = jetPoint M F γ 1 ∧
    σB (jetPoint M F γ 2) = jetPoint M F γ 2 ∧
    σB (jetPoint M F γ 3) = (jetPoint M F γ 3) ^ p7000 := by
  have hfix : (liftPoly (F.scalar γ)).map (frobenius L p) = liftPoly (F.scalar γ) := by
    rw [← K1_14.twist_lift]
    exact congrArg liftPoly (F.mark γ hγ).scalar_fixed
  have hfix' : (liftPoly (F.scalar γ)).map (σL : L →+* L) = liftPoly (F.scalar γ) := hfix
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [jetPoint, Matrix.cons_val_zero, σB_algebraMap, hfix']
  · simp only [jetPoint, Matrix.cons_val_one, Matrix.cons_val_zero, σB_algebraMap,
      ← Polynomial.derivative_map, hfix']
  · simp only [jetPoint, Matrix.cons_val, σB_algebraMap, ← Koala6971.Order2.hasse2_map, hfix']
  · change σB (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) =
      (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) ^ p7000
    rw [σB_algebraMap, Polynomial.map_C, ← map_pow, ← Polynomial.C_pow]
    rfl

/-- Parameter-swap Frobenius conjugation `f(Y, Z, E, z) ↦ f^σ(Y, Z, E, v) ∈ Poly5`. -/
def swapZVConj : Poly4 →+* Poly5 :=
  (Polynomial.mapRingHom (emb34.toRingHom.comp (MvPolynomial.map (σB : BaseField →+* BaseField)))).comp
    poly4EquivPolyZ.toRingHom

lemma coeff_swapZVConj (f : Poly4) (i : ℕ) :
    (swapZVConj f).coeff i = MvPolynomial.map (σB : BaseField →+* BaseField) (zCoeff i f) := by
  rw [swapZVConj, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← emb34_coeff_poly4EquivPolyZ]
  suffices h : ∀ q : Poly3, emb34 (MvPolynomial.map (σB : BaseField →+* BaseField) q) =
      MvPolynomial.map (σB : BaseField →+* BaseField) (emb34 q) from h _
  intro q
  induction q using MvPolynomial.induction_on with
  | C c => simp [emb34]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a k ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha]
    fin_cases k <;> simp [emb34]

lemma swapZVConj_hasCap4 {C : Cap4} {B : ℕ} {f : Poly4} (hf : HasCap4 f (C, B)) :
    (swapZVConj f).natDegree ≤ B ∧ ∀ i, HasCap4 ((swapZVConj f).coeff i) (C, 0) := by
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_swapZVConj]
    suffices hz : zCoeff i f = 0 by rw [hz, map_zero]
    unfold zCoeff
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨hmf, hm3⟩ := Finset.mem_filter.mp hm
    have hle := (hf m hmf).1
    omega
  · intro i m hm
    rw [coeff_swapZVConj] at hm
    have hm' := MvPolynomial.support_map_subset (σB : BaseField →+* BaseField) _ hm
    exact hasCap4_zCoeff hf i m hm'

lemma hasseDeriv_swapZVConj (r : ℕ) (f : Poly4) :
    Polynomial.hasseDeriv r (swapZVConj f) = swapZVConj (hasseZ4 r f) := by
  apply Polynomial.ext_iff.mpr; intro i
  simp only [Polynomial.hasseDeriv_coeff, coeff_swapZVConj, zCoeff_hasseZ4, Algebra.smul_def,
    map_mul, MvPolynomial.map_C, map_natCast]

lemma aeval_jetPoint_specFrob_swapZVConj {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {γ : K} (hγ : γ ∈ Γ) (f : Poly4) :
    MvPolynomial.aeval (jetPoint M F γ) (specFrob (swapZVConj f)) =
      σB (MvPolynomial.aeval (jetPoint M F γ) f) := by
  have ⟨h0, h1, h2, h3⟩ := σB_jetPoint_fixed M F hγ
  let lhs : Poly4 →+* BaseField := ((MvPolynomial.aeval (jetPoint M F γ)).toRingHom.comp specFrob).comp swapZVConj
  let rhs : Poly4 →+* BaseField := (σB : BaseField →+* BaseField).comp (MvPolynomial.aeval (jetPoint M F γ)).toRingHom
  change lhs f = rhs f
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext'
    · ext c; simp [lhs, rhs, swapZVConj, poly4EquivPolyZ, specFrob, emb34]
    · intro i; fin_cases i
      · simp [lhs, rhs, swapZVConj, poly4EquivPolyZ, specFrob, emb34, h0]
      · simp [lhs, rhs, swapZVConj, poly4EquivPolyZ, specFrob, emb34, h1]
      · simp [lhs, rhs, swapZVConj, poly4EquivPolyZ, specFrob, emb34, h2]
      · simp [lhs, rhs, swapZVConj, poly4EquivPolyZ, specFrob, h3]
  exact RingHom.congr_fun heq f

/-- Exact 4-cap of a `Poly5` polynomial across all its `v`-coefficients. -/
def cap4OfPoly5 (H : Poly5) : Cap4 :=
  (H.support.sup fun j => (H.coeff j).support.sup fun m => m 0 + m 1 + m 2,
   H.support.sup fun j => (H.coeff j).support.sup fun m => m 1 + m 2,
   H.support.sup fun j => (H.coeff j).support.sup fun m => m 2,
   H.support.sup fun j => (H.coeff j).support.sup fun m => m 1 + 2 * m 2)

lemma chamber4_cap4OfPoly5 (H : Poly5) : Chamber4 (cap4OfPoly5 H) := by
  unfold Chamber4 cap4OfPoly5
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Finset.sup_le fun j hj => Finset.sup_le fun m hm => ?_
    exact le_trans (by omega : m 2 ≤ m 1 + m 2)
      ((Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + s 2) hm).trans
        (Finset.le_sup (f := fun k => (H.coeff k).support.sup fun s => s 1 + s 2) hj))
  · apply Finset.sup_le fun j hj => Finset.sup_le fun m hm => ?_
    exact le_trans (by omega : m 1 + m 2 ≤ m 0 + m 1 + m 2)
      ((Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 0 + s 1 + s 2) hm).trans
        (Finset.le_sup (f := fun k => (H.coeff k).support.sup fun s => s 0 + s 1 + s 2) hj))
  · refine max_le ?_ ?_
    · apply Finset.sup_le fun j hj => Finset.sup_le fun m hm => ?_
      exact le_trans (by omega : m 1 + m 2 ≤ m 1 + 2 * m 2)
        ((Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + 2 * s 2) hm).trans
          (Finset.le_sup (f := fun k => (H.coeff k).support.sup fun s => s 1 + 2 * s 2) hj))
    · by_cases hne : H.support.Nonempty
      · obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup' hne (fun k => (H.coeff k).support.sup fun s => s 2)
        have hsup_eq : (H.support.sup fun k => (H.coeff k).support.sup fun s => s 2) =
            (H.coeff j).support.sup fun s => s 2 := by
          rw [← Finset.sup'_eq_sup hne]; exact hjmax
        rw [hsup_eq]
        have hmne : (H.coeff j).support.Nonempty := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
        obtain ⟨m, hm, hmmax⟩ := Finset.exists_mem_eq_sup' hmne (fun s : Fin 4 →₀ ℕ => s 2)
        have hm_eq : ((H.coeff j).support.sup fun s => s 2) = m 2 := by
          rw [← Finset.sup'_eq_sup hmne]; exact hmmax
        rw [hm_eq]
        exact le_trans (by omega : 2 * m 2 ≤ m 1 + 2 * m 2)
          ((Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + 2 * s 2) hm).trans
            (Finset.le_sup (f := fun k => (H.coeff k).support.sup fun s => s 1 + 2 * s 2) hj))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  · apply Finset.sup_le fun j hj => Finset.sup_le fun m hm => ?_
    have ht : m 1 + m 2 ≤ H.support.sup fun k => (H.coeff k).support.sup fun s => s 1 + s 2 :=
      (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + s 2) hm).trans
        (Finset.le_sup (f := fun k => (H.coeff k).support.sup fun s => s 1 + s 2) hj)
    have hu : m 2 ≤ H.support.sup fun k => (H.coeff k).support.sup fun s => s 2 :=
      (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm).trans
        (Finset.le_sup (f := fun k => (H.coeff k).support.sup fun s => s 2) hj)
    omega

lemma hasCap4_cap4OfPoly5 {B : ℕ} {H : Poly5} (hdegZ : ∀ j, ∀ m ∈ (H.coeff j).support, m 3 ≤ B)
    (j : ℕ) : HasCap4 (H.coeff j) (cap4OfPoly5 H, B) := by
  intro m hm
  have hj : j ∈ H.support := Polynomial.mem_support_iff.mpr fun h0 => by rw [h0] at hm; simp at hm
  refine ⟨hdegZ j m hm, ?_, ?_, ?_, ?_⟩
  · exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm).trans
      (Finset.le_sup (f := fun k => (H.coeff k).support.sup fun s => s 2) hj)
  · exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + s 2) hm).trans
      (Finset.le_sup (f := fun k => (H.coeff k).support.sup fun s => s 1 + s 2) hj)
  · exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + 2 * s 2) hm).trans
      (Finset.le_sup (f := fun k => (H.coeff k).support.sup fun s => s 1 + 2 * s 2) hj)
  · exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 0 + s 1 + s 2) hm).trans
      (Finset.le_sup (f := fun k => (H.coeff k).support.sup fun s => s 0 + s 1 + s 2) hj)

/-- **Static Content Stripping (`stripStaticContent5`):**
Factors any nonzero two-pole donor `H ∈ TriWeightedAmbient D w t u B B k W` as
`sourceToPoly5 H = C S_stat * H'` where `S_stat ∈ Poly4` is `z`-free with `TrueWeightLT S_stat k W`,
`H' ∈ Poly5` has NO non-unit `z`-free common divisor across all `(z, v)`-coefficients,
`exactCap4 S_stat + cap4OfPoly5 H' ≤ cap4OfRow D w t u`, `H'.natDegree ≤ B`, and all mixed Hasse tests
hold on `H'` at every shift where `S_stat ≠ 0`. -/
theorem stripStaticContent5 {D w t u B k W : ℕ} (hk : 2 ≤ k)
    {H : Source2} (hHne : H ≠ 0)
    (hHamb : H ∈ Koala7000.Plucker.TriWeightedAmbient D w t u B B k W) :
    ∃ (S_stat : Poly4) (H' : Poly5),
      S_stat ≠ 0 ∧ IsZFree S_stat ∧ H' ≠ 0 ∧
      sourceToPoly5 H = Polynomial.C S_stat * H' ∧
      (∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H'.coeff j)) ∧
      leCap4 (addCap4 (exactCap4 S_stat) (cap4OfPoly5 H')) (cap4OfRow D w t u) ∧
      H'.natDegree ≤ B ∧
      (∀ j, HasCap4 (H'.coeff j) (cap4OfPoly5 H', B)) ∧
      TrueWeightLT S_stat k W := by
  classical
  let H5 := sourceToPoly5 H
  have hH5_ne : H5 ≠ 0 := sourceToPoly5_ne_zero hHne
  have ⟨hH5_deg, hH5_cap⟩ := sourceToPoly5_caps (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hHamb)
  suffices hstrip : ∀ (N : ℕ) (S0 : Poly4) (Q : Poly5),
      S0 ≠ 0 → IsZFree S0 → Q ≠ 0 → H5 = Polynomial.C S0 * Q → (cap4OfPoly5 Q).1 ≤ N →
      ∃ (S_stat : Poly4) (H' : Poly5),
        S_stat ≠ 0 ∧ IsZFree S_stat ∧ H' ≠ 0 ∧
        H5 = Polynomial.C S_stat * H' ∧
        (∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H'.coeff j)) by
    obtain ⟨S_stat, H', hSne, hSZ, hH'ne, hfac, hprim⟩ :=
      hstrip (cap4OfPoly5 H5).1 1 H5 one_ne_zero (isZFree_C 1) hH5_ne (by simp) le_rfl
    have hH'_deg : H'.natDegree ≤ B := by
      have hmul := Polynomial.natDegree_C_mul (a := S_stat) hSne (p := H')
      rw [← hfac] at hmul; dsimp only [H5] at hmul; omega
    have hcoeff_eq : ∀ j i, zCoeff i (H5.coeff j) = S_stat * zCoeff i (H'.coeff j) := fun j i => by
      rw [hfac, Polynomial.coeff_C_mul, ← emb34_coeff_poly4EquivPolyZ, ← emb34_coeff_poly4EquivPolyZ,
        map_mul, ← emb34_proj43_of_isZFree hSZ, poly4EquivPolyZ_emb34, Polynomial.coeff_C_mul, map_mul]
    have hdegZ : ∀ j, ∀ m ∈ (H'.coeff j).support, m 3 ≤ B := by
      intro j m hm
      have hnz : zCoeff (m 3) (H'.coeff j) ≠ 0 := by
        intro hz; apply MvPolynomial.mem_support_iff.mp hm
        rw [← coeff_zCoeff_self, hz]; simp
      have hmul_ne : zCoeff (m 3) (H5.coeff j) ≠ 0 := by
        rw [hcoeff_eq]; exact mul_ne_zero hSne hnz
      obtain ⟨m', hm'⟩ := MvPolynomial.support_nonempty.mpr hmul_ne
      rw [MvPolynomial.mem_support_iff, coeff_zCoeff] at hm'
      split_ifs at hm' with hm'3
      · have hmem5 : m' + Finsupp.single (3 : Fin 4) (m 3) ∈ (H5.coeff j).support :=
          MvPolynomial.mem_support_iff.mpr hm'
        have hle := (hH5_cap j _ hmem5).1
        simp [hm'3] at hle; exact hle
      · exact (hm' rfl).elim
    have hcap_le : leCap4 (addCap4 (exactCap4 S_stat) (cap4OfPoly5 H')) (cap4OfRow D w t u) := by
      have hper : ∀ j ∈ H'.support, ∀ m ∈ (H'.coeff j).support,
          (exactCap4 S_stat).1 + (m 0 + m 1 + m 2) ≤ D ∧
          (exactCap4 S_stat).2.1 + (m 1 + m 2) ≤ t ∧
          (exactCap4 S_stat).2.2.1 + m 2 ≤ u ∧
          (exactCap4 S_stat).2.2.2 + (m 1 + 2 * m 2) ≤ min w (t + u) := by
        intro j _ m hm
        have hm_z : m - Finsupp.single (3 : Fin 4) (m 3) ∈ (zCoeff (m 3) (H'.coeff j)).support := by
          rw [MvPolynomial.mem_support_iff, coeff_zCoeff_self]; exact MvPolynomial.mem_support_iff.mp hm
        have hnz : zCoeff (m 3) (H'.coeff j) ≠ 0 := MvPolynomial.support_nonempty.mp ⟨_, hm_z⟩
        have hex_mul := exactCap4_mul hSne hnz
        rw [← hcoeff_eq] at hex_mul
        have hle5 := leCap4_exactCap4_of_hasCap4 (hasCap4_zCoeff (hH5_cap j) (m 3))
        rw [hex_mul] at hle5
        have hm_le := hasCap4_exactCap4 (isZFree_zCoeff (m 3) (H'.coeff j)) _ hm_z
        dsimp only [addCap4, leCap4, cap4OfRow] at hle5
        have h0s : (m - Finsupp.single (3 : Fin 4) (m 3)) 0 = m 0 := by simp
        have h1s : (m - Finsupp.single (3 : Fin 4) (m 3)) 1 = m 1 := by simp
        have h2s : (m - Finsupp.single (3 : Fin 4) (m 3)) 2 = m 2 := by simp
        rcases hm_le with ⟨_, h3, h2, h4, h1⟩
        rw [h0s, h1s, h2s] at h1
        rw [h1s, h2s] at h2 h4
        rw [h2s] at h3
        dsimp only at h1 h2 h3 h4
        omega
      obtain ⟨j0, hj0⟩ := Polynomial.support_nonempty.mpr hH'ne
      obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj0)
      have hS_le : (exactCap4 S_stat).1 ≤ D ∧ (exactCap4 S_stat).2.1 ≤ t ∧
          (exactCap4 S_stat).2.2.1 ≤ u ∧ (exactCap4 S_stat).2.2.2 ≤ min w (t + u) := by
        have := hper j0 hj0 m0 hm0; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (exactCap4 S_stat).1 + (cap4OfPoly5 H').1 ≤ D
        suffices h : (cap4OfPoly5 H').1 ≤ D - (exactCap4 S_stat).1 by omega
        exact Finset.sup_le fun j hj => Finset.sup_le fun m hm => by have := (hper j hj m hm).1; omega
      · change (exactCap4 S_stat).2.1 + (cap4OfPoly5 H').2.1 ≤ t
        suffices h : (cap4OfPoly5 H').2.1 ≤ t - (exactCap4 S_stat).2.1 by omega
        exact Finset.sup_le fun j hj => Finset.sup_le fun m hm => by have := (hper j hj m hm).2.1; omega
      · change (exactCap4 S_stat).2.2.1 + (cap4OfPoly5 H').2.2.1 ≤ u
        suffices h : (cap4OfPoly5 H').2.2.1 ≤ u - (exactCap4 S_stat).2.2.1 by omega
        exact Finset.sup_le fun j hj => Finset.sup_le fun m hm => by have := (hper j hj m hm).2.2.1; omega
      · change (exactCap4 S_stat).2.2.2 + (cap4OfPoly5 H').2.2.2 ≤ min w (t + u)
        suffices h : (cap4OfPoly5 H').2.2.2 ≤ min w (t + u) - (exactCap4 S_stat).2.2.2 by omega
        exact Finset.sup_le fun j hj => Finset.sup_le fun m hm => by have := (hper j hj m hm).2.2.2; omega
    have hS_wt : TrueWeightLT S_stat k W := by
      obtain ⟨j0, hj0⟩ := Polynomial.support_nonempty.mpr hH5_ne
      obtain ⟨i0, hi0⟩ := exists_zCoeff_ne_zero (Polynomial.mem_support_iff.mp hj0)
      have hzv_ne : zvCoeff4 H i0 j0 ≠ 0 := fun h0 => hi0 (by
        dsimp only [H5]; rw [zCoeff_coeff_sourceToPoly5, h0, map_zero])
      have hdvd : S_stat ∣ embedL4 (zvCoeff4 H i0 j0) := by
        rw [← zCoeff_coeff_sourceToPoly5]; exact ⟨zCoeff i0 (H'.coeff j0), hcoeff_eq j0 i0⟩
      exact trueWeightLT_of_dvd_zvCoeff4 hk hHamb hzv_ne hSZ hSne hdvd
    exact ⟨S_stat, H', hSne, hSZ, hH'ne, hfac, hprim, hcap_le, hH'_deg, hasCap4_cap4OfPoly5 hdegZ, hS_wt⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro S0 Q hS0_ne hS0_Z hQ_ne hfac hQN
    by_cases hprim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (Q.coeff j)
    · exact ⟨S0, Q, hS0_ne, hS0_Z, hQ_ne, hfac, hprim⟩
    · push Not at hprim
      obtain ⟨p, hp_irr, hp_dvd⟩ := hprim
      have hdiv_j : ∀ j, ∃ qj : Poly4, Q.coeff j = emb34 p * qj := fun j => by
        choose r hr using hp_dvd j
        refine ⟨∑ i ∈ Finset.range ((Q.coeff j).degreeOf 3 + 1), r i * (MvPolynomial.X 3) ^ i, ?_⟩
        rw [Finset.mul_sum]
        conv_lhs => rw [← sum_zCoeff_eq (Q.coeff j)]
        refine Finset.sum_congr rfl fun i _ => by rw [hr i, mul_assoc]
      choose qOf hqOf using hdiv_j
      let Q1 : Poly5 := ∑ j ∈ Q.support, Polynomial.monomial j (qOf j)
      have hQ_eq : Q = Polynomial.C (emb34 p) * Q1 := by
        apply Polynomial.ext_iff.mpr; intro j
        rw [Polynomial.coeff_C_mul]; dsimp only [Q1]
        rw [Polynomial.finsetSum_coeff]
        have hterm : ∀ k ∈ Q.support, (Polynomial.monomial k (qOf k)).coeff j =
            if k = j then qOf k else 0 := fun k _ => Polynomial.coeff_monomial_apply
        rw [Finset.sum_congr rfl hterm]
        by_cases hj : j ∈ Q.support
        · rw [Finset.sum_eq_single j (fun k _ hne => ite_eq_right hne) (fun h => (h hj).elim),
            ite_eq_left rfl, hqOf j]
        · rw [Finset.sum_eq_zero fun k hk => ite_eq_right (fun h : k = j => hj (h ▸ hk)), mul_zero,
            Polynomial.notMem_support_iff.mp hj]
      have hp_ne : emb34 p ≠ 0 := fun h0 => hp_irr.ne_zero (emb34_injective (h0.trans (map_zero _).symm))
      have hQ1_ne : Q1 ≠ 0 := fun h0 => hQ_ne (by rw [hQ_eq, h0, mul_zero])
      have hp_deg_pos : 1 ≤ (exactCap4 (emb34 p)).1 := by
        by_contra h0; have hz : (exactCap4 (emb34 p)).1 = 0 := by omega
        have htd : (emb34 p).totalDegree = 0 := by
          rw [MvPolynomial.totalDegree]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
          have hmZ : m 3 = 0 := isZFree_emb34 p m hm
          have hle : m 0 + m 1 + m 2 ≤ (exactCap4 (emb34 p)).1 := (hasCap4_exactCap4 (isZFree_emb34 p) m hm).2.2.2.2
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, hmZ]; omega
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
        have hc0 : (emb34 p).coeff 0 ≠ 0 := fun h => hp_ne (by rw [hC, h, map_zero])
        have hp_eqC : p = MvPolynomial.C ((emb34 p).coeff 0) :=
          emb34_injective (by rw [hC]; simp [emb34])
        exact hp_irr.not_isUnit (hp_eqC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
      have hQ1_lt : (cap4OfPoly5 Q1).1 < (cap4OfPoly5 Q).1 := by
        suffices h : (exactCap4 (emb34 p)).1 + (cap4OfPoly5 Q1).1 ≤ (cap4OfPoly5 Q).1 by omega
        have hper : ∀ j ∈ Q1.support, ∀ m ∈ (Q1.coeff j).support,
            (exactCap4 (emb34 p)).1 + (m 0 + m 1 + m 2) ≤ (cap4OfPoly5 Q).1 := by
          intro j _ m hm
          have hm_z : m - Finsupp.single (3 : Fin 4) (m 3) ∈ (zCoeff (m 3) (Q1.coeff j)).support := by
            rw [MvPolynomial.mem_support_iff, coeff_zCoeff_self]; exact MvPolynomial.mem_support_iff.mp hm
          have hnz : zCoeff (m 3) (Q1.coeff j) ≠ 0 := MvPolynomial.support_nonempty.mp ⟨_, hm_z⟩
          have hcoeffQ : zCoeff (m 3) (Q.coeff j) = emb34 p * zCoeff (m 3) (Q1.coeff j) := by
            rw [hQ_eq, Polynomial.coeff_C_mul, ← emb34_coeff_poly4EquivPolyZ, ← emb34_coeff_poly4EquivPolyZ,
              map_mul, poly4EquivPolyZ_emb34, Polynomial.coeff_C_mul, map_mul]
          have hex_mul := exactCap4_mul hp_ne hnz
          rw [← hcoeffQ] at hex_mul
          have hqj_ne : Q.coeff j ≠ 0 := by
            rw [hQ_eq, Polynomial.coeff_C_mul]
            exact mul_ne_zero hp_ne (MvPolynomial.support_nonempty.mp ⟨m, hm⟩)
          have hleQ : (exactCap4 (zCoeff (m 3) (Q.coeff j))).1 ≤ (cap4OfPoly5 Q).1 := by
            unfold exactCap4
            refine Finset.sup_le fun s hs => ?_
            rw [MvPolynomial.mem_support_iff, coeff_zCoeff] at hs
            split_ifs at hs with hs3
            · have hbQ : s + Finsupp.single (3 : Fin 4) (m 3) ∈ (Q.coeff j).support :=
                MvPolynomial.mem_support_iff.mpr hs
              have hsum_eq : s 0 + s 1 + s 2 =
                  (s + Finsupp.single (3 : Fin 4) (m 3)) 0 + (s + Finsupp.single (3 : Fin 4) (m 3)) 1 +
                  (s + Finsupp.single (3 : Fin 4) (m 3)) 2 := by simp
              rw [hsum_eq]
              exact (Finset.le_sup (f := fun k : Fin 4 →₀ ℕ => k 0 + k 1 + k 2) hbQ).trans
                (Finset.le_sup (f := fun l => (Q.coeff l).support.sup fun k => k 0 + k 1 + k 2)
                  (Polynomial.mem_support_iff.mpr hqj_ne))
            · exact (hs rfl).elim
          have hm_le := (hasCap4_exactCap4 (isZFree_zCoeff (m 3) (Q1.coeff j)) _ hm_z).2.2.2.2
          have h0s : (m - Finsupp.single (3 : Fin 4) (m 3)) 0 = m 0 := by simp
          have h1s : (m - Finsupp.single (3 : Fin 4) (m 3)) 1 = m 1 := by simp
          have h2s : (m - Finsupp.single (3 : Fin 4) (m 3)) 2 = m 2 := by simp
          rw [h0s, h1s, h2s] at hm_le
          dsimp only at hm_le
          rw [hex_mul] at hleQ; dsimp only [addCap4] at hleQ; omega
        obtain ⟨j0, hj0⟩ := Polynomial.support_nonempty.mpr hQ1_ne
        obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj0)
        have hp_le : (exactCap4 (emb34 p)).1 ≤ (cap4OfPoly5 Q).1 := by have := hper j0 hj0 m0 hm0; omega
        suffices h : (cap4OfPoly5 Q1).1 ≤ (cap4OfPoly5 Q).1 - (exactCap4 (emb34 p)).1 by omega
        exact Finset.sup_le fun j hj => Finset.sup_le fun m hm => by have := hper j hj m hm; omega
      exact ih (cap4OfPoly5 Q1).1 (lt_of_lt_of_le hQ1_lt hQN) (S0 * emb34 p) Q1
        (mul_ne_zero hS0_ne hp_ne) (isZFree_mul hS0_Z (isZFree_emb34 p)) hQ1_ne
        (by rw [hfac, hQ_eq, Polynomial.C_mul, mul_assoc]) le_rfl

/-! ### Section 2: Finite-Subspace Avoidance, Type I/II Selection, and Simultaneous `H0` Isolation -/

/-- Over any infinite field `F`, a finite family of proper subspaces of a vector space `V`
cannot cover `V`. -/
lemma exists_not_mem_finset_proper_subspace {F V ι : Type*} [Field F] [Infinite F]
    [AddCommGroup V] [Module F V] [DecidableEq ι]
    (T : Finset ι) (W : ι → Submodule F V) (hproper : ∀ i ∈ T, W i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ T, v ∉ W i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih (fun i hi => hproper i (Finset.mem_insert_of_mem hi))
    have ha_ne : W a ≠ ⊤ := hproper a (Finset.mem_insert_self a s)
    obtain ⟨w, hw⟩ : ∃ w : V, w ∉ W a := by
      by_contra! hall; apply ha_ne; ext x; simp [hall x]
    by_cases hva : v ∉ W a
    · exact ⟨v, fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hva
        · exact hv i his⟩
    · have hbad_le1 : ∀ i ∈ s, ∃ bad : Finset F, ∀ t : F, v + t • w ∈ W i → t ∈ bad := fun i hi => by
        by_cases hex : ∃ t0 : F, v + t0 • w ∈ W i
        · obtain ⟨t0, ht0⟩ := hex
          refine ⟨{t0}, fun t ht => Finset.mem_singleton.mpr ?_⟩
          by_contra hne
          have hsub : (t - t0) • w ∈ W i := by
            have := (W i).sub_mem ht ht0
            rwa [show (v + t • w) - (v + t0 • w) = (t - t0) • w by rw [sub_smul]; abel] at this
          have hw_in : w ∈ W i := by
            have := (W i).smul_mem (t - t0)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
          have hv_in : v ∈ W i := by
            have := (W i).sub_mem ht0 ((W i).smul_mem t0 hw_in)
            rwa [add_sub_cancel_right] at this
          exact hv i hi hv_in
        · push Not at hex; exact ⟨∅, fun t ht => (hex t ht).elim⟩
      choose badOf hbadOf using hbad_le1
      let badAll : Finset F := insert (0 : F) (s.attach.biUnion fun i => badOf i.1 i.2)
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badAll
      refine ⟨v + t • w, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with hi_eq | his
      · subst hi_eq
        intro hmem
        have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ Finset.mem_insert_self (0 : F) _)
        have hva' : v ∈ W i := by by_contra h; exact hva h
        have htw : t • w ∈ W i := by
          have := (W i).sub_mem hmem hva'; rwa [add_sub_cancel_left] at this
        have hwin : w ∈ W i := by
          have := (W i).smul_mem t⁻¹ htw; rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
        exact hw hwin
      · intro hmem
        exact ht (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨i, his⟩, Finset.mem_attach _ _, hbadOf i his t hmem⟩))

/-- A residual 2-dimensional prime surface `S ⊆ Poly4` after removing vertical, constant-`Y`,
algebraic-`Y`, and product surfaces (`O_0(x)`). -/
structure IsResidualSurf (S : Ideal Poly4) : Prop where
  isPrime : S.IsPrime
  dim2 : DimLE4 S 2
  ndim1 : ¬ DimLE4 S 1
  domZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ S
  domY : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) f ∉ S
  notAlgY : ∀ f : Poly4, f ≠ 0 → f.degreeOf 1 = 0 → f.degreeOf 2 = 0 → f ∉ S
  notProd : ¬ IsProductZ S

/-- Any nonzero non-unit element of a prime ideal `Ijet ≤ Poly3` has an irreducible factor lying in `Ijet`. -/
private lemma exists_irreducible_mem_of_mem_prime_poly3 {Ijet : Ideal Poly3} (hP : Ijet.IsPrime)
    {c : Poly3} (hc_ne : c ≠ 0) (hc_nu : ¬ IsUnit c) (hc_in : c ∈ Ijet) :
    ∃ p : Poly3, Irreducible p ∧ p ∈ Ijet := by
  suffices h : ∀ (d : ℕ) (f : Poly3), f ≠ 0 → ¬ IsUnit f → f ∈ Ijet → f.totalDegree ≤ d →
      ∃ p : Poly3, Irreducible p ∧ p ∈ Ijet from h c.totalDegree c hc_ne hc_nu hc_in le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hf_ne hf_nu hf_in hfd
    by_cases hirr : Irreducible f
    · exact ⟨f, hirr, hf_in⟩
    · rw [irreducible_iff] at hirr; push Not at hirr
      obtain ⟨f1, f2, hfac, hf1_nu, hf2_nu⟩ := hirr hf_nu
      have hf1_ne : f1 ≠ 0 := fun h0 => hf_ne (by rw [hfac, h0, zero_mul])
      have hf2_ne : f2 ≠ 0 := fun h0 => hf_ne (by rw [hfac, h0, mul_zero])
      have hpos : ∀ q : Poly3, q ≠ 0 → ¬ IsUnit q → 0 < q.totalDegree := fun q hq hqnu => by
        by_contra h0; have hz : q.totalDegree = 0 := by omega
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
        have hc0 : q.coeff 0 ≠ 0 := fun h => hq (by rw [hC, h, map_zero])
        exact hqnu (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
      have htd : f.totalDegree = f1.totalDegree + f2.totalDegree := by
        rw [hfac]
        exact Koala7000.StaticSurface.sup_weight_mul_field (fun m : Fin 3 →₀ ℕ => m.sum fun _ e => e)
          (fun a b => by simp [Finsupp.sum_add_index']) hf1_ne hf2_ne
      have h1pos := hpos f1 hf1_ne hf1_nu
      have h2pos := hpos f2 hf2_ne hf2_nu
      rcases hP.mem_or_mem (hfac ▸ hf_in) with h1 | h2
      · exact ih f1.totalDegree (by omega) f1 hf1_ne hf1_nu h1 le_rfl
      · exact ih f2.totalDegree (by omega) f2 hf2_ne hf2_nu h2 le_rfl

/-- For any residual 2D prime `S` and any static-stripped `H' : Poly5`, some `(z, v)`-coefficient
of `H'` has its `σB`-conjugate NOT lying in `S`. -/
theorem exists_conj_zCoeff_not_mem_residual {S : Ideal Poly4} (hS : IsResidualSurf S)
    {H' : Poly5} (hH'ne : H' ≠ 0)
    (hprim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H'.coeff j)) :
    ∃ j i, MvPolynomial.map (σB : BaseField →+* BaseField) (zCoeff i (H'.coeff j)) ∉ S := by
  classical
  by_contra! hall
  obtain ⟨j0, hj0⟩ := Polynomial.support_nonempty.mpr hH'ne
  obtain ⟨i0, hi0⟩ := exists_zCoeff_ne_zero (Polynomial.mem_support_iff.mp hj0)
  have hZ_conj : ∀ j i, IsZFree (MvPolynomial.map (σB : BaseField →+* BaseField) (zCoeff i (H'.coeff j))) :=
    fun j i m hm => isZFree_zCoeff i (H'.coeff j) m (MvPolynomial.support_map_subset _ _ hm)
  let c0 : Poly3 := proj43 (MvPolynomial.map (σB : BaseField →+* BaseField) (zCoeff i0 (H'.coeff j0)))
  have hc0_emb : emb34 c0 = MvPolynomial.map (σB : BaseField →+* BaseField) (zCoeff i0 (H'.coeff j0)) :=
    emb34_proj43_of_isZFree (hZ_conj j0 i0)
  have hc0_ne : c0 ≠ 0 := by
    intro h0; apply hi0
    have h1 : MvPolynomial.map (σB : BaseField →+* BaseField) (zCoeff i0 (H'.coeff j0)) = 0 := by
      rw [← hc0_emb, h0, map_zero]
    exact MvPolynomial.map_injective _ σB.injective (h1.trans (map_zero _).symm)
  have hc0_in : emb34 c0 ∈ S := hc0_emb ▸ hall j0 i0
  let Ijet : Ideal Poly3 := S.comap emb34
  have hIjet_prime : Ijet.IsPrime := Ideal.IsPrime.comap emb34 (hK := hS.isPrime)
  have hc0_nu : ¬ IsUnit c0 := fun hu => by
    have h1 : (1 : Poly4) ∈ S := by
      obtain ⟨u, hu'⟩ := hu.map emb34.toRingHom
      have hu'' : (u : Poly4) = emb34 c0 := hu'
      have := S.mul_mem_right (u⁻¹ : Poly4ˣ).1 hc0_in
      rwa [← hu'', Units.mul_inv] at this
    exact hS.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem S h1 isUnit_one)
  obtain ⟨p0, hp0_irr, hp0_in⟩ := exists_irreducible_mem_of_mem_prime_poly3 hIjet_prime hc0_ne hc0_nu hc0_in
  have hall_dvd : ∀ g ∈ Ijet, p0 ∣ g := by
    intro g hg
    by_contra hndvd
    have hp0_prime3 : (Ideal.span {p0} : Ideal Poly3).IsPrime :=
      (Ideal.span_singleton_prime hp0_irr.ne_zero).mpr hp0_irr.prime
    have hmap_prime : ∀ Q : Ideal Poly3, Q.IsPrime → (Ideal.map emb34 Q : Ideal Poly4).IsPrime := by
      intro Q hQp
      let φ : Poly4 →+* Polynomial (Poly3 ⧸ Q) :=
        (Polynomial.mapRingHom (Ideal.Quotient.mk Q)).comp poly4EquivPolyZ.toRingHom
      have hker : RingHom.ker φ = Ideal.map emb34 Q := by
        apply le_antisymm
        · intro f hf
          rw [RingHom.mem_ker] at hf
          have hcoeff : ∀ k, (poly4EquivPolyZ f).coeff k ∈ Q := fun k => by
            have hk := congrArg (fun p : Polynomial (Poly3 ⧸ Q) => p.coeff k) hf
            rw [Polynomial.coeff_zero] at hk
            exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [φ] using hk)
          have hf_sum : f = ∑ k ∈ (poly4EquivPolyZ f).support,
              emb34 ((poly4EquivPolyZ f).coeff k) * (MvPolynomial.X 3) ^ k := by
            have h1 := congrArg poly4EquivPolyZ.symm (poly4EquivPolyZ f).as_sum_support_C_mul_X_pow
            simp only [AlgEquiv.symm_apply_apply, map_sum, map_mul, map_pow, poly4EquivPolyZ_symm_C,
              poly4EquivPolyZ_symm_X] at h1
            exact h1
          rw [hf_sum]
          exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hcoeff k))
        · rw [Ideal.map_le_iff_le_comap]
          intro q hq
          rw [Ideal.mem_comap, RingHom.mem_ker]
          change Polynomial.map (Ideal.Quotient.mk Q) (poly4EquivPolyZ (emb34 q)) = 0
          rw [poly4EquivPolyZ_emb34, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
      haveI : Q.IsPrime := hQp
      rw [← hker]
      exact RingHom.ker_isPrime φ
    have hsp_eq : (Ideal.span {emb34 p0} : Ideal Poly4) = Ideal.map emb34 (Ideal.span {p0}) := by
      rw [Ideal.map_span, Set.image_singleton]
    have hsp_prime : (Ideal.span {emb34 p0} : Ideal Poly4).IsPrime := hsp_eq ▸ hmap_prime _ hp0_prime3
    have hp0_ne4 : emb34 p0 ≠ 0 := fun h0 => hp0_irr.ne_zero (emb34_injective (h0.trans (map_zero _).symm))
    have hdim3 : DimLE4 (Ideal.span {emb34 p0}) 3 := by
      have hreg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (emb34 p0)) :=
        IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hp0_ne4))
      simpa using dimLE4_after_section hreg dimLE4_bot
    have hg_not : emb34 g ∉ Ideal.span {emb34 p0} := by
      intro hmem
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      have hq3 := congrArg proj43 hq
      rw [proj43_emb34, map_mul, proj43_emb34] at hq3
      exact hndvd ⟨proj43 q, hq3⟩
    have hdim2_sp : DimLE4 (Ideal.span {emb34 p0} ⊔ Ideal.span {emb34 g}) 2 := by
      haveI := hsp_prime
      have hreg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {emb34 p0}) (emb34 g)) :=
        IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hg_not)
      exact dimLE4_after_section hreg hdim3
    let J : Ideal Poly4 := Ideal.map emb34 Ijet
    have hJ_prime : J.IsPrime := hmap_prime Ijet hIjet_prime
    have hsp_le_J : Ideal.span {emb34 p0} ⊔ Ideal.span {emb34 g} ≤ J := by
      refine sup_le ?_ ?_ <;> rw [Ideal.span_le, Set.singleton_subset_iff]
      · exact Ideal.mem_map_of_mem _ hp0_in
      · exact Ideal.mem_map_of_mem _ hg
    have hJ_le_S : J ≤ S := Ideal.map_le_iff_le_comap.mpr le_rfl
    have hJ_dim2 : DimLE4 J 2 := dimLE4_of_le hsp_le_J hdim2_sp
    have hS_eq_J : S = J := by
      apply le_antisymm _ hJ_le_S
      intro f hf
      by_contra hfJ
      haveI := hJ_prime
      have hreg : IsLeftRegular (Ideal.Quotient.mk J f) :=
        IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hfJ)
      have hdim1 := dimLE4_after_section hreg hJ_dim2
      exact hS.ndim1 (dimLE4_of_le (sup_le hJ_le_S (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf))) hdim1)
    apply hS.notProd
    unfold IsProductZ
    apply le_antisymm
    · rw [hS_eq_J, Ideal.map_le_iff_le_comap]
      intro q hq
      exact Ideal.subset_span ⟨Ideal.mem_map_of_mem emb34 hq, isZFree_emb34 q⟩
    · exact Ideal.span_le.mpr fun f hf => hf.1
  let e3 : Poly3 ≃+* Poly3 := MvPolynomial.mapEquiv (Fin 3) σB.symm
  let q0 : Poly3 := e3 p0
  have hq0_irr : Irreducible q0 := (MulEquiv.irreducible_iff e3.toMulEquiv).mpr hp0_irr
  refine hprim q0 hq0_irr fun j i => ?_
  let cij : Poly3 := proj43 (MvPolynomial.map (σB : BaseField →+* BaseField) (zCoeff i (H'.coeff j)))
  have hcij_in : cij ∈ Ijet := by
    change emb34 cij ∈ S
    rw [emb34_proj43_of_isZFree (hZ_conj j i)]
    exact hall j i
  obtain ⟨r, hr⟩ := hall_dvd cij hcij_in
  refine ⟨emb34 (e3 r), ?_⟩
  have h1 := congrArg (fun x : Poly3 => emb34 (e3 x)) hr
  rw [map_mul, map_mul] at h1
  have hcomm : ∀ x : Poly3, emb34 (e3 x) = MvPolynomial.map (σB.symm : BaseField →+* BaseField) (emb34 x) := by
    intro x; induction x using MvPolynomial.induction_on with
    | C c => simp [e3, emb34]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a k ha => rw [map_mul, map_mul, map_mul, map_mul, ha]; fin_cases k <;> simp [e3, emb34]
  rw [hcomm cij, emb34_proj43_of_isZFree (hZ_conj j i), MvPolynomial.map_map] at h1
  have hcomp : (σB.symm : BaseField →+* BaseField).comp (σB : BaseField →+* BaseField) = RingHom.id BaseField := by
    ext x; simp
  rw [hcomp, MvPolynomial.map_id] at h1
  exact h1

/-- Surface Type I predicate: some `z`-Hasse partial of order `≤ g` of `H'` is nonzero in `Poly5 mod S`. -/
def IsTypeI (H' : Poly5) (g : ℕ) (S : Ideal Poly4) : Prop :=
  ∃ i ≤ g, ∃ j, hasseZ4 i (H'.coeff j) ∉ S

/-- **Type I / Type II Generic Constant Selection (`select_typeI_typeII`):**
Given a finite set `Surfs` of residual 2D primes and a static-stripped symmetric donor `H'` of cap `(C, B)`
and depth `g`, constructs:
- `F_I : Poly5` (an `L`-linear combination of `hasseZ5 i H'`, `i ≤ g`), nonzero in `(Poly4 / S)[v]` on EVERY
  Type I surface `S ∈ Surfs` and identically zero in `(Poly4 / S)[v]` on EVERY Type II surface `S ∈ Surfs`;
- `F_II : Poly5` (an `L`-linear combination of `swapZVConj (H'.coeff j)`, `j ≤ B`), nonzero in `(Poly4 / S)[v]`
  on EVERY Type II surface `S ∈ Surfs`, with `z`-free coefficients of cap `(C, 0)`. -/
theorem select_typeI_typeII {C : Cap4} {B g : ℕ}
    {H' : Poly5} (hH'ne : H' ≠ 0)
    (hprim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H'.coeff j))
    (hdeg : H'.natDegree ≤ B) (hcap : ∀ j, HasCap4 (H'.coeff j) (C, B))
    (Surfs : Finset (Ideal Poly4)) (hSurfs : ∀ S ∈ Surfs, IsResidualSurf S) :
    ∃ (F_I F_II : Poly5) (cI : Fin (g + 1) → L) (cII : Fin (B + 1) → L),
      F_I = ∑ i : Fin (g + 1), Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cI i))) * hasseZ5 i.1 H' ∧
      F_II = ∑ j : Fin (B + 1), Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cII j))) * swapZVConj (H'.coeff j.1) ∧
      F_I.natDegree ≤ B ∧ (∀ j, HasCap4 (F_I.coeff j) (C, B)) ∧
      F_II.natDegree ≤ B ∧ (∀ j, HasCap4 (F_II.coeff j) (C, 0)) ∧
      (∀ S ∈ Surfs, IsTypeI H' g S → ∃ j, F_I.coeff j ∉ S) ∧
      (∀ S ∈ Surfs, ¬ IsTypeI H' g S → ∀ j, F_I.coeff j ∈ S) ∧
      (∀ S ∈ Surfs, ¬ IsTypeI H' g S → ∃ j, F_II.coeff j ∉ S) := by
  classical
  haveI : Infinite L := infinite_L
  let ιL : L →+* BaseField := algebraMap L BaseField
  let Surfs_I := Surfs.filter fun S => IsTypeI H' g S
  let WI (S : Ideal Poly4) : Submodule L (Fin (g + 1) → L) :=
    { carrier := { c | ∀ j, (∑ i : Fin (g + 1), MvPolynomial.C (ιL (c i)) * hasseZ4 i.1 (H'.coeff j)) ∈ S }
      zero_mem' := fun j => by simp
      add_mem' := fun {a b} ha hb j => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        exact S.add_mem (ha j) (hb j)
      smul_mem' := fun r {a} ha j => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
        exact S.mul_mem_left _ (ha j) }
  have hWI_prop : ∀ S ∈ Surfs_I, WI S ≠ ⊤ := by
    intro S hS htop
    obtain ⟨i0, hi0, j0, hj0⟩ := (Finset.mem_filter.mp hS).2
    let e : Fin (g + 1) → L := Pi.single ⟨i0, Nat.lt_succ_of_le hi0⟩ 1
    have hmem : e ∈ WI S := htop ▸ Submodule.mem_top
    have h1 := hmem j0
    rw [Finset.sum_eq_single ⟨i0, Nat.lt_succ_of_le hi0⟩
      (fun k _ hne => by simp [e, Pi.single_eq_of_ne hne])
      (fun h => (h (Finset.mem_univ _)).elim)] at h1
    simp [e] at h1
    exact hj0 h1
  obtain ⟨cI, hcI⟩ := exists_not_mem_finset_proper_subspace Surfs_I WI hWI_prop
  let Surfs_II := Surfs.filter fun S => ¬ IsTypeI H' g S
  let WII (S : Ideal Poly4) : Submodule L (Fin (B + 1) → L) :=
    { carrier := { c | ∀ i, (∑ j : Fin (B + 1), MvPolynomial.C (ιL (c j)) *
        (swapZVConj (H'.coeff j.1)).coeff i) ∈ S }
      zero_mem' := fun i => by simp
      add_mem' := fun {a b} ha hb i => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        exact S.add_mem (ha i) (hb i)
      smul_mem' := fun r {a} ha i => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
        exact S.mul_mem_left _ (ha i) }
  have hWII_prop : ∀ S ∈ Surfs_II, WII S ≠ ⊤ := by
    intro S hS htop
    have hres := hSurfs S (Finset.mem_filter.mp hS).1
    obtain ⟨j0, i0, hji⟩ := exists_conj_zCoeff_not_mem_residual hres hH'ne hprim
    have hj0_le : j0 ≤ B := by
      by_contra hgt
      have h0 : H'.coeff j0 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
      rw [h0] at hji
      have hz0 : zCoeff i0 (0 : Poly4) = 0 := by unfold zCoeff; simp
      rw [hz0, map_zero] at hji; exact hji S.zero_mem
    let e : Fin (B + 1) → L := Pi.single ⟨j0, Nat.lt_succ_of_le hj0_le⟩ 1
    have hmem : e ∈ WII S := htop ▸ Submodule.mem_top
    have h1 := hmem i0
    rw [Finset.sum_eq_single ⟨j0, Nat.lt_succ_of_le hj0_le⟩
      (fun k _ hne => by simp [e, Pi.single_eq_of_ne hne])
      (fun h => (h (Finset.mem_univ _)).elim)] at h1
    simp [e, coeff_swapZVConj] at h1
    exact hji h1
  obtain ⟨cII, hcII⟩ := exists_not_mem_finset_proper_subspace Surfs_II WII hWII_prop
  let F_I : Poly5 := ∑ i : Fin (g + 1), Polynomial.C (MvPolynomial.C (ιL (cI i))) * hasseZ5 i.1 H'
  let F_II : Poly5 := ∑ j : Fin (B + 1), Polynomial.C (MvPolynomial.C (ιL (cII j))) * swapZVConj (H'.coeff j.1)
  have hFI_coeff : ∀ j, F_I.coeff j = ∑ i : Fin (g + 1), MvPolynomial.C (ιL (cI i)) * hasseZ4 i.1 (H'.coeff j) := by
    intro j; dsimp only [F_I]; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_C_mul, coeff_hasseZ5]
  have hFII_coeff : ∀ i, F_II.coeff i = ∑ j : Fin (B + 1), MvPolynomial.C (ιL (cII j)) * (swapZVConj (H'.coeff j.1)).coeff i := by
    intro i; dsimp only [F_II]; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_C_mul]
  refine ⟨F_I, F_II, cI, cII, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj; rw [hFI_coeff]
    have h0 : H'.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj)
    simp [h0]
  · intro j; rw [hFI_coeff]
    refine hasCap4_sum _ _ fun i _ => hasCap4_C_mul _ ?_
    refine hasCap4_mono ?_ (hasCap4_hasseZ4 i.1 (hcap j))
    exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.sub_le B i.1⟩
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi; rw [hFII_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : (swapZVConj (H'.coeff j.1)).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (swapZVConj_hasCap4 (hcap j.1)).1 hi)
    rw [h0, mul_zero]
  · intro i; rw [hFII_coeff]
    refine hasCap4_sum _ _ fun j _ => hasCap4_C_mul _ ((swapZVConj_hasCap4 (hcap j.1)).2 i)
  · intro S hS hI
    have hnot := hcI S (Finset.mem_filter.mpr ⟨hS, hI⟩)
    change ¬ ∀ j, (∑ i : Fin (g + 1), MvPolynomial.C (ιL (cI i)) * hasseZ4 i.1 (H'.coeff j)) ∈ S at hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    exact ⟨j, by rw [hFI_coeff]; exact hj⟩
  · intro S hS hII j
    rw [hFI_coeff]
    refine S.sum_mem fun i _ => S.mul_mem_left _ ?_
    by_contra hnot
    exact hII ⟨i.1, Nat.le_of_lt_succ i.2, j, hnot⟩
  · intro S hS hII
    have hnot := hcII S (Finset.mem_filter.mpr ⟨hS, hII⟩)
    change ¬ ∀ i, (∑ j : Fin (B + 1), MvPolynomial.C (ιL (cII j)) * (swapZVConj (H'.coeff j.1)).coeff i) ∈ S at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact ⟨i, by rw [hFII_coeff]; exact hi⟩

/-- Helper: any ideal `C` with `domZ` satisfies `¬ DimLE4 C 0`. -/
lemma not_dimLE4_zero_of_domZ {C : Ideal Poly4}
    (hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C) :
    ¬ DimLE4 C 0 := by
  intro h0
  have hdeg0 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← Koala7000.StaticDiff.natDegree_affineHilbertPolynomial_ext5_eq C]
    exact K1_13_6_2_4_2.hilbert_degree_le h0
  haveI : Module.Finite BaseField (Poly4 ⧸ C) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hdeg0
  let n : ℕ := Module.finrank BaseField (Poly4 ⧸ C) + 1
  let v : Fin n → (Poly4 ⧸ C) := fun i => Ideal.Quotient.mk C ((MvPolynomial.X 3 : Poly4) ^ i.1)
  have hv_li : LinearIndependent BaseField v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let p : Polynomial BaseField := ∑ i : Fin n, Polynomial.monomial i.1 (c i)
    have hp_ev : Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) p =
        ∑ i : Fin n, c i • (MvPolynomial.X (3 : Fin 4) : Poly4) ^ i.1 := by
      dsimp only [p]; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.smul_def]
    have hp_mem : Polynomial.aeval (MvPolynomial.X 3) p ∈ C := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hp_ev, map_sum]
      convert hc using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change Ideal.Quotient.mk C (c i • (MvPolynomial.X 3 : Poly4) ^ i.1) =
        c i • (Ideal.Quotient.mk C ((MvPolynomial.X 3 : Poly4) ^ i.1))
      rfl
    have hp0 : p = 0 := by by_contra hne; exact hdomZ p hne hp_mem
    intro i
    have hci := congrArg (fun q : Polynomial BaseField => q.coeff i.1) hp0
    rw [Polynomial.coeff_zero] at hci; dsimp only [p] at hci
    rw [Polynomial.finsetSum_coeff] at hci
    have hterm : ∀ j : Fin n, (Polynomial.monomial j.1 (c j)).coeff i.1 = if j = i then c j else 0 := by
      intro j; rw [Polynomial.coeff_monomial_apply]
      by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hji, ite_eq_right (fun h => hji (Fin.ext h))]
    rw [Finset.sum_congr rfl (fun j _ => hterm j),
      Finset.sum_eq_single i (fun j _ hne => ite_eq_right hne) (fun h => (h (Finset.mem_univ i)).elim),
      ite_eq_left rfl] at hci
    exact hci
  have hle := hv_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- `toPoly3Z : Poly4 →+* Poly3Z` is injective. -/
lemma toPoly3Z_injective : Function.Injective toPoly3Z := by
  let ι : Polynomial BaseField →+* RatZ := algebraMap (Polynomial BaseField) RatZ
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial BaseField) RatZ
  let e4 : Poly4 →+* MvPolynomial (Fin 3) (Polynomial BaseField) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.C Polynomial.X]
  have he4_inj : Function.Injective e4 := by
    let inv : MvPolynomial (Fin 3) (Polynomial BaseField) →+* Poly4 :=
      MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 3))
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
    have hcomp : ∀ x : Poly4, inv (e4 x) = x := fun x => by
      have hring : inv.comp e4 = RingHom.id Poly4 := by
        apply MvPolynomial.ringHom_ext'
        · ext c; simp [inv, e4]
        · intro i; fin_cases i <;> simp [inv, e4]
      exact RingHom.congr_fun hring x
    exact Function.LeftInverse.injective hcomp
  have hfac : toPoly3Z = (MvPolynomial.map ι).comp e4 := by
    apply MvPolynomial.ringHom_ext'
    · ext c; simp [toPoly3Z, e4, ι]
    · intro i; fin_cases i <;> simp [toPoly3Z, e4, ι]
  rw [hfac]
  exact (MvPolynomial.map_injective ι hι).comp he4_inj

lemma toPoly3Z_aeval_X3 (p : Polynomial BaseField) :
    toPoly3Z (Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) p) =
      MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ p) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq, map_mul, map_pow, toPoly3Z, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', RingHom.comp_apply, map_mul, map_pow,
      MvPolynomial.C_mul, MvPolynomial.C_pow]
    rfl

/-- Clear denominators in `RatZ` for any `g : Poly3Z` into `toPoly3Z`. -/
lemma exists_clear_denom_toPoly3Z (g : Poly3Z) :
    ∃ (d : Polynomial BaseField) (f : Poly4),
      d ≠ 0 ∧ toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d) * g = toPoly3Z f := by
  classical
  let ι : Polynomial BaseField →+* RatZ := algebraMap (Polynomial BaseField) RatZ
  have hrat : ∀ q : RatZ, ∃ (n d : Polynomial BaseField), d ≠ 0 ∧ ι d * q = ι n := fun q => by
    obtain ⟨⟨n, d⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial BaseField)) q
    refine ⟨n, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
    rw [mul_comm]; exact hq
  choose numOf denOf hden_ne hden_eq using fun m : Fin 3 →₀ ℕ => hrat (g.coeff m)
  let d : Polynomial BaseField := ∏ m ∈ g.support, denOf m
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hden_ne m
  let f : Poly4 := ∑ m ∈ g.support,
    Polynomial.aeval (MvPolynomial.X 3) (numOf m * ∏ k ∈ g.support.erase m, denOf k) *
      ((MvPolynomial.X 0) ^ (m 0) * (MvPolynomial.X 1) ^ (m 1) * (MvPolynomial.X 2) ^ (m 2))
  refine ⟨d, f, hd_ne, ?_⟩
  rw [toPoly3Z_aeval_X3]
  conv_lhs => rw [g.as_sum, Finset.mul_sum]
  dsimp only [f]; rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, toPoly3Z_aeval_X3, MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_three]
  simp only [map_mul, map_pow, toPoly3Z, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [← mul_assoc, ← MvPolynomial.C_mul]
  congr 1; congr 1
  have hd_split : d = (∏ k ∈ g.support.erase m, denOf k) * denOf m := by
    dsimp only [d]; rw [mul_comm, Finset.mul_prod_erase _ _ hm]
  rw [← MvPolynomial.C_mul]
  congr 1
  rw [hd_split, map_mul, mul_assoc, hden_eq m, mul_comm]

lemma mem_map_toPoly3Z_iff {C : Ideal Poly4} (hC : C.IsPrime)
    (hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C)
    (f : Poly4) :
    toPoly3Z f ∈ C.map toPoly3Z ↔ f ∈ C := by
  constructor
  · intro hf
    have hclear : ∀ g ∈ C.map toPoly3Z, ∃ (d : Polynomial BaseField) (c : Poly4),
        d ≠ 0 ∧ c ∈ C ∧ toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d) * g = toPoly3Z c := by
      intro g hg
      rw [Ideal.map] at hg
      refine Submodule.span_induction (p := fun g _ => ∃ (d : Polynomial BaseField) (c : Poly4),
          d ≠ 0 ∧ c ∈ C ∧ toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d) * g = toPoly3Z c)
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨1, c, one_ne_zero, hc, by simp⟩
      · exact ⟨1, 0, one_ne_zero, C.zero_mem, by simp⟩
      · rintro x y _ _ ⟨d1, c1, hd1, hc1, h1⟩ ⟨d2, c2, hd2, hc2, h2⟩
        refine ⟨d1 * d2, Polynomial.aeval (MvPolynomial.X 3) d2 * c1 +
          Polynomial.aeval (MvPolynomial.X 3) d1 * c2, mul_ne_zero hd1 hd2,
          C.add_mem (C.mul_mem_left _ hc1) (C.mul_mem_left _ hc2), ?_⟩
        rw [map_mul, map_mul, mul_add, map_add, map_mul, map_mul, ← h1, ← h2]
        ring
      · rintro r x _ ⟨dx, cx, hdx, hcx, hx⟩
        obtain ⟨dr, fr, hdr, hfr⟩ := exists_clear_denom_toPoly3Z r
        refine ⟨dr * dx, fr * cx, mul_ne_zero hdr hdx, C.mul_mem_left _ hcx, ?_⟩
        rw [smul_eq_mul, map_mul, map_mul, map_mul, ← hfr, ← hx]; ring
    obtain ⟨d, c, hd, hc, heq⟩ := hclear _ hf
    rw [← map_mul] at heq
    have hmul := toPoly3Z_injective heq
    exact (hC.mem_or_mem (hmul ▸ hc)).resolve_left (hdomZ d hd)
  · intro hf; exact Ideal.mem_map_of_mem toPoly3Z hf

lemma isPrime_map_toPoly3Z {C : Ideal Poly4} (hC : C.IsPrime)
    (hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C) :
    (C.map toPoly3Z).IsPrime := by
  refine ⟨fun htop => ?_, fun {g1 g2} hmul => ?_⟩
  · have h1 : toPoly3Z 1 ∈ C.map toPoly3Z := by rw [htop]; trivial
    exact hC.ne_top (Ideal.eq_top_of_isUnit_mem C ((mem_map_toPoly3Z_iff hC hdomZ 1).mp h1) isUnit_one)
  · obtain ⟨d1, f1, hd1, hf1⟩ := exists_clear_denom_toPoly3Z g1
    obtain ⟨d2, f2, hd2, hf2⟩ := exists_clear_denom_toPoly3Z g2
    have h12 : toPoly3Z (f1 * f2) ∈ C.map toPoly3Z := by
      rw [map_mul, ← hf1, ← hf2]
      have : toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d1) * g1 *
          (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d2) * g2) =
          (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d1) *
            toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d2)) * (g1 * g2) := by ring
      rw [this]; exact Ideal.mul_mem_left _ _ hmul
    have hunit : ∀ d : Polynomial BaseField, d ≠ 0 → IsUnit (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d)) := by
      intro d hd
      rw [toPoly3Z_aeval_X3]
      exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mpr hd)).map MvPolynomial.C
    rcases hC.mem_or_mem ((mem_map_toPoly3Z_iff hC hdomZ (f1 * f2)).mp h12) with hf1C | hf2C
    · left
      obtain ⟨u, hu⟩ := hunit d1 hd1
      have hm := Ideal.mem_map_of_mem toPoly3Z hf1C
      rw [← hf1, ← hu] at hm
      have := Ideal.mul_mem_left _ (u⁻¹ : Poly3Zˣ).1 hm
      rwa [← mul_assoc, Units.inv_mul, one_mul] at this
    · right
      obtain ⟨u, hu⟩ := hunit d2 hd2
      have hm := Ideal.mem_map_of_mem toPoly3Z hf2C
      rw [← hf2, ← hu] at hm
      have := Ideal.mul_mem_left _ (u⁻¹ : Poly3Zˣ).1 hm
      rwa [← mul_assoc, Units.inv_mul, one_mul] at this

lemma toPoly3Z_support_subset {c : Class4} {f : Poly4} (hf : HasCap4 f c) :
    ∀ m ∈ (toPoly3Z f).support, m ∈ Support4Cap3 c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  conv at hm => rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
  obtain ⟨m4, hm4, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hm4_cap := hf m4 hm4
  have hmon : toPoly3Z (MvPolynomial.monomial m4 (f.coeff m4)) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 3) (m4 0) + Finsupp.single 1 (m4 1) + Finsupp.single 2 (m4 2))
        (algebraMap (Polynomial BaseField) RatZ (Polynomial.monomial (m4 3) (f.coeff m4))) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
      (fun _ _ => pow_zero _), Fin.prod_univ_four]
    simp only [toPoly3Z, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
      (fun _ _ => pow_zero _), Fin.prod_univ_three, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, MvPolynomial.C_mul, MvPolynomial.C_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
      add_zero, zero_add]
    ring
  rw [hmon, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with hmeq
  · rw [← hmeq]
    simp only [Support4Cap3, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply,
      Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
    exact ⟨hm4_cap.2.1, hm4_cap.2.2.1, hm4_cap.2.2.2.1, hm4_cap.2.2.2.2⟩
  · exact (hne rfl).elim

/-- **Bridge to `IsolatedCurve22J_7014`:**
Given a 1D prime `C` dominating `z` and `Y` that is a minimal prime of `Ideal.span {P0, P1, P2}`
(where `P0, P1, P2` have 4-caps summing to `≤ L0 + (3, 2, 1, 3)`) and satisfies `curveDeg4 C UClass4 < p7000`,
produces `IsolatedCurve22J_7014 179215 k L0 C`. -/
theorem isolatedCurve22J_of_minimalPrime {k : ℕ} {L0 : Cap4}
    (hChL : Chamber4 L0) (hL_pos : 1 ≤ L0.1) (heps : 1000 * lamMode1 179215 k L0 < 129 * p7000)
    {C : Ideal Poly4} (hC_prime : C.IsPrime) (hC_dim : DimLE4 C 1)
    (hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C)
    (hdomY : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) f ∉ C)
    (hdegU : curveDeg4 C UClass4 < (p7000 : ℚ))
    {s0 s1 s2 : Class4} (hs0 : Chamber4 s0.1) (hs1 : Chamber4 s1.1) (hs2 : Chamber4 s2.1)
    (hsum1 : s0.1.1 + s1.1.1 + s2.1.1 ≤ L0.1 + 3)
    (hsum2 : s0.1.2.1 + s1.1.2.1 + s2.1.2.1 ≤ L0.2.1 + 2)
    (hsum3 : s0.1.2.2.1 + s1.1.2.2.1 + s2.1.2.2.1 ≤ L0.2.2.1 + 1)
    (hsum4 : s0.1.2.2.2 + s1.1.2.2.2 + s2.1.2.2.2 ≤ L0.2.2.2 + 3)
    {P0 P1 P2 : Poly4} (hP0 : HasCap4 P0 s0) (hP1 : HasCap4 P1 s1) (hP2 : HasCap4 P2 s2)
    (hmin : (Ideal.span {P0, P1, P2}).IsMinimalPrime C) :
    IsolatedCurve22J_7014 179215 k L0 C := by
  classical
  have hli_bound : ∀ {m : ℕ} (v : Fin m → Poly3Z ⧸ C.map toPoly3Z),
      LinearIndependent RatZ v → (m : ℚ) ≤ curveDeg4 C UClass4 := by
    intro m v hv
    choose gOf hgOf using fun j : Fin m => Ideal.Quotient.mk_surjective (v j)
    choose dOf fOf hd_ne hf_eq using fun j : Fin m => exists_clear_denom_toPoly3Z (gOf j)
    apply finrank_le_curveDeg4_var 3 UClass4 chamber4_U hasCap4_X_3 hC_prime hC_dim fOf
    intro c hc
    have hsum_zero : ∑ j : Fin m, (algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) • v j = 0 := by
      have h1 : toPoly3Z (∑ j : Fin m, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (c j) * fOf j) ∈ C.map toPoly3Z :=
        Ideal.mem_map_of_mem toPoly3Z hc
      rw [map_sum] at h1
      have h2 : (∑ j : Fin m, MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) * gOf j) ∈ C.map toPoly3Z := by
        convert h1 using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        symm
        rw [map_mul, ← hf_eq j]
        have hc_eq : Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (3 : Fin 4)) (c j) =
            Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) (c j) := rfl
        rw [hc_eq, toPoly3Z_aeval_X3, toPoly3Z_aeval_X3, ← mul_assoc, ← MvPolynomial.C_mul, ← map_mul]
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum] at h2
      convert h2 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hgOf j, ← MvPolynomial.smul_eq_C_mul]
      rfl
    have hcoeff0 := Fintype.linearIndependent_iff.mp hv (fun j => algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) hsum_zero
    intro j
    have hj := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp (hcoeff0 j)
    exact (mul_eq_zero.mp hj).resolve_right (hd_ne j)
  let M3 := Poly3Z ⧸ C.map toPoly3Z
  let b := Module.Basis.ofVectorSpace RatZ M3
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex RatZ M3) := by
    by_contra hinf
    haveI : Infinite (Module.Basis.ofVectorSpaceIndex RatZ M3) := not_finite_iff_infinite.mp hinf
    let emb : Fin p7000 → Module.Basis.ofVectorSpaceIndex RatZ M3 :=
      fun i => Infinite.natEmbedding _ i.1
    have hemb_inj : Function.Injective emb := fun i j hij =>
      Fin.ext ((Infinite.natEmbedding _).injective hij)
    have hli : LinearIndependent RatZ (b ∘ emb) := b.linearIndependent.comp emb hemb_inj
    have hle := hli_bound (b ∘ emb) hli
    linarith
  haveI : Fintype (Module.Basis.ofVectorSpaceIndex RatZ M3) := Fintype.ofFinite _
  have hfin : Module.Finite RatZ M3 := Module.Finite.of_basis b
  have hfinrank_le : (Module.finrank RatZ M3 : ℚ) ≤ curveDeg4 C UClass4 := by
    let eFin : Fin (Fintype.card (Module.Basis.ofVectorSpaceIndex RatZ M3)) ≃
        Module.Basis.ofVectorSpaceIndex RatZ M3 := (Fintype.equivFin _).symm
    have hli : LinearIndependent RatZ (b ∘ eFin) := b.linearIndependent.comp eFin eFin.injective
    have hcard : Module.finrank RatZ M3 = Fintype.card (Module.Basis.ofVectorSpaceIndex RatZ M3) :=
      Module.finrank_eq_card_basis b
    rw [hcard]; exact hli_bound (b ∘ eFin) hli
  have hdeg_lt : Module.finrank RatZ M3 < p7000 := by
    have : (Module.finrank RatZ M3 : ℚ) < (p7000 : ℚ) := hfinrank_le.trans_lt hdegU
    exact_mod_cast this
  have hprime3 : (C.map toPoly3Z).IsPrime := isPrime_map_toPoly3Z hC_prime hdomZ
  have hdeg_pos : 1 ≤ Module.finrank RatZ M3 := by
    haveI : Nontrivial M3 := Ideal.Quotient.nontrivial_iff.mpr hprime3.ne_top
    exact Module.finrank_pos
  have hisol : (Ideal.span {toPoly3Z P0, toPoly3Z P1, toPoly3Z P2}).IsMinimalPrime (C.map toPoly3Z) := by
    refine ⟨⟨hprime3, ?_⟩, fun Q' hQ' hle => ?_⟩
    · rw [Ideal.span_le]
      rintro x (rfl | rfl | rfl)
      · exact Ideal.mem_map_of_mem _ (hmin.le (Ideal.subset_span (by simp)))
      · exact Ideal.mem_map_of_mem _ (hmin.le (Ideal.subset_span (by simp)))
      · exact Ideal.mem_map_of_mem _ (hmin.le (Ideal.subset_span (by simp)))
    · let Q : Ideal Poly4 := Q'.comap toPoly3Z
      have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap toPoly3Z (hK := hQ'.1)
      have hQ_ge : Ideal.span {P0, P1, P2} ≤ Q := by
        rw [Ideal.span_le]
        rintro x (rfl | rfl | rfl)
        · exact hQ'.2 (Ideal.subset_span (by simp))
        · exact hQ'.2 (Ideal.subset_span (by simp))
        · exact hQ'.2 (Ideal.subset_span (by simp))
      have hQ_le : Q ≤ C := fun f hf =>
        (mem_map_toPoly3Z_iff hC_prime hdomZ f).mp (hle hf)
      have hQ_eq : C ≤ Q := hmin.2 ⟨hQ_prime, hQ_ge⟩ hQ_le
      exact Ideal.map_le_iff_le_comap.mpr hQ_eq
  refine ⟨hC_prime, hChL, hL_pos, heps, hdomZ, hdomY, hfin, hdeg_pos, hdeg_lt,
    ![s0.1, s1.1, s2.1], ![toPoly3Z P0, toPoly3Z P1, toPoly3Z P2], ?_, hsum1, hsum2, hsum3, hsum4, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hs0
    · exact hs1
    · exact hs2
  · intro i; fin_cases i
    · exact toPoly3Z_support_subset hP0
    · exact toPoly3Z_support_subset hP1
    · exact toPoly3Z_support_subset hP2
  · simpa using hisol

/-- **Simultaneous `H0` Isolation (Type II before Type I):**
Given `F_I, F_II` from `select_typeI_typeII` for `H0'` of cap `(C0, B0)`, produces a single combined
`F_comb : Poly5` (of the SAME cap `(C0, B0)`) whose `specFrob` is nonzero in `(Poly4 / S)[v]` on EVERY
residual surface `S ∈ Surfs` (both Type I and Type II), and vanishes identically on every Type II surface's
`F_II` cut! -/
theorem exists_combined_H0_cut {C0 : Cap4} {B0 g0 : ℕ}
    {H0' F_I F_II : Poly5}
    (hFI_deg : F_I.natDegree ≤ B0) (hFI_cap : ∀ j, HasCap4 (F_I.coeff j) (C0, B0))
    (hFII_deg : F_II.natDegree ≤ B0) (hFII_cap : ∀ j, HasCap4 (F_II.coeff j) (C0, 0))
    (Surfs : Finset (Ideal Poly4))
    (hFI_I : ∀ S ∈ Surfs, IsTypeI H0' g0 S → ∃ j, F_I.coeff j ∉ S)
    (hFI_II : ∀ S ∈ Surfs, ¬ IsTypeI H0' g0 S → ∀ j, F_I.coeff j ∈ S)
    (hFII_II : ∀ S ∈ Surfs, ¬ IsTypeI H0' g0 S → ∃ j, F_II.coeff j ∉ S) :
    ∃ (c : L) (F_comb : Poly5),
      c ≠ 0 ∧
      F_comb = F_I + Polynomial.C (MvPolynomial.C (algebraMap L BaseField c)) * F_II ∧
      F_comb.natDegree ≤ B0 ∧
      (∀ j, HasCap4 (F_comb.coeff j) (C0, B0)) ∧
      (∀ S ∈ Surfs, ∃ j, F_comb.coeff j ∉ S) := by
  classical
  haveI : Infinite L := infinite_L
  let ιL : L →+* BaseField := algebraMap L BaseField
  let Surfs_I := Surfs.filter fun S => IsTypeI H0' g0 S
  have hbad : ∀ S ∈ Surfs_I, ∃ bad : Finset L, ∀ c : L,
      (∀ j, F_I.coeff j + MvPolynomial.C (ιL c) * F_II.coeff j ∈ S) → c ∈ bad := by
    intro S hS
    by_cases hex : ∃ c0 : L, ∀ j, F_I.coeff j + MvPolynomial.C (ιL c0) * F_II.coeff j ∈ S
    · obtain ⟨c0, hc0⟩ := hex
      refine ⟨{c0}, fun c hc => Finset.mem_singleton.mpr ?_⟩
      by_contra hne
      obtain ⟨j0, hj0⟩ := hFI_I S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
      have hsub : MvPolynomial.C (ιL (c - c0)) * F_II.coeff j0 ∈ S := by
        have := S.sub_mem (hc j0) (hc0 j0)
        rwa [show (F_I.coeff j0 + MvPolynomial.C (ιL c) * F_II.coeff j0) -
            (F_I.coeff j0 + MvPolynomial.C (ιL c0) * F_II.coeff j0) =
            MvPolynomial.C (ιL (c - c0)) * F_II.coeff j0 by rw [map_sub, map_sub]; ring] at this
      have hFII_in : F_II.coeff j0 ∈ S := by
        have := S.mul_mem_left (MvPolynomial.C (ιL (c - c0)⁻¹)) hsub
        rwa [← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne),
          map_one, map_one, one_mul] at this
      have hFI_in : F_I.coeff j0 ∈ S := by
        have := S.sub_mem (hc0 j0) (S.mul_mem_left (MvPolynomial.C (ιL c0)) hFII_in)
        rwa [add_sub_cancel_right] at this
      exact hj0 hFI_in
    · push Not at hex; exact ⟨∅, fun c hc => let ⟨j, hj⟩ := hex c; (hj (hc j)).elim⟩
  choose badOf hbadOf using hbad
  let badAll : Finset L := insert (0 : L) (Surfs_I.attach.biUnion fun S => badOf S.1 S.2)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset badAll
  have hc_ne : c ≠ 0 := fun h0 => hc (h0 ▸ Finset.mem_insert_self (0 : L) _)
  let F_comb : Poly5 := F_I + Polynomial.C (MvPolynomial.C (ιL c)) * F_II
  refine ⟨c, F_comb, hc_ne, rfl, ?_, ?_, ?_⟩
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    dsimp only [F_comb]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hFI_deg hj),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hFII_deg hj), mul_zero, add_zero]
  · intro j; dsimp only [F_comb]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    refine hasCap4_add (hFI_cap j) (hasCap4_C_mul _ ?_)
    refine hasCap4_mono ?_ (hFII_cap j)
    exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.zero_le B0⟩
  · intro S hS
    by_cases hI : IsTypeI H0' g0 S
    · by_contra! hall
      have hS_in : S ∈ Surfs_I := Finset.mem_filter.mpr ⟨hS, hI⟩
      have hc_bad : c ∈ badOf S hS_in := hbadOf S hS_in c (fun j => by
        simpa [F_comb, Polynomial.coeff_add, Polynomial.coeff_C_mul] using hall j)
      exact hc (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨S, hS_in⟩, Finset.mem_attach _ _, hc_bad⟩))
    · obtain ⟨j0, hj0⟩ := hFII_II S hS hI
      refine ⟨j0, fun hmem => hj0 ?_⟩
      simp only [F_comb, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hmem
      have h1 := S.sub_mem hmem (hFI_II S hS hI j0)
      rw [add_sub_cancel_left] at h1
      have h2 := S.mul_mem_left (MvPolynomial.C (ιL c⁻¹)) h1
      rwa [← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, map_one, one_mul] at h2

/-! ### Section 3: Purely Algebraic 4-Slice Instantiation of `Slice1D7000` -/

/-- Any finite field extension `K / F` of degree strictly below `char F = q` (`q` prime) is separable. -/
theorem separable_of_finrank_lt_char {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Module.Finite F K] {q : ℕ} (hq : Nat.Prime q) [CharP F q]
    (hfin : Module.finrank F K < q) :
    Algebra.IsSeparable F K := by
  refine ⟨fun x => ?_⟩
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  let P : Polynomial F := minpoly F x
  have hP_irr : Irreducible P := minpoly.irreducible hint
  have hP_mon : P.Monic := minpoly.monic hint
  have hP_deg_pos : 1 ≤ P.natDegree := by
    by_contra h0; have hz : P.natDegree = 0 := by omega
    have h1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon hz
    exact hP_irr.not_isUnit (h1 ▸ isUnit_one)
  have hP_deg_lt : P.natDegree < q := by
    have h1 : P.natDegree = Module.finrank F (IntermediateField.adjoin F ({x} : Set K)) :=
      (IntermediateField.adjoin.finrank hint).symm
    have h2 : Module.finrank F (IntermediateField.adjoin F ({x} : Set K)) ≤ Module.finrank F K :=
      Submodule.finrank_le (IntermediateField.adjoin F ({x} : Set K)).toSubmodule
    omega
  have hP_der_ne : P.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial F => f.coeff (P.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative,
      show P.natDegree - 1 + 1 = P.natDegree by omega, hP_mon.coeff_natDegree, one_mul,
      ← Nat.cast_add_one, show P.natDegree - 1 + 1 = P.natDegree by omega] at hc
    have hdvd : q ∣ P.natDegree := (CharP.cast_eq_zero_iff F q P.natDegree).mp hc
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd) hP_deg_lt
  change P.Separable
  rw [Polynomial.Separable]
  exact hP_irr.coprime_iff_not_dvd.mpr fun hdvd => by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP_der_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : P.natDegree ≠ 0)
    omega

/-- Any element `x` of the fraction field of a Dedekind domain `B` with `p.valuation K x ≤ 1`
at every height-one prime `p` lies in `B`. -/
lemma mem_of_forall_heightOne_valuation_le_one {B K : Type*} [CommRing B] [IsDomain B]
    [IsDedekindDomain B] [Field K] [Algebra B K] [IsFractionRing B K]
    (x : K) (hval : ∀ p : IsDedekindDomain.HeightOneSpectrum B, p.valuation K x ≤ 1) :
    ∃ b : B, algebraMap B K b = x := by
  classical
  obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors B) x
  have hd_ne : (d : B) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  by_cases ha : a = 0
  · refine ⟨0, ?_⟩
    have h0 : x * algebraMap B K d = 0 := by rw [hx, ha, map_zero]
    have hdK : algebraMap B K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hd_ne
    exact (map_zero _).trans ((mul_eq_zero.mp h0).resolve_right hdK).symm
  · let Ia : Ideal B := Ideal.span {a}
    let Id : Ideal B := Ideal.span {(d : B)}
    have hIa_ne : Ia ≠ ⊥ := by simpa [Ia, Ideal.span_singleton_eq_bot] using ha
    have hId_ne : Id ≠ ⊥ := by simpa [Id, Ideal.span_singleton_eq_bot] using hd_ne
    have hdvd : Id ∣ Ia := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hId_ne hIa_ne,
        Multiset.le_iff_count]
      intro q
      by_cases hq : q ∈ UniqueFactorizationMonoid.normalizedFactors Id
      · have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
        have hq_prime : q.IsPrime := Ideal.isPrime_of_prime hq_irr.prime
        have hq_ne : q ≠ ⊥ := hq_irr.ne_zero
        let p : IsDedekindDomain.HeightOneSpectrum B := ⟨q, hq_prime, hq_ne⟩
        have hv := hval p
        have hmul_le : p.valuation K (algebraMap B K a) ≤ p.valuation K (algebraMap B K d) := by
          rw [← hx, map_mul]
          calc p.valuation K x * p.valuation K (algebraMap B K d)
              ≤ 1 * p.valuation K (algebraMap B K d) := mul_le_mul' hv le_rfl
            _ = p.valuation K (algebraMap B K d) := one_mul _
        simp only [p.valuation_of_algebraMap, p.intValuation_eq_exp_neg_multiplicity ha,
          p.intValuation_eq_exp_neg_multiplicity hd_ne] at hmul_le
        have hle_int : -(↑((UniqueFactorizationMonoid.normalizedFactors Ia).count q) : ℤ) ≤
            -(↑((UniqueFactorizationMonoid.normalizedFactors Id).count q) : ℤ) := by
          rw [p.count_normalizedFactors_eq_multiplicity hIa_ne,
            p.count_normalizedFactors_eq_multiplicity hId_ne]
          exact WithZero.exp_le_exp.mp hmul_le
        omega
      · rw [Multiset.count_eq_zero.mpr hq]; exact Nat.zero_le _
    have hle_id : Ia ≤ Id := Ideal.dvd_iff_le.mp hdvd
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hle_id (Ideal.subset_span (Set.mem_singleton a)))
    refine ⟨b, ?_⟩
    have hdK : algebraMap B K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hd_ne
    apply mul_right_cancel₀ hdK
    rw [← map_mul, mul_comm b d, ← hb, hx]

/-- Base-change preservation of linear independence from `Poly4 ⧸ J` to `GeoJets5 ⧸ ext5 J`. -/
private lemma linearIndependent_ext5_of_baseField {J : Ideal Poly4} {ι : Type*} [Fintype ι]
    (f4 : ι → Poly4)
    (hli4 : LinearIndependent BaseField (fun x : ι => Ideal.Quotient.mk J (f4 x))) :
    LinearIndependent GeoField (fun x : ι => Ideal.Quotient.mk (ext5 J) (Koala7000.Bezout3Cap.toGeo5 (f4 x))) := by
  classical
  let ιBG := algebraMap BaseField GeoField
  let coord (φ : GeoField →ₗ[BaseField] BaseField) (q : MvPolynomial (Fin 4) GeoField) : Poly4 :=
    ∑ u ∈ q.support, MvPolynomial.monomial u (φ (q.coeff u))
  have hcoord_coeff : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (q : MvPolynomial (Fin 4) GeoField)
      (u : Fin 4 →₀ ℕ), (coord φ q).coeff u = φ (q.coeff u) := by
    intro φ q u; dsimp only [coord]
    rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]; rw [Finset.sum_ite_eq']
    by_cases hu : u ∈ q.support
    · rw [ite_eq_left hu]
    · rw [ite_eq_right hu, MvPolynomial.notMem_support_iff.mp hu, map_zero]
  have hcoord_add : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (q1 q2 : MvPolynomial (Fin 4) GeoField),
      coord φ (q1 + q2) = coord φ q1 + coord φ q2 := fun φ q1 q2 => by
    ext u; simp [hcoord_coeff]
  have hcoord_zero : ∀ (φ : GeoField →ₗ[BaseField] BaseField), coord φ 0 = 0 := fun φ => by
    ext u; rw [hcoord_coeff]; simp
  have hcoord_mul_map : ∀ (φ : GeoField →ₗ[BaseField] BaseField)
      (q : MvPolynomial (Fin 4) GeoField) (a : Poly4),
      coord φ (q * MvPolynomial.map ιBG a) = coord φ q * a := fun φ q a => by
    ext u; rw [hcoord_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [MvPolynomial.coeff_map, mul_comm (q.coeff xy.1), ← Algebra.smul_def, map_smul,
      smul_eq_mul, mul_comm, hcoord_coeff]
  have hcoord_monomial_mul : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (k : Fin 4 →₀ ℕ) (c : GeoField)
      (a : MvPolynomial (Fin 4) GeoField),
      coord φ (MvPolynomial.monomial k c * a) =
        MvPolynomial.monomial k (1 : BaseField) * coord (φ.comp (LinearMap.mulLeft BaseField c)) a := by
    intro φ k c a; ext u
    rw [hcoord_coeff, MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul', one_mul]
    by_cases hku : k ≤ u
    · rw [ite_eq_left hku, ite_eq_left hku, hcoord_coeff]; rfl
    · rw [ite_eq_right hku, ite_eq_right hku, map_zero]
  let coordHom (φ : GeoField →ₗ[BaseField] BaseField) : MvPolynomial (Fin 4) GeoField →+ Poly4 :=
    { toFun := coord φ, map_zero' := hcoord_zero φ, map_add' := hcoord_add φ }
  have hcoord_mem : ∀ q : MvPolynomial (Fin 4) GeoField,
      q ∈ J.map (MvPolynomial.map ιBG) → ∀ φ : GeoField →ₗ[BaseField] BaseField, coord φ q ∈ J := by
    let I0 : Ideal (MvPolynomial (Fin 4) GeoField) :=
      { carrier := {q | ∀ φ : GeoField →ₗ[BaseField] BaseField, coord φ q ∈ J}
        zero_mem' := fun φ => by rw [hcoord_zero]; exact Ideal.zero_mem J
        add_mem' := fun hx hy φ => by rw [hcoord_add]; exact Ideal.add_mem J (hx φ) (hy φ)
        smul_mem' := fun r a ha φ => by
          change coordHom φ (r * a) ∈ J
          have hmul : r * a = ∑ k ∈ r.support, MvPolynomial.monomial k (r.coeff k) * a := by
            rw [← Finset.sum_mul, r.support_sum_monomial_coeff]
          rw [hmul, map_sum]
          refine Ideal.sum_mem J fun k _ => ?_
          change coord φ (MvPolynomial.monomial k (r.coeff k) * a) ∈ J
          rw [hcoord_monomial_mul]; exact Ideal.mul_mem_left J _ (ha _) }
    have hle : J.map (MvPolynomial.map ιBG) ≤ I0 := by
      rw [Ideal.map_le_iff_le_comap]; intro a ha φ
      change coord φ (MvPolynomial.map ιBG a) ∈ J
      have h1 : MvPolynomial.map ιBG a = 1 * MvPolynomial.map ιBG a := (one_mul _).symm
      rw [h1, hcoord_mul_map]; exact Ideal.mul_mem_left J _ ha
    exact fun q hq => hle hq
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hmem5 : (∑ x : ι, MvPolynomial.C (g x) * Koala7000.Bezout3Cap.toGeo5 (f4 x)) ∈ ext5 J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hg]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]; exact Submodule.Quotient.mk_smul (ext5 J) (g x) _
  have hmem4 : (∑ x : ι, MvPolynomial.C (g x) * MvPolynomial.map ιBG (f4 x)) ∈ J.map (MvPolynomial.map ιBG) := by
    have hp := (Koala7000.Bezout3Cap.mem_ext5_iff J _).mp hmem5
    rw [map_sum] at hp; convert hp using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul Koala7000.Bezout3Cap.proj54, Koala7000.Bezout3Cap.proj54_toGeo5]
    congr 1; symm
    change Koala7000.Bezout3Cap.proj54 (algebraMap GeoField K1_13_6_2.GeoJets5 (g x)) =
      algebraMap GeoField (MvPolynomial (Fin 4) GeoField) (g x)
    exact AlgHom.commutes Koala7000.Bezout3Cap.proj54 (g x)
  let bG := Module.Basis.ofVectorSpace BaseField GeoField
  intro y; apply bG.repr.injective; ext α; rw [map_zero, Finsupp.zero_apply]
  let φ : GeoField →ₗ[BaseField] BaseField := (Finsupp.lapply α).comp bG.repr.toLinearMap
  have hJ_φ : (∑ x : ι, MvPolynomial.C (φ (g x)) * f4 x) ∈ J := by
    have h1 : coordHom φ (∑ x : ι, MvPolynomial.C (g x) * MvPolynomial.map ιBG (f4 x)) ∈ J :=
      hcoord_mem _ hmem4 φ
    rw [map_sum] at h1; convert h1 using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    change MvPolynomial.C (φ (g x)) * f4 x = coord φ (MvPolynomial.C (g x) * MvPolynomial.map ιBG (f4 x))
    rw [hcoord_mul_map]; congr 1; ext u
    rw [hcoord_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    by_cases hu : 0 = u
    · rw [ite_eq_left hu, ite_eq_left hu]
    · rw [ite_eq_right hu, ite_eq_right hu, map_zero]
  have hq0 : ∑ x : ι, (φ (g x)) • Ideal.Quotient.mk J (f4 x) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hJ_φ
    rw [← hJ_φ, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]; exact (Submodule.Quotient.mk_smul J (φ (g x)) (f4 x)).symm
  exact Fintype.linearIndependent_iff.mp hli4 (fun x => φ (g x)) hq0 y

/-- Generalization of `finrank_le_curveDeg4_var` to ANY element `t : Poly4` with `HasCap4 t D`
and ANY ideal `J : Ideal Poly4` with `DimLE4 J 1` (no primality hypothesis required). -/
theorem finrank_le_curveDeg4_elem (D : Class4) (hD_ch : Chamber4 D.1)
    (t : Poly4) (ht : HasCap4 t D)
    {J : Ideal Poly4} (hdim : DimLE4 J 1)
    {m : ℕ} (b : Fin m → Poly4)
    (hli : ∀ c : Fin m → Polynomial BaseField,
      (∑ j, Polynomial.eval₂ MvPolynomial.C t (c j) * b j) ∈ J → ∀ j, c j = 0) :
    (m : ℚ) ≤ curveDeg4 J D := by
  classical
  let cs : Fin 4 → Class4 := ![D, unitClass4, unitClass4, unitClass4]
  let B : Low48BentCycle.Family := family4 cs
  have h0B : ∀ i : Fin 5, (0 : Fin 5 →₀ ℕ) ∈ B i := zero_mem_family4 cs
  obtain ⟨p, _, hp, _, _⟩ := K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
    (Low48BentCycle.Generator B) (Low48BentCycle.slot B)
    (Low48BentCycle.gradedIdeal B (ext5 J)) (Low48BentCycle.gradedIdeal B (ext5 J))
    (Low48BentCycle.gradedIdeal_homogeneous B (ext5 J))
    (Low48BentCycle.gradedIdeal_homogeneous B (ext5 J)) le_rfl
  obtain ⟨N0, hN0⟩ := hp
  have hdiag (tG : K1_13_6_2_4_1.Grade) (_ : ∀ j, 0 < tG j) (n : ℕ) :=
    Low48BentCycle.diagonal_hilbert B h0B (ext5 J) tG n
  have hdeg_p : p.totalDegree ≤ 1 := by
    by_contra hgt; push Not at hgt
    let d := p.totalDegree
    have hd2 : 2 ≤ d := hgt
    let pd : MvPolynomial (Fin 5) ℚ := MvPolynomial.homogeneousComponent d p
    have hpd_ne : pd ≠ 0 := by
      have hne_s : p.support.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : p.totalDegree = 0 := by rw [MvPolynomial.totalDegree, hemp]; simp
        omega
      obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 5 →₀ ℕ => s.sum (fun _ k => k))
      have hαd : α.sum (fun _ k => k) = d := by rw [Finset.sup'_eq_sup] at hmax; exact hmax.symm
      intro h0
      have hc := congrArg (fun q : MvPolynomial (Fin 5) ℚ => q.coeff α) h0
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (show Finsupp.degree α = d from hαd)] at hc
      exact MvPolynomial.mem_support_iff.mp hα (by simpa using hc)
    have hex_t : ∃ tv : Fin 5 → ℕ, (∀ i, 1 ≤ tv i) ∧ MvPolynomial.eval (fun i => (tv i : ℚ)) pd ≠ 0 := by
      have hgen : ∀ (k : ℕ) (q : MvPolynomial (Fin k) ℚ), q ≠ 0 →
          ∃ tv : Fin k → ℕ, (∀ i, 1 ≤ tv i) ∧ MvPolynomial.eval (fun i => (tv i : ℚ)) q ≠ 0 := by
        intro k
        induction k with
        | zero =>
          intro q hq; refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
          have hqeq : q = MvPolynomial.C (MvPolynomial.eval (fun i => ((Fin.elim0 i : ℕ) : ℚ)) q) := by
            apply MvPolynomial.ext; intro m
            have hm0 : m = 0 := by ext i; exact i.elim0
            subst hm0; rw [MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.eval_eq']
            rw [Finset.sum_eq_single 0 (fun a _ ha0 => (ha0 (by ext i; exact i.elim0)).elim)
              (fun h0 => by simp [MvPolynomial.notMem_support_iff.mp h0])]
            simp
          intro h0; exact hq (by rw [hqeq, h0, map_zero])
        | succ k ih =>
          intro q hq
          let q' : Polynomial (MvPolynomial (Fin k) ℚ) := MvPolynomial.finSuccEquiv ℚ k q
          have hq'_ne : q' ≠ 0 := fun h0 => hq ((MvPolynomial.finSuccEquiv ℚ k).injective (by simpa [q'] using h0))
          have hlc_ne : q'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq'_ne
          obtain ⟨t', ht'1, ht'ne⟩ := ih q'.leadingCoeff hlc_ne
          let u : Polynomial ℚ := q'.map (MvPolynomial.eval (fun i => (t' i : ℚ)))
          have hu_ne : u ≠ 0 := by
            intro h0
            have hc := congrArg (fun f : Polynomial ℚ => f.coeff q'.natDegree) h0
            rw [Polynomial.coeff_zero, Polynomial.coeff_map, Polynomial.coeff_natDegree] at hc
            exact ht'ne hc
          have hex_a : ∃ a : ℕ, 1 ≤ a ∧ u.eval (a : ℚ) ≠ 0 := by
            by_contra! hall
            let S : Finset ℚ := (Finset.range (u.natDegree + 1)).image (fun n => ((n + 1 : ℕ) : ℚ))
            have hS_sub : S ⊆ u.roots.toFinset := fun x hx => by
              obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
              exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hu_ne).mpr (hall (n + 1) (by omega)))
            have hS_card : S.card = u.natDegree + 1 := by
              rw [Finset.card_image_of_injective _ (fun a b h => Nat.succ.inj (by exact_mod_cast h)),
                Finset.card_range]
            have hle := Finset.card_le_card hS_sub
            have hroots := (Multiset.toFinset_card_le u.roots).trans (Polynomial.card_roots' u)
            omega
          obtain ⟨a, ha1, hane⟩ := hex_a
          refine ⟨Fin.cons a t', fun i => Fin.cases ha1 ht'1 i, ?_⟩
          have heval : MvPolynomial.eval (fun i => (((Fin.cons a t' : Fin (k + 1) → ℕ) i : ℕ) : ℚ)) q = u.eval (a : ℚ) := by
            have h1 := MvPolynomial.eval_eq_eval_mv_eval' (s := fun i => (t' i : ℚ)) (y := (a : ℚ)) q
            have hfun : Fin.cons (a : ℚ) (fun i => (t' i : ℚ)) = fun i => (((Fin.cons a t' : Fin (k + 1) → ℕ) i : ℕ) : ℚ) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [← hfun, h1]
          rw [heval]; exact hane
      exact hgen 5 pd hpd_ne
    obtain ⟨tv, htv1, htvne⟩ := hex_t
    let tG : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm tv
    let qn : Polynomial ℚ :=
      ∑ α ∈ p.support, Polynomial.C (p.coeff α * ∏ i : Fin 5, (tv i : ℚ) ^ α i) *
        Polynomial.X ^ (α.sum fun _ k => k)
    have hqn_eval : ∀ n : ℕ, qn.eval (n : ℚ) = p.eval (fun i => ((n * tv i : ℕ) : ℚ)) := fun n => by
      dsimp only [qn]; rw [← Polynomial.coe_evalRingHom, map_sum, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul, mul_pow, Finset.prod_mul_distrib]
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.prod_pow_eq_pow_sum]; ring
    have hqn_coeff_d : qn.coeff d = MvPolynomial.eval (fun i => (tv i : ℚ)) pd := by
      dsimp only [qn, pd]; rw [Polynomial.finsetSum_coeff, MvPolynomial.eval_eq']
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hsup_sub : (MvPolynomial.homogeneousComponent d p).support ⊆ p.support := fun α hα => by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
        split_ifs at hα
        · exact MvPolynomial.mem_support_iff.mpr hα
        · exact (hα rfl).elim
      rw [Finset.sum_subset hsup_sub (fun α _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul])]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.coeff_homogeneousComponent]
      have hdeg_eq : (Finsupp.degree α = d) ↔ (d = α.sum fun _ k => k) := eq_comm
      by_cases hαd : Finsupp.degree α = d
      · rw [ite_eq_left hαd, ite_eq_left (hdeg_eq.mp hαd), mul_one]
      · rw [ite_eq_right hαd, ite_eq_right (mt hdeg_eq.mpr hαd), mul_zero, zero_mul]
    have hqn_deg : d ≤ qn.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hqn_coeff_d]; exact htvne)
    have hqn_eq : qn = MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 J) tG) := by
      apply MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0)
      intro n hn
      have hnt_ge : ∀ i : Fin 5, N0 ≤ (n • tG) i := fun i => by change N0 ≤ n * tv i; have := htv1 i; nlinarith
      rw [hqn_eval n, show p.eval (fun i => ((n * tv i : ℕ) : ℚ)) = p.eval (fun i => (((n • tG) i : ℕ) : ℚ)) from rfl,
        hN0 (n • tG) hnt_ge]
      exact congrArg (Nat.cast (R := ℚ)) (Low48BentCycle.diagonal_hilbert B h0B (ext5 J) tG n)
    have hdiag_dim : (MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 J) tG)).natDegree ≤ 1 := by
      let φ := MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B tG)
      let ψ : (MvPolynomial (Low48BentCycle.diagonalExponents B tG) GeoField ⧸
          Low48BentCycle.diagonalIdeal B (ext5 J) tG) →ₐ[GeoField] (K1_13_6_2.GeoJets5 ⧸ ext5 J) :=
        Ideal.quotientMapₐ (ext5 J) φ le_rfl
      have hψ_inj : Function.Injective ψ := Ideal.quotientMap_injective' (H := le_rfl) le_rfl
      exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective ψ hψ_inj).trans
        (K1_13_6_2_4_2.hilbert_degree_le hdim)
    rw [hqn_eq] at hqn_deg; omega
  have hlin : ∀ tv : Fin 5 → ℚ, p.eval tv = p.coeff 0 + ∑ i : Fin 5, p.coeff (Finsupp.single i 1) * tv i := by
    intro tv; rw [MvPolynomial.eval_eq']
    let Slin : Finset (Fin 5 →₀ ℕ) := insert 0 (Finset.univ.image fun i : Fin 5 => Finsupp.single i 1)
    have hsub : p.support ⊆ Slin := fun α hα => by
      have hle : α.sum (fun _ k => k) ≤ 1 := (MvPolynomial.le_totalDegree hα).trans hdeg_p
      by_cases h0 : α = 0
      · subst h0; exact Finset.mem_insert_self _ _
      · have hex : ∃ i : Fin 5, α i ≠ 0 := by by_contra! hall; exact h0 (Finsupp.ext hall)
        obtain ⟨i, hi⟩ := hex
        have hsum_eq : ∑ j : Fin 5, α j ≤ 1 := by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
        have hsingle : α = Finsupp.single i 1 := by
          ext j; by_cases hij : j = i
          · subst hij; have := Finset.single_le_sum (f := fun k => α k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j); simp; omega
          · have hpair := Finset.sum_le_sum_of_subset (f := fun k => α k) (Finset.subset_univ {i, j})
            rw [Finset.sum_pair (Ne.symm hij)] at hpair; simp [Ne.symm hij]; omega
        rw [hsingle]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [Finset.sum_subset hsub (fun α _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul])]
    have h0not : (0 : Fin 5 →₀ ℕ) ∉ Finset.univ.image (fun i : Fin 5 => Finsupp.single i 1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi; have := congrArg (fun s : Fin 5 →₀ ℕ => s i) hi; simp at this
    rw [Finset.sum_insert h0not]
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    congr 1
    rw [Finset.sum_image (fun i _ j _ heq => by
      by_contra hne; have := congrArg (fun s : Fin 5 →₀ ℕ => s i) heq; simp [hne] at this)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun h => (h (Finset.mem_univ i)).elim)]
    simp
  have hcur_eq : curveDeg4 J D = p.coeff (Finsupp.single 0 1) / 2 := by
    have hm0 := Low48BentCycle.mixedDegree_eq B (ext5 J) {0} ⟨N0, hN0⟩ hdiag
    have hsq : K1_13_6_2_4_1.squarefree ({0} : Finset (Fin 5)) = Finsupp.single 0 1 := by
      ext j; fin_cases j <;> simp [K1_13_6_2_4_1.squarefree, K1_13_6_2_4_1.unitGrade]
    rw [hsq, Finset.card_singleton, pow_one] at hm0
    have himg : ({0} : Finset (Fin 4)).image Fin.castSucc = ({0} : Finset (Fin 5)) := by decide
    change Low48BentCycle.mixedDegree B (ext5 J) (({0} : Finset (Fin 4)).image Fin.castSucc) = _
    rw [himg, hm0]
  let r : ℕ := Finset.univ.sup (fun j : Fin m => (b j).totalDegree)
  let N1 : ℕ := max (max N0 r) 1
  have hbound : ∀ N : ℕ, max N0 1 ≤ N →
      ((m * (2 * N + 1) : ℕ) : ℚ) ≤
        p.coeff 0 + p.coeff (Finsupp.single 0 1) * (N : ℚ) +
        (∑ i ∈ (Finset.univ.erase (0 : Fin 5)), p.coeff (Finsupp.single i 1) * (N1 : ℚ)) := by
    intro N hN
    let tG : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm (fun i => if i = 0 then N else N1)
    have ht_apply : ∀ i : Fin 5, tG i = if i = 0 then N else N1 := fun _ => rfl
    have ht_ge : ∀ i : Fin 5, N0 ≤ tG i := fun i => by rw [ht_apply]; split_ifs <;> omega
    have hfin_eq : (Module.finrank GeoField
        ((MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)).map
          (Ideal.Quotient.mkₐ GeoField (ext5 J)).toLinearMap) : ℚ) =
        p.coeff 0 + p.coeff (Finsupp.single 0 1) * (N : ℚ) +
        (∑ i ∈ (Finset.univ.erase (0 : Fin 5)), p.coeff (Finsupp.single i 1) * (N1 : ℚ)) := by
      have h1 := Low48BentCycle.diagonal_hilbert B h0B (ext5 J) tG 1
      rw [one_smul] at h1
      have haff := K1_13_6_2_4_1_2.quotient_image_finrank
        (MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B tG) GeoField 1)
        (Low48BentCycle.diagonalIdeal B (ext5 J) tG) (ext5 J)
        (MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B tG))
        le_rfl (fun _ _ h => h)
      have hzero_diag : (0 : (Fin 5 →₀ ℕ)) ∈ Low48BentCycle.diagonalExponents B tG :=
        ⟨fun _ _ => 0, fun i _ => h0B i, by simp⟩
      have himg' : (MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B tG) GeoField 1).map
          (MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B tG)).toLinearMap =
          MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG) := by
        simpa only [one_smul] using K1_13_6_2_4_1_2.affine_image (Low48BentCycle.diagonalExponents B tG) hzero_diag 1
      have hq : K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B) (Low48BentCycle.gradedIdeal B (ext5 J)) tG =
          Module.finrank GeoField
            ((MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)).map
              (Ideal.Quotient.mkₐ GeoField (ext5 J)).toLinearMap) := by
        rw [h1]
        change Module.finrank GeoField
            ((MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B tG) GeoField 1).map
              (Ideal.Quotient.mkₐ GeoField (Low48BentCycle.diagonalIdeal B (ext5 J) tG)).toLinearMap) = _
        rw [haff, himg']
      have hN0t : MvPolynomial.eval (fun j => (tG j : ℚ)) p =
          (K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B) (Low48BentCycle.gradedIdeal B (ext5 J)) tG : ℚ) :=
        hN0 tG ht_ge
      rw [← hq, ← hN0t, hlin, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
      have ht0 : (tG 0 : ℚ) = (N : ℚ) := by simp [ht_apply]
      rw [ht0, ← add_assoc]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => by
        simp [ht_apply, (Finset.mem_erase.mp hi).1])
    rw [← hfin_eq]
    norm_cast
    let ι := Fin m × Fin (2 * N + 1)
    let f4 : ι → Poly4 := fun x => t ^ (x.2 : ℕ) * b x.1
    have hsupp : ∀ x : ι, Koala7000.Bezout3Cap.toGeo5 (f4 x) ∈
        MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG) := by
      intro ⟨j, k⟩
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro s hs
      have hmul_cap : HasCap4 (f4 (j, k)) (addClass4 (scaleClass4 (2 * N) D) (scaleClass4 r unitClass4)) := by
        refine hasCap4_mul ?_ ?_
        · have hpow : HasCap4 (t ^ (k : ℕ)) (scaleClass4 (k : ℕ) D) := hasCap4_pow ht k
          have hk_le : (k : ℕ) ≤ 2 * N := Nat.lt_succ_iff.mp k.2
          exact hasCap4_mono
            ⟨⟨Nat.mul_le_mul_right _ hk_le, Nat.mul_le_mul_right _ hk_le,
              Nat.mul_le_mul_right _ hk_le, Nat.mul_le_mul_right _ hk_le⟩,
              Nat.mul_le_mul_right _ hk_le⟩ hpow
        · intro u hu
          have htd : u.sum (fun _ e => e) ≤ r :=
            (MvPolynomial.le_totalDegree hu).trans (Finset.le_sup (f := fun i => (b i).totalDegree) (Finset.mem_univ j))
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at htd
          simp only [Support4Cap, Set.mem_ofPred_eq, scaleClass4, scaleCap4, unitClass4, unitCap4, mul_one]; omega
      have hto : Koala7000.Bezout3Cap.toGeo5 (f4 (j, k)) = MvPolynomial.rename Fin.castSucc
          (MvPolynomial.map (algebraMap BaseField GeoField) (f4 (j, k))) := by
        unfold Koala7000.Bezout3Cap.toGeo5
        induction (f4 (j, k)) using MvPolynomial.induction_on with
        | C c => simp
        | add a1 a2 ha1 ha2 => rw [map_add, map_add, map_add, ha1, ha2]
        | mul_X a1 i ha1 => rw [map_mul, map_mul, map_mul, ha1]; simp
      rw [hto, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      have hu4 : u ∈ (f4 (j, k)).support := MvPolynomial.support_map_subset _ _ hu
      have hu_mem : Koala7000.Bezout3Cap.emb45Exp u ∈
          Support4Cap5 (addClass4 (scaleClass4 (2 * N) D) (scaleClass4 r unitClass4)) := by
        rw [support4Cap5_eq_image]; exact ⟨u, hmul_cap u hu4, rfl⟩
      rw [← support4Cap5_add (chamber4_scale hD_ch (2 * N)) (chamber4_scale chamber4_unit r)] at hu_mem
      obtain ⟨s0, hs0, s1, hs1, hseq⟩ := Set.mem_add.mp hu_mem
      have hs0' : s0 ∈ N • B 0 := by
        have hB0 : B 0 = Support4Cap5 (scaleClass4 2 D) := rfl
        rw [hB0, support4Cap5_nsmul (c := scaleClass4 2 D) (chamber4_scale hD_ch 2)]
        have hsc : scaleClass4 N (scaleClass4 2 D) = scaleClass4 (2 * N) D := by
          simp only [scaleClass4, scaleCap4]; ext <;> ring
        simpa [hsc] using hs0
      have hs1' : s1 ∈ N1 • B 1 := by
        have hB1 : B 1 = Support4Cap5 (scaleClass4 2 unitClass4) := rfl
        rw [hB1, support4Cap5_nsmul (c := scaleClass4 2 unitClass4) (chamber4_scale chamber4_unit 2)]
        have hle : leClass4 (scaleClass4 r unitClass4) (scaleClass4 N1 (scaleClass4 2 unitClass4)) := by
          simp only [leClass4, leCap4, scaleClass4, scaleCap4, unitClass4, unitCap4]
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
        exact support4Cap5_mono hle hs1
      have hmem_nsmul : ∀ (q : ℕ) (S : Set (Fin 5 →₀ ℕ)) (w : (Fin 5 →₀ ℕ)),
          w ∈ q • S → ∃ g : Fin q → (Fin 5 →₀ ℕ), (∀ a, g a ∈ S) ∧ ∑ a : Fin q, g a = w := by
        intro q S
        induction q with
        | zero => intro w hw; simp at hw; exact ⟨Fin.elim0, fun a => a.elim0, by simp [hw]⟩
        | succ q ih =>
          intro w hw; rw [succ_nsmul] at hw
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Set.mem_add.mp hw
          obtain ⟨g, hg, hsum⟩ := ih w1 hw1
          refine ⟨Fin.snoc g w2, fun a => Fin.lastCases (by simpa [Fin.snoc_last] using hw2)
            (fun j => by simpa [Fin.snoc_castSucc] using hg j) a, ?_⟩
          rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, hsum]
      obtain ⟨g0, hg0, hsum0⟩ := hmem_nsmul N (B 0) s0 hs0'
      obtain ⟨g1, hg1, hsum1⟩ := hmem_nsmul N1 (B 1) s1 hs1'
      change Koala7000.Bezout3Cap.emb45Exp u ∈ Low48BentCycle.diagonalExponents B tG
      rw [hseq.symm]
      refine ⟨fun i =>
          if h0 : i = 0 then (fun a => g0 (a.cast (by simp [tG, h0])))
          else if h1 : i = 1 then (fun a => g1 (a.cast (by simp [tG, h1])))
          else fun _ => 0, ?_, ?_⟩
      · intro i a; dsimp only
        by_cases h0 : i = 0
        · rw [dif_pos h0]; subst h0; exact hg0 _
        · rw [dif_neg h0]
          by_cases h1 : i = 1
          · rw [dif_pos h1]; subst h1; exact hg1 _
          · rw [dif_neg h1]; exact h0B i
      · rw [Fin.sum_univ_five]
        have hs0_eq : (∑ a : Fin (tG 0), g0 (a.cast (by simp [tG]))) = s0 := by
          have : tG 0 = N := by simp [tG]
          rw [← hsum0]
          exact Finset.sum_bij (fun a _ => a.cast this) (fun _ _ => Finset.mem_univ _)
            (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨b.cast this.symm, Finset.mem_univ _, by ext; simp⟩) (fun _ _ => rfl)
        have hs1_eq : (∑ a : Fin (tG 1), g1 (a.cast (by simp [tG]))) = s1 := by
          have : tG 1 = N1 := by simp [tG]
          rw [← hsum1]
          exact Finset.sum_bij (fun a _ => a.cast this) (fun _ _ => Finset.mem_univ _)
            (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨b.cast this.symm, Finset.mem_univ _, by ext; simp⟩) (fun _ _ => rfl)
        simp [hs0_eq, hs1_eq]
    have hli4 : LinearIndependent BaseField (fun x : ι => Ideal.Quotient.mk J (f4 x)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmemJ : (∑ x : ι, MvPolynomial.C (g x) * f4 x) ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hg]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← MvPolynomial.smul_eq_C_mul]; exact Submodule.Quotient.mk_smul J (g x) (f4 x)
      let c : Fin m → Polynomial BaseField :=
        fun j => ∑ k : Fin (2 * N + 1), Polynomial.monomial (k : ℕ) (g (j, k))
      have hsum_eq : ∑ j : Fin m, Polynomial.eval₂ MvPolynomial.C t (c j) * b j =
          ∑ x : ι, MvPolynomial.C (g x) * f4 x := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c]
        rw [← Polynomial.coe_eval₂RingHom, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_assoc]
      have hc0 := hli c (hsum_eq.symm ▸ hmemJ)
      intro ⟨j, k⟩
      have hck := congrArg (fun q : Polynomial BaseField => q.coeff (k : ℕ)) (hc0 j)
      rw [Polynomial.coeff_zero] at hck; dsimp only [c] at hck
      rw [Polynomial.finsetSum_coeff] at hck
      have hterm : ∀ l : Fin (2 * N + 1), (Polynomial.monomial (l : ℕ) (g (j, l))).coeff (k : ℕ) =
          if l = k then g (j, l) else 0 := by
        intro l; rw [Polynomial.coeff_monomial_apply]
        by_cases hlk : l = k
        · subst hlk; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hlk, ite_eq_right (fun h => hlk (Fin.ext h))]
      rw [Finset.sum_congr rfl (fun l _ => hterm l),
        Finset.sum_eq_single k (fun l _ hne => ite_eq_right hne) (fun h => (h (Finset.mem_univ k)).elim),
        ite_eq_left rfl] at hck
      exact hck
    -- Transfer `BaseField`-linear independence mod `J` to `GeoField`-linear independence mod `ext5 J`!
    let sub := (MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)).map
      (Ideal.Quotient.mkₐ GeoField (ext5 J)).toLinearMap
    have hfin_sub : Module.Finite GeoField sub := by
      have : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)) :=
        Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField _)
      exact Module.Finite.map _ _
    let v : ι → sub := fun x => ⟨Ideal.Quotient.mk (ext5 J) (Koala7000.Bezout3Cap.toGeo5 (f4 x)),
      ⟨Koala7000.Bezout3Cap.toGeo5 (f4 x), hsupp x, rfl⟩⟩
    have hv_li : LinearIndependent GeoField v :=
      LinearIndependent.of_comp sub.subtype (linearIndependent_ext5_of_baseField f4 hli4)
    have hcard := hv_li.fintype_card_le_finrank
    simpa [ι, Fintype.card_prod, Fintype.card_fin] using hcard
  -- Compare `2 * m * N + m ≤ p.coeff 0 + 2 * curveDeg4 J D * N + const` as `N → ∞`:
  by_contra hlt; push Not at hlt
  let C0 : ℚ := p.coeff 0 + ∑ i ∈ (Finset.univ.erase (0 : Fin 5)), p.coeff (Finsupp.single i 1) * (N1 : ℚ)
  have hdiff_pos : (0 : ℚ) < 2 * ((m : ℚ) - curveDeg4 J D) := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (N0 : ℚ) 1) (C0 / (2 * ((m : ℚ) - curveDeg4 J D))))
  have hN_ge : max N0 1 ≤ N := by
    have h1 : (max N0 1 : ℚ) < (N : ℚ) := lt_of_le_of_lt (by push_cast; exact le_max_left _ _) hN
    exact le_of_lt (by exact_mod_cast h1)
  have hN_gt : C0 / (2 * ((m : ℚ) - curveDeg4 J D)) < (N : ℚ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hb := hbound N hN_ge
  rw [show p.coeff (Finsupp.single 0 1) = 2 * curveDeg4 J D by linarith] at hb
  have hC0_lt : C0 < (N : ℚ) * (2 * ((m : ℚ) - curveDeg4 J D)) := (div_lt_iff₀ hdiff_pos).mp hN_gt
  push_cast at hb
  nlinarith

/-- 2D degree bound: for ANY 2D ideal `S` (`DimLE4 S 2`) and ANY element `t0 : Poly4` with
`HasCap4 t0 D`, any `m` elements `b : Fin m → Poly4` linearly independent over `K_X[t0, z]` mod `S`
satisfy `(m : ℚ) ≤ mixedDeg4 ![D, UClass4, unitClass4, unitClass4] S {0, 1}`. -/
theorem finrank_le_mixedDeg4_2D (D : Class4) (hD_ch : Chamber4 D.1)
    (t0 : Poly4) (ht0 : HasCap4 t0 D)
    {S : Ideal Poly4} (hdim : DimLE4 S 2)
    {m : ℕ} (b : Fin m → Poly4)
    (hli : ∀ c : Fin m → MvPolynomial (Fin 2) BaseField,
      (∑ j, MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] (c j) * b j) ∈ S →
      ∀ j, c j = 0) :
    (m : ℚ) ≤ mixedDeg4 ![D, UClass4, unitClass4, unitClass4] S {0, 1} := by
  classical
  let cs : Fin 4 → Class4 := ![D, UClass4, unitClass4, unitClass4]
  let B : Low48BentCycle.Family := family4 cs
  have h0B : ∀ i : Fin 5, (0 : Fin 5 →₀ ℕ) ∈ B i := zero_mem_family4 cs
  obtain ⟨p, _, hp, _, _⟩ := K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
    (Low48BentCycle.Generator B) (Low48BentCycle.slot B)
    (Low48BentCycle.gradedIdeal B (ext5 S)) (Low48BentCycle.gradedIdeal B (ext5 S))
    (Low48BentCycle.gradedIdeal_homogeneous B (ext5 S))
    (Low48BentCycle.gradedIdeal_homogeneous B (ext5 S)) le_rfl
  obtain ⟨N0, hN0⟩ := hp
  have hdiag (tG : K1_13_6_2_4_1.Grade) (_ : ∀ j, 0 < tG j) (n : ℕ) :=
    Low48BentCycle.diagonal_hilbert B h0B (ext5 S) tG n
  -- Step 1: `p.totalDegree ≤ 2` from `DimLE4 S 2`.
  have hdeg_p : p.totalDegree ≤ 2 := by
    by_contra hgt; push Not at hgt
    let d := p.totalDegree
    have hd3 : 3 ≤ d := hgt
    let pd : MvPolynomial (Fin 5) ℚ := MvPolynomial.homogeneousComponent d p
    have hpd_ne : pd ≠ 0 := by
      have hne_s : p.support.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : p.totalDegree = 0 := by rw [MvPolynomial.totalDegree, hemp]; simp
        omega
      obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 5 →₀ ℕ => s.sum (fun _ k => k))
      have hαd : α.sum (fun _ k => k) = d := by rw [Finset.sup'_eq_sup] at hmax; exact hmax.symm
      intro h0
      have hc := congrArg (fun q : MvPolynomial (Fin 5) ℚ => q.coeff α) h0
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (show Finsupp.degree α = d from hαd)] at hc
      exact MvPolynomial.mem_support_iff.mp hα (by simpa using hc)
    have hex_t : ∃ tv : Fin 5 → ℕ, (∀ i, 1 ≤ tv i) ∧ MvPolynomial.eval (fun i => (tv i : ℚ)) pd ≠ 0 := by
      have hgen : ∀ (k : ℕ) (q : MvPolynomial (Fin k) ℚ), q ≠ 0 →
          ∃ tv : Fin k → ℕ, (∀ i, 1 ≤ tv i) ∧ MvPolynomial.eval (fun i => (tv i : ℚ)) q ≠ 0 := by
        intro k
        induction k with
        | zero =>
          intro q hq; refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
          have hqeq : q = MvPolynomial.C (MvPolynomial.eval (fun i => ((Fin.elim0 i : ℕ) : ℚ)) q) := by
            apply MvPolynomial.ext; intro m
            have hm0 : m = 0 := by ext i; exact i.elim0
            subst hm0; rw [MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.eval_eq']
            rw [Finset.sum_eq_single 0 (fun a _ ha0 => (ha0 (by ext i; exact i.elim0)).elim)
              (fun h0 => by simp [MvPolynomial.notMem_support_iff.mp h0])]
            simp
          intro h0; exact hq (by rw [hqeq, h0, map_zero])
        | succ k ih =>
          intro q hq
          let q' : Polynomial (MvPolynomial (Fin k) ℚ) := MvPolynomial.finSuccEquiv ℚ k q
          have hq'_ne : q' ≠ 0 := fun h0 => hq ((MvPolynomial.finSuccEquiv ℚ k).injective (by simpa [q'] using h0))
          obtain ⟨t', ht'1, ht'ne⟩ := ih q'.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq'_ne)
          let u : Polynomial ℚ := q'.map (MvPolynomial.eval (fun i => (t' i : ℚ)))
          have hu_ne : u ≠ 0 := by
            intro h0
            have hc := congrArg (fun f : Polynomial ℚ => f.coeff q'.natDegree) h0
            rw [Polynomial.coeff_zero, Polynomial.coeff_map, Polynomial.coeff_natDegree] at hc
            exact ht'ne hc
          have hex_a : ∃ a : ℕ, 1 ≤ a ∧ u.eval (a : ℚ) ≠ 0 := by
            by_contra! hall
            let S0 : Finset ℚ := (Finset.range (u.natDegree + 1)).image (fun n => ((n + 1 : ℕ) : ℚ))
            have hS_sub : S0 ⊆ u.roots.toFinset := fun x hx => by
              obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
              exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hu_ne).mpr (hall (n + 1) (by omega)))
            have hS_card : S0.card = u.natDegree + 1 := by
              rw [Finset.card_image_of_injective _ (fun a b h => Nat.succ.inj (by exact_mod_cast h)),
                Finset.card_range]
            have hle := Finset.card_le_card hS_sub
            have hroots := (Multiset.toFinset_card_le u.roots).trans (Polynomial.card_roots' u)
            omega
          obtain ⟨a, ha1, hane⟩ := hex_a
          refine ⟨Fin.cons a t', fun i => Fin.cases ha1 ht'1 i, ?_⟩
          have heval : MvPolynomial.eval (fun i => (((Fin.cons a t' : Fin (k + 1) → ℕ) i : ℕ) : ℚ)) q = u.eval (a : ℚ) := by
            have h1 := MvPolynomial.eval_eq_eval_mv_eval' (s := fun i => (t' i : ℚ)) (y := (a : ℚ)) q
            have hfun : Fin.cons (a : ℚ) (fun i => (t' i : ℚ)) = fun i => (((Fin.cons a t' : Fin (k + 1) → ℕ) i : ℕ) : ℚ) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [← hfun, h1]
          rw [heval]; exact hane
      exact hgen 5 pd hpd_ne
    obtain ⟨tv, htv1, htvne⟩ := hex_t
    let tG : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm tv
    let qn : Polynomial ℚ :=
      ∑ α ∈ p.support, Polynomial.C (p.coeff α * ∏ i : Fin 5, (tv i : ℚ) ^ α i) *
        Polynomial.X ^ (α.sum fun _ k => k)
    have hqn_eval : ∀ n : ℕ, qn.eval (n : ℚ) = p.eval (fun i => ((n * tv i : ℕ) : ℚ)) := fun n => by
      dsimp only [qn]; rw [← Polynomial.coe_evalRingHom, map_sum, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul, mul_pow, Finset.prod_mul_distrib]
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.prod_pow_eq_pow_sum]; ring
    have hqn_coeff_d : qn.coeff d = MvPolynomial.eval (fun i => (tv i : ℚ)) pd := by
      dsimp only [qn, pd]; rw [Polynomial.finsetSum_coeff, MvPolynomial.eval_eq']
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hsup_sub : (MvPolynomial.homogeneousComponent d p).support ⊆ p.support := fun α hα => by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
        split_ifs at hα
        · exact MvPolynomial.mem_support_iff.mpr hα
        · exact (hα rfl).elim
      rw [Finset.sum_subset hsup_sub (fun α _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul])]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.coeff_homogeneousComponent]
      have hdeg_eq : (Finsupp.degree α = d) ↔ (d = α.sum fun _ k => k) := eq_comm
      by_cases hαd : Finsupp.degree α = d
      · rw [ite_eq_left hαd, ite_eq_left (hdeg_eq.mp hαd), mul_one]
      · rw [ite_eq_right hαd, ite_eq_right (mt hdeg_eq.mpr hαd), mul_zero, zero_mul]
    have hqn_deg : d ≤ qn.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hqn_coeff_d]; exact htvne)
    have hqn_eq : qn = MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 S) tG) := by
      apply MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0)
      intro n hn
      have hnt_ge : ∀ i : Fin 5, N0 ≤ (n • tG) i := fun i => by change N0 ≤ n * tv i; have := htv1 i; nlinarith
      rw [hqn_eval n, show p.eval (fun i => ((n * tv i : ℕ) : ℚ)) = p.eval (fun i => (((n • tG) i : ℕ) : ℚ)) from rfl,
        hN0 (n • tG) hnt_ge]
      exact congrArg (Nat.cast (R := ℚ)) (Low48BentCycle.diagonal_hilbert B h0B (ext5 S) tG n)
    have hdiag_dim : (MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 S) tG)).natDegree ≤ 2 := by
      let φ := MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B tG)
      let ψ : (MvPolynomial (Low48BentCycle.diagonalExponents B tG) GeoField ⧸
          Low48BentCycle.diagonalIdeal B (ext5 S) tG) →ₐ[GeoField] (K1_13_6_2.GeoJets5 ⧸ ext5 S) :=
        Ideal.quotientMapₐ (ext5 S) φ le_rfl
      have hψ_inj : Function.Injective ψ := Ideal.quotientMap_injective' (H := le_rfl) le_rfl
      exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective ψ hψ_inj).trans
        (K1_13_6_2_4_2.hilbert_degree_le hdim)
    rw [hqn_eq] at hqn_deg; omega
  -- Helper identifying `p.eval tG` with the `GeoField`-finrank of the `diagonalExponents` image in `GeoJets5 / ext5 S`:
  have hfin_eval : ∀ tG : K1_13_6_2_4_1.Grade, (∀ i, N0 ≤ tG i) →
      (Module.finrank GeoField
        ((MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)).map
          (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap) : ℚ) =
      p.eval (fun i => (tG i : ℚ)) := by
    intro tG htG
    have h1 := Low48BentCycle.diagonal_hilbert B h0B (ext5 S) tG 1
    rw [one_smul] at h1
    have haff := K1_13_6_2_4_1_2.quotient_image_finrank
      (MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B tG) GeoField 1)
      (Low48BentCycle.diagonalIdeal B (ext5 S) tG) (ext5 S)
      (MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B tG))
      le_rfl (fun _ _ h => h)
    have hzero_diag : (0 : (Fin 5 →₀ ℕ)) ∈ Low48BentCycle.diagonalExponents B tG :=
      ⟨fun _ _ => 0, fun i _ => h0B i, by simp⟩
    have himg' : (MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B tG) GeoField 1).map
        (MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B tG)).toLinearMap =
        MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG) := by
      simpa only [one_smul] using K1_13_6_2_4_1_2.affine_image (Low48BentCycle.diagonalExponents B tG) hzero_diag 1
    have hq : K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B) (Low48BentCycle.gradedIdeal B (ext5 S)) tG =
        Module.finrank GeoField
          ((MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)).map
            (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap) := by
      rw [h1]
      change Module.finrank GeoField
          ((MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B tG) GeoField 1).map
            (Ideal.Quotient.mkₐ GeoField (Low48BentCycle.diagonalIdeal B (ext5 S) tG)).toLinearMap) = _
      rw [haff, himg']
    have hN0t : MvPolynomial.eval (fun j => (tG j : ℚ)) p =
        (K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B) (Low48BentCycle.gradedIdeal B (ext5 S)) tG : ℚ) :=
      hN0 tG htG
    rw [← hq, ← hN0t]
  -- Step 2: `p.coeff (Finsupp.single 1 2) ≤ 0` because slot 1 is `UClass` (only `X 3` grows with `t 1`)!
  have hc11_le : p.coeff (Finsupp.single 1 2) ≤ 0 := by
    let N1 : ℕ := max N0 1
    let Mjet : ℕ := 2 * N1 * D.1.1 + 4 * N1
    let Mz : ℕ := 2 * N1 * D.2 + 4 * N1
    have hlin_ub : ∀ N : ℕ, N1 ≤ N →
        p.eval (fun i => if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ≤
          (((Mjet + 1) ^ 3 * (2 * N + Mz + 1) : ℕ) : ℚ) := by
      intro N hN
      let tG : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm (fun i => if i = 1 then N else N1)
      have ht_eq : (fun i : Fin 5 => (tG i : ℚ)) = fun i => if i = 1 then (N : ℚ) else (N1 : ℚ) := by
        ext i; change ((if i = 1 then N else N1 : ℕ) : ℚ) = _; split_ifs <;> rfl
      rw [← ht_eq, ← hfin_eval tG (fun i => by change N0 ≤ if i = 1 then N else N1; split_ifs <;> omega)]
      norm_cast
      -- Every monomial `u ∈ diagonalExponents B tG` with `u 4 = 0` has `u 0, u 1, u 2 ≤ Mjet` and `u 3 ≤ 2 * N + Mz`!
      -- And any monomial with `u 4 > 0` lies in `Ideal.span {X 4} ≤ ext5 S`, hence maps to `0`!
      let box : Finset (Fin 5 →₀ ℕ) :=
        ((Finset.range (Mjet + 1) ×ˢ Finset.range (Mjet + 1) ×ˢ Finset.range (Mjet + 1)) ×ˢ
          Finset.range (2 * N + Mz + 1)).image
          (fun x => Finsupp.single (0 : Fin 5) x.1.1 + Finsupp.single 1 x.1.2.1 +
            Finsupp.single 2 x.1.2.2 + Finsupp.single 3 x.2)
      let sub := (MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)).map
        (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap
      have hsub_le : sub ≤ Submodule.span GeoField
          (box.image (fun u => Ideal.Quotient.mk (ext5 S) (MvPolynomial.monomial u (1 : GeoField))) :
            Set (K1_13_6_2.GeoJets5 ⧸ ext5 S)) := by
        rintro _ ⟨f, hf, rfl⟩
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff] at hf
        change Ideal.Quotient.mk (ext5 S) f ∈ _
        rw [f.as_sum, map_sum]
        refine Submodule.sum_mem _ fun u hu => ?_
        by_cases hu4 : u 4 = 0
        · have hu_diag : u ∈ Low48BentCycle.diagonalExponents B tG := hf hu
          obtain ⟨g, hg, hsum⟩ := hu_diag
          have hu_le : u 0 ≤ Mjet ∧ u 1 ≤ Mjet ∧ u 2 ≤ Mjet ∧ u 3 ≤ 2 * N + Mz := by
            have hb0 : ∀ a : Fin (tG 0), (g 0 a) 0 + (g 0 a) 1 + (g 0 a) 2 ≤ 2 * D.1.1 ∧ (g 0 a) 3 ≤ 2 * D.2 := fun a => by
              have hga : g 0 a ∈ Support4Cap5 (scaleClass4 2 D) := hg 0 a
              simp only [Support4Cap5, scaleClass4, scaleCap4, Set.mem_ofPred_eq] at hga
              exact ⟨by omega, by omega⟩
            have hb1 : ∀ a : Fin (tG 1), (g 1 a) 0 + (g 1 a) 1 + (g 1 a) 2 ≤ 0 ∧ (g 1 a) 3 ≤ 2 := fun a => by
              have hga : g 1 a ∈ Support4Cap5 (scaleClass4 2 UClass4) := hg 1 a
              simp only [Support4Cap5, scaleClass4, scaleCap4, UClass4, zeroCap4, Set.mem_ofPred_eq] at hga
              exact ⟨by omega, by omega⟩
            have hb2 : ∀ a : Fin (tG 2), (g 2 a) 0 + (g 2 a) 1 + (g 2 a) 2 ≤ 2 ∧ (g 2 a) 3 ≤ 2 := fun a => by
              have hga : g 2 a ∈ Support4Cap5 (scaleClass4 2 unitClass4) := hg 2 a
              simp only [Support4Cap5, scaleClass4, scaleCap4, unitClass4, unitCap4, Set.mem_ofPred_eq] at hga
              exact ⟨by omega, by omega⟩
            have hb3 : ∀ a : Fin (tG 3), (g 3 a) 0 + (g 3 a) 1 + (g 3 a) 2 ≤ 2 ∧ (g 3 a) 3 ≤ 2 := fun a => by
              have hga : g 3 a ∈ Support4Cap5 (scaleClass4 2 unitClass4) := hg 3 a
              simp only [Support4Cap5, scaleClass4, scaleCap4, unitClass4, unitCap4, Set.mem_ofPred_eq] at hga
              exact ⟨by omega, by omega⟩
            have hb4 : ∀ a : Fin (tG 4), (g 4 a) 0 + (g 4 a) 1 + (g 4 a) 2 ≤ 0 ∧ (g 4 a) 3 ≤ 0 := fun a => by
              have hga : g 4 a ∈ Koala7000.Bezout3Cap.lastSlotSet := hg 4 a
              rcases hga with h0 | h1
              · simp [h0]
              · rw [Set.mem_singleton_iff] at h1; rw [h1]; simp
            have htG0 : tG 0 = N1 := rfl
            have htG1 : tG 1 = N := rfl
            have htG2 : tG 2 = N1 := rfl
            have htG3 : tG 3 = N1 := rfl
            have hsum_jet : u 0 + u 1 + u 2 ≤ Mjet := by
              rw [hsum]
              simp only [Fin.sum_univ_five, Finsupp.add_apply, finsupp_sum_apply]
              have s0 : ∑ a : Fin (tG 0), (g 0 a 0 + g 0 a 1 + g 0 a 2) ≤ N1 * (2 * D.1.1) := by
                calc _ ≤ ∑ _a : Fin (tG 0), (2 * D.1.1) := Finset.sum_le_sum fun a _ => (hb0 a).1
                  _ = N1 * (2 * D.1.1) := by simp [htG0]
              have s1 : ∑ a : Fin (tG 1), (g 1 a 0 + g 1 a 1 + g 1 a 2) ≤ 0 := by
                calc _ ≤ ∑ _a : Fin (tG 1), 0 := Finset.sum_le_sum fun a _ => (hb1 a).1
                  _ = 0 := by simp
              have s2 : ∑ a : Fin (tG 2), (g 2 a 0 + g 2 a 1 + g 2 a 2) ≤ N1 * 2 := by
                calc _ ≤ ∑ _a : Fin (tG 2), 2 := Finset.sum_le_sum fun a _ => (hb2 a).1
                  _ = N1 * 2 := by simp [htG2]
              have s3 : ∑ a : Fin (tG 3), (g 3 a 0 + g 3 a 1 + g 3 a 2) ≤ N1 * 2 := by
                calc _ ≤ ∑ _a : Fin (tG 3), 2 := Finset.sum_le_sum fun a _ => (hb3 a).1
                  _ = N1 * 2 := by simp [htG3]
              have s4 : ∑ a : Fin (tG 4), (g 4 a 0 + g 4 a 1 + g 4 a 2) ≤ 0 := by
                calc _ ≤ ∑ _a : Fin (tG 4), 0 := Finset.sum_le_sum fun a _ => (hb4 a).1
                  _ = 0 := by simp
              simp only [Finset.sum_add_distrib] at s0 s1 s2 s3 s4
              have hmul1 : N1 * (2 * D.1.1) = (2 * N1) * D.1.1 := by ring
              dsimp only [Mjet]; omega
            have hsum_3 : u 3 ≤ 2 * N + Mz := by
              rw [hsum]
              simp only [Fin.sum_univ_five, Finsupp.add_apply, finsupp_sum_apply]
              have s0 : ∑ a : Fin (tG 0), g 0 a 3 ≤ N1 * (2 * D.2) := by
                calc _ ≤ ∑ _a : Fin (tG 0), (2 * D.2) := Finset.sum_le_sum fun a _ => (hb0 a).2
                  _ = N1 * (2 * D.2) := by simp [htG0]
              have s1 : ∑ a : Fin (tG 1), g 1 a 3 ≤ N * 2 := by
                calc _ ≤ ∑ _a : Fin (tG 1), 2 := Finset.sum_le_sum fun a _ => (hb1 a).2
                  _ = N * 2 := by simp [htG1]
              have s2 : ∑ a : Fin (tG 2), g 2 a 3 ≤ N1 * 2 := by
                calc _ ≤ ∑ _a : Fin (tG 2), 2 := Finset.sum_le_sum fun a _ => (hb2 a).2
                  _ = N1 * 2 := by simp [htG2]
              have s3 : ∑ a : Fin (tG 3), g 3 a 3 ≤ N1 * 2 := by
                calc _ ≤ ∑ _a : Fin (tG 3), 2 := Finset.sum_le_sum fun a _ => (hb3 a).2
                  _ = N1 * 2 := by simp [htG3]
              have s4 : ∑ a : Fin (tG 4), g 4 a 3 ≤ 0 := by
                calc _ ≤ ∑ _a : Fin (tG 4), 0 := Finset.sum_le_sum fun a _ => (hb4 a).2
                  _ = 0 := by simp
              have hmul2 : N1 * (2 * D.2) = (2 * N1) * D.2 := by ring
              dsimp only [Mz]; omega
            exact ⟨by omega, by omega, by omega, hsum_3⟩
          have hu_box : u ∈ box := by
            rw [Finset.mem_image]
            refine ⟨(((u 0, (u 1, u 2)), u 3)), ?_, ?_⟩
            · simp [Finset.mem_product, Finset.mem_range]; omega
            · ext k; fin_cases k <;> simp [hu4]
          rw [show MvPolynomial.monomial u (f.coeff u) = f.coeff u • MvPolynomial.monomial u (1 : GeoField) by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
          have hsm : Ideal.Quotient.mk (ext5 S) (f.coeff u • MvPolynomial.monomial u 1) =
              f.coeff u • Ideal.Quotient.mk (ext5 S) (MvPolynomial.monomial u 1) := rfl
          rw [hsm]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by exact_mod_cast Finset.mem_image_of_mem _ hu_box))
        · have hzero : Ideal.Quotient.mk (ext5 S) (MvPolynomial.monomial u (f.coeff u)) = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem, Koala7000.Bezout3Cap.mem_ext5_iff]
            have hX4 : MvPolynomial.X (4 : Fin 5) ∣ MvPolynomial.monomial u (f.coeff u) := by
              refine ⟨MvPolynomial.monomial (u - Finsupp.single 4 1) (f.coeff u), ?_⟩
              rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
              have hu_eq : u = Finsupp.single (4 : Fin 5) 1 + (u - Finsupp.single (4 : Fin 5) 1) := by
                ext k; by_cases hk : k = 4
                · subst hk; simp; omega
                · simp [hk]
              exact congrArg (fun s => MvPolynomial.monomial s (f.coeff u)) hu_eq
            obtain ⟨q, hq⟩ := hX4
            rw [hq, map_mul, Koala7000.Bezout3Cap.proj54_X_last, zero_mul]
            exact Ideal.zero_mem _
          rw [hzero]; exact Submodule.zero_mem _
      have hcard_box : box.card ≤ (Mjet + 1) ^ 3 * (2 * N + Mz + 1) := by
        calc box.card ≤ (((Finset.range (Mjet + 1) ×ˢ Finset.range (Mjet + 1) ×ˢ Finset.range (Mjet + 1)) ×ˢ
              Finset.range (2 * N + Mz + 1))).card := Finset.card_image_le
          _ = (Mjet + 1) ^ 3 * (2 * N + Mz + 1) := by
              simp [Finset.card_product, Finset.card_range]; ring
      calc Module.finrank GeoField sub
          ≤ Module.finrank GeoField (Submodule.span GeoField
              (box.image (fun u => Ideal.Quotient.mk (ext5 S) (MvPolynomial.monomial u (1 : GeoField))) :
                Set (K1_13_6_2.GeoJets5 ⧸ ext5 S))) := Submodule.finrank_mono hsub_le
        _ ≤ (box.image (fun u => Ideal.Quotient.mk (ext5 S) (MvPolynomial.monomial u (1 : GeoField)))).card := by
            have h1 := finrank_span_le_card (R := GeoField)
              (s := (box.image (fun u => Ideal.Quotient.mk (ext5 S) (MvPolynomial.monomial u (1 : GeoField))) :
                Set (K1_13_6_2.GeoJets5 ⧸ ext5 S)))
            simpa using h1
        _ ≤ box.card := Finset.card_image_le
        _ ≤ (Mjet + 1) ^ 3 * (2 * N + Mz + 1) := hcard_box
    by_contra hpos; push Not at hpos
    -- Expand `p.eval (N1, N, N1, N1, N1)` = `c11 * N^2 + O(N)` and contradict `hlin_ub` for large `N`!
    let C1 : ℚ := ∑ α ∈ p.support.erase (Finsupp.single 1 2), |p.coeff α| * (N1 : ℚ) ^ 2
    have hsplit : ∀ N : ℕ, N1 ≤ N →
        p.coeff (Finsupp.single 1 2) * (N : ℚ) ^ 2 - C1 * (N : ℚ) ≤
          p.eval (fun i => if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) := by
      intro N hN
      rw [MvPolynomial.eval_eq']
      have hN1_ge1 : (1 : ℚ) ≤ (N1 : ℚ) := by exact_mod_cast (le_max_right N0 1)
      have hN_ge1 : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast (le_trans (le_max_right N0 1) hN)
      have hterm_single : p.coeff (Finsupp.single 1 2) *
          ∏ i : Fin 5, (if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ^ (Finsupp.single (1 : Fin 5) 2 i) =
          p.coeff (Finsupp.single 1 2) * (N : ℚ) ^ 2 := by
        congr 1
        rw [Finset.prod_eq_single (1 : Fin 5) (fun j _ hj => by simp [hj]) (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      have hrest : ∀ α ∈ p.support.erase (Finsupp.single 1 2),
          -(|p.coeff α| * (N1 : ℚ) ^ 2 * (N : ℚ)) ≤
            p.coeff α * ∏ i : Fin 5, (if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ^ (α i) := by
        intro α hα
        have hαs := (Finset.mem_erase.mp hα).2
        have hαne := (Finset.mem_erase.mp hα).1
        have hdegα : α.sum (fun _ k => k) ≤ 2 := (MvPolynomial.le_totalDegree hαs).trans hdeg_p
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdegα
        have hα1_le1 : α 1 ≤ 1 := by
          by_contra hgt; have h2 : α 1 = 2 := by
            have := Finset.single_le_sum (f := fun k => α k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (1 : Fin 5)); omega
          apply hαne; ext j; by_cases hj : j = 1
          · subst hj; simp [h2]
          · have hpair := Finset.sum_le_sum_of_subset (f := fun k => α k) (Finset.subset_univ {1, j})
            rw [Finset.sum_pair (Ne.symm hj)] at hpair; simp [Ne.symm hj]; omega
        have hprod_le : ∏ i : Fin 5, (if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ^ (α i) ≤ (N1 : ℚ) ^ 2 * (N : ℚ) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : Fin 5)), ite_eq_left rfl]
          have h1 : (N : ℚ) ^ (α 1) ≤ (N : ℚ) := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hα1_le1 with h0 | h1
            · rw [h0, pow_zero]; exact hN_ge1
            · rw [h1, pow_one]
          have h2 : ∏ i ∈ Finset.univ.erase (1 : Fin 5), (if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ^ (α i) ≤ (N1 : ℚ) ^ 2 := by
            have heq : ∏ i ∈ Finset.univ.erase (1 : Fin 5), (if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ^ (α i) =
                (N1 : ℚ) ^ (∑ i ∈ Finset.univ.erase (1 : Fin 5), α i) := by
              rw [← Finset.prod_pow_eq_pow_sum]
              exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1]
            rw [heq]
            exact pow_le_pow_right₀ hN1_ge1 (le_trans (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) hdegα)
          have hnn : (0 : ℚ) ≤ (N : ℚ) ^ (α 1) := by positivity
          have hnn2 : (0 : ℚ) ≤ ∏ i ∈ Finset.univ.erase (1 : Fin 5), (if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ^ (α i) :=
            Finset.prod_nonneg fun i _ => by split_ifs <;> positivity
          calc (N : ℚ) ^ (α 1) * _ ≤ (N : ℚ) * (N1 : ℚ) ^ 2 := mul_le_mul h1 h2 hnn2 (by positivity)
            _ = (N1 : ℚ) ^ 2 * (N : ℚ) := mul_comm _ _
        have hprod_nn : 0 ≤ ∏ i : Fin 5, (if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ^ (α i) :=
          Finset.prod_nonneg fun i _ => by split_ifs <;> positivity
        have habs := neg_abs_le (p.coeff α)
        have habs_nn := abs_nonneg (p.coeff α)
        calc -(|p.coeff α| * (N1 : ℚ) ^ 2 * (N : ℚ))
            = -(|p.coeff α| * ((N1 : ℚ) ^ 2 * (N : ℚ))) := by ring
          _ ≤ -(|p.coeff α| * ∏ i : Fin 5, (if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ^ (α i)) :=
              neg_le_neg (mul_le_mul_of_nonneg_left hprod_le habs_nn)
          _ = -|p.coeff α| * ∏ i : Fin 5, (if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ^ (α i) := by ring
          _ ≤ p.coeff α * ∏ i : Fin 5, (if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ^ (α i) :=
              mul_le_mul_of_nonneg_right habs hprod_nn
      have h11_mem : Finsupp.single (1 : Fin 5) 2 ∈ p.support := MvPolynomial.mem_support_iff.mpr (ne_of_gt hpos)
      rw [← Finset.add_sum_erase _ _ h11_mem, hterm_single]
      have hsum_le := Finset.sum_le_sum hrest
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hsum_le
      change -(C1 * (N : ℚ)) ≤ _ at hsum_le
      linarith
    let K_lin : ℚ := C1 + 2 * ((Mjet + 1 : ℚ) ^ 3) + ((Mjet + 1 : ℚ) ^ 3) * (Mz + 1 : ℚ)
    obtain ⟨N, hN⟩ := exists_nat_gt (max (N1 : ℚ) (K_lin / p.coeff (Finsupp.single 1 2)))
    have hN_ge : N1 ≤ N := le_of_lt (by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN))
    have hN_ge1 : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast (le_trans (le_max_right N0 1) hN_ge)
    have hK_lt : K_lin < (N : ℚ) * p.coeff (Finsupp.single 1 2) :=
      (div_lt_iff₀ hpos).mp (lt_of_le_of_lt (le_max_right _ _) hN)
    have hlo := hsplit N hN_ge
    have hhi := hlin_ub N hN_ge
    push_cast at hhi
    have hMjet_nn : (0 : ℚ) ≤ ((Mjet : ℚ) + 1) ^ 3 := by positivity
    have hMz_le : ((Mz : ℚ) + 1) ≤ ((Mz : ℚ) + 1) * (N : ℚ) := by nlinarith
    have hhi' : p.eval (fun i => if i = (1 : Fin 5) then (N : ℚ) else (N1 : ℚ)) ≤
        (2 * ((Mjet : ℚ) + 1) ^ 3 + ((Mjet : ℚ) + 1) ^ 3 * ((Mz : ℚ) + 1)) * (N : ℚ) := by
      have : ((Mjet : ℚ) + 1) ^ 3 * (2 * (N : ℚ) + (Mz : ℚ) + 1) ≤
          ((Mjet : ℚ) + 1) ^ 3 * (2 * (N : ℚ) + ((Mz : ℚ) + 1) * (N : ℚ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hMjet_nn
      linarith
    have hK_eq : K_lin = C1 + 2 * ((Mjet : ℚ) + 1) ^ 3 + ((Mjet : ℚ) + 1) ^ 3 * ((Mz : ℚ) + 1) := rfl
    rw [hK_eq] at hK_lt
    nlinarith
  -- Step 3: Identify `p.coeff (single 0 1 + single 1 1) = 4 * mixedDeg4 cs S {0, 1}`!
  have hmix_eq : p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 4 * mixedDeg4 cs S {0, 1} := by
    have hm01 := Low48BentCycle.mixedDegree_eq B (ext5 S) {0, 1} ⟨N0, hN0⟩ hdiag
    have hsq : K1_13_6_2_4_1.squarefree ({0, 1} : Finset (Fin 5)) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
      ext j; fin_cases j <;> simp [K1_13_6_2_4_1.squarefree, K1_13_6_2_4_1.unitGrade]
    rw [hsq, show ({0, 1} : Finset (Fin 5)).card = 2 by decide] at hm01
    have himg : ({0, 1} : Finset (Fin 4)).image Fin.castSucc = ({0, 1} : Finset (Fin 5)) := by decide
    have hm' : mixedDeg4 cs S {0, 1} = p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) / 4 := by
      change Low48BentCycle.mixedDegree B (ext5 S) (({0, 1} : Finset (Fin 4)).image Fin.castSucc) = _
      rw [himg, hm01]; norm_num
    linarith
  -- Step 4: Evaluate at `tG = (N, N^2, N1, N1, N1)` with `m * (2 N + 1) * (2 N^2 + 1)` linearly independent elements!
  let r : ℕ := Finset.univ.sup (fun j : Fin m => (b j).totalDegree)
  let N1 : ℕ := max (max N0 r) 1
  let C2 : ℚ := ∑ α ∈ (p.support.erase (Finsupp.single 1 2)).erase (Finsupp.single 0 1 + Finsupp.single 1 1),
    |p.coeff α| * (N1 : ℚ) ^ 2
  have hbound : ∀ N : ℕ, max N0 1 ≤ N →
      ((m * (2 * N + 1) * (2 * N ^ 2 + 1) : ℕ) : ℚ) ≤
        4 * mixedDeg4 cs S {0, 1} * (N : ℚ) ^ 3 + C2 * (N : ℚ) ^ 2 := by
    intro N hN
    let tG : K1_13_6_2_4_1.Grade :=
      Finsupp.equivFunOnFinite.symm (fun i => if i = 0 then N else if i = 1 then N ^ 2 else N1)
    have ht_ge : ∀ i : Fin 5, N0 ≤ tG i := fun i => by
      change N0 ≤ if i = 0 then N else if i = 1 then N ^ 2 else N1
      split_ifs
      · omega
      · have h1 : N ≤ N ^ 2 := by nlinarith
        omega
      · omega
    have hupper : p.eval (fun i => (tG i : ℚ)) ≤ 4 * mixedDeg4 cs S {0, 1} * (N : ℚ) ^ 3 + C2 * (N : ℚ) ^ 2 := by
      rw [MvPolynomial.eval_eq']
      have hN_ge1 : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast (le_trans (le_max_right N0 1) hN)
      have hN1_ge1 : (1 : ℚ) ≤ (N1 : ℚ) := by exact_mod_cast (le_max_right (max N0 r) 1)
      have hsplit : ∑ α ∈ p.support, p.coeff α * ∏ i : Fin 5, (tG i : ℚ) ^ α i ≤
          p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (N : ℚ) ^ 3 +
            ∑ α ∈ (p.support.erase (Finsupp.single 1 2)).erase (Finsupp.single 0 1 + Finsupp.single 1 1),
              p.coeff α * ∏ i : Fin 5, (tG i : ℚ) ^ α i := by
        have hterm11 : p.coeff (Finsupp.single 1 2) * ∏ i : Fin 5, (tG i : ℚ) ^ (Finsupp.single (1 : Fin 5) 2 i) ≤ 0 := by
          have hp_nn : 0 ≤ ∏ i : Fin 5, (tG i : ℚ) ^ (Finsupp.single (1 : Fin 5) 2 i) :=
            Finset.prod_nonneg fun i _ => by positivity
          exact mul_nonpos_of_nonpos_of_nonneg hc11_le hp_nn
        have hterm01 : p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) *
            ∏ i : Fin 5, (tG i : ℚ) ^ ((Finsupp.single (0 : Fin 5) 1 + Finsupp.single (1 : Fin 5) 1 : Fin 5 →₀ ℕ) i) =
            p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (N : ℚ) ^ 3 := by
          congr 1; rw [Fin.prod_univ_five]
          have ht0 : (tG 0 : ℚ) = (N : ℚ) := rfl
          have ht1 : (tG 1 : ℚ) = (N : ℚ) ^ 2 := by change ((N ^ 2 : ℕ) : ℚ) = _; push_cast; rfl
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
            add_zero, zero_add, pow_one, pow_zero, mul_one, ht0, ht1]
          ring
        by_cases h11 : Finsupp.single (1 : Fin 5) 2 ∈ p.support
        · rw [← Finset.add_sum_erase _ _ h11]
          by_cases h01 : Finsupp.single (0 : Fin 5) 1 + Finsupp.single 1 1 ∈ p.support.erase (Finsupp.single 1 2)
          · rw [← Finset.add_sum_erase _ _ h01, hterm01]; linarith
          · have hc01 : p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
              have hne : Finsupp.single (0 : Fin 5) 1 + Finsupp.single 1 1 ≠ Finsupp.single 1 2 := by
                intro h; have := congrArg (fun s : Fin 5 →₀ ℕ => s 0) h; simp at this
              exact MvPolynomial.notMem_support_iff.mp fun hm => h01 (Finset.mem_erase.mpr ⟨hne, hm⟩)
            rw [Finset.erase_eq_of_notMem h01, hc01, zero_mul, zero_add]; linarith
        · rw [Finset.erase_eq_of_notMem h11]
          by_cases h01 : Finsupp.single (0 : Fin 5) 1 + Finsupp.single 1 1 ∈ p.support
          · rw [← Finset.add_sum_erase _ _ h01, hterm01]
          · rw [Finset.erase_eq_of_notMem h01, MvPolynomial.notMem_support_iff.mp h01, zero_mul, zero_add]
      have hrest : ∑ α ∈ (p.support.erase (Finsupp.single 1 2)).erase (Finsupp.single 0 1 + Finsupp.single 1 1),
            p.coeff α * ∏ i : Fin 5, (tG i : ℚ) ^ α i ≤ C2 * (N : ℚ) ^ 2 := by
        dsimp only [C2]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun α hα => ?_
        have hne01 := (Finset.mem_erase.mp hα).1
        have hne11 := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
        have hαs := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).2
        have hdegα : ∑ i : Fin 5, α i ≤ 2 := by
          have := (MvPolynomial.le_totalDegree hαs).trans hdeg_p
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
        have hdeg_N : α 0 + 2 * α 1 ≤ 2 := by
          rw [Fin.sum_univ_five] at hdegα
          by_cases h1 : α 1 = 0
          · omega
          · by_cases h1' : α 1 = 1
            · by_cases h0 : α 0 = 0
              · omega
              · exfalso; apply hne01; ext k; fin_cases k <;> simp <;> omega
            · exfalso; apply hne11; ext k; fin_cases k <;> simp <;> omega
        have hdeg_rest : α 2 + α 3 + α 4 ≤ 2 := by rw [Fin.sum_univ_five] at hdegα; omega
        have hprod_eq : ∏ i : Fin 5, (tG i : ℚ) ^ α i = (N : ℚ) ^ (α 0 + 2 * α 1) * (N1 : ℚ) ^ (α 2 + α 3 + α 4) := by
          rw [Fin.prod_univ_five]
          have ht0 : (tG 0 : ℚ) = (N : ℚ) := rfl
          have ht1 : (tG 1 : ℚ) = (N : ℚ) ^ 2 := by change ((N ^ 2 : ℕ) : ℚ) = _; push_cast; rfl
          have ht2 : (tG 2 : ℚ) = (N1 : ℚ) := rfl
          have ht3 : (tG 3 : ℚ) = (N1 : ℚ) := rfl
          have ht4 : (tG 4 : ℚ) = (N1 : ℚ) := rfl
          rw [ht0, ht1, ht2, ht3, ht4, ← pow_mul, ← pow_add,
            mul_assoc ((N : ℚ) ^ _), ← pow_add, mul_assoc ((N : ℚ) ^ _), ← pow_add]
        have hprod_le : ∏ i : Fin 5, (tG i : ℚ) ^ α i ≤ (N1 : ℚ) ^ 2 * (N : ℚ) ^ 2 := by
          rw [hprod_eq, mul_comm]
          exact mul_le_mul (pow_le_pow_right₀ hN1_ge1 hdeg_rest) (pow_le_pow_right₀ hN_ge1 hdeg_N)
            (by positivity) (by positivity)
        have hprod_nn : 0 ≤ ∏ i : Fin 5, (tG i : ℚ) ^ α i := Finset.prod_nonneg fun i _ => by positivity
        calc p.coeff α * ∏ i : Fin 5, (tG i : ℚ) ^ α i
            ≤ |p.coeff α| * ∏ i : Fin 5, (tG i : ℚ) ^ α i := mul_le_mul_of_nonneg_right (le_abs_self _) hprod_nn
          _ ≤ |p.coeff α| * ((N1 : ℚ) ^ 2 * (N : ℚ) ^ 2) := mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
          _ = |p.coeff α| * (N1 : ℚ) ^ 2 * (N : ℚ) ^ 2 := by ring
      rw [hmix_eq] at hsplit; linarith
    refine le_trans ?_ ((hfin_eval tG ht_ge).symm ▸ hupper)
    norm_cast
    -- Exhibit `m * (2 N + 1) * (2 N^2 + 1)` linearly independent elements `t0^i * (X 3)^j * b k` in `diagonalExponents B tG`!
    let ι := Fin m × Fin (2 * N + 1) × Fin (2 * N ^ 2 + 1)
    let f4 : ι → Poly4 := fun x => t0 ^ (x.2.1 : ℕ) * (MvPolynomial.X 3 : Poly4) ^ (x.2.2 : ℕ) * b x.1
    have hsupp : ∀ x : ι, Koala7000.Bezout3Cap.toGeo5 (f4 x) ∈
        MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG) := by
      intro ⟨k, i, j⟩
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro s hs
      have hmul_cap : HasCap4 (f4 (k, i, j))
          (addClass4 (addClass4 (scaleClass4 (2 * N) D) (scaleClass4 (2 * N ^ 2) UClass4))
            (scaleClass4 r unitClass4)) := by
        refine hasCap4_mul (hasCap4_mul ?_ ?_) ?_
        · have hpow : HasCap4 (t0 ^ (i : ℕ)) (scaleClass4 (i : ℕ) D) := hasCap4_pow ht0 i
          have hi_le : (i : ℕ) ≤ 2 * N := Nat.lt_succ_iff.mp i.2
          exact hasCap4_mono
            ⟨⟨Nat.mul_le_mul_right _ hi_le, Nat.mul_le_mul_right _ hi_le,
              Nat.mul_le_mul_right _ hi_le, Nat.mul_le_mul_right _ hi_le⟩,
              Nat.mul_le_mul_right _ hi_le⟩ hpow
        · have hpow : HasCap4 ((MvPolynomial.X 3 : Poly4) ^ (j : ℕ)) (scaleClass4 (j : ℕ) UClass4) :=
            hasCap4_pow hasCap4_X_3 j
          have hj_le : (j : ℕ) ≤ 2 * N ^ 2 := Nat.lt_succ_iff.mp j.2
          exact hasCap4_mono
            ⟨⟨Nat.mul_le_mul_right _ hj_le, Nat.mul_le_mul_right _ hj_le,
              Nat.mul_le_mul_right _ hj_le, Nat.mul_le_mul_right _ hj_le⟩,
              Nat.mul_le_mul_right _ hj_le⟩ hpow
        · intro u hu
          have htd : u.sum (fun _ e => e) ≤ r :=
            (MvPolynomial.le_totalDegree hu).trans (Finset.le_sup (f := fun l => (b l).totalDegree) (Finset.mem_univ k))
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at htd
          simp only [Support4Cap, Set.mem_ofPred_eq, scaleClass4, scaleCap4, unitClass4, unitCap4, mul_one]; omega
      have hto : Koala7000.Bezout3Cap.toGeo5 (f4 (k, i, j)) = MvPolynomial.rename Fin.castSucc
          (MvPolynomial.map (algebraMap BaseField GeoField) (f4 (k, i, j))) := by
        unfold Koala7000.Bezout3Cap.toGeo5
        induction (f4 (k, i, j)) using MvPolynomial.induction_on with
        | C c => simp
        | add a1 a2 ha1 ha2 => rw [map_add, map_add, map_add, ha1, ha2]
        | mul_X a1 l ha1 => rw [map_mul, map_mul, map_mul, ha1]; simp
      rw [hto, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      have hu4 : u ∈ (f4 (k, i, j)).support := MvPolynomial.support_map_subset _ _ hu
      have hu_mem : Koala7000.Bezout3Cap.emb45Exp u ∈ Support4Cap5
          (addClass4 (addClass4 (scaleClass4 (2 * N) D) (scaleClass4 (2 * N ^ 2) UClass4)) (scaleClass4 r unitClass4)) := by
        rw [support4Cap5_eq_image]; exact ⟨u, hmul_cap u hu4, rfl⟩
      rw [← support4Cap5_add
        (chamber4_add (chamber4_scale hD_ch (2 * N)) (chamber4_scale chamber4_U (2 * N ^ 2)))
        (chamber4_scale chamber4_unit r)] at hu_mem
      obtain ⟨s01, hs01, s2, hs2, hseq2⟩ := Set.mem_add.mp hu_mem
      rw [← support4Cap5_add (chamber4_scale hD_ch (2 * N)) (chamber4_scale chamber4_U (2 * N ^ 2))] at hs01
      obtain ⟨s0, hs0, s1, hs1, hseq01⟩ := Set.mem_add.mp hs01
      have hs0' : s0 ∈ N • B 0 := by
        have hB0 : B 0 = Support4Cap5 (scaleClass4 2 D) := rfl
        rw [hB0, support4Cap5_nsmul (c := scaleClass4 2 D) (chamber4_scale hD_ch 2)]
        have hsc : scaleClass4 N (scaleClass4 2 D) = scaleClass4 (2 * N) D := by simp only [scaleClass4, scaleCap4]; ext <;> ring
        simpa [hsc] using hs0
      have hs1' : s1 ∈ (N ^ 2) • B 1 := by
        have hB1 : B 1 = Support4Cap5 (scaleClass4 2 UClass4) := rfl
        rw [hB1, support4Cap5_nsmul (c := scaleClass4 2 UClass4) (chamber4_scale chamber4_U 2)]
        have hsc : scaleClass4 (N ^ 2) (scaleClass4 2 UClass4) = scaleClass4 (2 * N ^ 2) UClass4 := by
          simp only [scaleClass4, scaleCap4]; ext <;> ring
        simpa [hsc] using hs1
      have hs2' : s2 ∈ N1 • B 2 := by
        have hB2 : B 2 = Support4Cap5 (scaleClass4 2 unitClass4) := rfl
        rw [hB2, support4Cap5_nsmul (c := scaleClass4 2 unitClass4) (chamber4_scale chamber4_unit 2)]
        have hle : leClass4 (scaleClass4 r unitClass4) (scaleClass4 N1 (scaleClass4 2 unitClass4)) := by
          simp only [leClass4, leCap4, scaleClass4, scaleCap4, unitClass4, unitCap4]
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
        exact support4Cap5_mono hle hs2
      have hmem_nsmul : ∀ (q : ℕ) (S0 : Set (Fin 5 →₀ ℕ)) (w : (Fin 5 →₀ ℕ)),
          w ∈ q • S0 → ∃ g : Fin q → (Fin 5 →₀ ℕ), (∀ a, g a ∈ S0) ∧ ∑ a : Fin q, g a = w := by
        intro q S0
        induction q with
        | zero => intro w hw; simp at hw; exact ⟨Fin.elim0, fun a => a.elim0, by simp [hw]⟩
        | succ q ih =>
          intro w hw; rw [succ_nsmul] at hw
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Set.mem_add.mp hw
          obtain ⟨g, hg, hsum⟩ := ih w1 hw1
          refine ⟨Fin.snoc g w2, fun a => Fin.lastCases (by simpa [Fin.snoc_last] using hw2)
            (fun l => by simpa [Fin.snoc_castSucc] using hg l) a, ?_⟩
          rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, hsum]
      obtain ⟨g0, hg0, hsum0⟩ := hmem_nsmul N (B 0) s0 hs0'
      obtain ⟨g1, hg1, hsum1⟩ := hmem_nsmul (N ^ 2) (B 1) s1 hs1'
      obtain ⟨g2, hg2, hsum2⟩ := hmem_nsmul N1 (B 2) s2 hs2'
      change Koala7000.Bezout3Cap.emb45Exp u ∈ Low48BentCycle.diagonalExponents B tG
      rw [hseq2.symm, hseq01.symm]
      refine ⟨fun l =>
          if h0 : l = 0 then (fun a => g0 (a.cast (by simp [tG, h0])))
          else if h1 : l = 1 then (fun a => g1 (a.cast (by simp [tG, h1])))
          else if h2 : l = 2 then (fun a => g2 (a.cast (by simp [tG, h2])))
          else fun _ => 0, ?_, ?_⟩
      · intro l a; dsimp only
        by_cases h0 : l = 0
        · rw [dif_pos h0]; subst h0; exact hg0 _
        · rw [dif_neg h0]
          by_cases h1 : l = 1
          · rw [dif_pos h1]; subst h1; exact hg1 _
          · rw [dif_neg h1]
            by_cases h2 : l = 2
            · rw [dif_pos h2]; subst h2; exact hg2 _
            · rw [dif_neg h2]; exact h0B l
      · rw [Fin.sum_univ_five]
        have hs0_eq : (∑ a : Fin (tG 0), g0 (a.cast (by simp [tG]))) = s0 := by
          have : tG 0 = N := by simp [tG]
          rw [← hsum0]
          exact Finset.sum_bij (fun a _ => a.cast this) (fun _ _ => Finset.mem_univ _)
            (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨b.cast this.symm, Finset.mem_univ _, by ext; simp⟩) (fun _ _ => rfl)
        have hs1_eq : (∑ a : Fin (tG 1), g1 (a.cast (by simp [tG]))) = s1 := by
          have : tG 1 = N ^ 2 := by simp [tG]
          rw [← hsum1]
          exact Finset.sum_bij (fun a _ => a.cast this) (fun _ _ => Finset.mem_univ _)
            (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨b.cast this.symm, Finset.mem_univ _, by ext; simp⟩) (fun _ _ => rfl)
        have hs2_eq : (∑ a : Fin (tG 2), g2 (a.cast (by simp [tG]))) = s2 := by
          have : tG 2 = N1 := by simp [tG]
          rw [← hsum2]
          exact Finset.sum_bij (fun a _ => a.cast this) (fun _ _ => Finset.mem_univ _)
            (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨b.cast this.symm, Finset.mem_univ _, by ext; simp⟩) (fun _ _ => rfl)
        simp [hs0_eq, hs1_eq, hs2_eq]
    have hli4 : LinearIndependent BaseField (fun x : ι => Ideal.Quotient.mk S (f4 x)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmemS : (∑ x : ι, MvPolynomial.C (g x) * f4 x) ∈ S := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hg]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← MvPolynomial.smul_eq_C_mul]; exact Submodule.Quotient.mk_smul S (g x) (f4 x)
      let c : Fin m → MvPolynomial (Fin 2) BaseField := fun k =>
        ∑ i : Fin (2 * N + 1), ∑ j : Fin (2 * N ^ 2 + 1),
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) i.1 + Finsupp.single 1 j.1) (g (k, i, j))
      have hsum_eq : ∑ k : Fin m, MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] (c k) * b k =
          ∑ x : ι, MvPolynomial.C (g x) * f4 x := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type]; dsimp only [c]
        rw [MvPolynomial.eval₂_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MvPolynomial.eval₂_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MvPolynomial.eval₂_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
          (fun _ _ => pow_zero _), Fin.prod_univ_two]
        simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
          add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [f4]; ring
      have hc0 := hli c (hsum_eq.symm ▸ hmemS)
      intro ⟨k, i, j⟩
      let eij : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) i.1 + Finsupp.single 1 j.1
      have hce := congrArg (fun q : MvPolynomial (Fin 2) BaseField => q.coeff eij) (hc0 k)
      dsimp only [c] at hce
      rw [MvPolynomial.coeff_sum] at hce
      simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hce
      have hterm : ∀ i' : Fin (2 * N + 1), ∑ j' : Fin (2 * N ^ 2 + 1),
          (if Finsupp.single (0 : Fin 2) i'.1 + Finsupp.single 1 j'.1 = eij then g (k, i', j') else 0) =
          if i' = i then g (k, i', j) else 0 := by
        intro i'
        by_cases hii : i' = i
        · subst hii; rw [ite_eq_left rfl]
          rw [Finset.sum_eq_single j]
          · rw [ite_eq_left rfl]
          · intro j' _ hne; refine ite_eq_right fun h => hne (Fin.ext ?_)
            simpa [eij] using congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
          · intro h; exact (h (Finset.mem_univ j)).elim
        · rw [ite_eq_right hii]
          refine Finset.sum_eq_zero fun j' _ => ite_eq_right fun h => hii (Fin.ext ?_)
          simpa [eij] using congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
      rw [Finset.sum_congr rfl (fun i' _ => hterm i'),
        Finset.sum_eq_single i (fun i' _ hne => ite_eq_right hne) (fun h => (h (Finset.mem_univ i)).elim),
        ite_eq_left rfl] at hce
      simpa using hce
    let sub := (MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)).map
      (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap
    have hfin_sub : Module.Finite GeoField sub := by
      have : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)) :=
        Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField _)
      exact Module.Finite.map _ _
    let v : ι → sub := fun x => ⟨Ideal.Quotient.mk (ext5 S) (Koala7000.Bezout3Cap.toGeo5 (f4 x)),
      ⟨Koala7000.Bezout3Cap.toGeo5 (f4 x), hsupp x, rfl⟩⟩
    have hv_li : LinearIndependent GeoField v :=
      LinearIndependent.of_comp sub.subtype (linearIndependent_ext5_of_baseField f4 hli4)
    have hcard := hv_li.fintype_card_le_finrank
    have hcard_eq : Fintype.card ι = m * (2 * N + 1) * (2 * N ^ 2 + 1) := by
      simp [ι, Fintype.card_prod, Fintype.card_fin]; ring
    rwa [hcard_eq] at hcard
  -- Compare `4 m N^3 ≤ 4 mixedDeg4 * N^3 + C2 * N^2` as `N → ∞`:
  by_contra hlt; push Not at hlt
  have hdiff_pos : (0 : ℚ) < 4 * ((m : ℚ) - mixedDeg4 cs S {0, 1}) := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (N0 : ℚ) 1) (C2 / (4 * ((m : ℚ) - mixedDeg4 cs S {0, 1}))))
  have hN_ge : max N0 1 ≤ N := by
    have h1 : ((max N0 1 : ℕ) : ℚ) < (N : ℚ) := lt_of_le_of_lt (by push_cast; exact le_max_left _ _) hN
    exact le_of_lt (by exact_mod_cast h1)
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N0 1) hN_ge))
  have hC2_lt : C2 < (N : ℚ) * (4 * ((m : ℚ) - mixedDeg4 cs S {0, 1})) :=
    (div_lt_iff₀ hdiff_pos).mp (lt_of_le_of_lt (le_max_right _ _) hN)
  have hb := hbound N hN_ge
  have hlhs_ge : 4 * (m : ℚ) * (N : ℚ) ^ 3 ≤ ((m * (2 * N + 1) * (2 * N ^ 2 + 1) : ℕ) : ℚ) := by
    push_cast; nlinarith
  have hN2_pos : (0 : ℚ) < (N : ℚ) ^ 2 := by positivity
  nlinarith

/-! ### Section 3b: Field-Degree Bounds, Curve Degree ≤ Finrank, and 4-Slice Package -/

/-- Canonical `BaseField`-algebra map `Poly4 → FractionRing (Poly4 ⧸ J)` for a prime `J`. -/
abbrev mkFrac (J : Ideal Poly4) [J.IsPrime] : Poly4 →ₐ[BaseField] FractionRing (Poly4 ⧸ J) :=
  (IsScalarTower.toAlgHom BaseField (Poly4 ⧸ J) (FractionRing (Poly4 ⧸ J))).comp
    (Ideal.Quotient.mkₐ BaseField J)

/-- The slice base field `BaseField(mkFrac S t)` inside `FractionRing (Poly4 ⧸ S)`. -/
abbrev SliceField (S : Ideal Poly4) [S.IsPrime] (t : Poly4) :
    IntermediateField BaseField (FractionRing (Poly4 ⧸ S)) :=
  IntermediateField.adjoin BaseField ({mkFrac S t} : Set (FractionRing (Poly4 ⧸ S)))

/-- From a polynomial linear-independence bound modulo a prime `J` over `BaseField[t]`, deduce
finiteness and a `finrank` bound for `Frac(Poly4 ⧸ J)` over `BaseField(t_J)`. -/
theorem finrank_adjoin_le_of_hli {J : Ideal Poly4} [J.IsPrime]
    (t : Poly4) (ht_trans : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C t q ∉ J)
    {B_deg : ℚ}
    (hbound : ∀ (m : ℕ) (b : Fin m → Poly4),
      (∀ c : Fin m → Polynomial BaseField,
        (∑ j, Polynomial.eval₂ MvPolynomial.C t (c j) * b j) ∈ J → ∀ j, c j = 0) →
      (m : ℚ) ≤ B_deg) :
    Module.Finite (SliceField J t) (FractionRing (Poly4 ⧸ J)) ∧
      (Module.finrank (SliceField J t) (FractionRing (Poly4 ⧸ J)) : ℚ) ≤ B_deg := by
  classical
  let A := Poly4 ⧸ J
  let K := FractionRing A
  let mkK : Poly4 →ₐ[BaseField] K := (IsScalarTower.toAlgHom BaseField A K).comp (Ideal.Quotient.mkₐ BaseField J)
  let tK : K := mkK t
  let E := IntermediateField.adjoin BaseField ({tK} : Set K)
  have hmk_eq : ∀ f : Poly4, mkK f = algebraMap A K (Ideal.Quotient.mk J f) := fun f => by
    simp only [mkK, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']; rfl
  have hli_bound : ∀ (m : ℕ) (v : Fin m → K), LinearIndependent E v → (m : ℚ) ≤ B_deg := by
    intro m v hv
    have hex_frac : ∀ j : Fin m, ∃ n d : Poly4, mkK d ≠ 0 ∧ v j * mkK d = mkK n := fun j => by
      obtain ⟨n, d, hd, hnd⟩ := @IsFractionRing.div_surjective (Poly4 ⧸ J) _ (FractionRing (Poly4 ⧸ J)) _ _ _ (v j)
      obtain ⟨np, rfl⟩ := Ideal.Quotient.mk_surjective n
      obtain ⟨dp, rfl⟩ := Ideal.Quotient.mk_surjective d
      have hd_ne : mkK dp ≠ 0 := by
        rw [hmk_eq]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd)
      refine ⟨np, dp, hd_ne, ?_⟩
      rw [← hnd, hmk_eq np, hmk_eq dp]
      exact div_mul_cancel₀ _ (hmk_eq dp ▸ hd_ne)
    choose nP dP hdP_ne hndP using hex_frac
    let D : Poly4 := ∏ j : Fin m, dP j
    have hDK_ne : mkK D ≠ 0 := by
      dsimp only [D]; rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hdP_ne j
    let b : Fin m → Poly4 := fun j => nP j * ∏ i ∈ Finset.univ.erase j, dP i
    have hb : ∀ j : Fin m, mkK D * v j = mkK (b j) := fun j => by
      dsimp only [D, b]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul]
      calc mkK (dP j) * mkK (∏ i ∈ Finset.univ.erase j, dP i) * v j
          = (v j * mkK (dP j)) * mkK (∏ i ∈ Finset.univ.erase j, dP i) := by ring
        _ = mkK (nP j) * mkK (∏ i ∈ Finset.univ.erase j, dP i) := by rw [hndP j]
    refine hbound m b fun c hc => ?_
    have hK0 : ∑ j : Fin m, (Polynomial.aeval tK (c j)) * mkK (b j) = 0 := by
      have h0 : mkK (∑ j : Fin m, Polynomial.eval₂ MvPolynomial.C t (c j) * b j) = 0 := by
        rw [hmk_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
      rw [map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul mkK (Polynomial.eval₂ MvPolynomial.C t (c j)) (b j)]; congr 1
      have hev : mkK (Polynomial.eval₂ MvPolynomial.C t (c j)) = Polynomial.aeval tK (c j) := by
        induction c j using Polynomial.induction_on' with
        | add p q hp hq => rw [Polynomial.eval₂_add, map_add, map_add, hp, hq]
        | monomial k r =>
          rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]
          rfl
      exact hev.symm
    have hmemE : ∀ j : Fin m, Polynomial.aeval tK (c j) ∈ E := fun j => by
      induction c j using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
      | monomial k r =>
        rw [Polynomial.aeval_monomial]
        exact E.mul_mem (E.algebraMap_mem r) (E.pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton tK)) k)
    let cE : Fin m → E := fun j => ⟨Polynomial.aeval tK (c j), hmemE j⟩
    have hsumE : ∑ j : Fin m, cE j • v j = 0 := by
      apply mul_left_cancel₀ hDK_ne
      rw [mul_zero, Finset.mul_sum]
      rw [← hK0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hb j]; change mkK D * (Polynomial.aeval tK (c j) * v j) = Polynomial.aeval tK (c j) * (mkK D * v j); ring
    have hcE0 := Fintype.linearIndependent_iff.mp hv cE hsumE
    intro j
    by_contra hcj
    have hval0 : Polynomial.aeval tK (c j) = 0 := congrArg Subtype.val (hcE0 j)
    have hmk_c : mkK (Polynomial.eval₂ MvPolynomial.C t (c j)) = 0 := by
      have hev : mkK (Polynomial.eval₂ MvPolynomial.C t (c j)) = Polynomial.aeval tK (c j) := by
        induction c j using Polynomial.induction_on' with
        | add p q hp hq => rw [Polynomial.eval₂_add, map_add, map_add, hp, hq]
        | monomial k r =>
          rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
      rw [hev, hval0]
    have hq0 : Ideal.Quotient.mk J (Polynomial.eval₂ MvPolynomial.C t (c j)) = 0 :=
      IsFractionRing.injective A K (hmk_c.trans (map_zero _).symm)
    exact ht_trans (c j) hcj (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  let bas := Module.Basis.ofVectorSpace E K
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex E K) := by
    by_contra hinf
    haveI : Infinite (Module.Basis.ofVectorSpaceIndex E K) := not_finite_iff_infinite.mp hinf
    let M : ℕ := Nat.floor (max B_deg 0) + 1
    let emb : Fin M ↪ Module.Basis.ofVectorSpaceIndex E K :=
      (Fin.valEmbedding).trans (Infinite.natEmbedding _)
    have hliM : LinearIndependent E (bas ∘ emb) := bas.linearIndependent.comp emb emb.injective
    have hle := hli_bound M (bas ∘ emb) hliM
    have hlt : max B_deg 0 < (M : ℚ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (max B_deg 0)
    have hB_le : B_deg ≤ max B_deg 0 := le_max_left _ _
    linarith
  haveI : Fintype (Module.Basis.ofVectorSpaceIndex E K) := Fintype.ofFinite _
  refine ⟨Module.Finite.of_basis bas, ?_⟩
  rw [Module.finrank_eq_card_basis bas]
  let eqv := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex E K)
  have hli_all : LinearIndependent E (bas ∘ eqv.symm) := bas.linearIndependent.comp eqv.symm eqv.symm.injective
  exact hli_bound (Fintype.card _) (bas ∘ eqv.symm) hli_all

/-- Two-variable version of `finrank_adjoin_le_of_hli` over `BaseField(t0_S, z_S)` for a 2D prime `S`. -/
theorem finrank_adjoin2_le_of_hli {S : Ideal Poly4} [S.IsPrime]
    (t0 : Poly4)
    (halg_indep : ∀ q : MvPolynomial (Fin 2) BaseField, q ≠ 0 →
      MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] q ∉ S)
    {B_deg : ℚ}
    (hbound : ∀ (m : ℕ) (b : Fin m → Poly4),
      (∀ c : Fin m → MvPolynomial (Fin 2) BaseField,
        (∑ j, MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] (c j) * b j) ∈ S → ∀ j, c j = 0) →
      (m : ℚ) ≤ B_deg) :
    Module.Finite (IntermediateField.adjoin BaseField ({mkFrac S t0, mkFrac S (MvPolynomial.X 3)} : Set (FractionRing (Poly4 ⧸ S))))
        (FractionRing (Poly4 ⧸ S)) ∧
      (Module.finrank (IntermediateField.adjoin BaseField ({mkFrac S t0, mkFrac S (MvPolynomial.X 3)} : Set (FractionRing (Poly4 ⧸ S))))
        (FractionRing (Poly4 ⧸ S)) : ℚ) ≤ B_deg := by
  classical
  let A := Poly4 ⧸ S
  let K := FractionRing A
  let mkK : Poly4 →ₐ[BaseField] K := (IsScalarTower.toAlgHom BaseField A K).comp (Ideal.Quotient.mkₐ BaseField S)
  let t0K : K := mkK t0
  let zK : K := mkK (MvPolynomial.X 3)
  let E := IntermediateField.adjoin BaseField ({t0K, zK} : Set K)
  have hmk_eq : ∀ f : Poly4, mkK f = algebraMap A K (Ideal.Quotient.mk S f) := fun f => by
    simp only [mkK, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']; rfl
  have hev_eq : ∀ q : MvPolynomial (Fin 2) BaseField,
      mkK (MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] q) = MvPolynomial.aeval ![t0K, zK] q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [mkK]
    | add p1 p2 hp1 hp2 => rw [MvPolynomial.eval₂_add, map_add, map_add, hp1, hp2]
    | mul_X p i hp =>
      rw [MvPolynomial.eval₂_mul, map_mul, map_mul, hp, MvPolynomial.eval₂_X, MvPolynomial.aeval_X]
      fin_cases i <;> rfl
  have hmemE : ∀ q : MvPolynomial (Fin 2) BaseField, MvPolynomial.aeval ![t0K, zK] q ∈ E := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.aeval_C]; exact E.algebraMap_mem r
    | add p1 p2 hp1 hp2 => rw [map_add]; exact E.add_mem hp1 hp2
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine E.mul_mem hp ?_
      fin_cases i
      · exact IntermediateField.subset_adjoin _ _ (by simp)
      · exact IntermediateField.subset_adjoin _ _ (by simp)
  have hli_bound : ∀ (m : ℕ) (v : Fin m → K), LinearIndependent E v → (m : ℚ) ≤ B_deg := by
    intro m v hv
    have hex_frac : ∀ j : Fin m, ∃ n d : Poly4, mkK d ≠ 0 ∧ v j * mkK d = mkK n := fun j => by
      obtain ⟨n, d, hd, hnd⟩ := @IsFractionRing.div_surjective (Poly4 ⧸ S) _ (FractionRing (Poly4 ⧸ S)) _ _ _ (v j)
      obtain ⟨np, rfl⟩ := Ideal.Quotient.mk_surjective n
      obtain ⟨dp, rfl⟩ := Ideal.Quotient.mk_surjective d
      have hd_ne : mkK dp ≠ 0 := by
        rw [hmk_eq]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd)
      refine ⟨np, dp, hd_ne, ?_⟩
      rw [← hnd, hmk_eq np, hmk_eq dp]
      exact div_mul_cancel₀ _ (hmk_eq dp ▸ hd_ne)
    choose nP dP hdP_ne hndP using hex_frac
    let D : Poly4 := ∏ j : Fin m, dP j
    have hDK_ne : mkK D ≠ 0 := by
      dsimp only [D]; rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hdP_ne j
    let b : Fin m → Poly4 := fun j => nP j * ∏ i ∈ Finset.univ.erase j, dP i
    have hb : ∀ j : Fin m, mkK D * v j = mkK (b j) := fun j => by
      dsimp only [D, b]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul]
      calc mkK (dP j) * mkK (∏ i ∈ Finset.univ.erase j, dP i) * v j
          = (v j * mkK (dP j)) * mkK (∏ i ∈ Finset.univ.erase j, dP i) := by ring
        _ = mkK (nP j) * mkK (∏ i ∈ Finset.univ.erase j, dP i) := by rw [hndP j]
    refine hbound m b fun c hc => ?_
    have hK0 : ∑ j : Fin m, MvPolynomial.aeval ![t0K, zK] (c j) * mkK (b j) = 0 := by
      have h0 : mkK (∑ j : Fin m, MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] (c j) * b j) = 0 := by
        rw [hmk_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
      rw [map_sum] at h0; rw [← h0]
      refine Finset.sum_congr rfl fun j _ => by
        rw [map_mul mkK (MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] (c j)) (b j), hev_eq]
    let cE : Fin m → E := fun j => ⟨MvPolynomial.aeval ![t0K, zK] (c j), hmemE (c j)⟩
    have hsumE : ∑ j : Fin m, cE j • v j = 0 := by
      apply mul_left_cancel₀ hDK_ne
      rw [mul_zero, Finset.mul_sum, ← hK0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hb j]; change mkK D * (MvPolynomial.aeval ![t0K, zK] (c j) * v j) = MvPolynomial.aeval ![t0K, zK] (c j) * (mkK D * v j); ring
    have hcE0 := Fintype.linearIndependent_iff.mp hv cE hsumE
    intro j; by_contra hcj
    have hval0 : MvPolynomial.aeval ![t0K, zK] (c j) = 0 := congrArg Subtype.val (hcE0 j)
    have hmk_c : mkK (MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] (c j)) = 0 := by rw [hev_eq, hval0]
    have hq0 : Ideal.Quotient.mk S (MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] (c j)) = 0 :=
      IsFractionRing.injective A K (hmk_c.trans (map_zero _).symm)
    exact halg_indep (c j) hcj (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  let bas := Module.Basis.ofVectorSpace E K
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex E K) := by
    by_contra hinf
    haveI : Infinite (Module.Basis.ofVectorSpaceIndex E K) := not_finite_iff_infinite.mp hinf
    let M : ℕ := Nat.floor (max B_deg 0) + 1
    let emb : Fin M ↪ Module.Basis.ofVectorSpaceIndex E K :=
      (Fin.valEmbedding).trans (Infinite.natEmbedding _)
    have hle := hli_bound M (bas ∘ emb) (bas.linearIndependent.comp emb emb.injective)
    have hlt : max B_deg 0 < (M : ℚ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (max B_deg 0)
    have hB_le : B_deg ≤ max B_deg 0 := le_max_left _ _
    linarith
  haveI : Fintype (Module.Basis.ofVectorSpaceIndex E K) := Fintype.ofFinite _
  refine ⟨Module.Finite.of_basis bas, ?_⟩
  rw [Module.finrank_eq_card_basis bas]
  let eqv := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex E K)
  exact hli_bound (Fintype.card _) (bas ∘ eqv.symm) (bas.linearIndependent.comp eqv.symm eqv.symm.injective)

/-- Transfer `Separating F K u` along an `F`-algebra equivalence `e : K1 ≃ₐ[F] K2`. -/
private lemma separating_of_algEquiv {F K1 K2 : Type} [Field F] [Field K1] [Field K2]
    [Algebra F K1] [Algebra F K2] (e : K1 ≃ₐ[F] K2) (u : K2) (hu : Separating F K2 u) :
    Separating F K1 (e.symm u) := by
  classical
  have htr : Transcendental F (e.symm u) := by
    rw [transcendental_iff]; intro q hq
    apply transcendental_iff.mp hu.1 q
    have h1 := congrArg e hq; rw [map_zero, Polynomial.aeval_algHom_apply] at h1; simpa using h1
  let E1 := IntermediateField.adjoin F ({e.symm u} : Set K1)
  let E0 := IntermediateField.adjoin F ({u} : Set K2)
  have hmem0 : ∀ x : K1, x ∈ E1 → e x ∈ E0 := by
    have hle : E1 ≤ E0.comap e.toAlgHom := by
      rw [IntermediateField.adjoin_le_iff]; rintro _ h; rw [Set.mem_singleton_iff] at h; subst h
      change e (e.symm u) ∈ E0; rw [e.apply_symm_apply]
      exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton u)
    exact fun x hx => hle hx
  have hmem1 : ∀ y : K2, y ∈ E0 → e.symm y ∈ E1 := by
    have hle : E0 ≤ E1.comap e.symm.toAlgHom := by
      rw [IntermediateField.adjoin_le_iff]; intro y hy; rw [Set.mem_singleton_iff] at hy; rw [hy]
      exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton (e.symm u))
    exact fun y hy => hle hy
  let eE : E1 ≃ₐ[F] E0 :=
    { toFun := fun x => ⟨e x.1, hmem0 x.1 x.2⟩
      invFun := fun y => ⟨e.symm y.1, hmem1 y.1 y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun c => Subtype.ext (e.commutes c) }
  have hfin1 : Module.Finite E1 K1 := by
    have := hu.2.1
    obtain ⟨m, v, hv⟩ := Module.Finite.exists_fin (R := E0) (M := K2)
    refine Module.Finite.of_surjective (Fintype.linearCombination E1 (fun i : Fin m => e.symm (v i))) fun y => ?_
    have hy : e y ∈ Submodule.span E0 (Set.range v) := hv ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, hc⟩ := hy
    refine ⟨fun i => eE.symm (c i), ?_⟩
    apply e.injective; rw [Fintype.linearCombination_apply, map_sum, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    change e ((eE.symm (c i) : K1) * e.symm (v i)) = (c i : K2) * v i
    rw [map_mul, e.apply_symm_apply]; congr 1; exact e.apply_symm_apply (c i).1
  have hsep_ext : Algebra.IsSeparable E1 K1 := by
    have := hu.2.2
    have : Algebra.IsIntegral E1 K1 := Algebra.IsIntegral.of_finite E1 K1
    constructor; intro x
    have hx0 := Algebra.IsSeparable.isSeparable E0 (e x)
    have hmin : minpoly E0 (e x) = (minpoly E1 x).map eE.toRingHom := by
      symm
      apply minpoly.eq_of_irreducible_of_monic
      · exact ((MulEquiv.irreducible_iff (Polynomial.mapEquiv eE.toRingEquiv).toMulEquiv).mpr
          (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := E1) x)))
      · have h1 := congrArg e (minpoly.aeval E1 x); rw [map_zero] at h1
        rw [← h1, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
          Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow]; rfl
      · exact (minpoly.monic (Algebra.IsIntegral.isIntegral (R := E1) x)).map eE.toRingHom
    unfold IsSeparable at hx0 ⊢; rw [hmin] at hx0
    exact (Polynomial.separable_map eE.toRingHom).mp hx0
  exact ⟨htr, hfin1, hsep_ext⟩

/-- Opaque-type transfer of `K1_14_2_2_7_4_4_5.proof` from `FractionRing A` to any isomorphic
ambient field `K` (`[IsFractionRing A K]`). -/
private lemma integralClosure_finite_dedekind_of_isFractionRing
    {F K A : Type} [Field F] [Field K] [Algebra F K]
    [CommRing A] [IsDomain A] [Algebra F A] [Algebra A K] [IsScalarTower F A K]
    [Algebra.FiniteType F A] [IsFractionRing A K]
    (hsep : ∃ s : K, Separating F K s) :
    Module.Finite A (integralClosure A K) ∧ IsDedekindDomain (integralClosure A K) ∧
      IsFractionRing (integralClosure A K) K := by
  classical
  let eKA : FractionRing A ≃ₐ[A] K := IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) K
  let eK : FractionRing A ≃ₐ[F] K :=
    { eKA.toRingEquiv with
      commutes' := fun c => by
        change eKA (algebraMap F (FractionRing A) c) = algebraMap F K c
        rw [IsScalarTower.algebraMap_apply F A (FractionRing A), eKA.commutes,
          ← IsScalarTower.algebraMap_apply F A K] }
  obtain ⟨s0, hs0⟩ := hsep
  have hsepA : ∃ s : FractionRing A, Separating F (FractionRing A) s := ⟨eK.symm s0, separating_of_algEquiv eK s0 hs0⟩
  obtain ⟨hfin_AB', hded_B'⟩ := K1_14_2_2_7_4_4_5.proof F A hsepA
  let B' := integralClosure A (FractionRing A)
  let B := integralClosure A K
  let eB : B' ≃ₐ[A] B :=
    { toFun := fun x => ⟨eKA x.1, by
        obtain ⟨q, hqmon, hqev⟩ := x.2
        refine ⟨q, hqmon, ?_⟩
        have h1 := congrArg eKA hqev; rw [map_zero] at h1
        rw [Polynomial.eval₂_eq_sum_range] at h1 ⊢
        rw [map_sum] at h1; rw [← h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, eKA.commutes]⟩
      invFun := fun y => ⟨eKA.symm y.1, by
        obtain ⟨q, hqmon, hqev⟩ := y.2
        refine ⟨q, hqmon, ?_⟩
        have h1 := congrArg eKA.symm hqev; rw [map_zero] at h1
        rw [Polynomial.eval₂_eq_sum_range] at h1 ⊢
        rw [map_sum] at h1; rw [← h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, eKA.symm.commutes]⟩
      left_inv := fun x => Subtype.ext (eKA.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eKA.apply_symm_apply y.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun a => Subtype.ext (eKA.commutes a) }
  have hfinB : Module.Finite A B := Module.Finite.equiv eB.toLinearEquiv
  have hfracB : IsFractionRing B K := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; exact IsUnit.mk0 (x : K) (fun h => mem_nonZeroDivisors_iff_ne_zero.mp x.2 (Subtype.ext h))
    · intro z
      obtain ⟨⟨n, ⟨d, hd⟩⟩, rfl⟩ := @IsLocalization.mk'_surjective A _ (nonZeroDivisors A) K _ _ _ z
      have hspec := IsLocalization.mk'_spec' K n ⟨d, hd⟩
      have hd_ne : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
      have hdB_ne : (algebraMap A B d : B) ≠ 0 := fun h => hd_ne (IsFractionRing.injective A K (by
        have h1 : (algebraMap A B d : K) = 0 := congrArg Subtype.val h
        simpa using h1))
      refine ⟨(algebraMap A B n, ⟨algebraMap A B d, mem_nonZeroDivisors_iff_ne_zero.mpr hdB_ne⟩), ?_⟩
      change IsLocalization.mk' K n ⟨d, hd⟩ * algebraMap A K d = algebraMap A K n
      rw [mul_comm]; exact hspec
    · intro x y hxy; exact ⟨⟨1, one_mem _⟩, by rw [one_mul, one_mul]; exact Subtype.ext hxy⟩
  have hdedB : IsDedekindDomain B := by
    have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv B' eB.toRingEquiv
    have hdim1 : Ring.DimensionLEOne B := by
      haveI := hded_B'
      constructor; intro p hp_ne hp_prime
      let p' : Ideal B' := p.comap eB.toRingHom
      have hp'_prime : p'.IsPrime := Ideal.IsPrime.comap eB.toRingHom (hK := hp_prime)
      have hp'_ne : p' ≠ ⊥ := by
        intro hbot; apply hp_ne
        rw [eq_bot_iff]; intro x hx
        have hx' : eB.symm x ∈ p' := by change eB (eB.symm x) ∈ p; rwa [eB.apply_symm_apply]
        rw [hbot, Ideal.mem_bot] at hx'
        have hx0 : x = 0 := by rw [← eB.apply_symm_apply x, hx', map_zero]
        simp [hx0]
      have hp'_max : p'.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp'_ne hp'_prime
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 => hp'_max.ne_top ((Ideal.eq_top_iff_one p').mpr (by
        change eB 1 ∈ p; rwa [map_one])), fun J x hle hx_not hxJ => ?_⟩
      let J' : Ideal B' := J.comap eB.toRingHom
      have hle' : p' ≤ J' := fun y hy => hle hy
      have hx'_not : eB.symm x ∉ p' := fun h => hx_not (by change eB (eB.symm x) ∈ p at h; rwa [eB.apply_symm_apply] at h)
      have hx'J : eB.symm x ∈ J' := by change eB (eB.symm x) ∈ J; rwa [eB.apply_symm_apply]
      have h1J' : (1 : B') ∈ J' := Ideal.isMaximal_iff.mp hp'_max |>.2 J' (eB.symm x) hle' hx'_not hx'J
      change eB 1 ∈ J at h1J'; rwa [map_one] at h1J'
    have hint_cl : ∀ {x : K}, IsIntegral B x → ∃ y : B, algebraMap B K y = x := by
      intro x hx
      have : Algebra.IsIntegral A B := ⟨fun b => by
        obtain ⟨q, hqmon, hqev⟩ := b.2
        refine ⟨q, hqmon, Subtype.ext ?_⟩
        rw [Polynomial.eval₂_eq_sum_range] at hqev ⊢
        change (B.val : B →+* K) (∑ i ∈ Finset.range (q.natDegree + 1), (algebraMap A B) (q.coeff i) * b ^ i) = 0
        rw [map_sum, ← hqev]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow]; rfl⟩
      have hxA : IsIntegral A x := isIntegral_trans (R := A) (A := B) x hx
      exact ⟨⟨x, hxA⟩, rfl⟩
    exact (isDedekindDomain_iff B K).mpr ⟨inferInstance, this, hdim1, @hint_cl⟩
  exact ⟨hfinB, hdedB, hfracB⟩

/-- Opaque-type helper for the pole-order dimension bound `dim_F W ≤ k * (M + 1)` via normalization
of a finite-type `F`-subalgebra `A` finite over `R ≃ F[u]` (`u = tC⁻¹`). -/
private lemma exists_pole_dim_bound_of_integral_subalgebra
    {F K R A Ft : Type} [Field F] [Field K] [Algebra F K]
    [CommRing R] [IsDomain R] [Algebra F R] [Algebra R K] [IsScalarTower F R K]
    [CommRing A] [IsDomain A] [Algebra F A] [Algebra A K] [IsScalarTower F A K]
    [Algebra R A] [IsScalarTower R A K] [Algebra.FiniteType F A]
    [IsFractionRing A K] [Module.Finite R A]
    [Field Ft] [Algebra F Ft] [Algebra Ft K] [IsScalarTower F Ft K]
    [Module.Finite Ft K]
    (u tC : K) (hu_ne : u ≠ 0) (htC_ne : tC ≠ 0) (hut : u * tC = 1)
    (hu_trans : Transcendental F u)
    (eR : Polynomial F ≃ₐ[F] R) (heR_X : algebraMap R K (eR Polynomial.X) = u)
    (hRK_inj : Function.Injective (algebraMap R K))
    (hFt_div : ∀ c : Ft, ∃ a b : R, b ≠ 0 ∧ algebraMap Ft K c = algebraMap R K a / algebraMap R K b)
    (hsep : ∃ s : K, Separating F K s) :
    ∃ k : ℕ, k ≤ Module.finrank Ft K ∧
      ∀ (M : ℕ) (W : Submodule F K),
        (∀ f ∈ W, ∀ w : Place F K, w.val f ≤ max 1 (w.val tC) ^ M) →
        Module.Finite F W ∧ Module.finrank F W ≤ k * (M + 1) := by
  classical
  haveI : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective eR.toRingHom eR.surjective
  let B := integralClosure A K
  obtain ⟨hfin_AB, hded_B, hfrac_B⟩ :=
    @integralClosure_finite_dedekind_of_isFractionRing F K A _ _ _ _ _ _ _ _ _ _ hsep
  haveI : Module.Finite A B := hfin_AB
  haveI : IsDedekindDomain B := hded_B
  haveI : IsFractionRing B K := hfrac_B
  letI : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have hRB_val : ∀ r : R, ((algebraMap R B r : B) : K) = algebraMap R K r := fun r => by
    change (algebraMap A K) (algebraMap R A r) = algebraMap R K r
    exact (IsScalarTower.algebraMap_apply R A K r).symm
  have : IsScalarTower R A B := ⟨fun r a b => by
    simp only [Algebra.smul_def, map_mul, mul_assoc]; rfl⟩
  have : IsScalarTower R B K := ⟨fun r b x => by
    simp only [Algebra.smul_def, map_mul, mul_assoc]
    change ((algebraMap R B r : B) : K) * ((b : K) * x) = algebraMap R K r * ((b : K) * x)
    rw [hRB_val]⟩
  have : Module.Finite R B := Module.Finite.trans A B
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have : Module.IsTorsionFree R B := by
    constructor; intro r hr b1 b2 h
    apply Subtype.ext
    have hK : algebraMap R K r * (b1 : K) = algebraMap R K r * (b2 : K) := by
      have h1 := congrArg Subtype.val h
      change ((algebraMap R B r : B) : K) * (b1 : K) = ((algebraMap R B r : B) : K) * (b2 : K) at h1
      rwa [hRB_val] at h1
    have hr_ne : r ≠ 0 := fun h0 => zero_ne_one (hr.left (by simp [h0]))
    exact mul_left_cancel₀ ((map_ne_zero_iff _ hRK_inj).mpr hr_ne) hK
  haveI : Module.Free R B := Module.free_of_finite_type_torsion_free'
  let bas0 := Module.Free.chooseBasis R B
  let k := Fintype.card (Module.Free.ChooseBasisIndex R B)
  let e : Module.Basis (Fin k) R B := bas0.reindex (Fintype.equivFin _)
  have hk_le : k ≤ Module.finrank Ft K := by
    have hli : LinearIndependent Ft (fun i : Fin k => (e i : K)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      choose aR bR hbR_ne habR using fun i : Fin k => hFt_div (c i)
      let D0 : R := ∏ i : Fin k, bR i
      have hD0_ne : D0 ≠ 0 := by dsimp only [D0]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hbR_ne i
      have hD0K : algebraMap R K D0 ≠ 0 := (map_ne_zero_iff _ hRK_inj).mpr hD0_ne
      let rR : Fin k → R := fun i => aR i * ∏ j ∈ Finset.univ.erase i, bR j
      have hsumB : ∑ i : Fin k, rR i • e i = 0 := by
        apply Subtype.ext
        have hmul := congrArg (fun x : K => algebraMap R K D0 * x) hc
        rw [mul_zero, Finset.mul_sum] at hmul
        rw [Subalgebra.coe_zero, ← hmul]
        change B.val (∑ i : Fin k, rR i • e i) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hDi : D0 = bR i * ∏ j ∈ Finset.univ.erase i, bR j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
        have hbK : algebraMap R K (bR i) ≠ 0 := (map_ne_zero_iff _ hRK_inj).mpr (hbR_ne i)
        rw [Algebra.smul_def, map_mul, Algebra.smul_def]
        change ((algebraMap R B (rR i) : B) : K) * (e i : K) = algebraMap R K D0 * (algebraMap Ft K (c i) * (e i : K))
        rw [hRB_val, habR i, hDi]; dsimp only [rR]; simp only [map_mul]; field_simp [hbK]
      have hr0 := Fintype.linearIndependent_iff.mp e.linearIndependent rR hsumB
      intro i
      apply FaithfulSMul.algebraMap_injective Ft K
      rw [map_zero, habR i]
      have ha0 : aR i = 0 := by
        have hprod_ne : (∏ j ∈ Finset.univ.erase i, bR j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => hbR_ne j
        exact (mul_eq_zero.mp (hr0 i)).resolve_right hprod_ne
      rw [ha0, map_zero, zero_div]
    simpa using hli.fintype_card_le_finrank
  have heR_aeval : ∀ q : Polynomial F, algebraMap R K (eR q) = Polynomial.aeval u q := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        ← Polynomial.algebraMap_eq, eR.commutes,
        ← IsScalarTower.algebraMap_apply F R K, heR_X, Polynomial.aeval_mul,
        AlgHom.commutes (Polynomial.aeval u) c, map_pow, Polynomial.aeval_X]
  have hmem_B : ∀ x : K, (∀ w : Place F K, w.val u ≤ 1 → w.val x ≤ 1) → x ∈ B := by
    intro x hx
    have hval : ∀ p : IsDedekindDomain.HeightOneSpectrum B, p.valuation K x ≤ 1 := fun p => by
      let w : Place F K := K1_14_2_2_7_4_4_7.chartPlace p
      have hwu : w.val u ≤ 1 := by
        have huB : algebraMap B K (algebraMap R B (eR Polynomial.X)) = u := by
          change ((algebraMap R B (eR Polynomial.X) : B) : K) = u
          rw [hRB_val, heR_X]
        change p.valuation K u ≤ 1
        rw [← huB]; exact p.valuation_le_one _
      exact hx w hwu
    obtain ⟨b, hb⟩ := mem_of_forall_heightOne_valuation_le_one (B := B) (K := K) x hval
    exact hb ▸ b.2
  have hB_le1 : ∀ (w : Place F K), w.val u ≤ 1 → ∀ b : B, w.val (b : K) ≤ 1 := fun w hwu b => by
    have hB_int : IsIntegral R (b : K) := by
      obtain ⟨q, hqmon, hqev⟩ := Algebra.IsIntegral.isIntegral (R := R) b
      refine ⟨q, hqmon, ?_⟩
      have h1 : B.val (∑ i ∈ Finset.range (q.natDegree + 1), (algebraMap R B) (q.coeff i) * b ^ i) = 0 := by
        have := congrArg Subtype.val hqev
        rwa [Polynomial.eval₂_eq_sum_range, Subalgebra.coe_zero] at this
      rw [Polynomial.eval₂_eq_sum_range, ← h1, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change algebraMap R K (q.coeff j) * (b : K) ^ j = B.val ((algebraMap R B) (q.coeff j) * b ^ j)
      rw [map_mul, map_pow]; change algebraMap R K (q.coeff j) * (b : K) ^ j = ((algebraMap R B (q.coeff j) : B) : K) * (b : K) ^ j
      rw [hRB_val]
    obtain ⟨q, hqmon, hqev⟩ := hB_int
    by_contra hgt; push Not at hgt
    have hdeg_pos : 0 < q.natDegree := by
      by_contra h0; have hz : q.natDegree = 0 := by omega
      rw [Polynomial.eq_one_of_monic_natDegree_zero hqmon hz, Polynomial.eval₂_one] at hqev
      exact one_ne_zero hqev
    set m := q.natDegree
    have hpow : (b : K) ^ m = -(∑ i ∈ Finset.range m, algebraMap R K (q.coeff i) * (b : K) ^ i) := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hqmon.coeff_natDegree, map_one, one_mul] at hqev
      exact eq_neg_of_add_eq_zero_right hqev
    have hR_le1 : ∀ r : R, w.val (algebraMap R K r) ≤ 1 := fun r => by
      have hr_eq : algebraMap R K r = Polynomial.aeval u (eR.symm r) := by
        rw [← heR_aeval (eR.symm r), eR.apply_symm_apply]
      rw [hr_eq, Polynomial.aeval_eq_sum_range]
      refine w.val.map_sum_le fun j _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      have hc1 : w.val (algebraMap F K ((eR.symm r).coeff j)) ≤ 1 := by
        by_cases hc0 : (eR.symm r).coeff j = 0
        · rw [hc0, map_zero, map_zero]; exact zero_le
        · rw [w.trivial _ hc0]
      simpa using mul_le_mul' hc1 (pow_le_one' hwu j)
    have hRHS : w.val ((b : K) ^ m) ≤ w.val (b : K) ^ (m - 1) := by
      rw [hpow, Valuation.map_neg]
      refine w.val.map_sum_le fun j hj => ?_
      rw [map_mul, map_pow]
      calc w.val (algebraMap R K (q.coeff j)) * w.val (b : K) ^ j
          ≤ 1 * w.val (b : K) ^ (m - 1) :=
            mul_le_mul' (hR_le1 (q.coeff j))
              (pow_le_pow_right₀ (le_of_lt hgt) (by have := Finset.mem_range.mp hj; omega))
        _ = w.val (b : K) ^ (m - 1) := one_mul _
    rw [map_pow] at hRHS
    have hlt : w.val (b : K) ^ (m - 1) < w.val (b : K) ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      simpa using mul_lt_mul_of_pos_left hgt (pow_pos (zero_lt_one.trans hgt) (m - 1))
    exact not_lt_of_ge hRHS hlt
  have hex_w_inf : ∃ w : Place F K, w.val u < 1 := by
    let uB : B := algebraMap R B (eR Polynomial.X)
    have huB_val : (uB : K) = u := by dsimp only [uB]; rw [hRB_val, heR_X]
    have huB_ne : uB ≠ 0 := fun h => hu_ne (huB_val.symm.trans (congrArg Subtype.val h))
    have hnot_top : Ideal.span ({uB} : Set B) ≠ ⊤ := by
      intro htop
      rw [Ideal.span_singleton_eq_top] at htop
      obtain ⟨vB, hvB⟩ := htop.exists_right_inv
      have hv_eq : (vB : K) = tC := by
        have h1 : (uB : K) * (vB : K) = 1 := congrArg Subtype.val hvB
        rw [huB_val] at h1
        exact mul_left_cancel₀ hu_ne (h1.trans hut.symm)
      have ht_int : IsIntegral R tC := by
        obtain ⟨q, hqmon, hqev⟩ := Algebra.IsIntegral.isIntegral (R := R) vB
        refine ⟨q, hqmon, ?_⟩
        rw [← hv_eq]
        have h1 : B.val (∑ i ∈ Finset.range (q.natDegree + 1), (algebraMap R B) (q.coeff i) * vB ^ i) = 0 := by
          have := congrArg Subtype.val hqev
          rwa [Polynomial.eval₂_eq_sum_range, Subalgebra.coe_zero] at this
        rw [Polynomial.eval₂_eq_sum_range, ← h1, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change algebraMap R K (q.coeff j) * (vB : K) ^ j = B.val ((algebraMap R B) (q.coeff j) * vB ^ j)
        rw [map_mul, map_pow]; change algebraMap R K (q.coeff j) * (vB : K) ^ j = ((algebraMap R B (q.coeff j) : B) : K) * (vB : K) ^ j
        rw [hRB_val]
      obtain ⟨q, hqmon, hqev⟩ := ht_int
      let m := q.natDegree
      have hsum0 : u ^ m * (tC ^ m + ∑ j ∈ Finset.range m, algebraMap R K (q.coeff j) * tC ^ j) = 0 := by
        have hq' : tC ^ m + ∑ j ∈ Finset.range m, algebraMap R K (q.coeff j) * tC ^ j = 0 := by
          rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hqmon.coeff_natDegree, map_one, one_mul] at hqev
          rw [add_comm]; exact hqev
        rw [hq', mul_zero]
      rw [mul_add, ← mul_pow, hut, one_pow, Finset.mul_sum] at hsum0
      let P : Polynomial F := 1 + ∑ j ∈ Finset.range m, eR.symm (q.coeff j) * Polynomial.X ^ (m - j)
      have hP0 : P.coeff 0 = 1 := by
        dsimp only [P]; rw [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff]
        have hz : ∑ j ∈ Finset.range m, (eR.symm (q.coeff j) * Polynomial.X ^ (m - j)).coeff 0 = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hjlt : j < m := Finset.mem_range.mp hj
            rw [Polynomial.coeff_mul_X_pow', ite_eq_right (by omega)]
        rw [hz, add_zero]
      have hP_ne : P ≠ 0 := fun h => one_ne_zero (hP0.symm.trans (by rw [h, Polynomial.coeff_zero]))
      have hP_ev : Polynomial.aeval u P = 0 := by
        dsimp only [P]; rw [map_add, map_one, map_sum, ← hsum0]; congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < m := Finset.mem_range.mp hj
        rw [map_mul, map_pow, Polynomial.aeval_X, ← heR_aeval (eR.symm (q.coeff j)), eR.apply_symm_apply]
        have hpow : u ^ m * tC ^ j = u ^ (m - j) := by
          conv_lhs => rw [show m = (m - j) + j by omega]
          rw [pow_add, mul_assoc, ← mul_pow, hut, one_pow, mul_one]
        calc algebraMap R K (q.coeff j) * u ^ (m - j)
            = algebraMap R K (q.coeff j) * (u ^ m * tC ^ j) := by rw [hpow]
          _ = u ^ m * (algebraMap R K (q.coeff j) * tC ^ j) := by ring
      exact hP_ne (transcendental_iff.mp hu_trans P hP_ev)
    obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {uB}) hnot_top
    have h𝔪_ne : 𝔪 ≠ ⊥ := fun h0 => huB_ne (Ideal.mem_bot.mp (h0 ▸ hle (Ideal.subset_span (Set.mem_singleton uB))))
    let p : IsDedekindDomain.HeightOneSpectrum B := ⟨𝔪, h𝔪_max.isPrime, h𝔪_ne⟩
    refine ⟨K1_14_2_2_7_4_4_7.chartPlace p, ?_⟩
    change p.valuation K u < 1
    rw [← huB_val]
    exact (p.valuation_lt_one_iff_mem uB).mpr (hle (Ideal.subset_span (Set.mem_singleton uB)))
  refine ⟨k, hk_le, fun M W hW => ?_⟩
  have hmem_uMf : ∀ f ∈ W, u ^ M * f ∈ B := fun f hf => by
    refine hmem_B _ fun w hwu => ?_
    have h1_le_t : (1 : ℤᵐ⁰) ≤ w.val tC := by
      have hmul : w.val u * w.val tC = 1 := by rw [← map_mul, hut, map_one]
      by_contra hlt; push Not at hlt
      have hlt1 : w.val u * w.val tC < 1 := by
        calc w.val u * w.val tC ≤ 1 * w.val tC := mul_le_mul' hwu le_rfl
          _ = w.val tC := one_mul _
          _ < 1 := hlt
      exact ne_of_lt hlt1 hmul
    rw [map_mul, map_pow]
    calc w.val u ^ M * w.val f
        ≤ w.val u ^ M * max 1 (w.val tC) ^ M := mul_le_mul' le_rfl (hW f hf w)
      _ = w.val u ^ M * w.val tC ^ M := by rw [max_eq_right h1_le_t]
      _ = (w.val (u * tC)) ^ M := by rw [← mul_pow, map_mul]
      _ = 1 := by rw [hut, map_one, one_pow]
  let Φ : W →ₗ[F] (Fin k → Fin (M + 1) → F) :=
    { toFun := fun f i j => (eR.symm (e.repr ⟨u ^ M * f.1, hmem_uMf f.1 f.2⟩ i)).coeff j.1
      map_add' := fun f1 f2 => by
        ext i j
        have hadd : (⟨u ^ M * (f1 + f2 : W).1, hmem_uMf _ (f1 + f2).2⟩ : B) =
            ⟨u ^ M * f1.1, hmem_uMf f1.1 f1.2⟩ + ⟨u ^ M * f2.1, hmem_uMf f2.1 f2.2⟩ :=
          Subtype.ext (by change u ^ M * (f1.1 + f2.1) = u ^ M * f1.1 + u ^ M * f2.1; rw [mul_add])
        change (eR.symm (e.repr ⟨u ^ M * (f1 + f2 : W).1, hmem_uMf _ (f1 + f2).2⟩ i)).coeff j.1 = _
        rw [hadd, map_add, Finsupp.add_apply, map_add, Polynomial.coeff_add]; rfl
      map_smul' := fun c f => by
        ext i j
        have hsm : (⟨u ^ M * (c • f : W).1, hmem_uMf _ (c • f).2⟩ : B) =
            algebraMap F R c • ⟨u ^ M * f.1, hmem_uMf f.1 f.2⟩ := by
          apply Subtype.ext
          simp only [Submodule.coe_smul, Algebra.smul_def, Subalgebra.coe_mul]
          change u ^ M * (algebraMap F K c * f.1) = ((algebraMap R B (algebraMap F R c) : B) : K) * (u ^ M * f.1)
          rw [hRB_val, ← IsScalarTower.algebraMap_apply F R K]; ring
        change (eR.symm (e.repr ⟨u ^ M * (c • f : W).1, hmem_uMf _ (c • f).2⟩ i)).coeff j.1 = _
        rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
        have hcR : eR.symm (algebraMap F R c) = Polynomial.C c := eR.symm.commutes c
        rw [hcR, Polynomial.coeff_C_mul]; rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro f hf
    have hcoeff0 : ∀ i : Fin k, ∀ j < M + 1,
        (eR.symm (e.repr ⟨u ^ M * f.1, hmem_uMf f.1 f.2⟩ i)).coeff j = 0 :=
      fun i j hj => congrFun (congrFun hf i) ⟨j, hj⟩
    have hdvd : ∀ i : Fin k, ∃ r : R, e.repr ⟨u ^ M * f.1, hmem_uMf f.1 f.2⟩ i =
        (eR Polynomial.X) ^ (M + 1) * r := fun i => by
      let q := eR.symm (e.repr ⟨u ^ M * f.1, hmem_uMf f.1 f.2⟩ i)
      have hq_dvd : Polynomial.X ^ (M + 1) ∣ q := by
        rw [Polynomial.X_pow_dvd_iff]; exact hcoeff0 i
      obtain ⟨q', hq'⟩ := hq_dvd
      refine ⟨eR q', ?_⟩
      have h1 := congrArg eR hq'
      rwa [eR.apply_symm_apply, map_mul, map_pow] at h1
    choose rR hrR using hdvd
    let b0 : B := ∑ i : Fin k, rR i • e i
    have huMf_eq : u ^ M * f.1 = u ^ (M + 1) * (b0 : K) := by
      have hB : (⟨u ^ M * f.1, hmem_uMf f.1 f.2⟩ : B) = ((eR Polynomial.X) ^ (M + 1)) • b0 := by
        rw [← e.sum_repr ⟨u ^ M * f.1, hmem_uMf f.1 f.2⟩]
        dsimp only [b0]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hrR i, mul_smul]
      have hval := congrArg Subtype.val hB
      change u ^ M * f.1 = ((algebraMap R B ((eR Polynomial.X) ^ (M + 1)) : B) : K) * (b0 : K) at hval
      rwa [hRB_val, map_pow, heR_X] at hval
    have hf_eq : f.1 = u * (b0 : K) := by
      apply mul_left_cancel₀ (pow_ne_zero M hu_ne)
      rw [huMf_eq, pow_succ, mul_assoc]
    by_contra hne
    have hfK_ne : f.1 ≠ 0 := fun h => hne (Subtype.ext h)
    have hle1 : ∀ w : Place F K, w.val f.1 ≤ 1 := fun w => by
      by_cases hwu : w.val u ≤ 1
      · rw [hf_eq, map_mul]; simpa using mul_le_mul' hwu (hB_le1 w hwu b0)
      · push Not at hwu
        have ht_lt1 : w.val tC < 1 := by
          have hmul : w.val u * w.val tC = 1 := by rw [← map_mul, hut, map_one]
          by_contra hge; push Not at hge
          have hgt1 : (1 : ℤᵐ⁰) < w.val u * w.val tC := by
            calc (1 : ℤᵐ⁰) < w.val u := hwu
              _ = w.val u * 1 := (mul_one _).symm
              _ ≤ w.val u * w.val tC := mul_le_mul' le_rfl hge
          exact ne_of_gt hgt1 hmul
        have := hW f.1 f.2 w
        rwa [max_eq_left (le_of_lt ht_lt1), one_pow] at this
    obtain ⟨w0, hw0⟩ := hex_w_inf
    have hw0_lt : w0.val f.1 < 1 := by
      rw [hf_eq, map_mul]
      calc w0.val u * w0.val (b0 : K) ≤ w0.val u * 1 := mul_le_mul' le_rfl (hB_le1 w0 (le_of_lt hw0) b0)
        _ = w0.val u := mul_one _
        _ < 1 := hw0
    obtain ⟨U, hcov, hzp, _⟩ := exact_product_formula hsep {f.1} (by simp [hfK_ne])
    have hp0 : poleDegree U f.1 = 0 := by
      unfold poleDegree; refine Finset.sum_eq_zero fun w _ => ?_
      have hpo : poleOrder w f.1 = 0 := by
        unfold poleOrder
        have hlog : WithZero.log (w.val f.1) ≤ 0 :=
          (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hfK_ne)).mpr (by rw [WithZero.exp_zero]; exact hle1 w)
        omega
      simp [hpo]
    have hw0U : w0 ∈ U := hcov f.1 (by simp) w0 (ne_of_lt hw0_lt)
    have hzo_pos : 1 ≤ zeroOrder w0 f.1 := by
      unfold zeroOrder
      have hlog : WithZero.log (w0.val f.1) < 0 :=
        (WithZero.log_lt_iff_lt_exp ((map_ne_zero w0.val).mpr hfK_ne)).mpr (by rw [WithZero.exp_zero]; exact hw0_lt)
      omega
    have hzd_pos : 1 ≤ zeroDegree U f.1 := by
      unfold zeroDegree
      calc 1 = 1 * 1 := (mul_one 1).symm
        _ ≤ residueDegree w0 * zeroOrder w0 f.1 := Nat.mul_le_mul (one_le_residueDegree hsep w0) hzo_pos
        _ ≤ ∑ w ∈ U, residueDegree w * zeroOrder w f.1 :=
            Finset.single_le_sum (f := fun w => residueDegree w * zeroOrder w f.1)
              (fun _ _ => Nat.zero_le _) hw0U
    have heq := hzp f.1 (by simp)
    omega
  have hfinW : Module.Finite F W := Module.Finite.of_injective Φ hΦ_inj
  refine ⟨hfinW, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  simpa [Module.finrank_pi_fintype, Fintype.card_fin] using hle

/-- Helper: every element of `IntermediateField.adjoin F {u}` is a ratio of elements of
`Algebra.adjoin F {u}` with nonzero denominator. -/
private lemma mem_adjoin_simple_eq_div {F K : Type*} [Field F] [Field K] [Algebra F K]
    (u : K) (x : K) (hx : x ∈ IntermediateField.adjoin F ({u} : Set K)) :
    ∃ a b : Algebra.adjoin F ({u} : Set K), b ≠ 0 ∧ x = (a : K) / (b : K) := by
  let R := Algebra.adjoin F ({u} : Set K)
  let S : IntermediateField F K :=
    { carrier := {y : K | ∃ a b : R, b ≠ 0 ∧ y = (a : K) / (b : K)}
      add_mem' := by
        rintro _ _ ⟨a1, b1, hb1, rfl⟩ ⟨a2, b2, hb2, rfl⟩
        have hb1K : (b1 : K) ≠ 0 := fun h => hb1 (Subtype.ext h)
        have hb2K : (b2 : K) ≠ 0 := fun h => hb2 (Subtype.ext h)
        refine ⟨a1 * b2 + a2 * b1, b1 * b2, mul_ne_zero hb1 hb2, ?_⟩
        push_cast; field_simp [hb1K, hb2K]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a1, b1, hb1, rfl⟩ ⟨a2, b2, hb2, rfl⟩
        refine ⟨a1 * a2, b1 * b2, mul_ne_zero hb1 hb2, ?_⟩
        push_cast; ring
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : a = 0
        · subst ha; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨b, a, ha, by simp⟩
      algebraMap_mem' := fun c => ⟨algebraMap F R c, 1, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin F ({u} : Set K) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y hy; rw [Set.mem_singleton_iff] at hy
    exact ⟨⟨u, Algebra.subset_adjoin (Set.mem_singleton u)⟩, 1, one_ne_zero, by simp [hy]⟩
  exact hle hx

/-- Separability-free upper bound `curveDeg4 C D ≤ [K_C : BaseField(t_C)]`:
For any 1D prime `C` (`DimLE4 C 1`) dominating `z = X 3` with `curveDeg4 C UClass4 < p7000`,
and any `t : Poly4` with `HasCap4 t D`, transcendental over `BaseField` mod `C`, whose class `tC`
dominates every monomial of `Support4Cap D` at every place of `K_C`, we have
`Module.Finite F_t K_C` and `curveDeg4 C D ≤ (Module.finrank F_t K_C : ℚ)`. -/
theorem curveDeg4_le_finrank_elem (D : Class4) (hD_ch : Chamber4 D.1)
    (t : Poly4) (ht : HasCap4 t D)
    {C : Ideal Poly4} [C.IsPrime] (hdim : DimLE4 C 1)
    (hdomZ : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q ∉ C)
    (hdegZ_lt : curveDeg4 C UClass4 < (p7000 : ℚ))
    (ht_trans : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C t q ∉ C)
    (hdom_val :
      ∀ (w : Place BaseField (FractionRing (Poly4 ⧸ C))) (u : Fin 4 →₀ ℕ),
        u ∈ Support4Cap D.1.1 D.1.2.1 D.1.2.2.1 D.1.2.2.2 D.2 →
        w.val (mkFrac C (MvPolynomial.monomial u 1)) ≤ max 1 (w.val (mkFrac C t))) :
    Module.Finite (SliceField C t) (FractionRing (Poly4 ⧸ C)) ∧
      curveDeg4 C D ≤ (Module.finrank (SliceField C t) (FractionRing (Poly4 ⧸ C)) : ℚ) := by
  classical
  let A := Poly4 ⧸ C
  let K := FractionRing A
  let mkC : Poly4 →ₐ[BaseField] K := (IsScalarTower.toAlgHom BaseField A K).comp (Ideal.Quotient.mkₐ BaseField C)
  let tC : K := mkC t
  let zC : K := mkC (MvPolynomial.X 3)
  let Ft := IntermediateField.adjoin BaseField ({tC} : Set K)
  let Fz := IntermediateField.adjoin BaseField ({zC} : Set K)
  -- Step 1: `zC` is separating for `K / BaseField`, and `K / Ft` is finite!
  have hFt_fin : Module.Finite Ft K :=
    (finrank_adjoin_le_of_hli (J := C) t ht_trans fun _ b hli => finrank_le_curveDeg4_elem D hD_ch t ht hdim b hli).1
  have ⟨hFz_fin, hFz_deg⟩ :=
    finrank_adjoin_le_of_hli (J := C) (MvPolynomial.X 3) hdomZ fun _ b hli =>
      finrank_le_curveDeg4_elem UClass4 chamber4_U (MvPolynomial.X 3) hasCap4_X_3 hdim b hli
  have hev_zC : ∀ q : Polynomial BaseField, mkC (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) = Polynomial.aeval zC q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, map_add, map_add, ha, hb]
    | monomial k r => rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have hev_tC : ∀ q : Polynomial BaseField, mkC (Polynomial.eval₂ MvPolynomial.C t q) = Polynomial.aeval tC q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, map_add, map_add, ha, hb]
    | monomial k r => rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have hzC_trans : Transcendental BaseField zC := by
    rw [transcendental_iff]; intro q hq
    have hmk : mkC (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) = 0 := by
      rw [hev_zC, hq]
    have hq0 : Ideal.Quotient.mk C (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) = 0 :=
      IsFractionRing.injective A K (hmk.trans (map_zero _).symm)
    by_contra hne; exact hdomZ q hne (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  have htC_trans : Transcendental BaseField tC := by
    rw [transcendental_iff]; intro q hq
    have hmk : mkC (Polynomial.eval₂ MvPolynomial.C t q) = 0 := by
      rw [hev_tC, hq]
    have hq0 : Ideal.Quotient.mk C (Polynomial.eval₂ MvPolynomial.C t q) = 0 :=
      IsFractionRing.injective A K (hmk.trans (map_zero _).symm)
    by_contra hne; exact ht_trans q hne (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  have hcharL : CharP L p7000 := charP_of_injective_ringHom (algebraMap K1.K L).injective K1.p
  have hcharPoly : CharP (Polynomial L) p7000 := charP_of_injective_ringHom Polynomial.C_injective p7000
  have hcharB : CharP BaseField p7000 :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial L) BaseField) p7000
  have hcharFz : CharP Fz p7000 := charP_of_injective_ringHom (algebraMap BaseField Fz).injective p7000
  have hprime_p : Nat.Prime p7000 := Fact.out
  have hsep_z : Separating BaseField K zC :=
    ⟨hzC_trans, hFz_fin, separable_of_finrank_lt_char hprime_p (by
      have hlt : (Module.finrank Fz K : ℚ) < (p7000 : ℚ) := lt_of_le_of_lt hFz_deg hdegZ_lt
      exact_mod_cast hlt)⟩
  have hsep : ∃ s : K, Separating BaseField K s := ⟨zC, hsep_z⟩
  refine ⟨hFt_fin, ?_⟩
  -- Step 2: Build the pole-at-infinity ring `R_∞ = BaseField[u]` (`u = tC⁻¹`), integral finite-type
  -- subalgebra `A_∞ ⊆ K`, and free `R_∞`-module `B_∞ = integralClosure A_∞ K` of rank `k ≤ [K : Ft]`!
  have htC_ne : tC ≠ 0 := by
    intro h0; exact htC_trans.ne_zero h0
  let u : K := tC⁻¹
  have hu_ne : u ≠ 0 := inv_ne_zero htC_ne
  have hu_trans : Transcendental BaseField u := by
    rw [transcendental_iff]; intro q hq
    by_contra hne
    let d := q.natDegree
    let qrev : Polynomial BaseField := ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (q.coeff i)
    have hrev_ne : qrev ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial BaseField => p.coeff d) h0
      rw [Polynomial.coeff_zero] at hc; dsimp only [qrev] at hc
      rw [Polynomial.finsetSum_coeff] at hc
      have hterm : ∀ i ∈ Finset.range (d + 1),
          (Polynomial.monomial (d - i) (q.coeff i)).coeff d = if i = 0 then q.coeff 0 else 0 := fun i hi => by
        rw [Polynomial.coeff_monomial_apply]
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases h0i : i = 0
        · subst h0i; simp
        · have hne' : d - i ≠ d := by omega
          rw [ite_eq_right hne', ite_eq_right h0i]
      -- Pick the smallest `i` with `q.coeff i ≠ 0` instead of `0`!
      have hex_i : ∃ i ∈ Finset.range (d + 1), q.coeff i ≠ 0 := ⟨d, Finset.mem_range.mpr (Nat.lt_succ_self _),
        Polynomial.leadingCoeff_ne_zero.mpr hne⟩
      obtain ⟨i0, hi0, hci0⟩ := hex_i
      have hci := congrArg (fun p : Polynomial BaseField => p.coeff (d - i0)) h0
      rw [Polynomial.coeff_zero] at hci; dsimp only [qrev] at hci
      rw [Polynomial.finsetSum_coeff] at hci
      have hi0_le : i0 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi0)
      rw [Finset.sum_eq_single i0] at hci
      · rw [Polynomial.coeff_monomial_apply, ite_eq_left rfl] at hci; exact hci0 hci
      · intro i hi hnei
        rw [Polynomial.coeff_monomial_apply]
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact ite_eq_right (by omega)
      · intro hnot; exact (hnot hi0).elim
    have hrev_zero : Polynomial.aeval tC qrev = 0 := by
      dsimp only [qrev]; rw [map_sum]
      have hmul : tC ^ d * Polynomial.aeval u q = ∑ i ∈ Finset.range (d + 1), Polynomial.aeval tC (Polynomial.monomial (d - i) (q.coeff i)) := by
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [Polynomial.aeval_monomial, Algebra.smul_def]
        have hpow : tC ^ d * u ^ i = tC ^ (d - i) := by
          dsimp only [u]; rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero i htC_ne), ← pow_add, Nat.sub_add_cancel hi_le]
        calc tC ^ d * (algebraMap BaseField K (q.coeff i) * u ^ i)
            = algebraMap BaseField K (q.coeff i) * (tC ^ d * u ^ i) := by ring
          _ = algebraMap BaseField K (q.coeff i) * tC ^ (d - i) := by rw [hpow]
      rw [← hmul, hq, mul_zero]
    exact hrev_ne (transcendental_iff.mp htC_trans qrev hrev_zero)
  let Rinf := Algebra.adjoin BaseField ({u} : Set K)
  have hFt_eq_Fu : Ft = IntermediateField.adjoin BaseField ({u} : Set K) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; rintro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
      have : tC = u⁻¹ := (inv_inv tC).symm
      rw [this]; exact inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton u))
    · rw [IntermediateField.adjoin_le_iff]; rintro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
      exact inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton tC))
  -- Equivalence `eR : Polynomial BaseField ≃ₐ[BaseField] Rinf`!
  let evR : Polynomial BaseField →ₐ[BaseField] Rinf := Polynomial.aeval ⟨u, Algebra.subset_adjoin (Set.mem_singleton u)⟩
  have hevR_val : ∀ q : Polynomial BaseField, (evR q : K) = Polynomial.aeval u q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, Subalgebra.coe_add, ha, hb]
    | monomial n c => simp [evR, Polynomial.aeval_monomial]
  have hevR_inj : Function.Injective evR := by
    rw [injective_iff_map_eq_zero]; intro q hq
    have hK0 : Polynomial.aeval u q = 0 := by
      have h1 := congrArg Subtype.val hq
      rw [← hevR_val q, h1]; rfl
    exact transcendental_iff.mp hu_trans q hK0
  have hevR_surj : Function.Surjective evR := by
    rintro ⟨y, hy⟩
    dsimp only [Rinf] at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨q, rfl⟩ := hy
    exact ⟨q, Subtype.ext (hevR_val q)⟩
  let eR : Polynomial BaseField ≃ₐ[BaseField] Rinf := AlgEquiv.ofBijective evR ⟨hevR_inj, hevR_surj⟩
  have : IsPrincipalIdealRing Rinf := IsPrincipalIdealRing.of_surjective eR.toRingHom eR.surjective
  have : Algebra.IsIntegral Ft K := Algebra.IsIntegral.of_finite Ft K
  -- Clear denominators of algebraic relations of `mkC (X i)` over `Ft` to build integral `y i = d i * mkC (X i)`.
  have hex_int : ∀ i : Fin 4, ∃ d : Rinf, d ≠ 0 ∧ IsIntegral Rinf ((d : K) * mkC (MvPolynomial.X i)) := fun i => by
    let x := mkC (MvPolynomial.X i)
    have hx_alg : IsIntegral Ft x := Algebra.IsIntegral.isIntegral x
    let mp := minpoly Ft x
    have hmp_ne : mp ≠ 0 := minpoly.ne_zero hx_alg
    have hmp_deg : 0 < mp.natDegree := minpoly.natDegree_pos hx_alg
    have hex_frac : ∀ j : Fin (mp.natDegree + 1), ∃ a b : Rinf, b ≠ 0 ∧
        (mp.coeff j.1 : K) = (a : K) / (b : K) := fun j =>
      mem_adjoin_simple_eq_div u (mp.coeff j.1 : K) (hFt_eq_Fu ▸ (mp.coeff j.1).2)
    choose aR bR hbR_ne habR using hex_frac
    let D0 : Rinf := ∏ j : Fin (mp.natDegree + 1), bR j
    have hD0_ne : D0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hbR_ne j
    have hD0K_ne : (D0 : K) ≠ 0 := fun h => hD0_ne (Subtype.ext h)
    let cR : Fin (mp.natDegree + 1) → Rinf := fun j => aR j * ∏ l ∈ Finset.univ.erase j, bR l
    have hcR_eq : ∀ j : Fin (mp.natDegree + 1), (cR j : K) = (D0 : K) * (mp.coeff j.1 : K) := fun j => by
      have hDj : D0 = bR j * ∏ l ∈ Finset.univ.erase j, bR l := (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
      have hbK : (bR j : K) ≠ 0 := fun h => hbR_ne j (Subtype.ext h)
      rw [habR j, hDj]; dsimp only [cR]; push_cast; field_simp [hbK]
    -- Leading coefficient `cR ⟨mp.natDegree, _⟩ = D0 * 1 = D0 ≠ 0`!
    have hlead : cR ⟨mp.natDegree, Nat.lt_succ_self _⟩ = D0 := by
      apply Subtype.ext
      rw [hcR_eq ⟨mp.natDegree, Nat.lt_succ_self _⟩]
      have hmon := (minpoly.monic hx_alg).coeff_natDegree
      rw [hmon]; simp
    -- Now `y := D0 * x` satisfies monic polynomial `∑_{j ≤ n} (cR j * D0^(n - 1 - j)) * Y^j` (`n = mp.natDegree`)!
    let n := mp.natDegree
    let Q : Polynomial Rinf := Polynomial.X ^ n +
      ∑ j : Fin n, Polynomial.monomial j.1 (cR ⟨j.1, by omega⟩ * D0 ^ (n - 1 - j.1))
    refine ⟨D0, hD0_ne, Q, ?_, ?_⟩
    · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_
      · refine Polynomial.natDegree_le_of_degree_le ?_
        refine Polynomial.degree_add_le_of_degree_le (Polynomial.degree_X_pow_le n) ?_
        refine le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
        exact le_trans (Polynomial.degree_monomial_le j.1 _) (WithBot.coe_le_coe.mpr (Nat.le_of_lt j.2))
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff]
        have h0 : ∑ j : Fin n, (Polynomial.monomial j.1 (cR ⟨j.1, by omega⟩ * D0 ^ (n - 1 - j.1))).coeff n = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
        rw [h0, add_zero]
    · have hroot : ∑ j ∈ Finset.range (n + 1), (mp.coeff j : K) * x ^ j = 0 := by
        have h := minpoly.aeval Ft x
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self n)] at h
        simpa [Algebra.smul_def] using h
      have hmul0 : (D0 : K) ^ n * (∑ j ∈ Finset.range (n + 1), (mp.coeff j : K) * x ^ j) = 0 := by
        rw [hroot, mul_zero]
      rw [Finset.mul_sum, Finset.sum_range_succ] at hmul0
      have htop : (D0 : K) ^ n * ((mp.coeff n : K) * x ^ n) = ((D0 : K) * x) ^ n := by
        rw [(minpoly.monic hx_alg).coeff_natDegree]; simp [mul_pow]
      rw [htop] at hmul0
      dsimp only [Q]
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        show Polynomial.eval₂ (algebraMap Rinf K) ((D0 : K) * x)
            (∑ j : Fin n, Polynomial.monomial j.1 (cR ⟨j.1, by omega⟩ * D0 ^ (n - 1 - j.1))) =
            ∑ j : Fin n, Polynomial.eval₂ (algebraMap Rinf K) ((D0 : K) * x)
              (Polynomial.monomial j.1 (cR ⟨j.1, by omega⟩ * D0 ^ (n - 1 - j.1))) from
          map_sum (Polynomial.eval₂RingHom (algebraMap Rinf K) ((D0 : K) * x)) _ _, add_comm]
      rw [← hmul0]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun j => (D0 : K) ^ n * ((mp.coeff j : K) * x ^ j)) n]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval₂_monomial]
      change (cR ⟨j.1, by omega⟩ : K) * (D0 : K) ^ (n - 1 - j.1) * ((D0 : K) * x) ^ j.1 = _
      rw [hcR_eq ⟨j.1, by omega⟩, mul_pow]
      have hexp : 1 + (n - 1 - j.1) + j.1 = n := by omega
      calc (D0 : K) * (mp.coeff j.1 : K) * (D0 : K) ^ (n - 1 - j.1) * ((D0 : K) ^ j.1 * x ^ j.1)
          = (D0 : K) ^ (1 + (n - 1 - j.1) + j.1) * ((mp.coeff j.1 : K) * x ^ j.1) := by
            rw [pow_add, pow_add, pow_one]; ring
        _ = (D0 : K) ^ n * ((mp.coeff j.1 : K) * x ^ j.1) := by rw [hexp]
  choose dR hdR_ne hy_int using hex_int
  let yK : Fin 4 → K := fun i => (dR i : K) * mkC (MvPolynomial.X i)
  let Ainf : Subalgebra BaseField K :=
    Algebra.adjoin BaseField (insert u (Set.range yK))
  have hR_le_A : Rinf ≤ Ainf := by
    rw [Algebra.adjoin_le_iff]; rintro _ h; rw [Set.mem_singleton_iff] at h; subst h
    exact Algebra.subset_adjoin (Set.mem_insert u _)
  have : Algebra.FiniteType BaseField Ainf := by
    refine Algebra.FiniteType.adjoin_of_finite ?_
    exact (Set.finite_range yK).insert u
  letI : Algebra Rinf Ainf := (Subalgebra.inclusion hR_le_A).toAlgebra
  have : IsScalarTower Rinf Ainf K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfin_RA : Module.Finite Rinf Ainf := by
    let genA : Finset Ainf := Finset.univ.image fun i : Fin 4 =>
      (⟨yK i, Algebra.subset_adjoin (Set.mem_insert_of_mem u ⟨i, rfl⟩)⟩ : Ainf)
    have htop_A : Algebra.adjoin Rinf (genA : Set Ainf) = ⊤ := by
      apply eq_top_iff.mpr; rintro ⟨z, hz⟩ _
      have hz' : z ∈ (Algebra.adjoin Rinf (Set.range yK) : Subalgebra Rinf K) := by
        have hle : Ainf ≤ (Algebra.adjoin Rinf (Set.range yK)).restrictScalars BaseField := by
          rw [Algebra.adjoin_le_iff]; rintro w (rfl | ⟨i, rfl⟩)
          · exact (Algebra.adjoin Rinf (Set.range yK)).algebraMap_mem (⟨u, Algebra.subset_adjoin (Set.mem_singleton u)⟩ : Rinf)
          · exact Algebra.subset_adjoin ⟨i, rfl⟩
        exact hle hz
      have hmap : Algebra.adjoin Rinf (Set.range yK) ≤
          (Algebra.adjoin Rinf (genA : Set Ainf)).map (IsScalarTower.toAlgHom Rinf Ainf K) := by
        rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
        exact ⟨⟨yK i, Algebra.subset_adjoin (Set.mem_insert_of_mem u ⟨i, rfl⟩)⟩,
          Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)), rfl⟩
      obtain ⟨w, hwT, hwz⟩ := hmap hz'
      have hweq : w = ⟨z, hz⟩ := Subtype.ext hwz
      exact hweq ▸ hwT
    have hfg : Submodule.FG (⊤ : Submodule Rinf Ainf) := by
      have hgen_int : ∀ x ∈ (genA : Set Ainf), IsIntegral Rinf x := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨q, hqmon, hqev⟩ := hy_int i
        refine ⟨q, hqmon, Subtype.ext ?_⟩
        rw [Polynomial.eval₂_eq_sum_range] at hqev ⊢
        change (Ainf.val : Ainf →+* K) (∑ j ∈ Finset.range (q.natDegree + 1), (algebraMap Rinf Ainf) (q.coeff j) * (⟨yK i, _⟩ : Ainf) ^ j) = 0
        rw [map_sum, ← hqev]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow]; rfl
      have hfg1 := fg_adjoin_of_finite (R := Rinf) genA.finite_toSet hgen_int
      rwa [htop_A] at hfg1
    exact Module.Finite.of_fg_top hfg
  have hfrac_Ainf : IsFractionRing Ainf K := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; exact IsUnit.mk0 (x : K) (fun h => mem_nonZeroDivisors_iff_ne_zero.mp x.2 (Subtype.ext h))
    · intro z
      obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := A) z
      have hmkC_eq : ∀ f : Poly4, algebraMap A K (Ideal.Quotient.mk C f) = mkC f := fun f => by
        simp only [mkC, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']; rfl
      have hA_in : ∀ a : A, ∃ p q : Ainf, q ≠ 0 ∧ algebraMap A K a = (p : K) / (q : K) := fun a => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
        suffices h : ∃ p q : Ainf, q ≠ 0 ∧ mkC f = (p : K) / (q : K) by
          obtain ⟨p, q, hq, heq⟩ := h; exact ⟨p, q, hq, (hmkC_eq f).trans heq⟩
        induction f using MvPolynomial.induction_on with
        | C c => exact ⟨algebraMap BaseField Ainf c, 1, one_ne_zero, by simp [mkC]⟩
        | add f1 f2 hf1 hf2 =>
          obtain ⟨p1, q1, hq1, h1⟩ := hf1; obtain ⟨p2, q2, hq2, h2⟩ := hf2
          have hq1K : (q1 : K) ≠ 0 := fun h => hq1 (Subtype.ext h)
          have hq2K : (q2 : K) ≠ 0 := fun h => hq2 (Subtype.ext h)
          refine ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
          rw [map_add, h1, h2]; push_cast; field_simp [hq1K, hq2K]
        | mul_X f i hf =>
          obtain ⟨p1, q1, hq1, h1⟩ := hf
          let yi : Ainf := ⟨yK i, Algebra.subset_adjoin (Set.mem_insert_of_mem u ⟨i, rfl⟩)⟩
          let di : Ainf := Subalgebra.inclusion hR_le_A (dR i)
          have hdi_ne : di ≠ 0 := fun h => hdR_ne i (Subtype.ext (congrArg (Subtype.val : Ainf → K) h))
          have hdRK : (dR i : K) ≠ 0 := fun h => hdR_ne i (Subtype.ext h)
          refine ⟨p1 * yi, q1 * di, mul_ne_zero hq1 hdi_ne, ?_⟩
          rw [map_mul, h1]; change (p1 : K) / (q1 : K) * mkC (MvPolynomial.X i) = ((p1 : K) * ((dR i : K) * mkC (MvPolynomial.X i))) / ((q1 : K) * (dR i : K))
          field_simp [hdRK]
      obtain ⟨pn, qn, hqn, hne⟩ := hA_in n
      obtain ⟨pd, qd, hqd, hde⟩ := hA_in d
      have hd_ne : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
      have hpd_ne : pd ≠ 0 := by
        intro h0; apply hd_ne; apply IsFractionRing.injective A K
        rw [hde, h0]; simp
      have hqnK : (qn : K) ≠ 0 := fun h => hqn (Subtype.ext h)
      have hqdK : (qd : K) ≠ 0 := fun h => hqd (Subtype.ext h)
      have hpdK : (pd : K) ≠ 0 := fun h => hpd_ne (Subtype.ext h)
      refine ⟨(pn * qd, ⟨qn * pd, mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hqn hpd_ne)⟩), ?_⟩
      change z * ((qn : K) * (pd : K)) = (pn : K) * (qd : K)
      rw [← hnd, hne, hde]; field_simp [hqnK, hqdK, hpdK]
    · intro x y hxy; exact ⟨⟨1, one_mem _⟩, by rw [one_mul, one_mul]; exact Subtype.ext hxy⟩
  -- Normalize `Ainf` and bound `dim_{BaseField} V_M ≤ k * (M + 1)` via opaque-type helper!
  obtain ⟨k, hk_le_r, hVM_dim⟩ :=
    @exists_pole_dim_bound_of_integral_subalgebra BaseField K Rinf Ainf Ft
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfrac_Ainf hfin_RA _ _ _ _ _
      u tC hu_ne htC_ne (inv_mul_cancel₀ htC_ne) hu_trans eR
      (by change (evR Polynomial.X : K) = u; rw [hevR_val, Polynomial.aeval_X]) Subtype.val_injective
      (fun c => mem_adjoin_simple_eq_div u (c : K) (hFt_eq_Fu ▸ c.2)) hsep
  -- Step 5: Construct fixed `q0(tC) ≠ 0` killing all poles of `X 0..3` where `w.val tC ≤ 1`!
  let xs : Fin 4 → K := fun i => mkC (MvPolynomial.X i)
  let G_fin : Finset K := insert tC ((Finset.univ.image xs).filter (· ≠ 0))
  have hG_ne : ∀ x ∈ G_fin, x ≠ 0 := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact htC_ne
    · exact (Finset.mem_filter.mp hx').2
  obtain ⟨U_fin, hU_cov, _, _⟩ := exact_product_formula hsep G_fin hG_ne
  let W_bad := U_fin.filter fun w => w.val tC ≤ 1 ∧ ∃ i : Fin 4, 1 < w.val (xs i)
  let W_pol := U_fin.filter fun w => 1 < w.val tC
  let M0 : ℕ := W_bad.sup fun w => Finset.univ.sup fun i : Fin 4 => poleOrder w (xs i)
  let M1 : ℕ := W_pol.sup fun w => Finset.univ.sup fun i : Fin 4 => poleOrder w (xs i)
  -- For each `w ∈ W_bad`, find nonzero `p_w ∈ Polynomial BaseField` with `w.val (aeval tC p_w) < 1`!
  have hex_pw : ∀ w ∈ W_bad, ∃ p : Polynomial BaseField, p ≠ 0 ∧ w.val (Polynomial.aeval tC p) < 1 := by
    intro w hw
    have hwt : w.val tC ≤ 1 := (Finset.mem_filter.mp hw).2.1
    by_contra hall; push Not at hall
    -- If `∀ p ≠ 0, w.val (aeval tC p) = 1`, then `w.val = 1` on `Ft \ {0}`, hence on `K \ {0}`, contradicting `w.nontrivial`!
    have hval1_poly : ∀ p : Polynomial BaseField, p ≠ 0 → w.val (Polynomial.aeval tC p) = 1 := fun p hp => by
      refine le_antisymm ?_ (hall p hp)
      rw [Polynomial.aeval_eq_sum_range]
      refine w.val.map_sum_le fun j _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      have hc1 : w.val (algebraMap BaseField K (p.coeff j)) ≤ 1 := by
        by_cases h0 : p.coeff j = 0
        · rw [h0, map_zero, map_zero]; exact zero_le
        · rw [w.trivial _ h0]
      simpa using mul_le_mul' hc1 (pow_le_one' hwt j)
    have hval1_Ft : ∀ x : Ft, x ≠ 0 → w.val (x : K) = 1 := fun x hx => by
      obtain ⟨a, b, hb, hdiv⟩ := mem_adjoin_simple_eq_div tC (x : K) x.2
      have hxK : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
      have ha_ne : a ≠ 0 := fun h => hxK (by rw [hdiv, h]; simp)
      have ha2 : (a : K) ∈ (Polynomial.aeval (R := BaseField) tC).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact a.2
      have hb2 : (b : K) ∈ (Polynomial.aeval (R := BaseField) tC).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact b.2
      obtain ⟨pa, hpa⟩ := ha2
      obtain ⟨pb, hpb⟩ := hb2
      have hpa' : Polynomial.aeval tC pa = (a : K) := hpa
      have hpb' : Polynomial.aeval tC pb = (b : K) := hpb
      have hpa_ne : pa ≠ 0 := fun h => ha_ne (Subtype.ext (by rw [← hpa', h, map_zero]; rfl))
      have hpb_ne : pb ≠ 0 := fun h => hb (Subtype.ext (by rw [← hpb', h, map_zero]; rfl))
      rw [hdiv, map_div₀, ← hpa', ← hpb', hval1_poly pa hpa_ne, hval1_poly pb hpb_ne, div_one]
    obtain ⟨y, hy_eq⟩ := w.surj (WithZero.exp (-1 : ℤ))
    have hy_ne : y ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hy_eq; exact WithZero.exp_ne_zero hy_eq.symm
    have hy_val : w.val y ≠ 1 := fun h1 => by
      rw [h1, ← WithZero.exp_zero] at hy_eq
      exact absurd (WithZero.exp_injective hy_eq) (by decide)
    have hval_le1_all : ∀ z : K, z ≠ 0 → w.val z ≤ 1 := fun z hz => by
      let mp := minpoly Ft z
      have hmp_mon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := Ft) z)
      have hdeg := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := Ft) z)
      by_contra hgt; push Not at hgt
      set m := mp.natDegree
      have hpow : z ^ m = -(∑ j ∈ Finset.range m, (mp.coeff j : K) * z ^ j) := by
        have h := minpoly.aeval Ft z
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self m), Finset.sum_range_succ, hmp_mon.coeff_natDegree] at h
        simpa [Algebra.smul_def] using eq_neg_of_add_eq_zero_right h
      have hRHS : w.val (z ^ m) ≤ w.val z ^ (m - 1) := by
        rw [hpow, Valuation.map_neg]
        refine w.val.map_sum_le fun j hj => ?_
        rw [map_mul, map_pow]
        have hc1 : w.val (mp.coeff j : K) ≤ 1 := by
          by_cases h0 : mp.coeff j = 0
          · rw [h0]; simp
          · rw [hval1_Ft _ h0]
        calc w.val (mp.coeff j : K) * w.val z ^ j
            ≤ 1 * w.val z ^ (m - 1) :=
              mul_le_mul' hc1 (pow_le_pow_right₀ (le_of_lt hgt) (by have := Finset.mem_range.mp hj; omega))
          _ = w.val z ^ (m - 1) := one_mul _
      rw [map_pow] at hRHS
      have hlt : w.val z ^ (m - 1) < w.val z ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        simpa using mul_lt_mul_of_pos_left hgt (pow_pos (zero_lt_one.trans hgt) (m - 1))
      exact not_lt_of_ge hRHS hlt
    have hy_le : w.val y ≤ 1 := hval_le1_all y hy_ne
    have hyinv_le : w.val y⁻¹ ≤ 1 := hval_le1_all y⁻¹ (inv_ne_zero hy_ne)
    rw [map_inv₀] at hyinv_le
    have hge1 : (1 : ℤᵐ⁰) ≤ w.val y := by
      have hmul : w.val y * (w.val y)⁻¹ = 1 := mul_inv_cancel₀ ((map_ne_zero w.val).mpr hy_ne)
      by_contra hlt; push Not at hlt
      have hlt1 : w.val y * (w.val y)⁻¹ < 1 := by
        calc w.val y * (w.val y)⁻¹ ≤ w.val y * 1 := mul_le_mul' le_rfl hyinv_le
          _ = w.val y := mul_one _
          _ < 1 := hlt
      exact ne_of_lt hlt1 hmul
    exact hy_val (le_antisymm hy_le hge1)
  choose pw hpw_ne hpw_lt using hex_pw
  -- Step 6: Compare `gradedHilbert (ext5 C) (N, N1, N1, N1, N1)` with `V_M` via `q0`!
  let cs : Fin 4 → Class4 := ![D, unitClass4, unitClass4, unitClass4]
  let B : Low48BentCycle.Family := family4 cs
  have h0B : ∀ i : Fin 5, (0 : Fin 5 →₀ ℕ) ∈ B i := zero_mem_family4 cs
  obtain ⟨p, _, hp, _, _⟩ := K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
    (Low48BentCycle.Generator B) (Low48BentCycle.slot B)
    (Low48BentCycle.gradedIdeal B (ext5 C)) (Low48BentCycle.gradedIdeal B (ext5 C))
    (Low48BentCycle.gradedIdeal_homogeneous B (ext5 C))
    (Low48BentCycle.gradedIdeal_homogeneous B (ext5 C)) le_rfl
  obtain ⟨N0, hN0⟩ := hp
  have hdiag (tG : K1_13_6_2_4_1.Grade) (_ : ∀ j, 0 < tG j) (n : ℕ) :=
    Low48BentCycle.diagonal_hilbert B h0B (ext5 C) tG n
  have hdeg_p : p.totalDegree ≤ 1 := by
    by_contra hgt; push Not at hgt
    let d := p.totalDegree
    have hd2 : 2 ≤ d := hgt
    let pd : MvPolynomial (Fin 5) ℚ := MvPolynomial.homogeneousComponent d p
    have hpd_ne : pd ≠ 0 := by
      have hsup : ∃ α ∈ p.support, 2 ≤ α.sum (fun _ k => k) := by
        rw [MvPolynomial.totalDegree] at hgt; by_contra! hall
        have hle1 : p.support.sup (fun s => s.sum (fun _ k => k)) ≤ 1 :=
          Finset.sup_le fun α hα => Nat.lt_succ_iff.mp (hall α hα)
        omega
      obtain ⟨α, hα, hαd⟩ : ∃ α ∈ p.support, α.sum (fun _ k => k) = d := by
        obtain ⟨α0, hα0, _⟩ := hsup
        obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup' ⟨α0, hα0⟩ (fun s : Fin 5 →₀ ℕ => s.sum (fun _ k => k))
        refine ⟨α, hα, ?_⟩
        dsimp only [d]; rw [MvPolynomial.totalDegree, ← Finset.sup'_eq_sup ⟨α0, hα0⟩]; exact hmax.symm
      intro h0
      have hc := congrArg (fun q : MvPolynomial (Fin 5) ℚ => q.coeff α) h0
      rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_homogeneousComponent,
        ite_eq_left (show Finsupp.degree α = d from hαd)] at hc
      exact MvPolynomial.mem_support_iff.mp hα hc
    have hex_t : ∃ tv : Fin 5 → ℕ, (∀ i, 1 ≤ tv i) ∧ MvPolynomial.eval (fun i => (tv i : ℚ)) pd ≠ 0 := by
      have hgen : ∀ (m0 : ℕ) (q : MvPolynomial (Fin m0) ℚ), q ≠ 0 →
          ∃ tv : Fin m0 → ℕ, (∀ i, 1 ≤ tv i) ∧ MvPolynomial.eval (fun i => (tv i : ℚ)) q ≠ 0 := by
        intro m0; induction m0 with
        | zero =>
          intro q hq; refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
          intro h0; apply hq; apply MvPolynomial.ext; intro s
          have hs : s = 0 := by ext i; exact i.elim0
          subst hs; rw [MvPolynomial.coeff_zero]; rw [MvPolynomial.eval_eq'] at h0
          by_cases h0s : (0 : Fin 0 →₀ ℕ) ∈ q.support
          · have hsub : q.support = {0} := by
              ext s'; simp only [Finset.mem_singleton]
              exact ⟨fun _ => by ext i; exact i.elim0, fun h => h ▸ h0s⟩
            rw [hsub, Finset.sum_singleton] at h0; simpa using h0
          · exact MvPolynomial.notMem_support_iff.mp h0s
        | succ m0 ih =>
          intro q hq
          let q' := MvPolynomial.finSuccEquiv ℚ m0 q
          have hq'_ne : q' ≠ 0 := fun h => hq ((MvPolynomial.finSuccEquiv ℚ m0).injective (h.trans (map_zero _).symm))
          have hcoeff_ne : q'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq'_ne
          obtain ⟨t', ht'1, ht'ne⟩ := ih q'.leadingCoeff hcoeff_ne
          let u0 : Polynomial ℚ := q'.map (MvPolynomial.eval (fun i => (t' i : ℚ)))
          have hu_ne : u0 ≠ 0 := by
            intro h0; apply ht'ne
            have hc := congrArg (fun p : Polynomial ℚ => p.coeff q'.natDegree) h0
            rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc; exact hc
          have hex_a : ∃ a : ℕ, 1 ≤ a ∧ u0.eval (a : ℚ) ≠ 0 := by
            by_contra! hall
            let S0 : Finset ℚ := (Finset.range (u0.natDegree + 1)).image (fun n => ((n + 1 : ℕ) : ℚ))
            have hS_sub : S0 ⊆ u0.roots.toFinset := fun x hx => by
              obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
              exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hu_ne).mpr (hall (n + 1) (by omega)))
            have hS_card : S0.card = u0.natDegree + 1 := by
              rw [Finset.card_image_of_injective _ (fun a b h => Nat.succ.inj (by exact_mod_cast h)), Finset.card_range]
            have := Finset.card_le_card hS_sub
            have := (Multiset.toFinset_card_le u0.roots).trans (Polynomial.card_roots' u0); omega
          obtain ⟨a, ha1, hane⟩ := hex_a
          refine ⟨Fin.cons a t', fun i => Fin.cases ha1 ht'1 i, ?_⟩
          have heval : MvPolynomial.eval (fun i => (((Fin.cons a t' : Fin (m0 + 1) → ℕ) i : ℕ) : ℚ)) q = u0.eval (a : ℚ) := by
            have h1 := MvPolynomial.eval_eq_eval_mv_eval' (s := fun i => (t' i : ℚ)) (y := (a : ℚ)) q
            have hfun : Fin.cons (a : ℚ) (fun i => (t' i : ℚ)) = fun i => (((Fin.cons a t' : Fin (m0 + 1) → ℕ) i : ℕ) : ℚ) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [← hfun, h1]
          rw [heval]; exact hane
      exact hgen 5 pd hpd_ne
    obtain ⟨tv, htv1, htvne⟩ := hex_t
    let tG : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm tv
    let qn : Polynomial ℚ :=
      ∑ α ∈ p.support, Polynomial.C (p.coeff α * ∏ i : Fin 5, (tv i : ℚ) ^ α i) *
        Polynomial.X ^ (α.sum fun _ k => k)
    have hqn_eval : ∀ n : ℕ, qn.eval (n : ℚ) = p.eval (fun i => ((n * tv i : ℕ) : ℚ)) := fun n => by
      dsimp only [qn]; rw [← Polynomial.coe_evalRingHom, map_sum, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul, mul_pow, Finset.prod_mul_distrib]
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.prod_pow_eq_pow_sum]; ring
    have hqn_coeff_d : qn.coeff d = MvPolynomial.eval (fun i => (tv i : ℚ)) pd := by
      dsimp only [qn, pd]; rw [Polynomial.finsetSum_coeff, MvPolynomial.eval_eq']
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hsup_sub : (MvPolynomial.homogeneousComponent d p).support ⊆ p.support := fun α hα => by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
        split_ifs at hα
        · exact MvPolynomial.mem_support_iff.mpr hα
        · exact (hα rfl).elim
      rw [Finset.sum_subset hsup_sub (fun α _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul])]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.coeff_homogeneousComponent]
      have hdeg_eq : (Finsupp.degree α = d) ↔ (d = α.sum fun _ k => k) := eq_comm
      by_cases hαd : Finsupp.degree α = d
      · rw [ite_eq_left hαd, ite_eq_left (hdeg_eq.mp hαd), mul_one]
      · rw [ite_eq_right hαd, ite_eq_right (mt hdeg_eq.mpr hαd), mul_zero, zero_mul]
    have hqn_deg : d ≤ qn.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hqn_coeff_d]; exact htvne)
    have hqn_eq : qn = MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 C) tG) := by
      apply MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0)
      intro n hn
      have hnt_ge : ∀ i : Fin 5, N0 ≤ (n • tG) i := fun i => by change N0 ≤ n * tv i; have := htv1 i; nlinarith
      rw [hqn_eval n, show p.eval (fun i => ((n * tv i : ℕ) : ℚ)) = p.eval (fun i => (((n • tG) i : ℕ) : ℚ)) from rfl,
        hN0 (n • tG) hnt_ge]
      exact congrArg (Nat.cast (R := ℚ)) (Low48BentCycle.diagonal_hilbert B h0B (ext5 C) tG n)
    have hdiag_dim : (MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 C) tG)).natDegree ≤ 1 := by
      let φ := MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B tG)
      let ψ : (MvPolynomial (Low48BentCycle.diagonalExponents B tG) GeoField ⧸
          Low48BentCycle.diagonalIdeal B (ext5 C) tG) →ₐ[GeoField] (K1_13_6_2.GeoJets5 ⧸ ext5 C) :=
        Ideal.quotientMapₐ (ext5 C) φ le_rfl
      exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective ψ
        (Ideal.quotientMap_injective' (H := le_rfl) le_rfl)).trans (K1_13_6_2_4_2.hilbert_degree_le hdim)
    rw [hqn_eq] at hqn_deg; omega
  have hlin : ∀ tv : Fin 5 → ℚ, p.eval tv = p.coeff 0 + ∑ i : Fin 5, p.coeff (Finsupp.single i 1) * tv i := by
    intro tv; rw [MvPolynomial.eval_eq']
    let Slin : Finset (Fin 5 →₀ ℕ) := insert 0 (Finset.univ.image fun i : Fin 5 => Finsupp.single i 1)
    have hsub : p.support ⊆ Slin := fun α hα => by
      have hle : α.sum (fun _ k => k) ≤ 1 := (MvPolynomial.le_totalDegree hα).trans hdeg_p
      by_cases h0 : α = 0
      · subst h0; exact Finset.mem_insert_self _ _
      · have hex : ∃ i : Fin 5, α i ≠ 0 := by by_contra! hall; exact h0 (Finsupp.ext hall)
        obtain ⟨i, hi⟩ := hex
        have hsum_eq : ∑ j : Fin 5, α j ≤ 1 := by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
        have hsingle : α = Finsupp.single i 1 := by
          ext j; by_cases hij : j = i
          · subst hij; have := Finset.single_le_sum (f := fun k => α k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j); simp; omega
          · have hpair := Finset.sum_le_sum_of_subset (f := fun k => α k) (Finset.subset_univ {i, j})
            rw [Finset.sum_pair (Ne.symm hij)] at hpair; simp [Ne.symm hij]; omega
        rw [hsingle]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [Finset.sum_subset hsub (fun α _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul])]
    have h0not : (0 : Fin 5 →₀ ℕ) ∉ Finset.univ.image (fun i : Fin 5 => Finsupp.single i 1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi; have := congrArg (fun s : Fin 5 →₀ ℕ => s i) hi; simp at this
    rw [Finset.sum_insert h0not]
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    congr 1
    rw [Finset.sum_image (fun i _ j _ heq => by
      by_contra hne; have := congrArg (fun s : Fin 5 →₀ ℕ => s i) heq; simp [hne] at this)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun h => (h (Finset.mem_univ i)).elim)]
    simp
  have hcur_eq : curveDeg4 C D = p.coeff (Finsupp.single 0 1) / 2 := by
    have hm0 := Low48BentCycle.mixedDegree_eq B (ext5 C) {0} ⟨N0, hN0⟩ hdiag
    have hsq : K1_13_6_2_4_1.squarefree ({0} : Finset (Fin 5)) = Finsupp.single 0 1 := by
      ext j; fin_cases j <;> simp [K1_13_6_2_4_1.squarefree, K1_13_6_2_4_1.unitGrade]
    rw [hsq, Finset.card_singleton, pow_one] at hm0
    have himg : ({0} : Finset (Fin 4)).image Fin.castSucc = ({0} : Finset (Fin 5)) := by decide
    change Low48BentCycle.mixedDegree B (ext5 C) (({0} : Finset (Fin 4)).image Fin.castSucc) = _
    rw [himg, hm0]
  let N1 : ℕ := max N0 1
  -- Fixed multiplier `q0 = ∏_{w ∈ W_bad} pw w ^ (12 * N1 * M0)` killing poles of `6 N1 • unitClass3` on `w.val tC ≤ 1`!
  let q0 : Polynomial BaseField := ∏ w ∈ W_bad.attach, (pw w.1 w.2) ^ (12 * N1 * M0)
  have hq0_ne : q0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (hpw_ne w.1 w.2)
  have hq0K_ne : Polynomial.aeval tC q0 ≠ 0 := fun h => hq0_ne (transcendental_iff.mp htC_trans q0 h)
  let M_const : ℕ := 12 * N1 * M1 + q0.natDegree
  have hub : ∀ N : ℕ, N1 ≤ N →
      p.coeff 0 + p.coeff (Finsupp.single 0 1) * (N : ℚ) +
        (∑ i ∈ Finset.univ.erase (0 : Fin 5), p.coeff (Finsupp.single i 1) * (N1 : ℚ)) ≤
      ((k * (2 * N + M_const + 1) : ℕ) : ℚ) := by
    intro N hN
    let tG : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm (fun i => if i = 0 then N else N1)
    have ht_apply : ∀ i : Fin 5, tG i = if i = 0 then N else N1 := fun _ => rfl
    have ht_ge : ∀ i : Fin 5, N0 ≤ tG i := fun i => by rw [ht_apply]; split_ifs <;> omega
    have hfin_eq : (Module.finrank GeoField
        ((MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)).map
          (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) =
        p.coeff 0 + p.coeff (Finsupp.single 0 1) * (N : ℚ) +
        (∑ i ∈ Finset.univ.erase (0 : Fin 5), p.coeff (Finsupp.single i 1) * (N1 : ℚ)) := by
      have h1 := Low48BentCycle.diagonal_hilbert B h0B (ext5 C) tG 1
      rw [one_smul] at h1
      have haff := K1_13_6_2_4_1_2.quotient_image_finrank
        (MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B tG) GeoField 1)
        (Low48BentCycle.diagonalIdeal B (ext5 C) tG) (ext5 C)
        (MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B tG))
        le_rfl (fun _ _ h => h)
      have hzero_diag : (0 : (Fin 5 →₀ ℕ)) ∈ Low48BentCycle.diagonalExponents B tG :=
        ⟨fun _ _ => 0, fun i _ => h0B i, by simp⟩
      have himg' : (MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B tG) GeoField 1).map
          (MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B tG)).toLinearMap =
          MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG) := by
        simpa only [one_smul] using K1_13_6_2_4_1_2.affine_image (Low48BentCycle.diagonalExponents B tG) hzero_diag 1
      have hq : K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B) (Low48BentCycle.gradedIdeal B (ext5 C)) tG =
          Module.finrank GeoField
            ((MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)).map
              (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) := by
        rw [h1]
        change Module.finrank GeoField
            ((MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B tG) GeoField 1).map
              (Ideal.Quotient.mkₐ GeoField (Low48BentCycle.diagonalIdeal B (ext5 C) tG)).toLinearMap) = _
        rw [haff, himg']
      have hN0t : MvPolynomial.eval (fun j => (tG j : ℚ)) p =
          (K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B) (Low48BentCycle.gradedIdeal B (ext5 C)) tG : ℚ) :=
        hN0 tG ht_ge
      rw [← hq, ← hN0t, hlin, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
      have ht0 : (tG 0 : ℚ) = (N : ℚ) := by simp [ht_apply]
      rw [ht0, ← add_assoc]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => by simp [ht_apply, (Finset.mem_erase.mp hi).1])
    rw [← hfin_eq]; refine Nat.cast_le.mpr ?_
    -- Define `S4 := { u : Fin 4 →₀ ℕ | emb45Exp u ∈ diagonalExponents B tG }` and `W_base := span_{BaseField} { mkC (monomial u 1) | u ∈ S4 }`.
    let S4 : Set (Fin 4 →₀ ℕ) := {v | Koala7000.Bezout3Cap.emb45Exp v ∈ Low48BentCycle.diagonalExponents B tG}
    let W_base : Submodule BaseField K :=
      Submodule.span BaseField ((fun v : Fin 4 →₀ ℕ => mkC (MvPolynomial.monomial v 1)) '' S4)
    let W_mul : Submodule BaseField K := W_base.map (LinearMap.mulLeft BaseField (Polynomial.aeval tC q0))
    -- Prove every generator `aeval tC q0 * mkC (monomial v 1)` (`v ∈ S4`) satisfies `w.val ≤ max 1 (w.val tC) ^ (2 N + M_const)`!
    have hW_mul_bound : ∀ f ∈ W_mul, ∀ w : Place BaseField K, w.val f ≤ max 1 (w.val tC) ^ (2 * N + M_const) := by
      -- First prove on generators `v ∈ S4`, then extend to the `BaseField`-span via ultrametric triangle inequality!
      have hgen_bound : ∀ v ∈ S4, ∀ w : Place BaseField K,
          w.val (Polynomial.aeval tC q0 * mkC (MvPolynomial.monomial v 1)) ≤ max 1 (w.val tC) ^ (2 * N + M_const) := by
        intro v hv w
        obtain ⟨g, hg, hsum⟩ := hv
        -- Split `v = v0 + vrest`, where `v0` comes from slot 0 (`2 * N • D`) and `vrest` from slots 1, 2, 3 (`totalDegree ≤ 12 * N1`)!
        have hproj4 : ∀ s : Fin 5 →₀ ℕ, s 4 = 0 →
            Koala7000.Bezout3Cap.emb45Exp (Finsupp.equivFunOnFinite.symm fun i : Fin 4 => s i.castSucc) = s := fun s hs4 => by
          ext j; refine Fin.lastCases ?_ (fun i => ?_) j
          · change Koala7000.Bezout3Cap.emb45Exp _ 4 = s 4
            rw [Koala7000.Bezout3Cap.emb45Exp_apply_last, hs4]
          · rw [Koala7000.Bezout3Cap.emb45Exp_apply_castSucc]; rfl
        have hg4 : ∀ i : Fin 5, ∀ a : Fin (tG i), (g i a) 4 = 0 := fun i a => by
          have hv4 : (Koala7000.Bezout3Cap.emb45Exp v) 4 = 0 := Koala7000.Bezout3Cap.emb45Exp_apply_last v
          rw [hsum] at hv4
          simp only [finsupp_sum_apply] at hv4
          have h1 := (Finset.sum_eq_zero_iff.mp hv4) i (Finset.mem_univ i)
          exact (Finset.sum_eq_zero_iff.mp h1) a (Finset.mem_univ a)
        -- Every `g 0 a` lies in `Support4Cap5 (scaleClass4 2 D)`, which splits as `a1 + a2` with `a1, a2 ∈ Support4Cap D`!
        have hg0_val : ∀ a : Fin (tG 0),
            w.val (mkC (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin 4 => (g 0 a) j.castSucc) 1)) ≤
              max 1 (w.val tC) ^ 2 := fun a => by
          have hga : g 0 a ∈ Support4Cap5 (scaleClass4 2 D) := hg 0 a
          have h2 : scaleClass4 2 D = addClass4 D D := by
            rcases D with ⟨⟨d1, t1, u1, w1⟩, a1⟩
            simp only [scaleClass4, addClass4, scaleCap4, addCap4, Prod.mk.injEq]
            refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
          rw [h2, ← support4Cap5_add hD_ch hD_ch] at hga
          obtain ⟨s1, hs1, s2, hs2, hseq⟩ := Set.mem_add.mp hga
          rw [support4Cap5_eq_image] at hs1 hs2
          obtain ⟨u1, hu1, rfl⟩ := hs1; obtain ⟨u2, hu2, rfl⟩ := hs2
          have heq4 : (Finsupp.equivFunOnFinite.symm fun j : Fin 4 => (g 0 a) j.castSucc) = u1 + u2 := by
            ext j; change (g 0 a) j.castSucc = u1 j + u2 j
            rw [← hseq, Finsupp.add_apply, Koala7000.Bezout3Cap.emb45Exp_apply_castSucc,
              Koala7000.Bezout3Cap.emb45Exp_apply_castSucc]
          rw [heq4, show MvPolynomial.monomial (u1 + u2) (1 : BaseField) =
              MvPolynomial.monomial u1 1 * MvPolynomial.monomial u2 1 by rw [MvPolynomial.monomial_mul_monomial, one_mul],
            map_mul, map_mul, pow_two]
          exact mul_le_mul' (hdom_val w u1 hu1) (hdom_val w u2 hu2)
        -- Every `g i a` for `i ∈ {1, 2, 3}` has `totalDegree ≤ 4` (since `Support4Cap5 (2 • unitClass4)` has `u0+u1+u2 ≤ 2, u3 ≤ 2`)!
        have hgr_deg : ∀ (i : Fin 5) (a : Fin (tG i)), i ≠ 0 →
            (g i a) 0 + (g i a) 1 + (g i a) 2 + (g i a) 3 ≤ 4 := fun i a hi0 => by
          have hga := hg i a
          fin_cases i
          · exact (hi0 rfl).elim
          · change g _ a ∈ Support4Cap5 (scaleClass4 2 unitClass4) at hga
            have h1 : (g _ a) 0 + (g _ a) 1 + (g _ a) 2 ≤ 2 := hga.2.2.2.2.1
            have h3 : (g _ a) 3 ≤ 2 := hga.1
            omega
          · change g _ a ∈ Support4Cap5 (scaleClass4 2 unitClass4) at hga
            have h1 : (g _ a) 0 + (g _ a) 1 + (g _ a) 2 ≤ 2 := hga.2.2.2.2.1
            have h3 : (g _ a) 3 ≤ 2 := hga.1
            omega
          · change g _ a ∈ Support4Cap5 (scaleClass4 2 unitClass4) at hga
            have h1 : (g _ a) 0 + (g _ a) 1 + (g _ a) 2 ≤ 2 := hga.2.2.2.2.1
            have h3 : (g _ a) 3 ≤ 2 := hga.1
            omega
          · change g 4 a ∈ Koala7000.Bezout3Cap.lastSlotSet at hga
            rcases hga with h0 | h1
            · simp [h0]
            · rw [Set.mem_singleton_iff] at h1
              change (g 4 a) 0 + (g 4 a) 1 + (g 4 a) 2 + (g 4 a) 3 ≤ 4
              rw [h1]; simp
        -- Decompose `v = v0 + vrest`!
        let v0 : Fin 4 →₀ ℕ := ∑ a : Fin (tG 0), Finsupp.equivFunOnFinite.symm fun j : Fin 4 => (g 0 a) j.castSucc
        let vrest : Fin 4 →₀ ℕ := ∑ i ∈ Finset.univ.erase (0 : Fin 5), ∑ a : Fin (tG i),
          Finsupp.equivFunOnFinite.symm fun j : Fin 4 => (g i a) j.castSucc
        have hv_split : v = v0 + vrest := by
          ext j
          have h1 : v j = (Koala7000.Bezout3Cap.emb45Exp v) j.castSucc :=
            (Koala7000.Bezout3Cap.emb45Exp_apply_castSucc v j).symm
          rw [h1, hsum]; simp only [v0, vrest, Finsupp.add_apply, finsupp_sum_apply]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]; rfl
        have hv0_val : w.val (mkC (MvPolynomial.monomial v0 1)) ≤ max 1 (w.val tC) ^ (2 * N) := by
          have hmon : MvPolynomial.monomial v0 (1 : BaseField) =
              ∏ a : Fin (tG 0), MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin 4 => (g 0 a) j.castSucc) 1 := by
            dsimp only [v0]
            induction (Finset.univ : Finset (Fin (tG 0))) using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.monomial_mul_monomial, one_mul]
          rw [hmon, map_prod, map_prod]
          calc ∏ a : Fin (tG 0), w.val (mkC (MvPolynomial.monomial _ 1))
              ≤ ∏ _a : Fin (tG 0), max 1 (w.val tC) ^ 2 := Finset.prod_le_prod' fun a _ => hg0_val a
            _ = (max 1 (w.val tC) ^ 2) ^ (tG 0) := by simp
            _ = max 1 (w.val tC) ^ (2 * N) := by rw [← pow_mul, ht_apply]; simp
        have hvrest_deg : vrest 0 + vrest 1 + vrest 2 + vrest 3 ≤ 12 * N1 := by
          simp only [vrest, finsupp_sum_apply]
          have hsum_eq : (∑ i ∈ Finset.univ.erase (0 : Fin 5), ∑ a : Fin (tG i), (g i a) 0) +
              (∑ i ∈ Finset.univ.erase (0 : Fin 5), ∑ a : Fin (tG i), (g i a) 1) +
              (∑ i ∈ Finset.univ.erase (0 : Fin 5), ∑ a : Fin (tG i), (g i a) 2) +
              (∑ i ∈ Finset.univ.erase (0 : Fin 5), ∑ a : Fin (tG i), (g i a) 3) =
              ∑ i ∈ Finset.univ.erase (0 : Fin 5), ∑ a : Fin (tG i),
                ((g i a) 0 + (g i a) 1 + (g i a) 2 + (g i a) 3) := by
            simp only [Finset.sum_add_distrib]
          change (∑ i ∈ Finset.univ.erase (0 : Fin 5), ∑ a : Fin (tG i), (g i a) 0) +
              (∑ i ∈ Finset.univ.erase (0 : Fin 5), ∑ a : Fin (tG i), (g i a) 1) +
              (∑ i ∈ Finset.univ.erase (0 : Fin 5), ∑ a : Fin (tG i), (g i a) 2) +
              (∑ i ∈ Finset.univ.erase (0 : Fin 5), ∑ a : Fin (tG i), (g i a) 3) ≤ 12 * N1
          rw [hsum_eq]
          -- Note slot 4 has 0! Wait: slots 1, 2, 3 each have `tG i = N1` and bound `≤ 4`, slot 4 has bound `0`!
          have h4 : ∀ a : Fin (tG 4), (g 4 a) 0 + (g 4 a) 1 + (g 4 a) 2 + (g 4 a) 3 = 0 := fun a => by
            have hga : g 4 a ∈ Koala7000.Bezout3Cap.lastSlotSet := hg 4 a
            rcases hga with h0 | h1
            · simp [h0]
            · rw [Set.mem_singleton_iff] at h1; rw [h1]; simp
          have h123 : ∀ i : Fin 5, i = 1 ∨ i = 2 ∨ i = 3 →
              ∑ a : Fin (tG i), ((g i a) 0 + (g i a) 1 + (g i a) 2 + (g i a) 3) ≤ 4 * N1 := fun i hi => by
            have hne0 : i ≠ 0 := by rcases hi with rfl | rfl | rfl <;> decide
            calc _ ≤ ∑ _a : Fin (tG i), 4 := Finset.sum_le_sum fun a _ => hgr_deg i a hne0
              _ = N1 * 4 := by simp [ht_apply, hne0]
              _ = 4 * N1 := mul_comm _ _
          have herase : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
          rw [herase]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
            not_false_eq_true, Finset.sum_singleton]
          have s1 := h123 1 (Or.inl rfl)
          have s2 := h123 2 (Or.inr (Or.inl rfl))
          have s3 := h123 3 (Or.inr (Or.inr rfl))
          have s4 : ∑ a : Fin (tG 4), ((g 4 a) 0 + (g 4 a) 1 + (g 4 a) 2 + (g 4 a) 3) = 0 :=
            Finset.sum_eq_zero fun a _ => h4 a
          omega
        -- Bound `w.val (aeval tC q0 * mkC (monomial vrest 1)) ≤ max 1 (w.val tC) ^ M_const`!
        have hvrest_q0 : w.val (Polynomial.aeval tC q0 * mkC (MvPolynomial.monomial vrest 1)) ≤
            max 1 (w.val tC) ^ M_const := by
          have hmon_prod : mkC (MvPolynomial.monomial vrest 1) = ∏ i : Fin 4, xs i ^ vrest i := by
            rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
            refine Finset.prod_congr rfl fun i _ => map_pow mkC (MvPolynomial.X i) (vrest i)
          rw [hmon_prod, map_mul, map_prod w.val (fun i : Fin 4 => xs i ^ vrest i)]
          by_cases hwt : w.val tC ≤ 1
          · rw [max_eq_left hwt, one_pow]
            by_cases hex_pol : ∃ i : Fin 4, 1 < w.val (xs i)
            · -- `w ∈ W_bad`!
              obtain ⟨i0, hi0⟩ := hex_pol
              have hxs0_ne : xs i0 ≠ 0 := fun h => by rw [h, map_zero] at hi0; exact (not_lt_of_ge zero_le) hi0
              have hwU : w ∈ U_fin := hU_cov (xs i0) (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩, hxs0_ne⟩)) w (ne_of_gt hi0)
              have hw_bad : w ∈ W_bad := Finset.mem_filter.mpr ⟨hwU, hwt, i0, hi0⟩
              have hq0_le : w.val (Polynomial.aeval tC q0) ≤ WithZero.exp (-(12 * N1 * M0 : ℤ)) := by
                dsimp only [q0]; rw [map_prod, map_prod]
                have hle_each : ∀ w' : {x // x ∈ W_bad}, w.val (Polynomial.aeval tC (pw w'.1 w'.2 ^ (12 * N1 * M0))) ≤ 1 := fun w' => by
                  rw [map_pow, map_pow]
                  refine pow_le_one' ?_ _
                  rw [Polynomial.aeval_eq_sum_range]
                  refine w.val.map_sum_le fun j _ => ?_
                  rw [Algebra.smul_def, map_mul, map_pow]
                  have hc1 : w.val (algebraMap BaseField K ((pw w'.1 w'.2).coeff j)) ≤ 1 := by
                    by_cases hc0 : (pw w'.1 w'.2).coeff j = 0
                    · rw [hc0, map_zero, map_zero]; exact zero_le
                    · rw [w.trivial _ hc0]
                  simpa using mul_le_mul' hc1 (pow_le_one' hwt j)
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach W_bad ⟨w, hw_bad⟩)]
                have hrest_le : ∏ w' ∈ W_bad.attach.erase ⟨w, hw_bad⟩,
                    w.val (Polynomial.aeval tC (pw w'.1 w'.2 ^ (12 * N1 * M0))) ≤ 1 :=
                  Finset.prod_le_one' fun w' _ => hle_each w'
                have hself : w.val (Polynomial.aeval tC (pw w hw_bad ^ (12 * N1 * M0))) ≤ WithZero.exp (-(12 * N1 * M0 : ℤ)) := by
                  rw [map_pow, map_pow]
                  have hlt1 : w.val (Polynomial.aeval tC (pw w hw_bad)) < 1 := hpw_lt w hw_bad
                  have hne0 : Polynomial.aeval tC (pw w hw_bad) ≠ 0 := fun h => hpw_ne w hw_bad (transcendental_iff.mp htC_trans _ h)
                  have hlog_neg : WithZero.log (w.val (Polynomial.aeval tC (pw w hw_bad))) ≤ -1 := by
                    have hlt0 : WithZero.log (w.val (Polynomial.aeval tC (pw w hw_bad))) < 0 :=
                      (WithZero.log_lt_iff_lt_exp ((map_ne_zero w.val).mpr hne0)).mpr (by simpa using hlt1)
                    omega
                  have hle_exp : w.val (Polynomial.aeval tC (pw w hw_bad)) ≤ WithZero.exp (-1) :=
                    (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hne0)).mp hlog_neg
                  calc w.val (Polynomial.aeval tC (pw w hw_bad)) ^ (12 * N1 * M0)
                      ≤ (WithZero.exp (-1)) ^ (12 * N1 * M0) := pow_le_pow_left' hle_exp _
                    _ = WithZero.exp (-(12 * N1 * M0 : ℤ)) := by
                        rw [← WithZero.exp_nsmul]; congr 1; simp
                simpa using mul_le_mul' hself hrest_le
              have hprod_le : ∏ i : Fin 4, w.val (xs i ^ vrest i) ≤ WithZero.exp ((12 * N1 * M0 : ℤ)) := by
                have heach : ∀ i : Fin 4, w.val (xs i ^ vrest i) ≤ WithZero.exp ((M0 * vrest i : ℕ) : ℤ) := fun i => by
                  rw [map_pow]
                  have hxi : w.val (xs i) ≤ WithZero.exp (M0 : ℤ) := by
                    by_cases hle1 : w.val (xs i) ≤ 1
                    · exact hle1.trans (by simpa using WithZero.exp_le_exp.mpr (Nat.cast_nonneg M0))
                    · push Not at hle1
                      have hne : xs i ≠ 0 := fun h => by rw [h, map_zero] at hle1; exact (not_lt_of_ge zero_le) hle1
                      have hpo : poleOrder w (xs i) ≤ M0 :=
                        le_trans (Finset.le_sup (f := fun j : Fin 4 => poleOrder w (xs j)) (Finset.mem_univ i))
                          (Finset.le_sup (f := fun w' => Finset.univ.sup fun j : Fin 4 => poleOrder w' (xs j)) hw_bad)
                      have hlog : WithZero.log (w.val (xs i)) ≤ (M0 : ℤ) := by
                        have hpos : 0 ≤ WithZero.log (w.val (xs i)) :=
                          (WithZero.le_log_iff_exp_le ((map_ne_zero w.val).mpr hne)).mpr (by simpa using le_of_lt hle1)
                        have hpo_eq : (poleOrder w (xs i) : ℤ) = WithZero.log (w.val (xs i)) := Int.toNat_of_nonneg hpos
                        omega
                      exact (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hne)).mp hlog
                  calc w.val (xs i) ^ vrest i ≤ (WithZero.exp (M0 : ℤ)) ^ vrest i := pow_le_pow_left' hxi _
                    _ = WithZero.exp ((M0 * vrest i : ℕ) : ℤ) := by rw [← WithZero.exp_nsmul]; congr 1; push_cast; ring
                calc ∏ i : Fin 4, w.val (xs i ^ vrest i)
                    ≤ ∏ i : Fin 4, WithZero.exp ((M0 * vrest i : ℕ) : ℤ) := Finset.prod_le_prod' fun i _ => heach i
                  _ = WithZero.exp (∑ i : Fin 4, ((M0 * vrest i : ℕ) : ℤ)) := by
                      rw [Fin.prod_univ_four, Fin.sum_univ_four]
                      simp only [← WithZero.exp_add, add_assoc]
                  _ ≤ WithZero.exp ((12 * N1 * M0 : ℤ)) := by
                      apply WithZero.exp_le_exp.mpr
                      rw [Fin.sum_univ_four]; push_cast
                      have : M0 * (vrest 0 + vrest 1 + vrest 2 + vrest 3) ≤ M0 * (12 * N1) := Nat.mul_le_mul_left M0 hvrest_deg
                      have hZ : ((M0 * (vrest 0 + vrest 1 + vrest 2 + vrest 3) : ℕ) : ℤ) ≤ ((M0 * (12 * N1) : ℕ) : ℤ) := by
                        exact_mod_cast this
                      push_cast at hZ; linarith
              calc w.val (Polynomial.aeval tC q0) * ∏ i : Fin 4, w.val (xs i ^ vrest i)
                  ≤ WithZero.exp (-(12 * N1 * M0 : ℤ)) * WithZero.exp ((12 * N1 * M0 : ℤ)) := mul_le_mul' hq0_le hprod_le
                _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
            · push Not at hex_pol
              have hq0_le1 : w.val (Polynomial.aeval tC q0) ≤ 1 := by
                rw [Polynomial.aeval_eq_sum_range]
                refine w.val.map_sum_le fun j _ => ?_
                rw [Algebra.smul_def, map_mul, map_pow]
                have hc1 : w.val (algebraMap BaseField K (q0.coeff j)) ≤ 1 := by
                  by_cases hc0 : q0.coeff j = 0
                  · rw [hc0, map_zero, map_zero]; exact zero_le
                  · rw [w.trivial _ hc0]
                simpa using mul_le_mul' hc1 (pow_le_one' hwt j)
              have hprod_le1 : ∏ i : Fin 4, w.val (xs i ^ vrest i) ≤ 1 :=
                Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hex_pol i) _
              simpa using mul_le_mul' hq0_le1 hprod_le1
          · push Not at hwt
            rw [max_eq_right (le_of_lt hwt)]
            have hwU : w ∈ U_fin := hU_cov tC (Finset.mem_insert_self _ _) w (ne_of_gt hwt)
            have hw_pol : w ∈ W_pol := Finset.mem_filter.mpr ⟨hwU, hwt⟩
            have hq0_le : w.val (Polynomial.aeval tC q0) ≤ w.val tC ^ q0.natDegree := by
              rw [Polynomial.aeval_eq_sum_range]
              refine w.val.map_sum_le fun j hj => ?_
              rw [Algebra.smul_def, map_mul, map_pow]
              have hc1 : w.val (algebraMap BaseField K (q0.coeff j)) ≤ 1 := by
                by_cases hc0 : q0.coeff j = 0
                · rw [hc0, map_zero, map_zero]; exact zero_le
                · rw [w.trivial _ hc0]
              calc w.val (algebraMap BaseField K (q0.coeff j)) * w.val tC ^ j
                  ≤ 1 * w.val tC ^ q0.natDegree :=
                    mul_le_mul' hc1 (pow_le_pow_right₀ (le_of_lt hwt) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
                _ = w.val tC ^ q0.natDegree := one_mul _
            have hprod_le : ∏ i : Fin 4, w.val (xs i ^ vrest i) ≤ w.val tC ^ (12 * N1 * M1) := by
              have hlogt : 1 ≤ WithZero.log (w.val tC) := by
                have hgt0 : 0 < WithZero.log (w.val tC) :=
                  (WithZero.lt_log_iff_exp_lt ((map_ne_zero w.val).mpr htC_ne)).mpr (by simpa using hwt)
                omega
              have heach : ∀ i : Fin 4, w.val (xs i) ≤ w.val tC ^ M1 := fun i => by
                by_cases hle1 : w.val (xs i) ≤ 1
                · exact hle1.trans (one_le_pow₀ (le_of_lt hwt))
                · push Not at hle1
                  have hne : xs i ≠ 0 := fun h => by rw [h, map_zero] at hle1; exact (not_lt_of_ge zero_le) hle1
                  have hpo : poleOrder w (xs i) ≤ M1 :=
                    le_trans (Finset.le_sup (f := fun j : Fin 4 => poleOrder w (xs j)) (Finset.mem_univ i))
                      (Finset.le_sup (f := fun w' => Finset.univ.sup fun j : Fin 4 => poleOrder w' (xs j)) hw_pol)
                  have hlogx : WithZero.log (w.val (xs i)) ≤ (M1 : ℤ) := by
                    have hpos : 0 ≤ WithZero.log (w.val (xs i)) :=
                      (WithZero.le_log_iff_exp_le ((map_ne_zero w.val).mpr hne)).mpr (by simpa using le_of_lt hle1)
                    have hpo_eq : (poleOrder w (xs i) : ℤ) = WithZero.log (w.val (xs i)) := Int.toNat_of_nonneg hpos
                    omega
                  have hle_exp : w.val (xs i) ≤ WithZero.exp (M1 : ℤ) :=
                    (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hne)).mp hlogx
                  have hexp_le_t : WithZero.exp (1 : ℤ) ≤ w.val tC :=
                    (WithZero.le_log_iff_exp_le ((map_ne_zero w.val).mpr htC_ne)).mp hlogt
                  calc w.val (xs i) ≤ WithZero.exp (M1 : ℤ) := hle_exp
                    _ = WithZero.exp (1 : ℤ) ^ M1 := by rw [← WithZero.exp_nsmul]; simp
                    _ ≤ w.val tC ^ M1 := pow_le_pow_left' hexp_le_t M1
              calc ∏ i : Fin 4, w.val (xs i ^ vrest i)
                  ≤ ∏ i : Fin 4, (w.val tC ^ M1) ^ vrest i := Finset.prod_le_prod' fun i _ => by
                    rw [map_pow]; exact pow_le_pow_left' (heach i) _
                _ = w.val tC ^ (∑ i : Fin 4, M1 * vrest i) := by
                    simp_rw [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum]
                _ ≤ w.val tC ^ (12 * N1 * M1) := by
                    refine pow_le_pow_right₀ (le_of_lt hwt) ?_
                    rw [Fin.sum_univ_four]
                    have : M1 * (vrest 0 + vrest 1 + vrest 2 + vrest 3) ≤ M1 * (12 * N1) := Nat.mul_le_mul_left M1 hvrest_deg
                    linarith
            dsimp only [M_const]; rw [pow_add, mul_comm (w.val tC ^ (12 * N1 * M1))]
            exact mul_le_mul' hq0_le hprod_le
        rw [hv_split, show MvPolynomial.monomial (v0 + vrest) (1 : BaseField) =
            MvPolynomial.monomial v0 1 * MvPolynomial.monomial vrest 1 by rw [MvPolynomial.monomial_mul_monomial, one_mul],
          map_mul mkC, ← mul_assoc, mul_comm (Polynomial.aeval tC q0), mul_assoc, map_mul, pow_add]
        exact mul_le_mul' hv0_val hvrest_q0
      rintro _ ⟨f, hf, rfl⟩ w
      refine Submodule.span_induction (p := fun y _ => w.val (Polynomial.aeval tC q0 * y) ≤ max 1 (w.val tC) ^ (2 * N + M_const))
        ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨v, hv, rfl⟩; exact hgen_bound v hv w
      · rw [mul_zero, map_zero]; exact zero_le
      · intro x y _ _ hx hy; rw [mul_add]; exact (w.val.map_add _ _).trans (max_le hx hy)
      · intro c x _ hx
        rw [Algebra.smul_def, ← mul_assoc, mul_comm (Polynomial.aeval tC q0), mul_assoc, map_mul]
        have hc1 : w.val (algebraMap BaseField K c) ≤ 1 := by
          by_cases hc0 : c = 0
          · rw [hc0, map_zero, map_zero]; exact zero_le
          · rw [w.trivial _ hc0]
        simpa using mul_le_mul' hc1 hx
    obtain ⟨hfin_Wmul, hdim_Wmul⟩ := hVM_dim (2 * N + M_const) W_mul hW_mul_bound
    have hmul_inj : Function.Injective (LinearMap.mulLeft BaseField (Polynomial.aeval tC q0)) :=
      fun _ _ h => mul_left_cancel₀ hq0K_ne h
    let eW : W_base ≃ₗ[BaseField] W_mul :=
      { toFun := fun x => ⟨Polynomial.aeval tC q0 * x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨(Polynomial.aeval tC q0)⁻¹ * y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2
          have hxy' : Polynomial.aeval tC q0 * x = y.1 := hxy
          rw [← hxy', inv_mul_cancel_left₀ hq0K_ne]; exact hx⟩
        left_inv := fun x => Subtype.ext (inv_mul_cancel_left₀ hq0K_ne x.1)
        right_inv := fun y => Subtype.ext (mul_inv_cancel_left₀ hq0K_ne y.1)
        map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
        map_smul' := fun c x => Subtype.ext (by
          change Polynomial.aeval tC q0 * (c • x.1) = c • (Polynomial.aeval tC q0 * x.1)
          simp only [Algebra.smul_def]; ring) }
    have hdim_Wbase : Module.finrank BaseField W_base ≤ k * (2 * N + M_const + 1) := by
      rw [eW.finrank_eq]; exact hdim_Wmul
    haveI : Module.Finite BaseField W_base := Module.Finite.equiv eW.symm
    -- Now lift a `BaseField`-basis of `W_base` (size `d_W = finrank W_base`) to span `sub` over `GeoField`!
    let basW := Module.Basis.ofVectorSpace BaseField W_base
    haveI : Fintype (Module.Basis.ofVectorSpaceIndex BaseField W_base) := Fintype.ofFinite _
    have hliftW : ∀ idx, ∃ g : Poly4, mkC g = (basW idx : K) := fun idx => by
      have hmem : (basW idx : K) ∈ Submodule.span BaseField (Set.range fun f : Poly4 => mkC f) := by
        refine Submodule.span_mono ?_ (basW idx).2
        rintro _ ⟨v, _, rfl⟩; exact ⟨MvPolynomial.monomial v 1, rfl⟩
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      obtain ⟨c, hc⟩ := hmem
      refine ⟨∑ f ∈ c.support, MvPolynomial.C (c f) * f, ?_⟩
      rw [map_sum, ← hc, Finsupp.sum]
      refine Finset.sum_congr rfl fun f _ => by
        rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def]
    choose gW hgW using hliftW
    let sub := (MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B tG)).map
      (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap
    let spanG := Submodule.span GeoField
      ((Finset.univ.image fun idx => Ideal.Quotient.mk (ext5 C) (Koala7000.Bezout3Cap.toGeo5 (gW idx))) :
        Set (K1_13_6_2.GeoJets5 ⧸ ext5 C))
    have hsub_le : sub ≤ spanG := by
      rintro _ ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff] at hf
      change Ideal.Quotient.mk (ext5 C) f ∈ spanG
      rw [f.as_sum, map_sum]
      refine Submodule.sum_mem _ fun s hs => ?_
      by_cases hs4 : s 4 = 0
      · let v : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin 4 => s i.castSucc
        have hv_eq : Koala7000.Bezout3Cap.emb45Exp v = s := by
          ext j; refine Fin.lastCases ?_ (fun i => ?_) j
          · change Koala7000.Bezout3Cap.emb45Exp v 4 = s 4
            rw [Koala7000.Bezout3Cap.emb45Exp_apply_last, hs4]
          · rw [Koala7000.Bezout3Cap.emb45Exp_apply_castSucc]; rfl
        have hvS4 : v ∈ S4 := by
          show Koala7000.Bezout3Cap.emb45Exp v ∈ Low48BentCycle.diagonalExponents B tG
          rw [hv_eq]; exact hf hs
        have hmemW : mkC (MvPolynomial.monomial v 1) ∈ W_base :=
          Submodule.subset_span ⟨v, hvS4, rfl⟩
        let xW : W_base := ⟨mkC (MvPolynomial.monomial v 1), hmemW⟩
        have hrepr := basW.sum_repr xW
        have hdiff_C : MvPolynomial.monomial v 1 - ∑ idx, MvPolynomial.C (basW.repr xW idx) * gW idx ∈ C := by
          have h0 : mkC (MvPolynomial.monomial v 1 - ∑ idx, MvPolynomial.C (basW.repr xW idx) * gW idx) = 0 := by
            rw [map_sub, map_sum, sub_eq_zero]
            have h1 : (xW : K) = ∑ idx, (basW.repr xW idx) • (basW idx : K) := by
              conv_lhs => rw [← hrepr]
              change Submodule.subtype W_base (∑ idx, (basW.repr xW idx) • basW idx) = _
              rw [map_sum]
              refine Finset.sum_congr rfl fun idx _ => rfl
            change (xW : K) = _
            rw [h1]
            refine Finset.sum_congr rfl fun idx _ => by
              rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hgW idx, Algebra.smul_def]
          exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
        have hdiff_ext : Koala7000.Bezout3Cap.toGeo5 (MvPolynomial.monomial v 1) -
            ∑ idx, MvPolynomial.C (algebraMap BaseField GeoField (basW.repr xW idx)) * Koala7000.Bezout3Cap.toGeo5 (gW idx) ∈ ext5 C := by
          have h1 := (Koala7000.Bezout3Cap.mem_ext5_toGeo5_iff C _).mpr hdiff_C
          simpa [map_sub, map_sum, map_mul, Koala7000.Bezout3Cap.toGeo5] using h1
        have hmon_eq : MvPolynomial.monomial s (f.coeff s) =
            f.coeff s • Koala7000.Bezout3Cap.toGeo5 (MvPolynomial.monomial v 1) := by
          have hto : Koala7000.Bezout3Cap.toGeo5 (MvPolynomial.monomial v 1) = MvPolynomial.monomial s 1 := by
            rw [← hv_eq, Koala7000.Bezout3Cap.toGeo5, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.map_monomial, map_one, MvPolynomial.rename_monomial]
            rfl
          rw [hto, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hmon_eq, show Ideal.Quotient.mk (ext5 C) (f.coeff s • Koala7000.Bezout3Cap.toGeo5 (MvPolynomial.monomial v 1)) =
            f.coeff s • Ideal.Quotient.mk (ext5 C) (Koala7000.Bezout3Cap.toGeo5 (MvPolynomial.monomial v 1)) from rfl]
        refine Submodule.smul_mem _ _ ?_
        have hmk_eq : Ideal.Quotient.mk (ext5 C) (Koala7000.Bezout3Cap.toGeo5 (MvPolynomial.monomial v 1)) =
            ∑ idx, (algebraMap BaseField GeoField (basW.repr xW idx)) •
              Ideal.Quotient.mk (ext5 C) (Koala7000.Bezout3Cap.toGeo5 (gW idx)) := by
          rw [← sub_eq_zero]
          have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff_ext
          rw [map_sub, map_sum] at h0
          rw [← h0]; congr 1
          refine Finset.sum_congr rfl fun idx _ => by
            rw [← MvPolynomial.smul_eq_C_mul]; rfl
        rw [hmk_eq]
        refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · have hzero : Ideal.Quotient.mk (ext5 C) (MvPolynomial.monomial s (f.coeff s)) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, Koala7000.Bezout3Cap.mem_ext5_iff]
          have hX4 : MvPolynomial.X (4 : Fin 5) ∣ MvPolynomial.monomial s (f.coeff s) := by
            refine ⟨MvPolynomial.monomial (s - Finsupp.single 4 1) (f.coeff s), ?_⟩
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
            have hs_eq : s = Finsupp.single (4 : Fin 5) 1 + (s - Finsupp.single (4 : Fin 5) 1) := by
              ext j; by_cases hj : j = 4
              · subst hj; simp; omega
              · simp [hj]
            exact congrArg (fun u => MvPolynomial.monomial u (f.coeff s)) hs_eq
          obtain ⟨q, hq⟩ := hX4
          rw [hq, map_mul, Koala7000.Bezout3Cap.proj54_X_last, zero_mul]; exact Ideal.zero_mem _
        rw [hzero]; exact Submodule.zero_mem _
    calc Module.finrank GeoField sub
        ≤ Module.finrank GeoField spanG := Submodule.finrank_mono hsub_le
      _ ≤ (Finset.univ.image fun idx => Ideal.Quotient.mk (ext5 C) (Koala7000.Bezout3Cap.toGeo5 (gW idx))).card := by
          simpa using finrank_span_le_card (R := GeoField)
            (s := ((Finset.univ.image fun idx => Ideal.Quotient.mk (ext5 C) (Koala7000.Bezout3Cap.toGeo5 (gW idx))) :
              Set (K1_13_6_2.GeoJets5 ⧸ ext5 C)))
      _ ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex BaseField W_base) := Finset.card_image_le
      _ = Module.finrank BaseField W_base := (Module.finrank_eq_card_basis basW).symm
      _ ≤ k * (2 * N + M_const + 1) := hdim_Wbase
  -- Step 7: Let `N → ∞` to deduce `curveDeg4 C D ≤ k ≤ Module.finrank Ft K`!
  have hcur_le_k : curveDeg4 C D ≤ (k : ℚ) := by
    by_contra hlt; push Not at hlt
    let C0 : ℚ := p.coeff 0 + ∑ i ∈ Finset.univ.erase (0 : Fin 5), p.coeff (Finsupp.single i 1) * (N1 : ℚ)
    have hdiff_pos : (0 : ℚ) < 2 * (curveDeg4 C D - (k : ℚ)) := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (max (N1 : ℚ) (((k : ℚ) * ((M_const : ℚ) + 1) - C0) / (2 * (curveDeg4 C D - (k : ℚ)))))
    have hN_ge : N1 ≤ N := le_of_lt (by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN))
    have hN_gt : ((k : ℚ) * ((M_const : ℚ) + 1) - C0) / (2 * (curveDeg4 C D - (k : ℚ))) < (N : ℚ) :=
      lt_of_le_of_lt (le_max_right _ _) hN
    have hnum_lt := (div_lt_iff₀ hdiff_pos).mp hN_gt
    have hb := hub N hN_ge
    rw [show p.coeff (Finsupp.single 0 1) = 2 * curveDeg4 C D by linarith] at hb
    push_cast at hb
    nlinarith
  exact hcur_le_k.trans (by exact_mod_cast hk_le_r)

/-- Abstract opaque-type transfer of `zeroDegree_centered_le_finrank` and
`poleDegree_le_finrank_of_no_inf_zero` from `FractionRing A` to any ambient field `K` with
`[IsFractionRing A K]`. Keeping `F`, `K`, `A` opaque avoids unfolding `IntermediateField.adjoin`
during typeclass synthesis. -/
private lemma slice_zero_and_pole_of_hli_quot {F K A : Type}
    [Field F] [Field K] [Algebra F K]
    [CommRing A] [IsDomain A] [Algebra F A] [Algebra A K] [IsScalarTower F A K]
    [Algebra.FiniteType F A] [IsFractionRing A K]
    (hsep : ∃ u : K, Separating F K u)
    (g : A) (hg_ne : g ≠ 0) {B_deg : ℚ}
    (hli_bound : ∀ (m : ℕ) (a_v : Fin m → A),
      (∀ c : Fin m → F,
        (∃ h : A, ∑ j : Fin m, algebraMap F K (c j) * algebraMap A K (a_v j) =
          algebraMap A K g * algebraMap A K h) →
        ∀ j, c j = 0) →
      (m : ℚ) ≤ B_deg) :
    (∀ T : Finset (Place F K),
      (∀ w ∈ T, ∀ a : A, w.val (algebraMap A K a) ≤ 1) →
      (zeroDegree T (algebraMap A K g) : ℚ) ≤ B_deg) ∧
    (∀ T : Finset (Place F K),
      (∀ w : Place F K, w.val (algebraMap A K g) < 1 → ∀ a : A, w.val (algebraMap A K a) ≤ 1) →
      (poleDegree T (algebraMap A K g) : ℚ) ≤ B_deg) := by
  classical
  let Q_A := A ⧸ Ideal.span ({g} : Set A)
  have hfin_quot : (Module.finrank F Q_A : ℚ) ≤ B_deg := by
    have hliQ : ∀ (m : ℕ) (v : Fin m → Q_A), LinearIndependent F v → (m : ℚ) ≤ B_deg := by
      intro m v hv
      choose a_v ha_v using fun j : Fin m => Ideal.Quotient.mk_surjective (v j)
      refine hli_bound m a_v fun c ⟨h, hh⟩ => ?_
      have hA_eq : ∑ j : Fin m, c j • a_v j = g * h := by
        apply IsFractionRing.injective A K
        rw [map_sum, map_mul, ← hh]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F A K]
      have hmem : (∑ j : Fin m, c j • a_v j) ∈ Ideal.span ({g} : Set A) :=
        Ideal.mem_span_singleton.mpr ⟨h, hA_eq⟩
      have hsumQ : ∑ j : Fin m, c j • v j = 0 := by
        have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [map_sum] at h0; rw [← h0]
        refine Finset.sum_congr rfl fun j _ => by
          rw [← ha_v j]; exact (map_smul (Ideal.Quotient.mkₐ F (Ideal.span ({g} : Set A))) (c j) (a_v j)).symm
      exact Fintype.linearIndependent_iff.mp hv c hsumQ
    let bas := Module.Basis.ofVectorSpace F Q_A
    have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex F Q_A) := by
      by_contra hinf
      have : Infinite (Module.Basis.ofVectorSpaceIndex F Q_A) := not_finite_iff_infinite.mp hinf
      let M : ℕ := Nat.floor (max B_deg 0) + 1
      let emb : Fin M ↪ Module.Basis.ofVectorSpaceIndex F Q_A :=
        (Fin.valEmbedding).trans (Infinite.natEmbedding _)
      have hle := hliQ M (bas ∘ emb) (bas.linearIndependent.comp emb emb.injective)
      have hlt : max B_deg 0 < (M : ℚ) := by
        dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
      have := le_max_left B_deg 0
      linarith
    have : Fintype (Module.Basis.ofVectorSpaceIndex F Q_A) := Fintype.ofFinite _
    rw [Module.finrank_eq_card_basis bas]
    let eqv := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex F Q_A)
    exact hliQ (Fintype.card _) (bas ∘ eqv.symm) (bas.linearIndependent.comp eqv.symm eqv.symm.injective)
  let eKA : FractionRing A ≃ₐ[A] K := IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) K
  let eK : FractionRing A ≃ₐ[F] K :=
    { eKA.toRingEquiv with
      commutes' := fun c => by
        change eKA (algebraMap F (FractionRing A) c) = algebraMap F K c
        rw [IsScalarTower.algebraMap_apply F A (FractionRing A), eKA.commutes,
          ← IsScalarTower.algebraMap_apply F A K] }
  have heK_algA : ∀ a : A, eK (algebraMap A (FractionRing A) a) = algebraMap A K a :=
    fun a => eKA.commutes a
  have heK_symm_algA : ∀ a : A, eK.symm (algebraMap A K a) = algebraMap A (FractionRing A) a :=
    fun a => eKA.symm.commutes a
  have hsep_AD : ∃ u : FractionRing A, Separating F (FractionRing A) u := by
    obtain ⟨u0, hu0⟩ := hsep
    exact ⟨eK.symm u0, separating_of_algEquiv eK u0 hu0⟩
  let pullPlace (w : Place F K) : Place F (FractionRing A) :=
    { val := w.val.comap eK.toRingHom
      surj := fun v => by
        obtain ⟨y, hy⟩ := w.surj v
        exact ⟨eK.symm y, by change w.val (eK (eK.symm y)) = v; rw [eK.apply_symm_apply, hy]⟩
      trivial := fun c hc => by
        change w.val (eK (algebraMap F (FractionRing A) c)) = 1
        rw [eK.commutes]; exact w.trivial c hc }
  have hpull_inj : Function.Injective pullPlace := fun w1 w2 h => by
    cases w1; cases w2; congr 1; ext y
    have h1 := congrArg (fun p : Place F (FractionRing A) => p.val (eK.symm y)) h
    simpa [pullPlace] using h1
  have hpull_res : ∀ w : Place F K, residueDegree (pullPlace w) = residueDegree w := fun w => by
    letI : Algebra F (pullPlace w).val.valuationSubring :=
      ((algebraMap F (FractionRing A)).codRestrict (pullPlace w).val.valuationSubring.toSubring fun c => by
        change (algebraMap F (FractionRing A)) c ∈ (pullPlace w).val.valuationSubring
        rw [Valuation.mem_valuationSubring_iff]
        by_cases hc : c = 0
        · simp [hc]
        · rw [(pullPlace w).trivial c hc]).toAlgebra
    letI : Algebra F w.val.valuationSubring :=
      ((algebraMap F K).codRestrict w.val.valuationSubring.toSubring fun c => by
        change (algebraMap F K) c ∈ w.val.valuationSubring
        rw [Valuation.mem_valuationSubring_iff]
        by_cases hc : c = 0
        · simp [hc]
        · rw [w.trivial c hc]).toAlgebra
    let eV : (pullPlace w).val.valuationSubring ≃ₐ[F] w.val.valuationSubring :=
      { toFun := fun x => ⟨eK x.1, x.2⟩
        invFun := fun y => ⟨eK.symm y.1, by change w.val (eK (eK.symm y.1)) ≤ 1; rw [eK.apply_symm_apply]; exact y.2⟩
        left_inv := fun x => Subtype.ext (eK.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eK.apply_symm_apply y.1)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        commutes' := fun c => Subtype.ext (eK.commutes c) }
    have : IsLocalHom eV.toRingEquiv.toRingHom :=
      ⟨fun a ha => by
        obtain ⟨u, hu⟩ := ha
        refine isUnit_iff_exists_inv.mpr ⟨eV.symm (u⁻¹ : _), ?_⟩
        apply eV.injective
        rw [map_mul, map_one, eV.apply_symm_apply]
        have hu' : eV a = (u : _) := hu.symm
        rw [hu']; exact Units.mul_inv u⟩
    let eRes : IsLocalRing.ResidueField (pullPlace w).val.valuationSubring ≃ₐ[F]
        IsLocalRing.ResidueField w.val.valuationSubring :=
      { IsLocalRing.ResidueField.mapEquiv eV.toRingEquiv with
        commutes' := fun c => by
          change IsLocalRing.ResidueField.map eV.toRingEquiv.toRingHom
              (IsLocalRing.residue _ (algebraMap F _ c)) =
            IsLocalRing.residue _ (algebraMap F _ c)
          rw [IsLocalRing.ResidueField.map_residue]
          exact congrArg (IsLocalRing.residue _) (eV.commutes c) }
    exact eRes.toLinearEquiv.finrank_eq
  refine ⟨fun T hT => ?_, fun T hno_inf => ?_⟩
  · have hzd_pull : zeroDegree T (algebraMap A K g) =
        zeroDegree (T.image pullPlace) (algebraMap A (FractionRing A) g) := by
      unfold zeroDegree
      rw [Finset.sum_image (fun x _ y _ h => hpull_inj h)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hpull_res w]; congr 1; unfold zeroOrder
      change (-WithZero.log (w.val (algebraMap A K g))).toNat =
        (-WithZero.log (w.val (eK (algebraMap A (FractionRing A) g)))).toNat
      rw [heK_algA]
    have hT_AD : ∀ w ∈ T.image pullPlace, ∀ a : A, w.val (algebraMap A (FractionRing A) a) ≤ 1 := by
      intro wp hwp a
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hwp
      change w.val (eK (algebraMap A (FractionRing A) a)) ≤ 1
      rw [heK_algA]; exact hT w hw a
    have hzd_le := zeroDegree_centered_le_finrank hsep_AD hg_ne (T.image pullPlace) hT_AD
    rw [← hzd_pull] at hzd_le
    exact le_trans (by exact_mod_cast hzd_le) hfin_quot
  · have hpd_pull : poleDegree T (algebraMap A K g) =
        poleDegree (T.image pullPlace) (algebraMap A (FractionRing A) g) := by
      unfold poleDegree
      rw [Finset.sum_image (fun x _ y _ h => hpull_inj h)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hpull_res w]; congr 1; unfold poleOrder
      change (WithZero.log (w.val (algebraMap A K g))).toNat =
        (WithZero.log (w.val (eK (algebraMap A (FractionRing A) g)))).toNat
      rw [heK_algA]
    have hno_inf_pull : ∀ w : Place F (FractionRing A),
        w.val (algebraMap A (FractionRing A) g) < 1 →
        ∀ a : A, w.val (algebraMap A (FractionRing A) a) ≤ 1 := by
      intro w hw a
      let pushW : Place F K :=
        { val := w.val.comap eK.symm.toRingHom
          surj := fun v => by
            obtain ⟨y, hy⟩ := w.surj v
            exact ⟨eK y, by change w.val (eK.symm (eK y)) = v; rw [eK.symm_apply_apply, hy]⟩
          trivial := fun c hc => by
            change w.val (eK.symm (algebraMap F K c)) = 1
            rw [eK.symm.commutes]; exact w.trivial c hc }
      have hw' : pushW.val (algebraMap A K g) < 1 := by
        change w.val (eK.symm (algebraMap A K g)) < 1
        rwa [heK_symm_algA]
      have ha' := hno_inf pushW hw' a
      change w.val (eK.symm (algebraMap A K a)) ≤ 1 at ha'
      rwa [heK_symm_algA] at ha'
    have hpd_le := poleDegree_le_finrank_of_no_inf_zero hsep_AD hg_ne hno_inf_pull (T.image pullPlace)
    rw [← hpd_pull] at hpd_le
    exact le_trans (by exact_mod_cast hpd_le) hfin_quot

/-- **Uniform 1D Slice Package** for any residual 2D prime `S` and any transcendental linear element
`t : Poly4` (`HasCap4 t D`) whose slice `K_S / BaseField(t_S)` has a separating element.
Exports the exact centered `zeroDegree` bound for any `g ∉ S`, the `polyLogMax` pole sum bound
for any `F5 ∉ S[v]`, and the `poleDegree` bound on `z_S`! -/
theorem slice_package_of_linear_element {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    (D : Class4) (hD_ch : Chamber4 D.1) (t : Poly4) (ht : HasCap4 t D)
    (ht_trans : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C t q ∉ S)
    (hsep_D : ∃ u : FractionRing (Poly4 ⧸ S), Separating (SliceField S t) (FractionRing (Poly4 ⧸ S)) u) :
    (∀ (R_F : Class4) (_hR_ch : Chamber4 R_F.1) (g : Poly4), g ∉ S → HasCap4 g R_F →
      ∀ T : Finset (Place (SliceField S t) (FractionRing (Poly4 ⧸ S))),
        (∀ w ∈ T, ∀ f : Poly4, w.val (mkFrac S f) ≤ 1) →
        (zeroDegree T (mkFrac S g) : ℚ) ≤
          mixedDeg4 ![D, R_F, unitClass4, unitClass4] S {0, 1}) ∧
    (∀ (R_F : Class4) (_hR_ch : Chamber4 R_F.1) (F5 : Poly5),
      (∃ j, F5.coeff j ∉ S) → (∀ j, HasCap4 (F5.coeff j) R_F) →
      ∀ T : Finset (Place (SliceField S t) (FractionRing (Poly4 ⧸ S))),
        ∑ w ∈ T, (residueDegree w : ℤ) * max 0 (polyLogMax w (F5.map (mkFrac S).toRingHom)) ≤
          Int.floor (mixedDeg4 ![D, R_F, unitClass4, unitClass4] S {0, 1})) ∧
    (∀ T : Finset (Place (SliceField S t) (FractionRing (Poly4 ⧸ S))),
      (poleDegree T (mkFrac S (MvPolynomial.X 3)) : ℚ) ≤
        mixedDeg4 ![D, UClass4, unitClass4, unitClass4] S {0, 1}) := by
  classical
  let ι : L →+* BaseField := (algebraMap (Polynomial L) BaseField).comp Polynomial.C
  let A_S := Poly4 ⧸ S
  let K_S := FractionRing A_S
  let mkS : Poly4 →ₐ[BaseField] K_S := mkFrac S
  let tS : K_S := mkS t
  let F_D := SliceField S t
  let A_D : Subalgebra F_D K_S := Algebra.adjoin F_D (Set.range fun i : Fin 4 => mkS (MvPolynomial.X i))
  have hmk_mem : ∀ f : Poly4, mkS f ∈ A_D := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      have hC : mkS (MvPolynomial.C c) = algebraMap F_D K_S (algebraMap BaseField F_D c) := by
        rw [← IsScalarTower.algebraMap_apply BaseField F_D K_S]
        exact AlgHom.commutes mkS c
      rw [hC]; exact A_D.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact A_D.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact A_D.mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hft_AD : Algebra.FiniteType F_D A_D := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have hfrac_AD : IsFractionRing A_D K_S := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; exact IsUnit.mk0 (x : K_S) (fun h => mem_nonZeroDivisors_iff_ne_zero.mp x.2 (Subtype.ext h))
    · intro z
      obtain ⟨n, d, hd, hnd⟩ := @IsFractionRing.div_surjective (Poly4 ⧸ S) _ (FractionRing (Poly4 ⧸ S)) _ _ _ z
      obtain ⟨fn, rfl⟩ := Ideal.Quotient.mk_surjective n
      obtain ⟨fd, rfl⟩ := Ideal.Quotient.mk_surjective d
      have hd_ne : mkS fd ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A_S K_S)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hd)
      refine ⟨(⟨mkS fn, hmk_mem fn⟩, ⟨⟨mkS fd, hmk_mem fd⟩, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => hd_ne (congrArg Subtype.val h))⟩), ?_⟩
      change z * mkS fd = mkS fn
      rw [← hnd]
      exact div_mul_cancel₀ _ hd_ne
    · intro x y hxy; exact ⟨⟨1, one_mem _⟩, by rw [one_mul, one_mul]; exact Subtype.ext hxy⟩
  have hmk_eval₂ : ∀ q : Polynomial BaseField, mkS (Polynomial.eval₂ MvPolynomial.C t q) = Polynomial.aeval tS q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, map_add, map_add, ha, hb]
    | monomial k r => rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have htS_trans : Transcendental BaseField tS := by
    rw [transcendental_iff]; intro q hq
    have h0 : Ideal.Quotient.mk S (Polynomial.eval₂ MvPolynomial.C t q) = 0 :=
      IsFractionRing.injective A_S K_S (((hmk_eval₂ q).trans hq).trans (map_zero _).symm)
    by_contra hne; exact ht_trans q hne (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hAD_clear : ∀ a : A_D, ∃ (f : Poly4) (q : Polynomial BaseField), q ≠ 0 ∧
      Polynomial.aeval tS q * (a : K_S) = mkS f := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction
      (p := fun y _ => ∃ (f : Poly4) (q : Polynomial BaseField), q ≠ 0 ∧ Polynomial.aeval tS q * y = mkS f)
      ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, 1, one_ne_zero, by simp⟩
    · intro c
      obtain ⟨⟨a0_val, ha0_mem⟩, ⟨b0_val, hb0_mem⟩, hb0, hdiv⟩ := mem_adjoin_simple_eq_div tS (c : K_S) c.2
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha0_mem hb0_mem
      obtain ⟨pa, hpa⟩ := ha0_mem
      obtain ⟨pb, hpb⟩ := hb0_mem
      have hpb_ne : pb ≠ 0 := fun h => hb0 (Subtype.ext (by change b0_val = 0; rw [← hpb, h, map_zero]))
      have hbK : Polynomial.aeval tS pb ≠ 0 := fun h => hpb_ne (transcendental_iff.mp htS_trans pb h)
      refine ⟨Polynomial.eval₂ MvPolynomial.C t pa, pb, hpb_ne, ?_⟩
      have hdiv' : (c : K_S) = a0_val / b0_val := hdiv
      change Polynomial.aeval tS pb * (c : K_S) = _
      rw [hdiv', ← hpa, ← hpb]
      change Polynomial.aeval tS pb * (Polynomial.aeval tS pa / Polynomial.aeval tS pb) = _
      rw [mul_div_cancel₀ _ hbK, hmk_eval₂ pa]
    · rintro x y _ _ ⟨fx, qx, hqx, hx⟩ ⟨fy, qy, hqy, hy⟩
      refine ⟨Polynomial.eval₂ MvPolynomial.C t qy * fx + Polynomial.eval₂ MvPolynomial.C t qx * fy, qx * qy,
        mul_ne_zero hqx hqy, ?_⟩
      rw [map_add, map_mul, map_mul, map_mul, hmk_eval₂ qy, hmk_eval₂ qx, mul_add, ← hx, ← hy]; ring
    · rintro x y _ _ ⟨fx, qx, hqx, hx⟩ ⟨fy, qy, hqy, hy⟩
      refine ⟨fx * fy, qx * qy, mul_ne_zero hqx hqy, ?_⟩
      rw [map_mul, map_mul, ← hx, ← hy]; ring
  have hmem_F : ∀ q : Polynomial BaseField, Polynomial.aeval tS q ∈ F_D := fun q => by
    induction q using Polynomial.induction_on' with
    | add p1 p2 hp1 hp2 => rw [map_add]; exact F_D.add_mem hp1 hp2
    | monomial k r => rw [Polynomial.aeval_monomial]; exact F_D.mul_mem (F_D.algebraMap_mem r) (F_D.pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton tS)) k)
  have hpkg_g : ∀ (R_F : Class4) (_hR_ch : Chamber4 R_F.1) (g : Poly4), g ∉ S → HasCap4 g R_F →
      (∀ T : Finset (Place F_D K_S), (∀ w ∈ T, ∀ a : A_D, w.val (a : K_S) ≤ 1) →
        (zeroDegree T (mkS g) : ℚ) ≤ mixedDeg4 ![D, R_F, unitClass4, unitClass4] S {0, 1}) ∧
      (∀ T : Finset (Place F_D K_S),
        (∀ w : Place F_D K_S, w.val (mkS g) < 1 → ∀ a : A_D, w.val (a : K_S) ≤ 1) →
        (poleDegree T (mkS g) : ℚ) ≤ mixedDeg4 ![D, R_F, unitClass4, unitClass4] S {0, 1}) := by
    intro R_F hR_ch g hg_not hg_cap
    have hreg : IsLeftRegular (Ideal.Quotient.mk S g) := fun x y hxy =>
      mul_left_cancel₀ (Ideal.Quotient.eq_zero_iff_mem.not.mpr hg_not) hxy
    have hJ_dim : DimLE4 (S ⊔ Ideal.span {g}) 1 := dimLE4_after_section hreg hS.dim2
    have hdeg_le : curveDeg4 (S ⊔ Ideal.span {g}) D ≤ mixedDeg4 ![D, R_F, unitClass4, unitClass4] S {0, 1} := by
      have hpc := properCut4_poly4 ![D, R_F, unitClass4, unitClass4] S {0} 1 (by decide)
        (by simpa using hS.dim2) g hg_cap hreg
      have hpair : insert (1 : Fin 4) ({0} : Finset (Fin 4)) = ({0, 1} : Finset (Fin 4)) := by decide
      rw [hpair] at hpc
      have hcurve_eq : curveDeg4 (S ⊔ Ideal.span {g}) D =
          mixedDeg4 ![D, R_F, unitClass4, unitClass4] (S ⊔ Ideal.span {g}) {0} := by
        have hch : ∀ i : Fin 4, Chamber4 ((![D, R_F, unitClass4, unitClass4] : Fin 4 → Class4) i).1 := fun i => by
          fin_cases i <;> first | exact hD_ch | exact hR_ch | exact chamber4_unit
        have hcov : leClass4 unitClass4
            (addClass4 ((![D, R_F, unitClass4, unitClass4] : Fin 4 → Class4) 1)
              (addClass4 ((![D, R_F, unitClass4, unitClass4] : Fin 4 → Class4) 2)
                ((![D, R_F, unitClass4, unitClass4] : Fin 4 → Class4) 3))) := by
          simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4]
        exact (mixedDeg4_curve_eq_curveDeg4 hJ_dim hch hcov).symm
      rw [hcurve_eq]; exact hpc
    have hg_ne : (⟨mkS g, hmk_mem g⟩ : A_D) ≠ 0 := fun h => by
      have h0 : mkS g = 0 := congrArg Subtype.val h
      exact hg_not (Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective A_S K_S (h0.trans (map_zero _).symm)))
    have hli_AD : ∀ (m : ℕ) (a_v : Fin m → A_D),
        (∀ c : Fin m → F_D,
          (∃ h : A_D, ∑ j : Fin m, (c j : K_S) * (a_v j : K_S) = mkS g * (h : K_S)) →
          ∀ j, c j = 0) →
        (m : ℚ) ≤ mixedDeg4 ![D, R_F, unitClass4, unitClass4] S {0, 1} := by
      intro m a_v hli
      choose b_v q_v hqv_ne hbq using fun j : Fin m => hAD_clear (a_v j)
      refine (finrank_le_curveDeg4_elem D hD_ch t ht hJ_dim b_v fun c hc => ?_).trans hdeg_le
      rw [Submodule.mem_sup] at hc
      obtain ⟨s, hs, r, hr, hsr⟩ := hc
      obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hr
      let coeffF : Fin m → F_D := fun j => ⟨Polynomial.aeval tS (c j) * Polynomial.aeval tS (q_v j),
        F_D.mul_mem (hmem_F (c j)) (hmem_F (q_v j))⟩
      have hcf0 := hli coeffF ⟨⟨mkS h, hmk_mem h⟩, by
        have hmk_sum := congrArg mkS hsr
        have hs0 : mkS s = 0 := by
          dsimp only [mkS, mkFrac]
          rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
        rw [map_add, hs0, zero_add, map_mul, map_sum] at hmk_sum
        change (∑ j : Fin m, (coeffF j : K_S) * (a_v j : K_S)) = mkS g * mkS h
        rw [hmk_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hmk_eval₂, ← hbq j]
        change (Polynomial.aeval tS (c j) * Polynomial.aeval tS (q_v j)) * (a_v j : K_S) = _; ring⟩
      intro j
      have hmul0 : Polynomial.aeval tS (c j) * Polynomial.aeval tS (q_v j) = 0 := congrArg Subtype.val (hcf0 j)
      have hqvK : Polynomial.aeval tS (q_v j) ≠ 0 := fun h => hqv_ne j (transcendental_iff.mp htS_trans _ h)
      exact transcendental_iff.mp htS_trans (c j) ((mul_eq_zero.mp hmul0).resolve_right hqvK)
    exact @slice_zero_and_pole_of_hli_quot F_D K_S A_D _ _ _ _ _ _ _ _ hft_AD hfrac_AD
      hsep_D ⟨mkS g, hmk_mem g⟩ hg_ne _ hli_AD
  have hzero_centered : ∀ (R_F : Class4) (hR_ch : Chamber4 R_F.1) (g : Poly4), g ∉ S → HasCap4 g R_F →
      ∀ T : Finset (Place F_D K_S), (∀ w ∈ T, ∀ f : Poly4, w.val (mkS f) ≤ 1) →
        (zeroDegree T (mkS g) : ℚ) ≤ mixedDeg4 ![D, R_F, unitClass4, unitClass4] S {0, 1} := by
    intro R_F hR_ch g hg_not hg_cap T hT
    refine (hpkg_g R_F hR_ch g hg_not hg_cap).1 T fun w hw ⟨a, ha⟩ => ?_
    refine Algebra.adjoin_induction (p := fun y _ => w.val y ≤ 1) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩; exact hT w hw (MvPolynomial.X i)
    · intro c; by_cases hc : c = 0
      · rw [hc, map_zero, map_zero]; exact zero_le
      · rw [w.trivial c hc]
    · intro x y _ _ hx hy; exact (w.val.map_add x y).trans (max_le hx hy)
    · intro x y _ _ hx hy; rw [map_mul]; simpa using mul_le_mul' hx hy
  let xs : Fin 4 → K_S := fun i => mkS (MvPolynomial.X i)
  let G_xs : Finset K_S := (Finset.univ.image xs).filter (· ≠ 0)
  obtain ⟨U_inf, hU_inf, _, _⟩ := exact_product_formula hsep_D G_xs (fun x hx => (Finset.mem_filter.mp hx).2)
  let W_inf : Finset (Place F_D K_S) := U_inf.filter fun w => ∃ i : Fin 4, 1 < w.val (xs i)
  have hcentered_of_not_Winf : ∀ w : Place F_D K_S, w ∉ W_inf → ∀ a : A_D, w.val (a : K_S) ≤ 1 := by
    intro w hnot ⟨a, ha⟩
    have hxs_le1 : ∀ i : Fin 4, w.val (xs i) ≤ 1 := fun i => by
      by_contra hgt; push Not at hgt
      have hne : xs i ≠ 0 := fun h => by rw [h, map_zero] at hgt; exact (not_lt_of_ge zero_le) hgt
      have hwU : w ∈ U_inf := hU_inf (xs i) (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hne⟩) w (ne_of_gt hgt)
      exact hnot (Finset.mem_filter.mpr ⟨hwU, i, hgt⟩)
    refine Algebra.adjoin_induction (p := fun y _ => w.val y ≤ 1) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩; exact hxs_le1 i
    · intro c
      by_cases hc : c = 0
      · rw [hc, map_zero, map_zero]; exact zero_le
      · rw [w.trivial c hc]
    · intro x y _ _ hx hy; exact (w.val.map_add x y).trans (max_le hx hy)
    · intro x y _ _ hx hy; rw [map_mul]; simpa using mul_le_mul' hx hy
  have hval_L_eq1 : ∀ (w : Place F_D K_S) (a : L), a ≠ 0 → w.val (algebraMap BaseField K_S (ι a)) = 1 := by
    intro w a ha
    rw [IsScalarTower.algebraMap_apply BaseField F_D K_S]
    exact w.trivial _ (fun h => ha (Polynomial.C_eq_zero.mp ((map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp
      ((map_eq_zero_iff (algebraMap BaseField F_D) (algebraMap BaseField F_D).injective).mp h))))
  have hval_L_le1 : ∀ (w : Place F_D K_S) (a : L), w.val (algebraMap BaseField K_S (ι a)) ≤ 1 := fun w a => by
    by_cases ha : a = 0
    · rw [ha]; simp [ι]
    · exact le_of_eq (hval_L_eq1 w a ha)
  have hmk_C_eq : ∀ b : BaseField, mkS (MvPolynomial.C b) = algebraMap BaseField K_S b :=
    fun b => AlgHom.commutes mkS b
  have hpole_of_poly : ∀ (R_F : Class4) (hR_ch : Chamber4 R_F.1) (g0 : Poly4), g0 ∉ S → HasCap4 g0 R_F →
      ∀ T : Finset (Place F_D K_S),
        (poleDegree T (mkS g0) : ℚ) ≤ mixedDeg4 ![D, R_F, unitClass4, unitClass4] S {0, 1} := by
    intro R_F hR_ch g0 hg0_not hg0_cap T
    have hex_bad_w : ∀ w ∈ W_inf, ∃ bad : Finset L, ∀ lam : L, lam ∉ bad →
        (w.val (mkS g0 - mkS (MvPolynomial.C (ι lam))) < 1 → False) := fun w _ => by
      by_cases hex : ∃ lam0 : L, w.val (mkS g0 - mkS (MvPolynomial.C (ι lam0))) < 1
      · obtain ⟨lam0, hlam0⟩ := hex
        refine ⟨{lam0}, fun lam hnot hlam => ?_⟩
        have hne : lam ≠ lam0 := fun h => hnot (Finset.mem_singleton.mpr h)
        have hdiff_ne : lam0 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        have hdiff_eq : mkS (MvPolynomial.C (ι (lam0 - lam))) =
            (mkS g0 - mkS (MvPolynomial.C (ι lam))) - (mkS g0 - mkS (MvPolynomial.C (ι lam0))) := by
          simp only [ι, map_sub, MvPolynomial.C_sub]; ring
        have hlt1 : w.val (mkS (MvPolynomial.C (ι (lam0 - lam)))) < 1 := by
          rw [hdiff_eq]; exact (w.val.map_sub _ _).trans_lt (max_lt hlam hlam0)
        have hval1 : w.val (mkS (MvPolynomial.C (ι (lam0 - lam)))) = 1 := by
          rw [hmk_C_eq]; exact hval_L_eq1 w (lam0 - lam) hdiff_ne
        exact ne_of_lt hlt1 hval1
      · push Not at hex; exact ⟨∅, fun lam _ h => not_le_of_gt h (hex lam)⟩
    choose badW hbadW using hex_bad_w
    have hex_badS : ∃ badS : Finset L, ∀ lam : L, lam ∉ badS → g0 - MvPolynomial.C (ι lam) ∉ S := by
      by_cases hex : ∃ lam0 : L, g0 - MvPolynomial.C (ι lam0) ∈ S
      · obtain ⟨lam0, hlam0⟩ := hex
        refine ⟨{lam0}, fun lam hnot hlam => ?_⟩
        have hne : lam ≠ lam0 := fun h => hnot (Finset.mem_singleton.mpr h)
        have hsub : MvPolynomial.C (ι (lam0 - lam)) ∈ S := by
          have := S.sub_mem hlam hlam0
          convert this using 1; simp only [ι, map_sub, MvPolynomial.C_sub]; ring
        have hunit : IsUnit (MvPolynomial.C (ι (lam0 - lam)) : Poly4) := by
          have hnz : ι (lam0 - lam) ≠ 0 := fun h => (sub_ne_zero.mpr (Ne.symm hne))
            (Polynomial.C_eq_zero.mp ((map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp h))
          exact (IsUnit.mk0 _ hnz).map MvPolynomial.C
        exact hS.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem S hsub hunit)
      · push Not at hex; exact ⟨∅, fun lam _ => hex lam⟩
    obtain ⟨badS, hbadS⟩ := hex_badS
    let allBad : Finset L := badS ∪ W_inf.attach.biUnion (fun w => badW w.1 w.2)
    have : Infinite L := infinite_L
    obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset allBad
    have hlamS : lam ∉ badS := fun h => hlam (Finset.mem_union_left _ h)
    have hlamW : ∀ w (hw : w ∈ W_inf), lam ∉ badW w hw := fun w hw h =>
      hlam (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, h⟩))
    let g := g0 - MvPolynomial.C (ι lam)
    have hg_not : g ∉ S := hbadS lam hlamS
    have hg_cap : HasCap4 g R_F := hasCap4_sub hg0_cap (hasCap4_C R_F (ι lam))
    have hg_ne_K : mkS g ≠ 0 := fun h0 =>
      hg_not (Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective A_S K_S (h0.trans (map_zero _).symm)))
    have hno_inf : ∀ w : Place F_D K_S, w.val (mkS g) < 1 → ∀ a : A_D, w.val (a : K_S) ≤ 1 := by
      intro w hwlt a
      apply hcentered_of_not_Winf w
      intro hwW
      exact hbadW w hwW lam (hlamW w hwW) (by simpa [g, map_sub] using hwlt)
    have hpole_eq : ∀ w : Place F_D K_S, poleOrder w (mkS g0) = poleOrder w (mkS g) := fun w => by
      have hlam_le1 : w.val (mkS (MvPolynomial.C (ι lam))) ≤ 1 := by
        rw [hmk_C_eq]; exact hval_L_le1 w lam
      by_cases hgt : 1 < w.val (mkS g0)
      · have heq : w.val (mkS g) = w.val (mkS g0) := by
          dsimp only [g]; rw [map_sub]
          have hlt := lt_of_le_of_lt hlam_le1 hgt
          apply le_antisymm
          · exact (w.val.map_sub _ _).trans (max_le le_rfl (le_of_lt hlt))
          · by_contra hlt2; push Not at hlt2
            have hadd : mkS g0 = (mkS g0 - mkS (MvPolynomial.C (ι lam))) + mkS (MvPolynomial.C (ι lam)) := by ring
            have hlt_both := (w.val.map_add (mkS g0 - mkS (MvPolynomial.C (ι lam))) (mkS (MvPolynomial.C (ι lam)))).trans_lt (max_lt hlt2 hlt)
            rw [← hadd] at hlt_both
            exact lt_irrefl _ hlt_both
        unfold poleOrder; rw [heq]
      · push Not at hgt
        have hgle1 : w.val (mkS g) ≤ 1 := by
          dsimp only [g]; rw [map_sub]; exact (w.val.map_sub _ _).trans (max_le hgt hlam_le1)
        have hpo0 : poleOrder w (mkS g0) = 0 := by
          unfold poleOrder
          by_cases hz : mkS g0 = 0
          · rw [hz, map_zero, WithZero.log_zero]; rfl
          · have := (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hz)).mpr (by rw [WithZero.exp_zero]; exact hgt); omega
        have hpo1 : poleOrder w (mkS g) = 0 := by
          unfold poleOrder
          have := (WithZero.log_le_iff_le_exp ((map_ne_zero w.val).mpr hg_ne_K)).mpr (by rw [WithZero.exp_zero]; exact hgle1); omega
        rw [hpo0, hpo1]
    have hpd_eq : poleDegree T (mkS g0) = poleDegree T (mkS g) := by
      unfold poleDegree; exact Finset.sum_congr rfl fun w _ => by rw [hpole_eq w]
    rw [hpd_eq]
    exact (hpkg_g R_F hR_ch g hg_not hg_cap).2 T hno_inf
  -- Part 2: `∑_{w ∈ T} deg(w) * max 0 (polyLogMax w F_S) ≤ ⌊mixedDeg4 ![D, R_F, unit, unit] S {0, 1}⌋`!
  have hpoly_log : ∀ (R_F : Class4) (hR_ch : Chamber4 R_F.1) (F5 : Poly5),
      (∃ j, F5.coeff j ∉ S) → (∀ j, HasCap4 (F5.coeff j) R_F) →
      ∀ T : Finset (Place F_D K_S),
        ∑ w ∈ T, (residueDegree w : ℤ) * max 0 (polyLogMax w (F5.map mkS.toRingHom)) ≤
          Int.floor (mixedDeg4 ![D, R_F, unitClass4, unitClass4] S {0, 1}) := by
    intro R_F hR_ch F5 ⟨j0, hj0⟩ hcapF T
    let F_S : Polynomial K_S := F5.map mkS.toRingHom
    have hFS_ne : F_S ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : Polynomial K_S => q.coeff j0) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
      exact hj0 (Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective A_S K_S (hc.trans (map_zero _).symm)))
    let B := F5.natDegree
    have hj0_le : j0 ≤ B := Polynomial.le_natDegree_of_ne_zero (fun h => hj0 (h ▸ S.zero_mem))
    let subS : Submodule L (Fin (B + 1) → L) :=
      { carrier := {c | (∑ j : Fin (B + 1), MvPolynomial.C (ι (c j)) * F5.coeff j.1) ∈ S}
        add_mem' := fun {c1 c2} h1 h2 => by
          change (∑ j : Fin (B + 1), MvPolynomial.C (ι (c1 j + c2 j)) * F5.coeff j.1) ∈ S
          have hsum : ∑ j : Fin (B + 1), MvPolynomial.C (ι (c1 j + c2 j)) * F5.coeff j.1 =
              (∑ j : Fin (B + 1), MvPolynomial.C (ι (c1 j)) * F5.coeff j.1) +
              (∑ j : Fin (B + 1), MvPolynomial.C (ι (c2 j)) * F5.coeff j.1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by rw [map_add, map_add, add_mul]
          rw [hsum]; exact S.add_mem h1 h2
        zero_mem' := by
          change (∑ j : Fin (B + 1), MvPolynomial.C (ι 0) * F5.coeff j.1) ∈ S
          simp only [map_zero, zero_mul, Finset.sum_const_zero]; exact S.zero_mem
        smul_mem' := fun a {c} hc => by
          change (∑ j : Fin (B + 1), MvPolynomial.C (ι (a * c j)) * F5.coeff j.1) ∈ S
          have hsum : ∑ j : Fin (B + 1), MvPolynomial.C (ι (a * c j)) * F5.coeff j.1 =
              MvPolynomial.C (ι a) * (∑ j : Fin (B + 1), MvPolynomial.C (ι (c j)) * F5.coeff j.1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul, map_mul, mul_assoc]
          rw [hsum]; exact Ideal.mul_mem_left S _ hc }
    have hsubS_ne : subS ≠ ⊤ := by
      intro htop
      let j0F : Fin (B + 1) := ⟨j0, Nat.lt_succ_of_le hj0_le⟩
      let e0 : Fin (B + 1) → L := Pi.single j0F 1
      have hmem : e0 ∈ subS := htop ▸ Submodule.mem_top
      have hmem' : (∑ j : Fin (B + 1), MvPolynomial.C (ι (e0 j)) * F5.coeff j.1) ∈ S := hmem
      rw [Finset.sum_eq_single j0F] at hmem'
      · simp only [e0, Pi.single_eq_same, map_one, one_mul, j0F] at hmem'; exact hj0 hmem'
      · intro j _ hne; simp only [e0, Pi.single_eq_of_ne hne, map_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hex_jw : ∀ w ∈ W_inf, ∃ jw : Fin (B + 1), w.val (F_S.coeff jw.1) = polyMaxVal w F_S := fun w _ => by
      have hsup : F_S.support.Nonempty := Polynomial.support_nonempty.mpr hFS_ne
      obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' hsup (fun i => w.val (F_S.coeff i))
      have hj_le : j ≤ B := by
        have hF5_ne : F5.coeff j ≠ 0 := fun h0 => Polynomial.mem_support_iff.mp hj (by simp [F_S, h0])
        exact Polynomial.le_natDegree_of_ne_zero hF5_ne
      refine ⟨⟨j, by omega⟩, ?_⟩
      change w.val (F_S.coeff j) = F_S.support.sup (fun i => w.val (F_S.coeff i))
      rw [← Finset.sup'_eq_sup hsup, hmax]
    choose jw hjw using hex_jw
    let subW (w : Place F_D K_S) (hw : w ∈ W_inf) : Submodule L (Fin (B + 1) → L) :=
      { carrier := {c | w.val (∑ j : Fin (B + 1), (algebraMap BaseField K_S (ι (c j))) * F_S.coeff j.1) < polyMaxVal w F_S}
        add_mem' := fun {c1 c2} h1 h2 => by
          change w.val (∑ j : Fin (B + 1), algebraMap BaseField K_S (ι (c1 j + c2 j)) * F_S.coeff j.1) < polyMaxVal w F_S
          have hsum : ∑ j : Fin (B + 1), algebraMap BaseField K_S (ι (c1 j + c2 j)) * F_S.coeff j.1 =
              (∑ j : Fin (B + 1), algebraMap BaseField K_S (ι (c1 j)) * F_S.coeff j.1) +
              (∑ j : Fin (B + 1), algebraMap BaseField K_S (ι (c2 j)) * F_S.coeff j.1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by rw [map_add, map_add, add_mul]
          rw [hsum]; exact (w.val.map_add _ _).trans_lt (max_lt h1 h2)
        zero_mem' := by
          change w.val (∑ j : Fin (B + 1), algebraMap BaseField K_S (ι 0) * F_S.coeff j.1) < polyMaxVal w F_S
          simp only [map_zero, zero_mul, Finset.sum_const_zero]
          exact zero_lt_iff.mpr (polyMaxVal_ne_zero w hFS_ne)
        smul_mem' := fun a {c} hc => by
          change w.val (∑ j : Fin (B + 1), algebraMap BaseField K_S (ι (a * c j)) * F_S.coeff j.1) < polyMaxVal w F_S
          have hsum : ∑ j : Fin (B + 1), algebraMap BaseField K_S (ι (a * c j)) * F_S.coeff j.1 =
              algebraMap BaseField K_S (ι a) * (∑ j : Fin (B + 1), algebraMap BaseField K_S (ι (c j)) * F_S.coeff j.1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul, map_mul, mul_assoc]
          rw [hsum, map_mul]
          exact lt_of_le_of_lt (mul_le_mul' (hval_L_le1 w a) le_rfl) (by simpa using hc) }
    have hsubW_ne : ∀ w (hw : w ∈ W_inf), subW w hw ≠ ⊤ := fun w hw htop => by
      let ew : Fin (B + 1) → L := Pi.single (jw w hw) 1
      have hmem : ew ∈ subW w hw := htop ▸ Submodule.mem_top
      have hmem' : w.val (∑ j : Fin (B + 1), algebraMap BaseField K_S (ι (ew j)) * F_S.coeff j.1) < polyMaxVal w F_S := hmem
      rw [Finset.sum_eq_single (jw w hw)] at hmem'
      · simp only [ew, Pi.single_eq_same, map_one, one_mul, hjw w hw] at hmem'
        exact lt_irrefl _ hmem'
      · intro j _ hne; simp only [ew, Pi.single_eq_of_ne hne, map_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let subs : Finset (Submodule L (Fin (B + 1) → L)) :=
      insert subS (W_inf.attach.image fun w => subW w.1 w.2)
    have hsubs_ne : ∀ U ∈ subs, U ≠ ⊤ := fun U hU => by
      rcases Finset.mem_insert.mp hU with rfl | hU'
      · exact hsubS_ne
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hU'; exact hsubW_ne w.1 w.2
    obtain ⟨c, hc⟩ := exists_not_mem_finset_proper_subspace subs id hsubs_ne
    let g0 : Poly4 := ∑ j : Fin (B + 1), MvPolynomial.C (ι (c j)) * F5.coeff j.1
    have hg0_not : g0 ∉ S := hc subS (Finset.mem_insert_self _ _)
    have hg0_cap : HasCap4 g0 R_F := hasCap4_sum Finset.univ _ fun j _ => hasCap4_C_mul _ (hcapF j.1)
    have hmk_g0 : mkS g0 = ∑ j : Fin (B + 1), algebraMap BaseField K_S (ι (c j)) * F_S.coeff j.1 := by
      dsimp only [g0]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, hmk_C_eq]; simp [F_S, mkS]
    have hval_g0_Winf : ∀ w (hw : w ∈ W_inf), w.val (mkS g0) = polyMaxVal w F_S := fun w hw => by
      apply le_antisymm
      · rw [hmk_g0]; refine w.val.map_sum_le fun j _ => ?_
        rw [map_mul]
        simpa using mul_le_mul' (hval_L_le1 w (c j)) (val_coeff_le_polyMaxVal w F_S j.1)
      · have hnot := hc (subW w hw) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩))
        change ¬ (w.val (∑ j : Fin (B + 1), algebraMap BaseField K_S (ι (c j)) * F_S.coeff j.1) < polyMaxVal w F_S) at hnot
        rw [hmk_g0]; exact le_of_not_gt hnot
    have hsum_le_pd : ∑ w ∈ T, (residueDegree w : ℤ) * max 0 (polyLogMax w F_S) ≤ (poleDegree W_inf (mkS g0) : ℤ) := by
      have hterm0 : ∀ w ∈ T, w ∉ W_inf → (residueDegree w : ℤ) * max 0 (polyLogMax w F_S) = 0 := fun w _ hnot => by
        have hpm_le1 : polyMaxVal w F_S ≤ 1 := by
          rw [polyMaxVal_le_iff]; intro j
          rw [show F_S.coeff j = mkS (F5.coeff j) from Polynomial.coeff_map (mkS.toRingHom) j]
          exact hcentered_of_not_Winf w hnot ⟨mkS (F5.coeff j), hmk_mem (F5.coeff j)⟩
        have hlog_le0 : polyLogMax w F_S ≤ 0 :=
          (WithZero.log_le_iff_le_exp (polyMaxVal_ne_zero w hFS_ne)).mpr (by rw [WithZero.exp_zero]; exact hpm_le1)
        simp [max_eq_left hlog_le0]
      calc ∑ w ∈ T, (residueDegree w : ℤ) * max 0 (polyLogMax w F_S)
          = ∑ w ∈ T ∩ W_inf, (residueDegree w : ℤ) * max 0 (polyLogMax w F_S) := by
            symm; refine Finset.sum_subset Finset.inter_subset_left fun w hw hnot =>
              hterm0 w hw (fun hwW => hnot (Finset.mem_inter.mpr ⟨hw, hwW⟩))
        _ ≤ ∑ w ∈ W_inf, (residueDegree w : ℤ) * max 0 (polyLogMax w F_S) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun w _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
        _ = (poleDegree W_inf (mkS g0) : ℤ) := by
            unfold poleDegree; push_cast
            refine Finset.sum_congr rfl fun w hw => ?_
            congr 1; unfold poleOrder polyLogMax; rw [hval_g0_Winf w hw]
            by_cases hpos : 0 ≤ WithZero.log (polyMaxVal w F_S)
            · rw [max_eq_right hpos, Int.toNat_of_nonneg hpos]
            · push Not at hpos; rw [max_eq_left (le_of_lt hpos)]; omega
    have hpd_Q := hpole_of_poly R_F hR_ch g0 hg0_not hg0_cap W_inf
    exact hsum_le_pd.trans (Int.le_floor.mpr (by exact_mod_cast hpd_Q))
  -- Part 3: `poleDegree T (mkS (X 3)) ≤ mixedDeg4 ![D, UClass4, unit, unit] S {0, 1}`!
  have hpole_z : ∀ T : Finset (Place F_D K_S),
      (poleDegree T (mkS (MvPolynomial.X 3)) : ℚ) ≤ mixedDeg4 ![D, UClass4, unitClass4, unitClass4] S {0, 1} := fun T => by
    have hX3_not : MvPolynomial.X (3 : Fin 4) ∉ S := fun h => by
      have h1 := hS.domZ Polynomial.X Polynomial.X_ne_zero
      exact h1 (by simpa using h)
    exact hpole_of_poly UClass4 chamber4_U (MvPolynomial.X 3) hX3_not hasCap4_X_3 T
  exact ⟨hzero_centered, hpoly_log, hpole_z⟩

/-! ### Section 4: Surface Properness, 4-Slice Curve Places, Cycle Multiplicity, `25.V`, and `26.F` -/

/-- Helper: if `z` is transcendental over `F`, then `z ≠ 0` and `z⁻¹` is transcendental over `F`. -/
private lemma transcendental_inv_of_transcendental {F K : Type} [Field F] [Field K] [Algebra F K]
    {z : K} (hz : Transcendental F z) : z ≠ 0 ∧ Transcendental F z⁻¹ := by
  have hz_ne : z ≠ 0 := fun h0 => by
    have h1 := transcendental_iff.mp hz Polynomial.X (by simp [h0])
    exact Polynomial.X_ne_zero h1
  refine ⟨hz_ne, ?_⟩
  rw [transcendental_iff]; intro q hq
  by_contra hne
  let d := q.natDegree
  let qrev : Polynomial F := ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (q.coeff i)
  have hrev_ne : qrev ≠ 0 := by
    intro h0
    have hcd : q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    have hci := congrArg (fun p : Polynomial F => p.coeff 0) h0
    rw [Polynomial.coeff_zero] at hci; dsimp only [qrev] at hci
    rw [Polynomial.finsetSum_coeff] at hci
    rw [Finset.sum_eq_single d] at hci
    · rw [Nat.sub_self, Polynomial.coeff_monomial_apply, ite_eq_left rfl] at hci; exact hcd hci
    · intro i hi hne'
      have hilt : i < d := by have := Finset.mem_range.mp hi; omega
      rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
  have hrev_ev : Polynomial.aeval z qrev = 0 := by
    dsimp only [qrev]; rw [map_sum]
    have hmul : z ^ d * Polynomial.aeval z⁻¹ q =
        ∑ i ∈ Finset.range (d + 1), Polynomial.aeval z (Polynomial.monomial (d - i) (q.coeff i)) := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [Polynomial.aeval_monomial, Algebra.smul_def]
      have hpow : z ^ d * (z⁻¹) ^ i = z ^ (d - i) := by
        rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero i hz_ne), ← pow_add, Nat.sub_add_cancel hile]
      calc z ^ d * (algebraMap F K (q.coeff i) * (z⁻¹) ^ i)
          = algebraMap F K (q.coeff i) * (z ^ d * (z⁻¹) ^ i) := by ring
        _ = algebraMap F K (q.coeff i) * z ^ (d - i) := by rw [hpow]
    rw [← hmul, hq, mul_zero]
  exact hrev_ne (transcendental_iff.mp hz qrev hrev_ev)

/-- Opaque-type helper: for any separating element `z` of a 1D function field `K / F`,
there exists a place `w : Place F K` at which `z` has a pole (`1 < w.val z`). -/
private lemma exists_pole_place_of_separating {F K : Type} [Field F] [Field K] [Algebra F K]
    {z : K} (hsep : Separating F K z) :
    ∃ w : Place F K, 1 < w.val z := by
  classical
  obtain ⟨hz_ne, hu_trans⟩ := transcendental_inv_of_transcendental hsep.1
  let u : K := z⁻¹
  have hu_ne : u ≠ 0 := inv_ne_zero hz_ne
  have hut : u * z = 1 := inv_mul_cancel₀ hz_ne
  let Fz := IntermediateField.adjoin F ({z} : Set K)
  haveI : Module.Finite Fz K := hsep.2.1
  haveI : Algebra.IsIntegral Fz K := Algebra.IsIntegral.of_finite Fz K
  let R := Algebra.adjoin F ({u} : Set K)
  have hFz_eq_Fu : Fz = IntermediateField.adjoin F ({u} : Set K) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; intro y hy; rw [Set.mem_singleton_iff] at hy; rw [hy]
      rw [show z = u⁻¹ from (inv_inv z).symm]
      exact inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton u))
    · rw [IntermediateField.adjoin_le_iff]; intro y hy; rw [Set.mem_singleton_iff] at hy; rw [hy]
      exact inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton z))
  let evR : Polynomial F →ₐ[F] R := Polynomial.aeval ⟨u, Algebra.subset_adjoin (Set.mem_singleton u)⟩
  have hevR_val : ∀ q : Polynomial F, (evR q : K) = Polynomial.aeval u q := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, Subalgebra.coe_add, ha, hb]
    | monomial n c => simp [evR, Polynomial.aeval_monomial]
  have hevR_inj : Function.Injective evR := by
    rw [injective_iff_map_eq_zero]; intro q hq
    exact transcendental_iff.mp hu_trans q (by rw [← hevR_val q, hq]; rfl)
  have hevR_surj : Function.Surjective evR := by
    rintro ⟨y, hy⟩
    dsimp only [R] at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨q, rfl⟩ := hy
    exact ⟨q, Subtype.ext (hevR_val q)⟩
  let eR : Polynomial F ≃ₐ[F] R := AlgEquiv.ofBijective evR ⟨hevR_inj, hevR_surj⟩
  obtain ⟨m, v, hv_span⟩ := Module.Finite.exists_fin (R := Fz) (M := K)
  -- Clear denominators of minimal polynomials of `v i` over `Fz = F(u)` to obtain `y i = d i * v i` integral over `R`!
  have hex_int : ∀ i : Fin m, ∃ d : R, d ≠ 0 ∧ IsIntegral R ((d : K) * v i) := fun i => by
    let x := v i
    have hx_alg : IsIntegral Fz x := Algebra.IsIntegral.isIntegral x
    let mp := minpoly Fz x
    have hex_frac : ∀ j : Fin (mp.natDegree + 1), ∃ a b : R, b ≠ 0 ∧ (mp.coeff j.1 : K) = (a : K) / (b : K) :=
      fun j => mem_adjoin_simple_eq_div u (mp.coeff j.1 : K) (hFz_eq_Fu ▸ (mp.coeff j.1).2)
    choose aR bR hbR_ne habR using hex_frac
    let D0 : R := ∏ j : Fin (mp.natDegree + 1), bR j
    have hD0_ne : D0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hbR_ne j
    let cR : Fin (mp.natDegree + 1) → R := fun j => aR j * ∏ l ∈ Finset.univ.erase j, bR l
    have hcR_eq : ∀ j : Fin (mp.natDegree + 1), (cR j : K) = (D0 : K) * (mp.coeff j.1 : K) := fun j => by
      have hDj : D0 = bR j * ∏ l ∈ Finset.univ.erase j, bR l := (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
      have hbK : (bR j : K) ≠ 0 := fun h => hbR_ne j (Subtype.ext h)
      rw [habR j, hDj]; dsimp only [cR]; push_cast; field_simp [hbK]
    let n := mp.natDegree
    let Q : Polynomial R := Polynomial.X ^ n +
      ∑ j : Fin n, Polynomial.monomial j.1 (cR ⟨j.1, by omega⟩ * D0 ^ (n - 1 - j.1))
    refine ⟨D0, hD0_ne, Q, ?_, ?_⟩
    · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_
      · refine Polynomial.natDegree_le_of_degree_le
          (Polynomial.degree_add_le_of_degree_le (Polynomial.degree_X_pow_le n)
            ((Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ =>
              (Polynomial.degree_monomial_le j.1 _).trans (WithBot.coe_le_coe.mpr (Nat.le_of_lt j.2)))))
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff]
        have h0 : ∑ j : Fin n, (Polynomial.monomial j.1 (cR ⟨j.1, by omega⟩ * D0 ^ (n - 1 - j.1))).coeff n = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
        rw [h0, add_zero]
    · have hroot : ∑ j ∈ Finset.range (n + 1), (mp.coeff j : K) * x ^ j = 0 := by
        have h := minpoly.aeval Fz x
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self n)] at h
        simpa [Algebra.smul_def] using h
      have hmul0 : (D0 : K) ^ n * (∑ j ∈ Finset.range (n + 1), (mp.coeff j : K) * x ^ j) = 0 := by
        rw [hroot, mul_zero]
      rw [Finset.mul_sum, Finset.sum_range_succ] at hmul0
      have htop : (D0 : K) ^ n * ((mp.coeff n : K) * x ^ n) = ((D0 : K) * x) ^ n := by
        rw [(minpoly.monic hx_alg).coeff_natDegree]; simp [mul_pow]
      rw [htop] at hmul0
      dsimp only [Q]
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        show Polynomial.eval₂ (algebraMap R K) ((D0 : K) * x)
            (∑ j : Fin n, Polynomial.monomial j.1 (cR ⟨j.1, by omega⟩ * D0 ^ (n - 1 - j.1))) =
            ∑ j : Fin n, Polynomial.eval₂ (algebraMap R K) ((D0 : K) * x)
              (Polynomial.monomial j.1 (cR ⟨j.1, by omega⟩ * D0 ^ (n - 1 - j.1))) from
          map_sum (Polynomial.eval₂RingHom (algebraMap R K) ((D0 : K) * x)) _ _, add_comm]
      rw [← hmul0]; congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun j => (D0 : K) ^ n * ((mp.coeff j : K) * x ^ j)) n]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval₂_monomial]
      change (cR ⟨j.1, by omega⟩ : K) * (D0 : K) ^ (n - 1 - j.1) * ((D0 : K) * x) ^ j.1 = _
      rw [hcR_eq ⟨j.1, by omega⟩, mul_pow]
      have hexp : 1 + (n - 1 - j.1) + j.1 = n := by omega
      calc (D0 : K) * (mp.coeff j.1 : K) * (D0 : K) ^ (n - 1 - j.1) * ((D0 : K) ^ j.1 * x ^ j.1)
          = (D0 : K) ^ (1 + (n - 1 - j.1) + j.1) * ((mp.coeff j.1 : K) * x ^ j.1) := by
            rw [pow_add, pow_add, pow_one]; ring
        _ = (D0 : K) ^ n * ((mp.coeff j.1 : K) * x ^ j.1) := by rw [hexp]
  choose dR hdR_ne hy_int using hex_int
  let yK : Fin m → K := fun i => (dR i : K) * v i
  let A : Subalgebra F K := Algebra.adjoin F (insert u (Set.range yK))
  have hR_le_A : R ≤ A := by
    rw [Algebra.adjoin_le_iff]; intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
    exact Algebra.subset_adjoin (Set.mem_insert u _)
  haveI : Algebra.FiniteType F A := Algebra.FiniteType.adjoin_of_finite ((Set.finite_range yK).insert u)
  letI : Algebra R A := (Subalgebra.inclusion hR_le_A).toAlgebra
  haveI : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfin_RA : Module.Finite R A := by
    let genA : Finset A := Finset.univ.image fun i : Fin m =>
      (⟨yK i, Algebra.subset_adjoin (Set.mem_insert_of_mem u ⟨i, rfl⟩)⟩ : A)
    have htop_A : Algebra.adjoin R (genA : Set A) = ⊤ := by
      apply eq_top_iff.mpr; rintro ⟨x, hx⟩ _
      have hx' : x ∈ (Algebra.adjoin R (Set.range yK) : Subalgebra R K) := by
        have hle : A ≤ (Algebra.adjoin R (Set.range yK)).restrictScalars F := by
          rw [Algebra.adjoin_le_iff]; rintro w (rfl | ⟨i, rfl⟩)
          · exact (Algebra.adjoin R (Set.range yK)).algebraMap_mem ⟨u, Algebra.subset_adjoin (Set.mem_singleton u)⟩
          · exact Algebra.subset_adjoin ⟨i, rfl⟩
        exact hle hx
      have hmap : Algebra.adjoin R (Set.range yK) ≤
          (Algebra.adjoin R (genA : Set A)).map (IsScalarTower.toAlgHom R A K) := by
        rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
        exact ⟨⟨yK i, Algebra.subset_adjoin (Set.mem_insert_of_mem u ⟨i, rfl⟩)⟩,
          Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)), rfl⟩
      obtain ⟨w, hwT, hwx⟩ := hmap hx'
      exact (Subtype.ext hwx : w = ⟨x, hx⟩) ▸ hwT
    have hgen_int : ∀ x ∈ (genA : Set A), IsIntegral R x := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨q, hqmon, hqev⟩ := hy_int i
      refine ⟨q, hqmon, Subtype.ext ?_⟩
      rw [Polynomial.eval₂_eq_sum_range] at hqev ⊢
      change A.val (∑ j ∈ Finset.range (q.natDegree + 1), (algebraMap R A) (q.coeff j) * (⟨yK i, _⟩ : A) ^ j) = 0
      rw [map_sum, ← hqev]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow]; rfl
    have hfg1 := fg_adjoin_of_finite (R := R) genA.finite_toSet hgen_int
    rw [htop_A] at hfg1
    exact Module.Finite.of_fg_top hfg1
  have hfrac_A : IsFractionRing A K := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; exact IsUnit.mk0 (x : K) (fun h => mem_nonZeroDivisors_iff_ne_zero.mp x.2 (Subtype.ext h))
    · intro x
      have hx : x ∈ Submodule.span Fz (Set.range v) := by rw [hv_span]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, hc⟩ := hx
      choose aR bR hbR_ne habR using fun i : Fin m =>
        mem_adjoin_simple_eq_div u (c i : K) (by rw [← hFz_eq_Fu]; exact (c i).2)
      let D : R := ∏ i : Fin m, (bR i * dR i)
      have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hbR_ne i) (hdR_ne i)
      let DA : A := Subalgebra.inclusion hR_le_A D
      have hDA_ne : DA ≠ 0 := fun h => hD_ne (Subtype.ext (congrArg (Subtype.val : A → K) h))
      let numA : A := ∑ i : Fin m,
        Subalgebra.inclusion hR_le_A (aR i * ∏ j ∈ Finset.univ.erase i, (bR j * dR j)) *
          ⟨yK i, Algebra.subset_adjoin (Set.mem_insert_of_mem u ⟨i, rfl⟩)⟩
      refine ⟨(numA, ⟨DA, mem_nonZeroDivisors_iff_ne_zero.mpr hDA_ne⟩), ?_⟩
      change x * (D : K) = A.val numA
      rw [← hc, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hDi : D = (bR i * dR i) * ∏ j ∈ Finset.univ.erase i, (bR j * dR j) :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
      have hbK : (bR i : K) ≠ 0 := fun h => hbR_ne i (Subtype.ext h)
      have hdK : (dR i : K) ≠ 0 := fun h => hdR_ne i (Subtype.ext h)
      change ((c i : K) * v i) * (D : K) =
        ((aR i : K) * (∏ j ∈ Finset.univ.erase i, (bR j * dR j) : R)) * ((dR i : K) * v i)
      rw [habR i, hDi]; push_cast; field_simp [hbK, hdK]
    · intro x y hxy; exact ⟨⟨1, one_mem _⟩, by rw [one_mul, one_mul]; exact Subtype.ext hxy⟩
  obtain ⟨hfin_AB, hded_B, hfrac_B⟩ :=
    @integralClosure_finite_dedekind_of_isFractionRing F K A _ _ _ _ _ _ _ _ _ hfrac_A ⟨z, hsep⟩
  let B := integralClosure A K
  haveI : Module.Finite A B := hfin_AB
  haveI : IsDedekindDomain B := hded_B
  haveI : IsFractionRing B K := hfrac_B
  letI : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have hRB_val : ∀ r : R, ((algebraMap R B r : B) : K) = (r : K) := fun _ => rfl
  haveI : IsScalarTower R A B := ⟨fun r a b => by simp only [Algebra.smul_def, map_mul, mul_assoc]; rfl⟩
  haveI : Module.Finite R B := Module.Finite.trans A B
  haveI : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  let uB : B := algebraMap R B ⟨u, Algebra.subset_adjoin (Set.mem_singleton u)⟩
  have huB_val : (uB : K) = u := rfl
  have huB_ne : uB ≠ 0 := fun h => hu_ne (congrArg Subtype.val h)
  have hnot_top : Ideal.span ({uB} : Set B) ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨vB, hvB⟩ := htop.exists_right_inv
    have hv_eq : (vB : K) = z := mul_left_cancel₀ hu_ne ((congrArg Subtype.val hvB).trans hut.symm)
    obtain ⟨q, hqmon, hqev⟩ := Algebra.IsIntegral.isIntegral (R := R) vB
    have hqK : Polynomial.eval₂ (algebraMap R K) z q = 0 := by
      rw [← hv_eq]
      have h1 : B.val (∑ i ∈ Finset.range (q.natDegree + 1), (algebraMap R B) (q.coeff i) * vB ^ i) = 0 := by
        have := congrArg Subtype.val hqev
        rwa [Polynomial.eval₂_eq_sum_range, Subalgebra.coe_zero] at this
      rw [Polynomial.eval₂_eq_sum_range, ← h1, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (q.coeff j : K) * (vB : K) ^ j = B.val ((algebraMap R B) (q.coeff j) * vB ^ j)
      rw [map_mul, map_pow]; rfl
    let deg := q.natDegree
    have hsum0 : u ^ deg * (z ^ deg + ∑ j ∈ Finset.range deg, (q.coeff j : K) * z ^ j) = 0 := by
      have hq' : z ^ deg + ∑ j ∈ Finset.range deg, (q.coeff j : K) * z ^ j = 0 := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hqmon.coeff_natDegree, map_one, one_mul] at hqK
        rw [add_comm]; exact hqK
      rw [hq', mul_zero]
    rw [mul_add, ← mul_pow, hut, one_pow, Finset.mul_sum] at hsum0
    let P : Polynomial F := 1 + ∑ j ∈ Finset.range deg, eR.symm (q.coeff j) * Polynomial.X ^ (deg - j)
    have hP0 : P.coeff 0 = 1 := by
      dsimp only [P]; rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero, Polynomial.finsetSum_coeff]
      have hz0 : ∑ j ∈ Finset.range deg, (eR.symm (q.coeff j) * Polynomial.X ^ (deg - j)).coeff 0 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hjlt : j < deg := Finset.mem_range.mp hj
          rw [Polynomial.coeff_mul_X_pow', ite_eq_right (by omega)]
      rw [hz0, add_zero]
    have hP_ne : P ≠ 0 := fun h => one_ne_zero (hP0.symm.trans (by rw [h, Polynomial.coeff_zero]))
    have hP_ev : Polynomial.aeval u P = 0 := by
      dsimp only [P]; rw [map_add, map_one, map_sum, ← hsum0]; congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < deg := Finset.mem_range.mp hj
      rw [map_mul, map_pow, Polynomial.aeval_X, ← hevR_val (eR.symm (q.coeff j))]
      change (eR (eR.symm (q.coeff j)) : K) * u ^ (deg - j) = _
      rw [eR.apply_symm_apply]
      have hpow : u ^ deg * z ^ j = u ^ (deg - j) := by
        conv_lhs => rw [show deg = (deg - j) + j by omega]
        rw [pow_add, mul_assoc, ← mul_pow, hut, one_pow, mul_one]
      calc (q.coeff j : K) * u ^ (deg - j) = (q.coeff j : K) * (u ^ deg * z ^ j) := by rw [hpow]
        _ = u ^ deg * ((q.coeff j : K) * z ^ j) := by ring
    exact hP_ne (transcendental_iff.mp hu_trans P hP_ev)
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {uB}) hnot_top
  have h𝔪_ne : 𝔪 ≠ ⊥ := fun h0 => huB_ne (Ideal.mem_bot.mp (h0 ▸ hle (Ideal.subset_span (Set.mem_singleton uB))))
  let p : IsDedekindDomain.HeightOneSpectrum B := ⟨𝔪, h𝔪_max.isPrime, h𝔪_ne⟩
  let w : Place F K := K1_14_2_2_7_4_4_7.chartPlace p
  have hwu : w.val u < 1 := by
    change p.valuation K (algebraMap B K uB) < 1
    exact (p.valuation_lt_one_iff_mem uB).mpr (hle (Ideal.subset_span (Set.mem_singleton uB)))
  refine ⟨w, ?_⟩
  by_contra hle1; push Not at hle1
  have hmul : w.val u * w.val z = 1 := by rw [← map_mul, hut, map_one]
  have hlt1 : w.val u * w.val z < 1 := calc
    w.val u * w.val z ≤ w.val u * 1 := mul_le_mul' le_rfl hle1
    _ = w.val u := mul_one _
    _ < 1 := hwu
  exact ne_of_lt hlt1 hmul

/-- Helper: `mkFrac S f = 0 ↔ f ∈ S`. -/
private lemma mkFrac_eq_zero_iff {S : Ideal Poly4} [S.IsPrime] (f : Poly4) :
    mkFrac S f = 0 ↔ f ∈ S := by
  constructor
  · intro h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (Poly4 ⧸ S) (FractionRing (Poly4 ⧸ S))
      (h0.trans (map_zero _).symm))
  · intro hf
    dsimp only [mkFrac]
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]

/-- Helper: `(F5.map (mkFrac S).toRingHom).eval (mkFrac S (X 3) ^ p7000) = mkFrac S (specFrob F5)`. -/
private lemma eval_map_mkFrac_specFrob {S : Ideal Poly4} [S.IsPrime] (F5 : Poly5) :
    (F5.map (mkFrac S).toRingHom).eval ((mkFrac S (MvPolynomial.X 3)) ^ p7000) =
      mkFrac S (specFrob F5) := by
  dsimp only [specFrob]
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.coe_evalRingHom,
    Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- Opaque-type helper: given `BaseField ⊆ K` and two algebraically independent elements `(a, b)`
whose adjoined field `BaseField(a, b)` has `Module.finrank < p7000` in `K`, `b` is a separating
element of `K` over `BaseField(a)`. -/
private lemma separating_of_adjoin2_pair {S : Ideal Poly4} [S.IsPrime]
    (a b : Poly4)
    (halg : ∀ q : MvPolynomial (Fin 2) BaseField, q ≠ 0 → MvPolynomial.eval₂ MvPolynomial.C ![a, b] q ∉ S)
    (hfin : Module.Finite (IntermediateField.adjoin BaseField ({mkFrac S a, mkFrac S b} : Set (FractionRing (Poly4 ⧸ S))))
        (FractionRing (Poly4 ⧸ S)))
    (hdeg_lt : Module.finrank (IntermediateField.adjoin BaseField ({mkFrac S a, mkFrac S b} : Set (FractionRing (Poly4 ⧸ S))))
        (FractionRing (Poly4 ⧸ S)) < p7000) :
    Separating (SliceField S a) (FractionRing (Poly4 ⧸ S)) (mkFrac S b) := by
  classical
  let K_S := FractionRing (Poly4 ⧸ S)
  let mkS := mkFrac S
  let aK : K_S := mkS a
  let bK : K_S := mkS b
  let Fa := SliceField S a
  let E := IntermediateField.adjoin BaseField ({aK, bK} : Set K_S)
  let E1 := IntermediateField.adjoin Fa ({bK} : Set K_S)
  have hev_eq : ∀ q : MvPolynomial (Fin 2) BaseField,
      mkS (MvPolynomial.eval₂ MvPolynomial.C ![a, b] q) = MvPolynomial.aeval ![aK, bK] q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.eval₂_C, MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    | add p1 p2 hp1 hp2 => rw [MvPolynomial.eval₂_add, map_add, map_add, hp1, hp2]
    | mul_X p i hp =>
      rw [MvPolynomial.eval₂_mul, map_mul, map_mul, hp, MvPolynomial.eval₂_X, MvPolynomial.aeval_X]
      fin_cases i <;> rfl
  -- Step 1: `Transcendental Fa bK`!
  have hb_trans : Transcendental Fa bK := by
    rw [transcendental_iff]; intro q hq
    by_contra hq_ne
    let d := q.natDegree
    have hcd_ne : q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hex_div : ∀ j : Fin (d + 1), ∃ num den : Polynomial BaseField, den ≠ 0 ∧
        (q.coeff j.1 : K_S) = Polynomial.aeval aK num / Polynomial.aeval aK den := fun j => by
      obtain ⟨r1, r2, hr2_ne, hdiv⟩ := mem_adjoin_simple_eq_div aK (q.coeff j.1 : K_S) (q.coeff j.1).2
      have h1 : (r1 : K_S) ∈ (Polynomial.aeval (R := BaseField) aK).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r1.2
      have h2 : (r2 : K_S) ∈ (Polynomial.aeval (R := BaseField) aK).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r2.2
      obtain ⟨p1, hp1⟩ := h1; obtain ⟨p2, hp2⟩ := h2
      have hp1' : Polynomial.aeval aK p1 = (r1 : K_S) := hp1
      have hp2' : Polynomial.aeval aK p2 = (r2 : K_S) := hp2
      have hp2_ne : p2 ≠ 0 := fun h => hr2_ne (Subtype.ext (by rw [← hp2', h, map_zero]; rfl))
      exact ⟨p1, p2, hp2_ne, by rw [hdiv, hp1', hp2']⟩
    choose numP denP hden_ne hq_div using hex_div
    have ha_aeval_ne : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval aK p ≠ 0 := fun p hp h0 => by
      let Q2 : MvPolynomial (Fin 2) BaseField := Polynomial.aeval (MvPolynomial.X 0) p
      have hQ2_ne : Q2 ≠ 0 := by
        intro hz
        have hcomp := congrArg (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial BaseField)]) hz
        rw [map_zero] at hcomp
        have heq_all : ∀ r : Polynomial BaseField,
            MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial BaseField)]
              (Polynomial.aeval (MvPolynomial.X 0) r : MvPolynomial (Fin 2) BaseField) = r := fun r => by
          induction r using Polynomial.induction_on' with
          | add x y hx hy => rw [map_add, map_add, hx, hy]
          | monomial n c =>
            rw [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, MvPolynomial.aeval_X]
            change Polynomial.C c * Polynomial.X ^ n = Polynomial.monomial n c
            exact Polynomial.C_mul_X_pow_eq_monomial
        rw [heq_all p] at hcomp; exact hp hcomp
      have hQ2_ev : MvPolynomial.aeval ![aK, bK] Q2 = 0 := by
        have hev_all : ∀ r : Polynomial BaseField,
            MvPolynomial.aeval ![aK, bK]
              (Polynomial.aeval (MvPolynomial.X 0) r : MvPolynomial (Fin 2) BaseField) =
              Polynomial.aeval aK r := fun r => by
          induction r using Polynomial.induction_on' with
          | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
          | monomial n c =>
            rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
              AlgHom.commutes, MvPolynomial.aeval_X]; rfl
        exact (hev_all p).trans h0
      have hmk0 : mkS (MvPolynomial.eval₂ MvPolynomial.C ![a, b] Q2) = 0 := (hev_eq Q2).trans hQ2_ev
      exact halg Q2 hQ2_ne ((mkFrac_eq_zero_iff _).mp hmk0)
    let D0 : Polynomial BaseField := ∏ j : Fin (d + 1), denP j
    have hD0_ne : D0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
    let cP : Fin (d + 1) → Polynomial BaseField := fun j => numP j * ∏ i ∈ Finset.univ.erase j, denP i
    have hcP_eq : ∀ j : Fin (d + 1), Polynomial.aeval aK (cP j) = Polynomial.aeval aK D0 * (q.coeff j.1 : K_S) := fun j => by
      have hDj : D0 = denP j * ∏ i ∈ Finset.univ.erase j, denP i := (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
      have hdk : Polynomial.aeval aK (denP j) ≠ 0 := ha_aeval_ne (denP j) (hden_ne j)
      rw [hq_div j, hDj]; dsimp only [cP]; simp only [map_mul]; field_simp [hdk]
    let Q2 : MvPolynomial (Fin 2) BaseField :=
      ∑ j : Fin (d + 1), Polynomial.aeval (MvPolynomial.X 0) (cP j) * (MvPolynomial.X 1) ^ j.1
    have hQ2_ev : MvPolynomial.aeval ![aK, bK] Q2 = 0 := by
      have hmul : Polynomial.aeval aK D0 * Polynomial.aeval bK q = 0 := by rw [hq, mul_zero]
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.mul_sum] at hmul
      simp only [Algebra.smul_def] at hmul
      have hmul' : ∑ j : Fin (d + 1), Polynomial.aeval aK D0 * ((q.coeff j.1 : K_S) * bK ^ j.1) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.aeval aK D0 * ((q.coeff j : K_S) * bK ^ j)) (d + 1)]
        exact hmul
      dsimp only [Q2]; rw [map_sum, ← hmul']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, MvPolynomial.aeval_X]
      have h1 : MvPolynomial.aeval ![aK, bK]
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) BaseField) (cP j)) =
          Polynomial.aeval aK (cP j) := by
        have hall : ∀ r : Polynomial BaseField,
            MvPolynomial.aeval ![aK, bK]
              (Polynomial.aeval (MvPolynomial.X 0) r : MvPolynomial (Fin 2) BaseField) =
              Polynomial.aeval aK r := fun r => by
          induction r using Polynomial.induction_on' with
          | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
          | monomial n c =>
            rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
              AlgHom.commutes, MvPolynomial.aeval_X]; rfl
        exact hall (cP j)
      rw [h1, hcP_eq j]; change (Polynomial.aeval aK D0 * (q.coeff j.1 : K_S)) * bK ^ j.1 = _; ring
    have hQ2_ne : Q2 ≠ 0 := by
      intro h0
      let jtop : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
      have hcPd_ne : cP jtop ≠ 0 := by
        intro hc0
        have h1 := hcP_eq jtop
        rw [hc0, map_zero] at h1
        have hD0K : Polynomial.aeval aK D0 ≠ 0 := ha_aeval_ne D0 hD0_ne
        have hcdK : (q.coeff d : K_S) ≠ 0 := fun h => hcd_ne (Subtype.ext h)
        exact mul_ne_zero hD0K hcdK h1.symm
      have hcoeff_ne : (cP jtop).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hcPd_ne
      let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 (cP jtop).natDegree + Finsupp.single 1 d
      have hc0 : Q2.coeff e0 = 0 := by rw [h0]; simp
      dsimp only [Q2] at hc0; rw [MvPolynomial.coeff_sum] at hc0
      have hterm : ∀ j : Fin (d + 1),
          (Polynomial.aeval (MvPolynomial.X 0) (cP j) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) BaseField) ^ j.1).coeff e0 =
          if j = jtop then (cP jtop).leadingCoeff else 0 := fun j => by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, MvPolynomial.coeff_sum]
        have hin : ∀ k ∈ Finset.range ((cP j).natDegree + 1),
            ((cP j).coeff k • (MvPolynomial.X 0 : MvPolynomial (Fin 2) BaseField) ^ k * (MvPolynomial.X 1) ^ j.1).coeff e0 =
            if k = (cP jtop).natDegree ∧ j = jtop then (cP j).coeff k else 0 := fun k _ => by
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          have hiff : Finsupp.single (0 : Fin 2) k + Finsupp.single 1 j.1 = e0 ↔
              k = (cP jtop).natDegree ∧ j = jtop := by
            constructor
            · intro h
              have h0' := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
              have h1' := congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
              simp [e0] at h0' h1'
              exact ⟨h0', Fin.ext h1'⟩
            · rintro ⟨rfl, rfl⟩; rfl
          by_cases hkj : k = (cP jtop).natDegree ∧ j = jtop
          · rw [ite_eq_left (hiff.mpr hkj), ite_eq_left hkj]
          · rw [ite_eq_right (mt hiff.mp hkj), ite_eq_right hkj]
        rw [Finset.sum_congr rfl hin]
        by_cases hjd : j = jtop
        · subst hjd; rw [ite_eq_left rfl]
          rw [Finset.sum_eq_single (cP jtop).natDegree]
          · rw [ite_eq_left ⟨rfl, rfl⟩]; rfl
          · intro k _ hne; exact ite_eq_right fun h => hne h.1
          · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
        · rw [ite_eq_right hjd]
          exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hjd h.2
      rw [Finset.sum_congr rfl (fun j _ => hterm j),
        Finset.sum_eq_single jtop (fun j _ hne => ite_eq_right hne) (fun h => (h (Finset.mem_univ _)).elim),
        ite_eq_left rfl] at hc0
      exact hcoeff_ne hc0
    have hmk0 : mkS (MvPolynomial.eval₂ MvPolynomial.C ![a, b] Q2) = 0 := (hev_eq Q2).trans hQ2_ev
    exact halg Q2 hQ2_ne ((mkFrac_eq_zero_iff _).mp hmk0)
  -- Step 2: Identify `E1 = IntermediateField.adjoin Fa {bK}` with `E = IntermediateField.adjoin BaseField {aK, bK}`!
  have hE1_eq_E : ∀ x : K_S, x ∈ E1 ↔ x ∈ E := fun x => by
    have hFa_le : Fa ≤ E := by
      rw [IntermediateField.adjoin_le_iff]; intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact IntermediateField.subset_adjoin BaseField ({aK, bK} : Set K_S) (Set.mem_insert aK {bK})
    let E_Fa : IntermediateField Fa K_S := { E.toSubfield with algebraMap_mem' := fun c => hFa_le c.2 }
    constructor
    · intro hx
      have hle : E1 ≤ E_Fa := by
        rw [IntermediateField.adjoin_le_iff]; intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact IntermediateField.subset_adjoin BaseField ({aK, bK} : Set K_S)
          (Set.mem_insert_of_mem aK (Set.mem_singleton bK))
      exact hle hx
    · intro hx
      have hle : E ≤ E1.restrictScalars BaseField := by
        rw [IntermediateField.adjoin_le_iff]; intro y hy
        rcases hy with rfl | hy'
        · exact E1.algebraMap_mem ⟨aK, IntermediateField.subset_adjoin _ _ (Set.mem_singleton aK)⟩
        · rw [Set.mem_singleton_iff.mp hy']
          exact IntermediateField.subset_adjoin Fa ({bK} : Set K_S) (Set.mem_singleton bK)
      exact hle hx
  have hfin1 : Module.Finite E1 K_S := by
    obtain ⟨m, v, hv⟩ := Module.Finite.exists_fin (R := E) (M := K_S)
    refine Module.Finite.of_surjective (Fintype.linearCombination E1 v) fun y => ?_
    have hy : y ∈ Submodule.span E (Set.range v) := hv ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, hc⟩ := hy
    refine ⟨fun i => ⟨(c i : K_S), (hE1_eq_E _).mpr (c i).2⟩, ?_⟩
    rw [Fintype.linearCombination_apply, ← hc]; rfl
  have hfr_eq : Module.finrank E1 K_S = Module.finrank E K_S := by
    let bas := Module.Basis.ofVectorSpace E K_S
    haveI : Fintype (Module.Basis.ofVectorSpaceIndex E K_S) := Fintype.ofFinite _
    have hli : LinearIndependent E1 bas := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 := Fintype.linearIndependent_iff.mp bas.linearIndependent
        (fun i => (⟨(c i : K_S), (hE1_eq_E _).mp (c i).2⟩ : E)) hc
      intro i; exact Subtype.ext (congrArg (Subtype.val : E → K_S) (h0 i))
    have hsp : Submodule.span E1 (Set.range bas) = ⊤ := by
      apply eq_top_iff.mpr; intro y _
      have hy : y ∈ Submodule.span E (Set.range bas) := bas.span_eq ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hy
      obtain ⟨c, hc⟩ := hy
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun i => ⟨(c i : K_S), (hE1_eq_E _).mpr (c i).2⟩, hc⟩
    let bas1 : Module.Basis (Module.Basis.ofVectorSpaceIndex E K_S) E1 K_S := Module.Basis.mk hli hsp.ge
    rw [Module.finrank_eq_card_basis bas1, Module.finrank_eq_card_basis bas]
  have hlt1 : Module.finrank E1 K_S < p7000 := hfr_eq ▸ hdeg_lt
  haveI : CharP E1 p7000 := charP_of_injective_algebraMap (algebraMap BaseField E1).injective p7000
  have hsep_ext : Algebra.IsSeparable E1 K_S :=
    separable_of_finrank_lt_char (q := p7000) (Fact.out : Nat.Prime p7000) hlt1
  exact ⟨hb_trans, hfin1, hsep_ext⟩

/-- Both `X 3` over `SliceField S t0` and `t0` over `SliceField S (X 3)` are separating whenever
`![t0, X 3]` are algebraically independent mod `S` and `mixedDeg4 ![D, UClass4, unit, unit] S {0, 1} < p7000`. -/
theorem separating_of_adjoin2_lt_char {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    (D : Class4) (hD_ch : Chamber4 D.1) (t0 : Poly4) (ht0 : HasCap4 t0 D)
    (halg_indep : ∀ q : MvPolynomial (Fin 2) BaseField, q ≠ 0 →
      MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] q ∉ S)
    (hdeg_lt : mixedDeg4 ![D, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ)) :
    Separating (SliceField S t0) (FractionRing (Poly4 ⧸ S)) (mkFrac S (MvPolynomial.X 3)) ∧
    Separating (SliceField S (MvPolynomial.X 3)) (FractionRing (Poly4 ⧸ S)) (mkFrac S t0) := by
  have hbound : ∀ (m : ℕ) (b : Fin m → Poly4),
      (∀ c : Fin m → MvPolynomial (Fin 2) BaseField,
        (∑ j, MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] (c j) * b j) ∈ S → ∀ j, c j = 0) →
      (m : ℚ) ≤ mixedDeg4 ![D, UClass4, unitClass4, unitClass4] S {0, 1} :=
    fun _ b hli => finrank_le_mixedDeg4_2D D hD_ch t0 ht0 hS.dim2 b hli
  obtain ⟨hfin, hfr⟩ := finrank_adjoin2_le_of_hli t0 halg_indep hbound
  have hlt_nat : Module.finrank
      (IntermediateField.adjoin BaseField ({mkFrac S t0, mkFrac S (MvPolynomial.X 3)} : Set (FractionRing (Poly4 ⧸ S))))
      (FractionRing (Poly4 ⧸ S)) < p7000 := by
    exact_mod_cast hfr.trans_lt hdeg_lt
  have hsep1 := separating_of_adjoin2_pair t0 (MvPolynomial.X 3) halg_indep hfin hlt_nat
  have halg_swap : ∀ q : MvPolynomial (Fin 2) BaseField, q ≠ 0 →
      MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 3, t0] q ∉ S := fun q hq => by
    let sw := MvPolynomial.rename (R := BaseField) (Equiv.swap (0 : Fin 2) 1)
    have hsw_ne : sw q ≠ 0 := fun h0 => hq (by
      have h1 := congrArg (MvPolynomial.rename (R := BaseField) (Equiv.swap (0 : Fin 2) 1)) h0
      have hsw : ((Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1) = id := by
        ext i; fin_cases i <;> rfl
      simp only [sw, MvPolynomial.rename_rename, hsw, MvPolynomial.rename_id, map_zero] at h1
      exact h1)
    have heq : ∀ r : MvPolynomial (Fin 2) BaseField,
        MvPolynomial.eval₂ MvPolynomial.C ![t0, MvPolynomial.X 3] (sw r) =
          MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 3, t0] r := fun r => by
      dsimp only [sw]
      induction r using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, ha, MvPolynomial.rename_X,
          MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
        fin_cases i <;> rfl
    rw [← heq q]; exact halg_indep (sw q) hsw_ne
  have hset_eq : ({mkFrac S (MvPolynomial.X 3), mkFrac S t0} : Set (FractionRing (Poly4 ⧸ S))) =
      {mkFrac S t0, mkFrac S (MvPolynomial.X 3)} := Set.pair_comm _ _
  have hfin2 : Module.Finite
      (IntermediateField.adjoin BaseField ({mkFrac S (MvPolynomial.X 3), mkFrac S t0} : Set (FractionRing (Poly4 ⧸ S))))
      (FractionRing (Poly4 ⧸ S)) := hset_eq ▸ hfin
  have hlt2 : Module.finrank
      (IntermediateField.adjoin BaseField ({mkFrac S (MvPolynomial.X 3), mkFrac S t0} : Set (FractionRing (Poly4 ⧸ S))))
      (FractionRing (Poly4 ⧸ S)) < p7000 := hset_eq ▸ hlt_nat
  exact ⟨hsep1, separating_of_adjoin2_pair (MvPolynomial.X 3) t0 halg_swap hfin2 hlt2⟩

/-- Helper: `hS.notAlgY` implies algebraic independence of `![X 0, X 3]` over `BaseField` mod `S`. -/
lemma halg_indep_Y0_of_residual {S : Ideal Poly4} (hS : IsResidualSurf S) :
    ∀ q : MvPolynomial (Fin 2) BaseField, q ≠ 0 →
      MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 3] q ∉ S := by
  have hren_eq : ∀ q : MvPolynomial (Fin 2) BaseField,
      MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 3] q =
        MvPolynomial.rename (![0, 3] : Fin 2 → Fin 4) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => rw [MvPolynomial.eval₂_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [MvPolynomial.eval₂_mul, map_mul, ha, MvPolynomial.eval₂_X, MvPolynomial.rename_X]
      fin_cases i <;> rfl
  have hdeg_zero : ∀ (k : Fin 4), k = 1 ∨ k = 2 → ∀ q : MvPolynomial (Fin 2) BaseField,
      (MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 3] q).degreeOf k = 0 := fun k hk q => by
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb =>
      rw [MvPolynomial.eval₂_add]
      exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le k _ _).trans (by rw [ha, hb]; simp))
    | mul_X a i ha =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      have hXi : (MvPolynomial.X (![0, 3] i : Fin 4) : Poly4).degreeOf k = 0 := by
        rw [MvPolynomial.degreeOf_X]; split_ifs with h
        · exfalso; fin_cases i <;> rcases hk with rfl | rfl <;> simp at h
        · rfl
      exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le k _ _).trans (by
        have hX : (![MvPolynomial.X 0, MvPolynomial.X 3] i : Poly4) = MvPolynomial.X (![0, 3] i) := by fin_cases i <;> rfl
        rw [hX, ha, hXi]))
  intro q hq
  let f : Poly4 := MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 3] q
  have hf_ne : f ≠ 0 := by
    change MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 3] q ≠ 0
    rw [hren_eq q]; intro h0; apply hq
    apply MvPolynomial.rename_injective (![0, 3] : Fin 2 → Fin 4) (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all)
    rwa [map_zero]
  exact hS.notAlgY f hf_ne (hdeg_zero 1 (Or.inl rfl) q) (hdeg_zero 2 (Or.inr rfl) q)

/-- **Surface Properness Theorem (`surface_proper_cut`):**
For any residual 2D prime `S` and any `F5 : Poly5` nonzero mod `S` with coefficients of class `R_F`,
under the guards `mixedDeg4 ![Y0Class4, UClass4, unit, unit] S {0, 1} < p7000` and
`mixedDeg4 ![Y0Class4, R_F, unit, unit] S {0, 1} < p7000`, the Frobenius specialization
`specFrob F5` does NOT lie in `S`. -/
theorem surface_proper_cut {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    {R_F : Class4} (hR_ch : Chamber4 R_F.1) {F5 : Poly5}
    (hF_nz : ∃ j, F5.coeff j ∉ S) (hF_cap : ∀ j, HasCap4 (F5.coeff j) R_F)
    (hguard_U : mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ))
    (hguard_F : mixedDeg4 ![Y0Class4, R_F, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ)) :
    specFrob F5 ∉ S := by
  classical
  have halg_Y0 := halg_indep_Y0_of_residual hS
  have hsep_Y0 : Separating (SliceField S (MvPolynomial.X 0)) (FractionRing (Poly4 ⧸ S)) (mkFrac S (MvPolynomial.X 3)) :=
    (separating_of_adjoin2_lt_char hS Y0Class4 chamber4_Y0 (MvPolynomial.X 0) hasCap4_X_0 halg_Y0 hguard_U).1
  have ht_trans_Y0 : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) q ∉ S :=
    fun q hq => by
      have h1 := hS.domY q hq
      rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq] at h1
  obtain ⟨w0, hw0⟩ := exists_pole_place_of_separating hsep_Y0
  have hpkg := (slice_package_of_linear_element hS Y0Class4 chamber4_Y0 (MvPolynomial.X 0) hasCap4_X_0
    ht_trans_Y0 ⟨_, hsep_Y0⟩).2.1 R_F hR_ch F5 hF_nz hF_cap
  intro hmem
  let F_S : Polynomial (FractionRing (Poly4 ⧸ S)) := F5.map (mkFrac S).toRingHom
  have hFS_ne : F_S ≠ 0 := by
    obtain ⟨j, hj⟩ := hF_nz; intro h0
    have hc := congrArg (fun p : Polynomial (FractionRing (Poly4 ⧸ S)) => p.coeff j) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
    exact hj ((mkFrac_eq_zero_iff _).mp hc)
  have hFS_ev : F_S.eval ((mkFrac S (MvPolynomial.X 3)) ^ p7000) = 0 := by
    rw [eval_map_mkFrac_specFrob F5]
    exact (mkFrac_eq_zero_iff _).mpr hmem
  have hle := slice1D_proper ⟨_, hsep_Y0⟩ ⟨w0, hw0⟩ hFS_ne hFS_ev hpkg
  have hfl_le : (Int.floor (mixedDeg4 ![Y0Class4, R_F, unitClass4, unitClass4] S {0, 1}) : ℚ) ≤
      mixedDeg4 ![Y0Class4, R_F, unitClass4, unitClass4] S {0, 1} := Int.floor_le _
  have hp_le : (p7000 : ℚ) ≤ (Int.floor (mixedDeg4 ![Y0Class4, R_F, unitClass4, unitClass4] S {0, 1}) : ℚ) := by
    exact_mod_cast hle
  linarith

/-- Opaque-type wrapper transporting `exists_place_centered_on_prime` to any finite-type
`F`-subalgebra `A` with `[IsFractionRing A K]`. -/
private lemma exists_place_centered_on_subalgebra_prime {F K A : Type}
    [Field F] [Field K] [Algebra F K] [CommRing A] [IsDomain A] [Algebra F A]
    [Algebra A K] [IsScalarTower F A K] [Algebra.FiniteType F A] [IsFractionRing A K]
    (hsep : ∃ u : K, Separating F K u) {𝔭 : Ideal A} (hprime : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    ∃ w : Place F K,
      (∀ x : A, w.val (algebraMap A K x) ≤ 1) ∧
      (∀ x : A, w.val (algebraMap A K x) < 1 ↔ x ∈ 𝔭) := by
  classical
  let eKA : FractionRing A ≃ₐ[A] K := IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) K
  let eK : FractionRing A ≃ₐ[F] K :=
    { eKA.toRingEquiv with
      commutes' := fun c => by
        change eKA (algebraMap F (FractionRing A) c) = algebraMap F K c
        rw [IsScalarTower.algebraMap_apply F A (FractionRing A), eKA.commutes,
          ← IsScalarTower.algebraMap_apply F A K] }
  obtain ⟨u0, hu0⟩ := hsep
  have hsepA : ∃ u : FractionRing A, Separating F (FractionRing A) u := ⟨eK.symm u0, separating_of_algEquiv eK u0 hu0⟩
  obtain ⟨wA, hwA_le, hwA_lt⟩ := exists_place_centered_on_prime (F := F) (A := A) hsepA hprime hne
  let w : Place F K :=
    { val := wA.val.comap eK.symm.toRingHom
      surj := fun v => by
        obtain ⟨y, hy⟩ := wA.surj v
        exact ⟨eK y, by change wA.val (eK.symm (eK y)) = v; rw [eK.symm_apply_apply, hy]⟩
      trivial := fun c hc => by
        change wA.val (eK.symm (algebraMap F K c)) = 1
        rw [eK.symm.commutes]; exact wA.trivial c hc }
  have heK_symm : ∀ a : A, eK.symm (algebraMap A K a) = algebraMap A (FractionRing A) a := fun a => by
    apply eK.injective; rw [eK.apply_symm_apply]; exact (eKA.commutes a).symm
  refine ⟨w, fun x => ?_, fun x => ?_⟩
  · change wA.val (eK.symm (algebraMap A K x)) ≤ 1; rw [heK_symm]; exact hwA_le x
  · change wA.val (eK.symm (algebraMap A K x)) < 1 ↔ x ∈ 𝔭; rw [heK_symm]; exact hwA_lt x

/-- Opaque-type helper: given a place `w : Place F K` centered on an `F`-subalgebra `A ≤ K` with center
`ker ψ` of an `F`-algebra homomorphism `ψ : A →+* K_C` whose range generates `K_C` as a field of fractions,
`Module.finrank F K_C ≤ residueDegree w`. -/
private lemma finrank_le_residueDegree_of_centered_hom {F K A K_C : Type}
    [Field F] [Field K] [Field K_C] [Algebra F K] [Algebra F K_C]
    [CommRing A] [IsDomain A] [Algebra F A] [Algebra A K] [IsScalarTower F A K]
    (hsep : ∃ u : K, Separating F K u)
    (w : Place F K) (ψ : A →ₐ[F] K_C)
    (hcent : ∀ a : A, w.val (algebraMap A K a) ≤ 1)
    (hker : ∀ a : A, w.val (algebraMap A K a) < 1 ↔ ψ a = 0)
    (hfrac : ∀ y : K_C, ∃ a b : A, ψ b ≠ 0 ∧ y = ψ a / ψ b) :
    Module.finrank F K_C ≤ residueDegree w := by
  classical
  have hpos_Rw : 0 < Module.finrank F (IsLocalRing.ResidueField w.val.valuationSubring) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_residueDegree hsep w)
  haveI : Module.Finite F (IsLocalRing.ResidueField w.val.valuationSubring) :=
    Module.finite_of_finrank_pos hpos_Rw
  let Rw := IsLocalRing.ResidueField w.val.valuationSubring
  let toRw : A →ₐ[F] Rw :=
    { toFun := fun a => IsLocalRing.residue w.val.valuationSubring ⟨algebraMap A K a, hcent a⟩
      map_one' := by
        change IsLocalRing.residue w.val.valuationSubring ⟨algebraMap A K 1, hcent 1⟩ = 1
        rw [show (⟨algebraMap A K 1, hcent 1⟩ : w.val.valuationSubring) = 1 from Subtype.ext (map_one _), map_one]
      map_mul' := fun a b => by
        change IsLocalRing.residue w.val.valuationSubring ⟨algebraMap A K (a * b), hcent (a * b)⟩ = _
        rw [show (⟨algebraMap A K (a * b), hcent (a * b)⟩ : w.val.valuationSubring) =
          ⟨algebraMap A K a, hcent a⟩ * ⟨algebraMap A K b, hcent b⟩ from Subtype.ext (map_mul _ _ _), map_mul]
      map_zero' := by
        change IsLocalRing.residue w.val.valuationSubring ⟨algebraMap A K 0, hcent 0⟩ = 0
        rw [show (⟨algebraMap A K 0, hcent 0⟩ : w.val.valuationSubring) = 0 from Subtype.ext (map_zero _), map_zero]
      map_add' := fun a b => by
        change IsLocalRing.residue w.val.valuationSubring ⟨algebraMap A K (a + b), hcent (a + b)⟩ = _
        rw [show (⟨algebraMap A K (a + b), hcent (a + b)⟩ : w.val.valuationSubring) =
          ⟨algebraMap A K a, hcent a⟩ + ⟨algebraMap A K b, hcent b⟩ from Subtype.ext (map_add _ _ _), map_add]
      commutes' := fun c => by
        change IsLocalRing.residue w.val.valuationSubring ⟨algebraMap A K (algebraMap F A c), hcent _⟩ =
          IsLocalRing.residue w.val.valuationSubring (algebraMap F w.val.valuationSubring c)
        congr 1; apply Subtype.ext
        exact (IsScalarTower.algebraMap_apply F A K c).symm }
  have hmem_max : ∀ x : w.val.valuationSubring, x ∈ IsLocalRing.maximalIdeal w.val.valuationSubring ↔ w.val (x : K) < 1 := fun x => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hxle : w.val (x : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp x.2
    constructor
    · intro hnu
      rcases lt_or_eq_of_le hxle with hlt | heq1
      · exact hlt
      · exfalso; apply hnu
        have hx0 : (x : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at heq1; exact zero_ne_one heq1
        have hinv_le : w.val (x : K)⁻¹ ≤ 1 := by rw [map_inv₀, heq1, inv_one]
        exact isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, hinv_le⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
    · intro hlt hu
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
      have hyle : w.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp y.2
      have hmul : w.val (x : K) * w.val (y : K) = 1 := by
        rw [← map_mul]; exact (congrArg w.val (congrArg Subtype.val hy)).trans (map_one _)
      have hlt1 : w.val (x : K) * w.val (y : K) < 1 := calc
        w.val (x : K) * w.val (y : K) ≤ w.val (x : K) * 1 := mul_le_mul' le_rfl hyle
        _ = w.val (x : K) := mul_one _
        _ < 1 := hlt
      exact ne_of_lt hlt1 hmul
  have htoRw_zero : ∀ a : A, toRw a = 0 ↔ ψ a = 0 := fun a => by
    change IsLocalRing.residue w.val.valuationSubring ⟨algebraMap A K a, hcent a⟩ = 0 ↔ ψ a = 0
    rw [IsLocalRing.residue_eq_zero_iff, hmem_max]
    exact hker a
  have hpair_eq : ∀ a1 b1 a2 b2 : A, ψ b1 ≠ 0 → ψ b2 ≠ 0 →
      ψ a1 / ψ b1 = ψ a2 / ψ b2 → toRw a1 / toRw b1 = toRw a2 / toRw b2 := by
    intro a1 b1 a2 b2 hb1 hb2 heq
    have htb1 : toRw b1 ≠ 0 := mt (htoRw_zero b1).mp hb1
    have htb2 : toRw b2 ≠ 0 := mt (htoRw_zero b2).mp hb2
    have hcross : ψ (a1 * b2 - a2 * b1) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff hb1 hb2).mp heq
    have hcrossR : toRw (a1 * b2 - a2 * b1) = 0 := (htoRw_zero _).mpr hcross
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at hcrossR
    exact (div_eq_div_iff htb1 htb2).mpr hcrossR
  choose numA denA hdenA_ne hdivA using hfrac
  let embFun : K_C → Rw := fun y => toRw (numA y) / toRw (denA y)
  have hemb_div : ∀ a b : A, ψ b ≠ 0 → embFun (ψ a / ψ b) = toRw a / toRw b := fun a b hb =>
    hpair_eq (numA (ψ a / ψ b)) (denA (ψ a / ψ b)) a b (hdenA_ne _) hb (hdivA _).symm
  let emb : K_C →ₐ[F] Rw :=
    { toFun := embFun
      map_one' := by
        have h1 : (1 : K_C) = ψ 1 / ψ 1 := by simp
        rw [h1, hemb_div 1 1 (by simp), map_one, div_one]
      map_zero' := by
        have h0 : (0 : K_C) = ψ 0 / ψ 1 := by simp
        rw [h0, hemb_div 0 1 (by simp), map_zero, zero_div]
      map_add' := fun x y => by
        have hx := hdivA x; have hy := hdivA y
        have hbx := hdenA_ne x; have hby := hdenA_ne y
        have hsum : x + y = ψ (numA x * denA y + numA y * denA x) / ψ (denA x * denA y) := by
          conv_lhs => rw [hx, hy]
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hbx hby]; ring
        rw [hsum, hemb_div _ _ (by rw [map_mul]; exact mul_ne_zero hbx hby)]
        dsimp only [embFun]; rw [map_add, map_mul, map_mul, map_mul]
        have htbx : toRw (denA x) ≠ 0 := mt (htoRw_zero _).mp hbx
        have htby : toRw (denA y) ≠ 0 := mt (htoRw_zero _).mp hby
        rw [div_add_div _ _ htbx htby]; ring
      map_mul' := fun x y => by
        have hx := hdivA x; have hy := hdivA y
        have hbx := hdenA_ne x; have hby := hdenA_ne y
        have hmul : x * y = ψ (numA x * numA y) / ψ (denA x * denA y) := by
          conv_lhs => rw [hx, hy]
          rw [map_mul, map_mul, div_mul_div_comm]
        rw [hmul, hemb_div _ _ (by rw [map_mul]; exact mul_ne_zero hbx hby)]
        dsimp only [embFun]; rw [map_mul, map_mul, div_mul_div_comm]
      commutes' := fun c => by
        have hc : algebraMap F K_C c = ψ (algebraMap F A c) / ψ 1 := by simp
        rw [hc, hemb_div _ 1 (by simp), map_one, div_one, toRw.commutes] }
  exact LinearMap.finrank_le_finrank_of_injective (f := emb.toLinearMap) emb.injective

/-- Opaque-type helper: if two subfields `F1, F2` of a field `K` have identical images in `K`,
their `Module.finrank` over `K` coincide (with zero typeclass unfolding). -/
private lemma finrank_eq_of_alg_iso {F1 F2 K : Type} [Field F1] [Field F2] [Field K]
    [Algebra F1 K] [Algebra F2 K] (hfin2 : Module.Finite F2 K)
    (h12 : ∀ c : F1, ∃ d : F2, algebraMap F1 K c = algebraMap F2 K d)
    (h21 : ∀ d : F2, ∃ c : F1, algebraMap F1 K c = algebraMap F2 K d) :
    Module.finrank F2 K = Module.finrank F1 K := by
  classical
  have hfin1 : Module.Finite F1 K := by
    obtain ⟨m, v, hv⟩ := Module.Finite.exists_fin (R := F2) (M := K)
    refine Module.Finite.of_surjective (Fintype.linearCombination F1 v) fun y => ?_
    have hy : y ∈ Submodule.span F2 (Set.range v) := by rw [hv]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, hc⟩ := hy
    choose c1 hc1 using fun i => h21 (c i)
    refine ⟨c1, ?_⟩
    rw [Fintype.linearCombination_apply, ← hc]
    refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, Algebra.smul_def, hc1 i]
  let bas := Module.Basis.ofVectorSpace F1 K
  haveI : Fintype (Module.Basis.ofVectorSpaceIndex F1 K) := Fintype.ofFinite _
  have hli : LinearIndependent F2 bas := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    choose c1 hc1 using fun i => h21 (c i)
    have hc' : ∑ i, c1 i • bas i = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, Algebra.smul_def, hc1 i]
    have h0 := Fintype.linearIndependent_iff.mp bas.linearIndependent c1 hc'
    intro i
    apply (algebraMap F2 K).injective
    rw [← hc1 i, h0 i, map_zero, map_zero]
  have hsp : Submodule.span F2 (Set.range bas) = ⊤ := by
    apply eq_top_iff.mpr; intro y _
    have hy : y ∈ Submodule.span F1 (Set.range bas) := by rw [bas.span_eq]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, hc⟩ := hy
    choose c2 hc2 using fun i => h12 (c i)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c2, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, Algebra.smul_def, hc2 i]
  let bas2 := Module.Basis.mk hli hsp.ge
  rw [Module.finrank_eq_card_basis bas2, Module.finrank_eq_card_basis bas]

/-- Given a residual surface `S` with `mixedDeg4 ![Y0Class4, UClass4, unit, unit] S {0, 1} < p7000`
and any 1D prime `C ≥ S` (`DimLE4 C 1`, `domZ`), constructs a place `w0 : Place (SliceField S (X 3)) K_S`
centered on `Poly4` with center EXACTLY `C` (`∀ f, w0.val (mkS f) ≤ 1` and `w0.val (mkS f) < 1 ↔ f ∈ C`). -/
theorem exists_curve_place_U {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    (hguard_Y0 : mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ))
    {C : Ideal Poly4} [C.IsPrime] (hSC : S ≤ C) (hdimC : DimLE4 C 1)
    (hdomZ : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q ∉ C) :
    ∃ w0 : Place (SliceField S (MvPolynomial.X 3)) (FractionRing (Poly4 ⧸ S)),
      (∀ f : Poly4, w0.val (mkFrac S f) ≤ 1) ∧
      (∀ f : Poly4, w0.val (mkFrac S f) < 1 ↔ f ∈ C) := by
  classical
  let K_S := FractionRing (Poly4 ⧸ S)
  let mkS := mkFrac S
  let F_U := SliceField S (MvPolynomial.X 3)
  let K_C := FractionRing (Poly4 ⧸ C)
  let mkC := mkFrac C
  let A_U : Subalgebra F_U K_S := Algebra.adjoin F_U (Set.range fun i : Fin 4 => mkS (MvPolynomial.X i))
  have hmk_mem : ∀ f : Poly4, mkS f ∈ A_U := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      have hC : mkS (MvPolynomial.C c) = algebraMap F_U K_S (algebraMap BaseField F_U c) := by
        rw [← IsScalarTower.algebraMap_apply BaseField F_U K_S]; exact AlgHom.commutes mkS c
      rw [hC]; exact A_U.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact A_U.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact A_U.mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hft_AU : Algebra.FiniteType F_U A_U := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have hfrac_AU : IsFractionRing A_U K_S := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; exact IsUnit.mk0 (x : K_S) (fun h => mem_nonZeroDivisors_iff_ne_zero.mp x.2 (Subtype.ext h))
    · intro z
      obtain ⟨n, d, hd, hnd⟩ := @IsFractionRing.div_surjective (Poly4 ⧸ S) _ (FractionRing (Poly4 ⧸ S)) _ _ _ z
      obtain ⟨fn, rfl⟩ := Ideal.Quotient.mk_surjective n
      obtain ⟨fd, rfl⟩ := Ideal.Quotient.mk_surjective d
      have hd_ne : mkS fd ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Poly4 ⧸ S) K_S)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hd)
      refine ⟨(⟨mkS fn, hmk_mem fn⟩, ⟨⟨mkS fd, hmk_mem fd⟩, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => hd_ne (congrArg Subtype.val h))⟩), ?_⟩
      change z * mkS fd = mkS fn; rw [← hnd]; exact div_mul_cancel₀ _ hd_ne
    · intro x y hxy; exact ⟨⟨1, one_mem _⟩, by rw [one_mul, one_mul]; exact Subtype.ext hxy⟩
  have hsep_U : ∃ u : K_S, Separating F_U K_S u :=
    ⟨mkS (MvPolynomial.X 0),
      (separating_of_adjoin2_lt_char hS Y0Class4 chamber4_Y0 (MvPolynomial.X 0) hasCap4_X_0
        (halg_indep_Y0_of_residual hS) hguard_Y0).2⟩
  -- Build well-defined `BaseField`-algebra map `ψ : A_U →+* K_C` sending `mkS f ↦ mkC f`!
  have hmkS_eval : ∀ q : Polynomial BaseField, mkS (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) =
      Polynomial.aeval (mkS (MvPolynomial.X 3)) q := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, map_add, map_add, ha, hb]
    | monomial n c => rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have hmkC_eval : ∀ q : Polynomial BaseField, mkC (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) =
      Polynomial.aeval (mkC (MvPolynomial.X 3)) q := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, map_add, map_add, ha, hb]
    | monomial n c => rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have hqC_ne : ∀ q : Polynomial BaseField, q ≠ 0 → mkC (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) ≠ 0 :=
    fun q hq h0 => hdomZ q hq (Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (Poly4 ⧸ C) K_C (h0.trans (map_zero _).symm)))
  have hqS_ne : ∀ q : Polynomial BaseField, q ≠ 0 → mkS (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) ≠ 0 :=
    fun q hq h0 => hdomZ q hq (hSC (Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (Poly4 ⧸ S) K_S (h0.trans (map_zero _).symm))))
  -- Every `x ∈ A_U` is of the form `mkS f / mkS (q(X 3))` with `q ≠ 0`!
  have hAU_rep : ∀ x : A_U, ∃ (f : Poly4) (q : Polynomial BaseField), q ≠ 0 ∧
      (x : K_S) = mkS f / mkS (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) := by
    rintro ⟨x, hx⟩
    refine Algebra.adjoin_induction (p := fun y _ => ∃ (f : Poly4) (q : Polynomial BaseField), q ≠ 0 ∧
      y = mkS f / mkS (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, 1, one_ne_zero, by simp⟩
    · intro c
      obtain ⟨r1, r2, hr2_ne, hdiv⟩ := mem_adjoin_simple_eq_div (mkS (MvPolynomial.X 3)) (c : K_S) c.2
      have h1 : (r1 : K_S) ∈ (Polynomial.aeval (R := BaseField) (mkS (MvPolynomial.X 3))).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r1.2
      have h2 : (r2 : K_S) ∈ (Polynomial.aeval (R := BaseField) (mkS (MvPolynomial.X 3))).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r2.2
      obtain ⟨p1, hp1⟩ := h1; obtain ⟨p2, hp2⟩ := h2
      have hp1' : Polynomial.aeval (mkS (MvPolynomial.X 3)) p1 = (r1 : K_S) := hp1
      have hp2' : Polynomial.aeval (mkS (MvPolynomial.X 3)) p2 = (r2 : K_S) := hp2
      have hp2_ne : p2 ≠ 0 := fun h => hr2_ne (Subtype.ext (by rw [← hp2', h, map_zero]; rfl))
      exact ⟨Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) p1, p2, hp2_ne,
        by rw [hmkS_eval p1, hmkS_eval p2, hp1', hp2', ← hdiv]; rfl⟩
    · rintro _ _ _ _ ⟨f1, q1, hq1, h1⟩ ⟨f2, q2, hq2, h2⟩
      refine ⟨f1 * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q2 +
          f2 * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q1, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
      rw [h1, h2, Polynomial.eval₂_mul, map_add, map_mul, map_mul, map_mul]
      field_simp [hqS_ne q1 hq1, hqS_ne q2 hq2]
    · rintro _ _ _ _ ⟨f1, q1, hq1, h1⟩ ⟨f2, q2, hq2, h2⟩
      refine ⟨f1 * f2, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
      rw [h1, h2, Polynomial.eval₂_mul, map_mul, map_mul]
      field_simp [hqS_ne q1 hq1, hqS_ne q2 hq2]
  have hwell : ∀ f1 f2 : Poly4, ∀ q1 q2 : Polynomial BaseField, q1 ≠ 0 → q2 ≠ 0 →
      mkS f1 / mkS (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q1) =
        mkS f2 / mkS (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q2) →
      mkC f1 / mkC (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q1) =
        mkC f2 / mkC (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q2) := by
    intro f1 f2 q1 q2 hq1 hq2 heq
    have hcrossS : mkS (f1 * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q2 -
        f2 * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q1) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff (hqS_ne q1 hq1) (hqS_ne q2 hq2)).mp heq
    have hmemS : f1 * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q2 -
        f2 * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q1 ∈ S :=
      Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (Poly4 ⧸ S) K_S (hcrossS.trans (map_zero _).symm))
    have hmemC : f1 * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q2 -
        f2 * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q1 ∈ C := hSC hmemS
    have hcrossC : mkC (f1 * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q2 -
        f2 * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q1) = 0 :=
      (mkFrac_eq_zero_iff _).mpr hmemC
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at hcrossC
    exact (div_eq_div_iff (hqC_ne q1 hq1) (hqC_ne q2 hq2)).mpr hcrossC
  choose fA qA hqA_ne hrepA using hAU_rep
  let ψFun : A_U → K_C := fun x => mkC (fA x) / mkC (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (qA x))
  have hψ_div : ∀ (x : A_U) (f : Poly4) (q : Polynomial BaseField), q ≠ 0 →
      (x : K_S) = mkS f / mkS (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) →
      ψFun x = mkC f / mkC (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) := fun x f q hq heq =>
    hwell (fA x) f (qA x) q (hqA_ne x) hq ((hrepA x).symm.trans heq)
  let ψ : A_U →+* K_C :=
    { toFun := ψFun
      map_one' := by
        rw [hψ_div 1 1 1 one_ne_zero (by simp)]; simp
      map_zero' := by
        rw [hψ_div 0 0 1 one_ne_zero (by simp)]; simp
      map_add' := fun x y => by
        have hx := hrepA x; have hy := hrepA y
        have hqx := hqA_ne x; have hqy := hqA_ne y
        have hsum : ((x + y : A_U) : K_S) =
            mkS (fA x * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (qA y) +
              fA y * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (qA x)) /
            mkS (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (qA x * qA y)) := by
          rw [Subalgebra.coe_add, hx, hy, Polynomial.eval₂_mul, map_add, map_mul, map_mul, map_mul]
          field_simp [hqS_ne _ hqx, hqS_ne _ hqy]
        rw [hψ_div (x + y) _ _ (mul_ne_zero hqx hqy) hsum]
        dsimp only [ψFun]
        rw [Polynomial.eval₂_mul, map_add, map_mul, map_mul, map_mul]
        field_simp [hqC_ne _ hqx, hqC_ne _ hqy]
      map_mul' := fun x y => by
        have hx := hrepA x; have hy := hrepA y
        have hqx := hqA_ne x; have hqy := hqA_ne y
        have hmul : ((x * y : A_U) : K_S) =
            mkS (fA x * fA y) / mkS (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (qA x * qA y)) := by
          rw [Subalgebra.coe_mul, hx, hy, Polynomial.eval₂_mul, map_mul, map_mul]
          field_simp [hqS_ne _ hqx, hqS_ne _ hqy]
        rw [hψ_div (x * y) _ _ (mul_ne_zero hqx hqy) hmul]
        dsimp only [ψFun]
        rw [Polynomial.eval₂_mul, map_mul, map_mul]
        field_simp [hqC_ne _ hqx, hqC_ne _ hqy] }
  have hψ_mk : ∀ f : Poly4, ψ ⟨mkS f, hmk_mem f⟩ = mkC f := fun f => by
    change ψFun ⟨mkS f, hmk_mem f⟩ = mkC f
    rw [hψ_div ⟨mkS f, hmk_mem f⟩ f 1 one_ne_zero (by simp)]; simp
  let 𝔭 : Ideal A_U := RingHom.ker ψ
  have h𝔭_prime : 𝔭.IsPrime := RingHom.ker_isPrime ψ
  have h𝔭_ne : 𝔭 ≠ ⊥ := by
    have hnot_eq : S ≠ C := fun h => hS.ndim1 (h ▸ hdimC)
    have hex : ∃ f : Poly4, f ∈ C ∧ f ∉ S := by
      by_contra hall; push Not at hall
      exact hnot_eq (le_antisymm hSC fun f hf => hall f hf)
    obtain ⟨f, hfC, hfS⟩ := hex
    intro hbot
    have hmem : (⟨mkS f, hmk_mem f⟩ : A_U) ∈ 𝔭 := by
      change ψ ⟨mkS f, hmk_mem f⟩ = 0; rw [hψ_mk]
      exact (mkFrac_eq_zero_iff _).mpr hfC
    rw [hbot, Ideal.mem_bot] at hmem
    have h0 : mkS f = 0 := congrArg Subtype.val hmem
    exact hfS ((mkFrac_eq_zero_iff _).mp h0)
  obtain ⟨w0, hw0_le, hw0_lt⟩ :=
    @exists_place_centered_on_subalgebra_prime F_U K_S A_U _ _ _ _ _ _ _ _ hft_AU hfrac_AU hsep_U 𝔭 h𝔭_prime h𝔭_ne
  refine ⟨w0, fun f => hw0_le ⟨mkS f, hmk_mem f⟩, fun f => ?_⟩
  have h1 := hw0_lt ⟨mkS f, hmk_mem f⟩
  change w0.val (mkFrac S f) < 1 ↔ ψ ⟨mkS f, hmk_mem f⟩ = 0 at h1
  rw [h1, hψ_mk]
  exact mkFrac_eq_zero_iff f

/-- Re-view a `U`-slice curve place `w0` centered at `C` as a `Place (SliceField S t) K_S` for any
linear slice `t` transcendental mod `C`, with the EXACT same underlying valuation `w0.val`,
preserving `IsFullAt`/`IsGoodAt` and satisfying `curveDeg C D ≤ residueDegree`. -/
def restrictCurvePlace {S : Ideal Poly4} [S.IsPrime]
    (t : Poly4) {C : Ideal Poly4}
    (w0 : Place (SliceField S (MvPolynomial.X 3)) (FractionRing (Poly4 ⧸ S)))
    (hw0_le : ∀ f : Poly4, w0.val (mkFrac S f) ≤ 1)
    (hw0_lt : ∀ f : Poly4, w0.val (mkFrac S f) < 1 ↔ f ∈ C)
    (ht_trans : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C t q ∉ C) :
    Place (SliceField S t) (FractionRing (Poly4 ⧸ S)) where
  val := w0.val
  surj := w0.surj
  trivial := fun c hc => by
    let K_S := FractionRing (Poly4 ⧸ S)
    let mkS := mkFrac S
    have hmk_eval : ∀ q : Polynomial BaseField, mkS (Polynomial.eval₂ MvPolynomial.C t q) =
        Polynomial.aeval (mkS t) q := fun q => by
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.eval₂_add, map_add, map_add, ha, hb]
      | monomial n r => rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
    have hval1 : ∀ q : Polynomial BaseField, q ≠ 0 → w0.val (Polynomial.aeval (mkS t) q) = 1 := fun q hq => by
      rw [← hmk_eval q]
      exact le_antisymm (hw0_le _) (le_of_not_gt fun hlt => ht_trans q hq ((hw0_lt _).mp hlt))
    obtain ⟨r1, r2, hr2_ne, hdiv⟩ := mem_adjoin_simple_eq_div (mkS t) (c : K_S) c.2
    have h1 : (r1 : K_S) ∈ (Polynomial.aeval (R := BaseField) (mkS t)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r1.2
    have h2 : (r2 : K_S) ∈ (Polynomial.aeval (R := BaseField) (mkS t)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r2.2
    obtain ⟨p1, hp1⟩ := h1; obtain ⟨p2, hp2⟩ := h2
    have hp1' : Polynomial.aeval (mkS t) p1 = (r1 : K_S) := hp1
    have hp2' : Polynomial.aeval (mkS t) p2 = (r2 : K_S) := hp2
    have hp1_ne : p1 ≠ 0 := fun h => hc (Subtype.ext (by rw [hdiv, ← hp1', h, map_zero, zero_div]; rfl))
    have hp2_ne : p2 ≠ 0 := fun h => hr2_ne (Subtype.ext (by rw [← hp2', h, map_zero]; rfl))
    change w0.val (c : K_S) = 1
    rw [hdiv, map_div₀, ← hp1', ← hp2', hval1 p1 hp1_ne, hval1 p2 hp2_ne, div_one]

/-- Residue-degree lower bound on any linear slice `t` of class `D`:
`curveDeg4 C D ≤ residueDegree (restrictCurvePlace t w0 ...)`. -/
theorem curveDeg4_le_residueDegree_restrict {S : Ideal Poly4} [S.IsPrime]
    (D : Class4) (hD_ch : Chamber4 D.1) (t : Poly4) (ht : HasCap4 t D)
    {C : Ideal Poly4} [C.IsPrime] (hSC : S ≤ C) (hdimC : DimLE4 C 1)
    (hdomZ : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q ∉ C)
    (hdegZ_lt : curveDeg4 C UClass4 < (p7000 : ℚ))
    (ht_trans : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C t q ∉ C)
    (hdom_val : ∀ (w : Place BaseField (FractionRing (Poly4 ⧸ C))) (u : Fin 4 →₀ ℕ),
      u ∈ Support4Cap D.1.1 D.1.2.1 D.1.2.2.1 D.1.2.2.2 D.2 →
      w.val (mkFrac C (MvPolynomial.monomial u 1)) ≤ max 1 (w.val (mkFrac C t)))
    (hsep_D : ∃ u : FractionRing (Poly4 ⧸ S), Separating (SliceField S t) (FractionRing (Poly4 ⧸ S)) u)
    (w0 : Place (SliceField S (MvPolynomial.X 3)) (FractionRing (Poly4 ⧸ S)))
    (hw0_le : ∀ f : Poly4, w0.val (mkFrac S f) ≤ 1)
    (hw0_lt : ∀ f : Poly4, w0.val (mkFrac S f) < 1 ↔ f ∈ C) :
    curveDeg4 C D ≤ (residueDegree (restrictCurvePlace t w0 hw0_le hw0_lt ht_trans) : ℚ) := by
  classical
  let K_S := FractionRing (Poly4 ⧸ S)
  let mkS := mkFrac S
  let K_C := FractionRing (Poly4 ⧸ C)
  let mkC := mkFrac C
  let F_D := SliceField S t
  let wD := restrictCurvePlace t w0 hw0_le hw0_lt ht_trans
  have hcd_le_fr := curveDeg4_le_finrank_elem D hD_ch t ht hdimC hdomZ hdegZ_lt ht_trans hdom_val
  -- Define `F_D`-algebra structure on `K_C` via `eF : F_D ≃ₐ[BaseField] SliceField C t`!
  have hmkS_eval : ∀ q : Polynomial BaseField, mkS (Polynomial.eval₂ MvPolynomial.C t q) =
      Polynomial.aeval (mkS t) q := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, map_add, map_add, ha, hb]
    | monomial n r => rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have hmkC_eval : ∀ q : Polynomial BaseField, mkC (Polynomial.eval₂ MvPolynomial.C t q) =
      Polynomial.aeval (mkC t) q := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, map_add, map_add, ha, hb]
    | monomial n r => rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have hqC_ne : ∀ q : Polynomial BaseField, q ≠ 0 → mkC (Polynomial.eval₂ MvPolynomial.C t q) ≠ 0 :=
    fun q hq h0 => ht_trans q hq (Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (Poly4 ⧸ C) K_C (h0.trans (map_zero _).symm)))
  have hqS_ne : ∀ q : Polynomial BaseField, q ≠ 0 → mkS (Polynomial.eval₂ MvPolynomial.C t q) ≠ 0 :=
    fun q hq h0 => ht_trans q hq (hSC (Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (Poly4 ⧸ S) K_S (h0.trans (map_zero _).symm))))
  let A_D : Subalgebra F_D K_S := Algebra.adjoin F_D (Set.range fun i : Fin 4 => mkS (MvPolynomial.X i))
  have hmk_mem : ∀ f : Poly4, mkS f ∈ A_D := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      have hC : mkS (MvPolynomial.C c) = algebraMap F_D K_S (algebraMap BaseField F_D c) := by
        rw [← IsScalarTower.algebraMap_apply BaseField F_D K_S]; exact AlgHom.commutes mkS c
      rw [hC]; exact A_D.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact A_D.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact A_D.mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hAD_rep : ∀ x : A_D, ∃ (f : Poly4) (q : Polynomial BaseField), q ≠ 0 ∧
      (x : K_S) = mkS f / mkS (Polynomial.eval₂ MvPolynomial.C t q) := by
    rintro ⟨x, hx⟩
    refine Algebra.adjoin_induction (p := fun y _ => ∃ (f : Poly4) (q : Polynomial BaseField), q ≠ 0 ∧
      y = mkS f / mkS (Polynomial.eval₂ MvPolynomial.C t q)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, 1, one_ne_zero, by simp⟩
    · intro c
      obtain ⟨r1, r2, hr2_ne, hdiv⟩ := mem_adjoin_simple_eq_div (mkS t) (c : K_S) c.2
      have h1 : (r1 : K_S) ∈ (Polynomial.aeval (R := BaseField) (mkS t)).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r1.2
      have h2 : (r2 : K_S) ∈ (Polynomial.aeval (R := BaseField) (mkS t)).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r2.2
      obtain ⟨p1, hp1⟩ := h1; obtain ⟨p2, hp2⟩ := h2
      have hp1' : Polynomial.aeval (mkS t) p1 = (r1 : K_S) := hp1
      have hp2' : Polynomial.aeval (mkS t) p2 = (r2 : K_S) := hp2
      have hp2_ne : p2 ≠ 0 := fun h => hr2_ne (Subtype.ext (by rw [← hp2', h, map_zero]; rfl))
      exact ⟨Polynomial.eval₂ MvPolynomial.C t p1, p2, hp2_ne, by rw [hmkS_eval p1, hmkS_eval p2, hp1', hp2', ← hdiv]; rfl⟩
    · rintro _ _ _ _ ⟨f1, q1, hq1, h1⟩ ⟨f2, q2, hq2, h2⟩
      refine ⟨f1 * Polynomial.eval₂ MvPolynomial.C t q2 + f2 * Polynomial.eval₂ MvPolynomial.C t q1,
        q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
      rw [h1, h2, Polynomial.eval₂_mul, map_add, map_mul, map_mul, map_mul]
      field_simp [hqS_ne q1 hq1, hqS_ne q2 hq2]
    · rintro _ _ _ _ ⟨f1, q1, hq1, h1⟩ ⟨f2, q2, hq2, h2⟩
      refine ⟨f1 * f2, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
      rw [h1, h2, Polynomial.eval₂_mul, map_mul, map_mul]
      field_simp [hqS_ne q1 hq1, hqS_ne q2 hq2]
  have hwell : ∀ f1 f2 : Poly4, ∀ q1 q2 : Polynomial BaseField, q1 ≠ 0 → q2 ≠ 0 →
      mkS f1 / mkS (Polynomial.eval₂ MvPolynomial.C t q1) = mkS f2 / mkS (Polynomial.eval₂ MvPolynomial.C t q2) →
      mkC f1 / mkC (Polynomial.eval₂ MvPolynomial.C t q1) = mkC f2 / mkC (Polynomial.eval₂ MvPolynomial.C t q2) := by
    intro f1 f2 q1 q2 hq1 hq2 heq
    have hcrossS : mkS (f1 * Polynomial.eval₂ MvPolynomial.C t q2 - f2 * Polynomial.eval₂ MvPolynomial.C t q1) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff (hqS_ne q1 hq1) (hqS_ne q2 hq2)).mp heq
    have hmemC : f1 * Polynomial.eval₂ MvPolynomial.C t q2 - f2 * Polynomial.eval₂ MvPolynomial.C t q1 ∈ C :=
      hSC (Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (Poly4 ⧸ S) K_S (hcrossS.trans (map_zero _).symm)))
    have hcrossC : mkC (f1 * Polynomial.eval₂ MvPolynomial.C t q2 - f2 * Polynomial.eval₂ MvPolynomial.C t q1) = 0 :=
      (mkFrac_eq_zero_iff _).mpr hmemC
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at hcrossC
    exact (div_eq_div_iff (hqC_ne q1 hq1) (hqC_ne q2 hq2)).mpr hcrossC
  choose fA qA hqA_ne hrepA using hAD_rep
  let ψFun : A_D → K_C := fun x => mkC (fA x) / mkC (Polynomial.eval₂ MvPolynomial.C t (qA x))
  have hψ_div : ∀ (x : A_D) (f : Poly4) (q : Polynomial BaseField), q ≠ 0 →
      (x : K_S) = mkS f / mkS (Polynomial.eval₂ MvPolynomial.C t q) →
      ψFun x = mkC f / mkC (Polynomial.eval₂ MvPolynomial.C t q) := fun x f q hq heq =>
    hwell (fA x) f (qA x) q (hqA_ne x) hq ((hrepA x).symm.trans heq)
  let ψRing : A_D →+* K_C :=
    { toFun := ψFun
      map_one' := by rw [hψ_div 1 1 1 one_ne_zero (by simp)]; simp
      map_zero' := by rw [hψ_div 0 0 1 one_ne_zero (by simp)]; simp
      map_add' := fun x y => by
        have hsum : ((x + y : A_D) : K_S) =
            mkS (fA x * Polynomial.eval₂ MvPolynomial.C t (qA y) + fA y * Polynomial.eval₂ MvPolynomial.C t (qA x)) /
            mkS (Polynomial.eval₂ MvPolynomial.C t (qA x * qA y)) := by
          rw [Subalgebra.coe_add, hrepA x, hrepA y, Polynomial.eval₂_mul, map_add, map_mul, map_mul, map_mul]
          field_simp [hqS_ne _ (hqA_ne x), hqS_ne _ (hqA_ne y)]
        rw [hψ_div (x + y) _ _ (mul_ne_zero (hqA_ne x) (hqA_ne y)) hsum]
        dsimp only [ψFun]; rw [Polynomial.eval₂_mul, map_add, map_mul, map_mul, map_mul]
        field_simp [hqC_ne _ (hqA_ne x), hqC_ne _ (hqA_ne y)]
      map_mul' := fun x y => by
        have hmul : ((x * y : A_D) : K_S) =
            mkS (fA x * fA y) / mkS (Polynomial.eval₂ MvPolynomial.C t (qA x * qA y)) := by
          rw [Subalgebra.coe_mul, hrepA x, hrepA y, Polynomial.eval₂_mul, map_mul, map_mul]
          field_simp [hqS_ne _ (hqA_ne x), hqS_ne _ (hqA_ne y)]
        rw [hψ_div (x * y) _ _ (mul_ne_zero (hqA_ne x) (hqA_ne y)) hmul]
        dsimp only [ψFun]; rw [Polynomial.eval₂_mul, map_mul, map_mul]
        field_simp [hqC_ne _ (hqA_ne x), hqC_ne _ (hqA_ne y)] }
  let ιF : F_D →+* K_C := ψRing.comp (algebraMap F_D A_D)
  let instAlgFD : Algebra F_D K_C := ιF.toAlgebra
  let ψ : @AlgHom F_D A_D K_C _ _ _ _ instAlgFD :=
    @AlgHom.mk F_D A_D K_C _ _ _ _ instAlgFD ψRing (fun _ => rfl)
  have hψ_mk : ∀ f : Poly4, ψ ⟨mkS f, hmk_mem f⟩ = mkC f := fun f => by
    change ψFun ⟨mkS f, hmk_mem f⟩ = mkC f
    rw [hψ_div ⟨mkS f, hmk_mem f⟩ f 1 one_ne_zero (by simp)]; simp
  have hval_q1 : ∀ q : Polynomial BaseField, q ≠ 0 → wD.val (mkS (Polynomial.eval₂ MvPolynomial.C t q)) = 1 :=
    fun q hq => le_antisymm (hw0_le _) (le_of_not_gt fun hlt => ht_trans q hq ((hw0_lt _).mp hlt))
  have hcent : ∀ x : A_D, wD.val (x : K_S) ≤ 1 := fun x => by
    rw [hrepA x, map_div₀, hval_q1 _ (hqA_ne x), div_one]; exact hw0_le _
  have hker : ∀ x : A_D, wD.val (x : K_S) < 1 ↔ ψ x = 0 := fun x => by
    rw [hrepA x, map_div₀, hval_q1 _ (hqA_ne x), div_one]
    change w0.val (mkS (fA x)) < 1 ↔ mkC (fA x) / mkC (Polynomial.eval₂ MvPolynomial.C t (qA x)) = 0
    rw [hw0_lt, div_eq_zero_iff]
    have hqne := hqC_ne _ (hqA_ne x)
    constructor
    · intro hfC; left; exact (mkFrac_eq_zero_iff _).mpr hfC
    · rintro (h0 | h0)
      · exact (mkFrac_eq_zero_iff _).mp h0
      · exact (hqne h0).elim
  have hfrac : ∀ y : K_C, ∃ a b : A_D, ψ b ≠ 0 ∧ y = ψ a / ψ b := fun y => by
    obtain ⟨n, d, hd, hnd⟩ := @IsFractionRing.div_surjective (Poly4 ⧸ C) _ (FractionRing (Poly4 ⧸ C)) _ _ _ y
    obtain ⟨fn, rfl⟩ := Ideal.Quotient.mk_surjective n
    obtain ⟨fd, rfl⟩ := Ideal.Quotient.mk_surjective d
    refine ⟨⟨mkS fn, hmk_mem fn⟩, ⟨mkS fd, hmk_mem fd⟩, ?_, ?_⟩
    · rw [hψ_mk]; exact (map_ne_zero_iff _ (IsFractionRing.injective (Poly4 ⧸ C) K_C)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd)
    · rw [hψ_mk, hψ_mk, ← hnd]; rfl
  have hfr_le : @Module.finrank F_D K_C _ _ instAlgFD.toModule ≤ residueDegree wD :=
    @finrank_le_residueDegree_of_centered_hom F_D K_S A_D K_C _ _ _ _ instAlgFD _ _ _ _ _ hsep_D wD ψ hcent hker hfrac
  -- Show `Module.finrank (SliceField C t) K_C = @Module.finrank F_D K_C ...` via `finrank_eq_of_alg_iso`!
  have hιF_mem : ∀ c : F_D, ιF c ∈ SliceField C t := fun c => by
    obtain ⟨r1, r2, hr2_ne, hdiv⟩ := mem_adjoin_simple_eq_div (mkS t) (c : K_S) c.2
    have h1 : (r1 : K_S) ∈ (Polynomial.aeval (R := BaseField) (mkS t)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r1.2
    have h2 : (r2 : K_S) ∈ (Polynomial.aeval (R := BaseField) (mkS t)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r2.2
    obtain ⟨p1, hp1⟩ := h1; obtain ⟨p2, hp2⟩ := h2
    have hp1' : Polynomial.aeval (mkS t) p1 = (r1 : K_S) := hp1
    have hp2' : Polynomial.aeval (mkS t) p2 = (r2 : K_S) := hp2
    have hp2_ne : p2 ≠ 0 := fun h => hr2_ne (Subtype.ext (by rw [← hp2', h, map_zero]; rfl))
    have hval_c : ιF c = Polynomial.aeval (mkC t) p1 / Polynomial.aeval (mkC t) p2 := by
      change ψFun (algebraMap F_D A_D c) = _
      rw [hψ_div (algebraMap F_D A_D c) (Polynomial.eval₂ MvPolynomial.C t p1) p2 hp2_ne
        (by rw [hmkS_eval p1, hmkS_eval p2, hp1', hp2', ← hdiv]; rfl), hmkC_eval, hmkC_eval]
    rw [hval_c]
    have hmemP : ∀ p : Polynomial BaseField, Polynomial.aeval (mkC t) p ∈ SliceField C t := fun p => by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact (SliceField C t).add_mem ha hb
      | monomial n r =>
        rw [Polynomial.aeval_monomial]
        exact (SliceField C t).mul_mem ((SliceField C t).algebraMap_mem r)
          ((SliceField C t).pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) n)
    exact div_mem (hmemP p1) (hmemP p2)
  have hιF_surj : ∀ y : SliceField C t, ∃ c : F_D, ιF c = (y : K_C) := fun y => by
    obtain ⟨r1, r2, hr2_ne, hdiv⟩ := mem_adjoin_simple_eq_div (mkC t) (y : K_C) y.2
    have h1 : (r1 : K_C) ∈ (Polynomial.aeval (R := BaseField) (mkC t)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r1.2
    have h2 : (r2 : K_C) ∈ (Polynomial.aeval (R := BaseField) (mkC t)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r2.2
    obtain ⟨p1, hp1⟩ := h1; obtain ⟨p2, hp2⟩ := h2
    have hp1' : Polynomial.aeval (mkC t) p1 = (r1 : K_C) := hp1
    have hp2' : Polynomial.aeval (mkC t) p2 = (r2 : K_C) := hp2
    have hp2_ne : p2 ≠ 0 := fun h => hr2_ne (Subtype.ext (by rw [← hp2', h, map_zero]; rfl))
    have hmemS : ∀ p : Polynomial BaseField, Polynomial.aeval (mkS t) p ∈ F_D := fun p => by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact F_D.add_mem ha hb
      | monomial n r =>
        rw [Polynomial.aeval_monomial]
        exact F_D.mul_mem (F_D.algebraMap_mem r) (F_D.pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) n)
    let c : F_D := ⟨Polynomial.aeval (mkS t) p1 / Polynomial.aeval (mkS t) p2, div_mem (hmemS p1) (hmemS p2)⟩
    refine ⟨c, ?_⟩
    change ψFun (algebraMap F_D A_D c) = (y : K_C)
    rw [hψ_div (algebraMap F_D A_D c) (Polynomial.eval₂ MvPolynomial.C t p1) p2 hp2_ne
      (by rw [hmkS_eval p1, hmkS_eval p2]; rfl), hmkC_eval, hmkC_eval, hp1', hp2', ← hdiv]
  have hfin_KC : Module.Finite (SliceField C t) K_C := by
    have h1 : ∀ (m : ℕ) (b : Fin m → Poly4),
        (∀ c : Fin m → Polynomial BaseField, (∑ j, Polynomial.eval₂ MvPolynomial.C t (c j) * b j) ∈ C → ∀ j, c j = 0) →
        (m : ℚ) ≤ curveDeg4 C D := fun _ b hli => finrank_le_curveDeg4_elem D hD_ch t ht hdimC b hli
    exact (finrank_adjoin_le_of_hli t ht_trans h1).1
  have hfr_eq : Module.finrank (SliceField C t) K_C = @Module.finrank F_D K_C _ _ instAlgFD.toModule :=
    @finrank_eq_of_alg_iso F_D (SliceField C t) K_C _ _ _ instAlgFD _ hfin_KC
      (fun c => ⟨⟨ιF c, hιF_mem c⟩, rfl⟩)
      (fun d => let ⟨c, hc⟩ := hιF_surj d; ⟨c, hc⟩)
  calc curveDeg4 C D ≤ (Module.finrank (SliceField C t) K_C : ℚ) := hcd_le_fr.2
    _ = (@Module.finrank F_D K_C _ _ instAlgFD.toModule : ℚ) := by rw [hfr_eq]
    _ ≤ (residueDegree wD : ℚ) := by exact_mod_cast hfr_le

/-- Helper: given a finite family of 1D primes `Curves` (each `domZ`, `domY`), a residual surface `S`,
and two polynomials `t1, x2 : Poly4` with `![t1, X 3]` alg. indep. mod `S` and `t1` transcendental mod
every `C ∈ Curves`, there exists `lam : L` such that `t := t1 + C (ι lam) * x2` satisfies:
(1) `![t, X 3]` alg. indep. mod `S`,
(2) `t` transcendental mod every `C ∈ Curves`,
(3) at every `C ∈ Curves` and every `w : Place BaseField K_C`, `max (w.val (mkC t1)) (w.val (mkC x2)) ≤ max 1 (w.val (mkC t))`. -/
private lemma exists_good_linear_comb {S : Ideal Poly4} [S.IsPrime]
    (t1 x2 : Poly4)
    (halg_S : ∀ q : MvPolynomial (Fin 2) BaseField, q ≠ 0 →
      MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3] q ∉ S)
    (Curves : Finset (Ideal Poly4))
    (hPrime : ∀ C ∈ Curves, C.IsPrime)
    (hCurves : ∀ C ∈ Curves, DimLE4 C 1 ∧
      (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q ∉ C) ∧
      curveDeg4 C UClass4 < (p7000 : ℚ) ∧
      (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C t1 q ∉ C)) :
    ∃ lam : L,
      let t := t1 + MvPolynomial.C (algebraMap L BaseField lam) * x2
      (∀ q : MvPolynomial (Fin 2) BaseField, q ≠ 0 → MvPolynomial.eval₂ MvPolynomial.C ![t, MvPolynomial.X 3] q ∉ S) ∧
      (∀ C ∈ Curves, ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C t q ∉ C) ∧
      (∀ C (hC : C ∈ Curves), haveI := hPrime C hC;
        ∀ w : Place BaseField (FractionRing (Poly4 ⧸ C)),
          max (w.val (mkFrac C t1)) (w.val (mkFrac C x2)) ≤ max 1 (w.val (mkFrac C t))) := by
  classical
  let ιL : L →+* BaseField := algebraMap L BaseField
  -- Bad set 1: at most 1 `lam : L` makes `![t1 + lam * x2, X 3]` alg. dependent mod `S`!
  let badSProp (lam : L) : Prop :=
    ∃ q : MvPolynomial (Fin 2) BaseField, q ≠ 0 ∧
      MvPolynomial.eval₂ MvPolynomial.C ![t1 + MvPolynomial.C (ιL lam) * x2, MvPolynomial.X 3] q ∈ S
  have hbadS_sub : ∀ l1 l2 : L, badSProp l1 → badSProp l2 → l1 = l2 := by
    intro l1 l2 h1 h2
    by_contra hne
    let K_S := FractionRing (Poly4 ⧸ S)
    let mkS := mkFrac S
    let F_U := SliceField S (MvPolynomial.X 3)
    have hisAlg : ∀ lam : L, badSProp lam → IsAlgebraic F_U (mkS (t1 + MvPolynomial.C (ιL lam) * x2)) := by
      rintro lam ⟨q, hq_ne, hq_in⟩
      let e0 := MvPolynomial.finSuccEquiv BaseField 1 q
      have he0_ne : e0 ≠ 0 := fun h => hq_ne ((MvPolynomial.finSuccEquiv BaseField 1).injective (h.trans (map_zero _).symm))
      let evalZ : MvPolynomial (Fin 1) BaseField →ₐ[BaseField] F_U :=
        MvPolynomial.aeval (fun _ : Fin 1 => (⟨mkS (MvPolynomial.X 3),
          IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩ : F_U))
      let pU : Polynomial F_U := e0.map evalZ.toRingHom
      have hevalZ_inj : Function.Injective evalZ := by
        rw [injective_iff_map_eq_zero]; intro r hr
        by_contra hr_ne
        let qZ : MvPolynomial (Fin 2) BaseField := MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) r
        have hqZ_ne : qZ ≠ 0 := fun h0 => hr_ne (MvPolynomial.rename_injective (fun _ => (1 : Fin 2))
          (fun a b _ => Subsingleton.elim a b) (h0.trans (map_zero _).symm))
        have hqZ_in : MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3] qZ ∈ S := by
          have h0 : mkS (MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3] qZ) = 0 := by
            have hall : ∀ r' : MvPolynomial (Fin 1) BaseField,
                mkS (MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3]
                  (MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) r')) = (evalZ r' : K_S) := fun r' => by
              dsimp only [evalZ]
              induction r' using MvPolynomial.induction_on with
              | C c => simp [mkS]
              | add a b ha hb => rw [map_add, MvPolynomial.eval₂_add, map_add, map_add, IntermediateField.coe_add, ha, hb]
              | mul_X a i ha =>
                rw [map_mul, MvPolynomial.eval₂_mul, map_mul, map_mul, IntermediateField.coe_mul, ha,
                  MvPolynomial.rename_X, MvPolynomial.eval₂_X, MvPolynomial.aeval_X]; rfl
            exact (hall r).trans (congrArg Subtype.val hr)
          exact (mkFrac_eq_zero_iff _).mp h0
        exact halg_S qZ hqZ_ne hqZ_in
      have hpU_ne : pU ≠ 0 := fun h0 =>
        he0_ne (Polynomial.map_injective evalZ.toRingHom (show Function.Injective evalZ.toRingHom from hevalZ_inj)
          (h0.trans (Polynomial.map_zero evalZ.toRingHom).symm))
      refine ⟨pU, hpU_ne, ?_⟩
      have h0 : mkS (MvPolynomial.eval₂ MvPolynomial.C ![t1 + MvPolynomial.C (ιL lam) * x2, MvPolynomial.X 3] q) = 0 :=
        (mkFrac_eq_zero_iff _).mpr hq_in
      have hall_q : Polynomial.aeval (mkS (t1 + MvPolynomial.C (ιL lam) * x2))
            ((MvPolynomial.finSuccEquiv BaseField 1 q).map evalZ.toRingHom) =
            mkS (MvPolynomial.eval₂ MvPolynomial.C ![t1 + MvPolynomial.C (ιL lam) * x2, MvPolynomial.X 3] q) := by
        let tlam : Poly4 := t1 + MvPolynomial.C (ιL lam) * x2
        let lhsHom : MvPolynomial (Fin 2) BaseField →+* K_S :=
          ((Polynomial.aeval (mkS tlam)).toRingHom.comp (Polynomial.mapRingHom evalZ.toRingHom)).comp
            (MvPolynomial.finSuccEquiv BaseField 1).toRingHom
        let rhsHom : MvPolynomial (Fin 2) BaseField →+* K_S :=
          mkS.toRingHom.comp (MvPolynomial.eval₂Hom MvPolynomial.C ![tlam, MvPolynomial.X 3])
        change lhsHom q = rhsHom q
        have heq : lhsHom = rhsHom := by
          apply MvPolynomial.ringHom_ext
          · intro c
            change Polynomial.aeval (mkS tlam) (Polynomial.map evalZ.toRingHom ((MvPolynomial.finSuccEquiv BaseField 1) (MvPolynomial.C c))) =
              mkS (MvPolynomial.eval₂Hom MvPolynomial.C ![tlam, MvPolynomial.X 3] (MvPolynomial.C c))
            have hC : (MvPolynomial.finSuccEquiv BaseField 1) (MvPolynomial.C c) =
                Polynomial.C (MvPolynomial.C c) := by
              simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using
                (MvPolynomial.finSuccEquiv BaseField 1).commutes c
            rw [hC, Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.eval₂Hom_C]
            change (evalZ (MvPolynomial.C c) : K_S) = mkS (MvPolynomial.C c)
            dsimp only [evalZ]; simp [mkS]
          · intro i; fin_cases i
            · change Polynomial.aeval (mkS tlam) (Polynomial.map evalZ.toRingHom ((MvPolynomial.finSuccEquiv BaseField 1) (MvPolynomial.X 0))) =
                mkS (MvPolynomial.eval₂Hom MvPolynomial.C ![tlam, MvPolynomial.X 3] (MvPolynomial.X 0))
              rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.aeval_X, MvPolynomial.eval₂Hom_X']
              rfl
            · change Polynomial.aeval (mkS tlam) (Polynomial.map evalZ.toRingHom ((MvPolynomial.finSuccEquiv BaseField 1) (MvPolynomial.X (Fin.succ 0)))) =
                mkS (MvPolynomial.eval₂Hom MvPolynomial.C ![tlam, MvPolynomial.X 3] (MvPolynomial.X 1))
              rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.eval₂Hom_X']
              change (evalZ (MvPolynomial.X 0) : K_S) = mkS (MvPolynomial.X 3)
              dsimp only [evalZ]; rw [MvPolynomial.aeval_X]
        exact RingHom.congr_fun heq q
      exact hall_q.trans h0
    have ha1 : IsIntegral F_U (mkS (t1 + MvPolynomial.C (ιL l1) * x2)) :=
      (hisAlg l1 h1).isIntegral
    have ha2 : IsIntegral F_U (mkS (t1 + MvPolynomial.C (ιL l2) * x2)) :=
      (hisAlg l2 h2).isIntegral
    have hdiff : IsIntegral F_U (mkS (t1 + MvPolynomial.C (ιL l1) * x2) - mkS (t1 + MvPolynomial.C (ιL l2) * x2)) :=
      ha1.sub ha2
    have hdiff_eq : mkS (t1 + MvPolynomial.C (ιL l1) * x2) - mkS (t1 + MvPolynomial.C (ιL l2) * x2) =
        algebraMap F_U K_S (algebraMap BaseField F_U (ιL (l1 - l2))) * mkS x2 := by
      rw [← IsScalarTower.algebraMap_apply BaseField F_U K_S]
      simp only [map_add, map_mul, map_sub]
      have hC : ∀ c : BaseField, mkS (MvPolynomial.C c) = algebraMap BaseField K_S c := fun c => AlgHom.commutes mkS c
      rw [hC, hC]; ring
    have hc_ne : algebraMap BaseField F_U (ιL (l1 - l2)) ≠ 0 := by
      intro h0
      have h1 : ιL (l1 - l2) = 0 := (algebraMap BaseField F_U).injective (h0.trans (map_zero _).symm)
      have h2 : l1 - l2 = 0 := ιL.injective (h1.trans (map_zero _).symm)
      exact hne (sub_eq_zero.mp h2)
    have hx2_int : IsIntegral F_U (mkS x2) := by
      rw [hdiff_eq] at hdiff
      have hsm := (isIntegral_algebraMap (x := (algebraMap BaseField F_U (ιL (l1 - l2)))⁻¹)).mul hdiff
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at hsm
    have ht1_int : IsIntegral F_U (mkS t1) := by
      have hsub := ha1.sub ((isIntegral_algebraMap (x := algebraMap BaseField F_U (ιL l1))).mul hx2_int)
      have heq : mkS (t1 + MvPolynomial.C (ιL l1) * x2) -
          algebraMap F_U K_S (algebraMap BaseField F_U (ιL l1)) * mkS x2 = mkS t1 := by
        rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply BaseField F_U K_S,
          show mkS (MvPolynomial.C (ιL l1)) = algebraMap BaseField K_S (ιL l1) from AlgHom.commutes mkS _]
        ring
      rwa [heq] at hsub
    obtain ⟨pU, hpU_mon, hpU_ev⟩ := ht1_int
    let d := pU.natDegree
    have hex_div : ∀ j : Fin (d + 1), ∃ num den : Polynomial BaseField, den ≠ 0 ∧
        (pU.coeff j.1 : K_S) = Polynomial.aeval (mkS (MvPolynomial.X 3)) num / Polynomial.aeval (mkS (MvPolynomial.X 3)) den := fun j => by
      obtain ⟨r1, r2, hr2_ne, hdiv⟩ := mem_adjoin_simple_eq_div (mkS (MvPolynomial.X 3)) (pU.coeff j.1 : K_S) (pU.coeff j.1).2
      have h1' : (r1 : K_S) ∈ (Polynomial.aeval (R := BaseField) (mkS (MvPolynomial.X 3))).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r1.2
      have h2' : (r2 : K_S) ∈ (Polynomial.aeval (R := BaseField) (mkS (MvPolynomial.X 3))).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r2.2
      obtain ⟨a1, ha1'⟩ := h1'; obtain ⟨a2, ha2'⟩ := h2'
      have ha1'' : Polynomial.aeval (mkS (MvPolynomial.X 3)) a1 = (r1 : K_S) := ha1'
      have ha2'' : Polynomial.aeval (mkS (MvPolynomial.X 3)) a2 = (r2 : K_S) := ha2'
      have ha2_ne : a2 ≠ 0 := fun h => hr2_ne (Subtype.ext (by rw [← ha2'', h, map_zero]; rfl))
      exact ⟨a1, a2, ha2_ne, by rw [hdiv, ha1'', ha2'']⟩
    choose numP denP hden_ne hq_div using hex_div
    have hz_ne : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (mkS (MvPolynomial.X 3)) p ≠ 0 := fun p hp h0 => by
      let qZ : MvPolynomial (Fin 2) BaseField := Polynomial.aeval (MvPolynomial.X 1) p
      have hqZ_ne : qZ ≠ 0 := by
        intro hz
        have hcomp := congrArg (MvPolynomial.aeval ![(0 : Polynomial BaseField), Polynomial.X]) hz
        rw [map_zero] at hcomp
        have heq_all : ∀ r : Polynomial BaseField,
            MvPolynomial.aeval ![(0 : Polynomial BaseField), Polynomial.X]
              (Polynomial.aeval (MvPolynomial.X 1) r : MvPolynomial (Fin 2) BaseField) = r := fun r => by
          induction r using Polynomial.induction_on' with
          | add x y hx hy => rw [map_add, map_add, hx, hy]
          | monomial n c =>
            rw [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, MvPolynomial.aeval_X]
            change Polynomial.C c * Polynomial.X ^ n = Polynomial.monomial n c
            exact Polynomial.C_mul_X_pow_eq_monomial
        rw [heq_all p] at hcomp; exact hp hcomp
      have hqZ_in : MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3] qZ ∈ S := by
        have hmk0 : mkS (MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3] qZ) = 0 := by
          have hall : ∀ r : Polynomial BaseField,
              mkS (MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3]
                (Polynomial.aeval (MvPolynomial.X 1) r : MvPolynomial (Fin 2) BaseField)) =
                Polynomial.aeval (mkS (MvPolynomial.X 3)) r := fun r => by
            induction r using Polynomial.induction_on' with
            | add x y hx hy => rw [map_add, MvPolynomial.eval₂_add, map_add, map_add, hx, hy]
            | monomial n c =>
              rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
                MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, map_mul, map_pow]
              change mkS (MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3] (MvPolynomial.C c)) * _ = _
              rw [MvPolynomial.eval₂_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
          exact (hall p).trans h0
        exact (mkFrac_eq_zero_iff _).mp hmk0
      exact halg_S qZ hqZ_ne hqZ_in
    let D0 : Polynomial BaseField := ∏ j : Fin (d + 1), denP j
    have hD0_ne : D0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
    let cP : Fin (d + 1) → Polynomial BaseField := fun j => numP j * ∏ i ∈ Finset.univ.erase j, denP i
    have hcP_eq : ∀ j : Fin (d + 1), Polynomial.aeval (mkS (MvPolynomial.X 3)) (cP j) =
        Polynomial.aeval (mkS (MvPolynomial.X 3)) D0 * (pU.coeff j.1 : K_S) := fun j => by
      have hDj : D0 = denP j * ∏ i ∈ Finset.univ.erase j, denP i := (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
      rw [hq_div j, hDj]; dsimp only [cP]; simp only [map_mul]; field_simp [hz_ne (denP j) (hden_ne j)]
    let Q2 : MvPolynomial (Fin 2) BaseField :=
      ∑ j : Fin (d + 1), Polynomial.aeval (MvPolynomial.X 1) (cP j) * (MvPolynomial.X 0) ^ j.1
    have hQ2_ne : Q2 ≠ 0 := by
      intro h0
      let jtop : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
      have hcPd_ne : cP jtop ≠ 0 := by
        intro hc0; have h1 := hcP_eq jtop
        rw [hc0, map_zero, hpU_mon.coeff_natDegree, OneMemClass.coe_one, mul_one] at h1
        exact hz_ne D0 hD0_ne h1.symm
      have hlc : (cP jtop).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hcPd_ne
      let e0 : Fin 2 →₀ ℕ := Finsupp.single 1 (cP jtop).natDegree + Finsupp.single 0 d
      have hc0 : Q2.coeff e0 = 0 := by rw [h0]; simp
      dsimp only [Q2] at hc0; rw [MvPolynomial.coeff_sum] at hc0
      have hterm : ∀ j : Fin (d + 1),
          (Polynomial.aeval (MvPolynomial.X 1) (cP j) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) BaseField) ^ j.1).coeff e0 =
          if j = jtop then (cP jtop).leadingCoeff else 0 := fun j => by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, MvPolynomial.coeff_sum]
        have hin : ∀ k ∈ Finset.range ((cP j).natDegree + 1),
            ((cP j).coeff k • (MvPolynomial.X 1 : MvPolynomial (Fin 2) BaseField) ^ k * (MvPolynomial.X 0) ^ j.1).coeff e0 =
            if k = (cP jtop).natDegree ∧ j = jtop then (cP j).coeff k else 0 := fun k _ => by
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          have hiff : Finsupp.single (1 : Fin 2) k + Finsupp.single 0 j.1 = e0 ↔
              k = (cP jtop).natDegree ∧ j = jtop := by
            constructor
            · intro h
              have h0' := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
              have h1' := congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
              simp [e0] at h0' h1'; exact ⟨h1', Fin.ext h0'⟩
            · rintro ⟨rfl, rfl⟩; rfl
          by_cases hkj : k = (cP jtop).natDegree ∧ j = jtop
          · rw [ite_eq_left (hiff.mpr hkj), ite_eq_left hkj]
          · rw [ite_eq_right (mt hiff.mp hkj), ite_eq_right hkj]
        rw [Finset.sum_congr rfl hin]
        by_cases hjd : j = jtop
        · subst hjd; rw [ite_eq_left rfl]
          rw [Finset.sum_eq_single (cP jtop).natDegree]
          · rw [ite_eq_left ⟨rfl, rfl⟩]; rfl
          · intro k _ hne'; exact ite_eq_right fun h => hne' h.1
          · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
        · rw [ite_eq_right hjd]; exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hjd h.2
      rw [Finset.sum_congr rfl (fun j _ => hterm j),
        Finset.sum_eq_single jtop (fun j _ hne' => ite_eq_right hne') (fun h => (h (Finset.mem_univ _)).elim),
        ite_eq_left rfl] at hc0
      exact hlc hc0
    have hQ2_in : MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3] Q2 ∈ S := by
      have hmk0 : mkS (MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3] Q2) = 0 := by
        have hmul : Polynomial.aeval (mkS (MvPolynomial.X 3)) D0 * Polynomial.eval₂ (algebraMap F_U K_S) (mkS t1) pU = 0 := by
          rw [hpU_ev, mul_zero]
        rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hmul
        have hmul' : ∑ j : Fin (d + 1), Polynomial.aeval (mkS (MvPolynomial.X 3)) D0 * ((pU.coeff j.1 : K_S) * mkS t1 ^ j.1) = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.aeval (mkS (MvPolynomial.X 3)) D0 * ((pU.coeff j : K_S) * mkS t1 ^ j)) (d + 1)]
          exact hmul
        dsimp only [Q2]; rw [MvPolynomial.eval₂_sum, map_sum, ← hmul']
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, map_mul, map_pow]
        have h1 : mkS (MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3] (Polynomial.aeval (MvPolynomial.X 1) (cP j))) =
            Polynomial.aeval (mkS (MvPolynomial.X 3)) (cP j) := by
          have hall : ∀ r : Polynomial BaseField,
              mkS (MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3]
                (Polynomial.aeval (MvPolynomial.X 1) r : MvPolynomial (Fin 2) BaseField)) =
                Polynomial.aeval (mkS (MvPolynomial.X 3)) r := fun r => by
            induction r using Polynomial.induction_on' with
            | add x y hx hy => rw [map_add, MvPolynomial.eval₂_add, map_add, map_add, hx, hy]
            | monomial n c =>
              rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
                MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, map_mul, map_pow]
              change mkS (MvPolynomial.eval₂ MvPolynomial.C ![t1, MvPolynomial.X 3] (MvPolynomial.C c)) * _ = _
              rw [MvPolynomial.eval₂_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
          exact hall (cP j)
        rw [h1, hcP_eq j]; change (Polynomial.aeval (mkS (MvPolynomial.X 3)) D0 * (pU.coeff j.1 : K_S)) * mkS t1 ^ j.1 = _; ring
      exact (mkFrac_eq_zero_iff _).mp hmk0
    exact halg_S Q2 hQ2_ne hQ2_in
  -- Collect all bad `lam : L` from `S` and from every `C ∈ Curves` (transcendence + finite pole places)!
  let badS : Finset L := if h : ∃ lam : L, badSProp lam then {Classical.choose h} else ∅
  have hbadS_cov : ∀ lam : L, badSProp lam → lam ∈ badS := fun lam hlam => by
    have hex : ∃ l : L, badSProp l := ⟨lam, hlam⟩
    simp only [badS, dif_pos hex, Finset.mem_singleton]
    exact hbadS_sub lam (Classical.choose hex) hlam (Classical.choose_spec hex)
  have hbadC_fin : ∀ C (hC : C ∈ Curves), haveI := hPrime C hC; ∃ B : Finset L,
      ∀ lam : L, lam ∉ B →
        (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (t1 + MvPolynomial.C (ιL lam) * x2) q ∉ C) ∧
        (∀ w : Place BaseField (FractionRing (Poly4 ⧸ C)),
          max (w.val (mkFrac C t1)) (w.val (mkFrac C x2)) ≤ max 1 (w.val (mkFrac C (t1 + MvPolynomial.C (ιL lam) * x2)))) := by
    intro C hC
    haveI : C.IsPrime := hPrime C hC
    obtain ⟨hdimC, hdomZ, hdegZ_lt, ht1_C⟩ := hCurves C hC
    let K_C := FractionRing (Poly4 ⧸ C)
    let mkC := mkFrac C
    let badTrProp (lam : L) : Prop :=
      ∃ q : Polynomial BaseField, q ≠ 0 ∧ Polynomial.eval₂ MvPolynomial.C (t1 + MvPolynomial.C (ιL lam) * x2) q ∈ C
    have hbadTr_sub : ∀ l1 l2 : L, badTrProp l1 → badTrProp l2 → l1 = l2 := by
      intro l1 l2 h1 h2; by_contra hne
      have hmk_ev : ∀ (f : Poly4) (q : Polynomial BaseField),
          mkC (Polynomial.eval₂ MvPolynomial.C f q) = Polynomial.aeval (mkC f) q := fun f q => by
        induction q using Polynomial.induction_on' with
        | add a b ha hb => rw [Polynomial.eval₂_add, map_add, map_add, ha, hb]
        | monomial n r => rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
      have hI : ∀ lam : L, badTrProp lam → IsIntegral BaseField (mkC (t1 + MvPolynomial.C (ιL lam) * x2)) := by
        rintro lam ⟨q, hq, hqin⟩
        refine IsAlgebraic.isIntegral ⟨q, hq, ?_⟩
        rw [← hmk_ev]; exact (mkFrac_eq_zero_iff _).mpr hqin
      have ha1 := hI l1 h1; have ha2 := hI l2 h2
      have hdiff := ha1.sub ha2
      have hc_ne : ιL (l1 - l2) ≠ 0 := fun h0 => hne (sub_eq_zero.mp (ιL.injective (h0.trans (map_zero _).symm)))
      have hdiff_eq : mkC (t1 + MvPolynomial.C (ιL l1) * x2) - mkC (t1 + MvPolynomial.C (ιL l2) * x2) =
          algebraMap BaseField K_C (ιL (l1 - l2)) * mkC x2 := by
        simp only [map_add, map_mul, map_sub]
        have hC' : ∀ c : BaseField, mkC (MvPolynomial.C c) = algebraMap BaseField K_C c := fun c => AlgHom.commutes mkC c
        rw [hC', hC']; ring
      rw [hdiff_eq] at hdiff
      have hx2_int : IsIntegral BaseField (mkC x2) := by
        have hsm := (isIntegral_algebraMap (x := (ιL (l1 - l2))⁻¹)).mul hdiff
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at hsm
      have ht1_int : IsIntegral BaseField (mkC t1) := by
        have hsub := ha1.sub ((isIntegral_algebraMap (x := ιL l1)).mul hx2_int)
        have heq : mkC (t1 + MvPolynomial.C (ιL l1) * x2) - algebraMap BaseField K_C (ιL l1) * mkC x2 = mkC t1 := by
          rw [map_add, map_mul, show mkC (MvPolynomial.C (ιL l1)) = algebraMap BaseField K_C (ιL l1) from AlgHom.commutes mkC _]
          ring
        rwa [heq] at hsub
      obtain ⟨q, hqmon, hqev⟩ := ht1_int
      have hqin : Polynomial.eval₂ MvPolynomial.C t1 q ∈ C := (mkFrac_eq_zero_iff _).mp (by rwa [hmk_ev])
      exact ht1_C q hqmon.ne_zero hqin
    let badTr : Finset L := if h : ∃ lam : L, badTrProp lam then {Classical.choose h} else ∅
    have hsep_C : ∃ u : K_C, Separating BaseField K_C u := by
      have hbound : ∀ (m : ℕ) (b : Fin m → Poly4),
          (∀ c : Fin m → Polynomial BaseField, (∑ j, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (c j) * b j) ∈ C → ∀ j, c j = 0) →
          (m : ℚ) ≤ curveDeg4 C UClass4 := fun _ b hli => finrank_le_curveDeg4_elem UClass4 chamber4_U (MvPolynomial.X 3) hasCap4_X_3 hdimC b hli
      obtain ⟨hfin, hfr⟩ := finrank_adjoin_le_of_hli (MvPolynomial.X 3) hdomZ hbound
      have hlt : Module.finrank (SliceField C (MvPolynomial.X 3)) K_C < p7000 := by
        exact_mod_cast hfr.trans_lt hdegZ_lt
      haveI : CharP (SliceField C (MvPolynomial.X 3)) p7000 :=
        charP_of_injective_algebraMap (algebraMap BaseField _).injective p7000
      have hz_tr : Transcendental BaseField (mkC (MvPolynomial.X 3)) := by
        rw [transcendental_iff]; intro q hq; by_contra hne
        have hev_all : ∀ r : Polynomial BaseField,
            mkC (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) r) =
              Polynomial.aeval (mkC (MvPolynomial.X 3)) r := fun r => by
          induction r using Polynomial.induction_on' with
          | add a b ha hb => rw [Polynomial.eval₂_add, map_add, map_add, ha, hb]
          | monomial n c => rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
        have hev : mkC (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) = 0 := (hev_all q).trans hq
        exact hdomZ q hne ((mkFrac_eq_zero_iff _).mp hev)
      exact ⟨mkC (MvPolynomial.X 3), hz_tr, hfin, separable_of_finrank_lt_char (q := p7000) (Fact.out : Nat.Prime p7000) hlt⟩
    let G_C : Finset K_C := ({mkC t1, mkC x2} : Finset K_C).filter (· ≠ 0)
    obtain ⟨U_C, hU_cov, _, _⟩ := exact_product_formula hsep_C G_C (fun x hx => (Finset.mem_filter.mp hx).2)
    let badValProp (w : Place BaseField K_C) (lam : L) : Prop :=
      w.val (mkC (t1 + MvPolynomial.C (ιL lam) * x2)) < max (w.val (mkC t1)) (w.val (mkC x2))
    have hbadVal_sub : ∀ (w : Place BaseField K_C) (l1 l2 : L), badValProp w l1 → badValProp w l2 → l1 = l2 := by
      intro w l1 l2 h1 h2; by_contra hne
      let M := max (w.val (mkC t1)) (w.val (mkC x2))
      have hc_ne : ιL (l1 - l2) ≠ 0 := fun h0 => hne (sub_eq_zero.mp (ιL.injective (h0.trans (map_zero _).symm)))
      have hdiff_lt : w.val (mkC (t1 + MvPolynomial.C (ιL l1) * x2) - mkC (t1 + MvPolynomial.C (ιL l2) * x2)) < M :=
        (w.val.map_sub _ _).trans_lt (max_lt h1 h2)
      have hdiff_eq : mkC (t1 + MvPolynomial.C (ιL l1) * x2) - mkC (t1 + MvPolynomial.C (ιL l2) * x2) =
          algebraMap BaseField K_C (ιL (l1 - l2)) * mkC x2 := by
        simp only [map_add, map_mul, map_sub]
        have hC' : ∀ c : BaseField, mkC (MvPolynomial.C c) = algebraMap BaseField K_C c := fun c => AlgHom.commutes mkC c
        rw [hC', hC']; ring
      rw [hdiff_eq, map_mul, w.trivial _ hc_ne, one_mul] at hdiff_lt
      have hx2_lt : w.val (mkC x2) < M := hdiff_lt
      have ht1_eq : w.val (mkC t1) = M := by
        rcases le_total (w.val (mkC t1)) (w.val (mkC x2)) with hle | hle
        · rw [show M = w.val (mkC x2) from max_eq_right hle] at hx2_lt; exact (lt_irrefl _ hx2_lt).elim
        · exact (max_eq_left hle).symm
      have hl1_x2_lt : w.val (mkC (MvPolynomial.C (ιL l1) * x2)) < w.val (mkC t1) := by
        rw [map_mul, show mkC (MvPolynomial.C (ιL l1)) = algebraMap BaseField K_C (ιL l1) from AlgHom.commutes mkC _,
          map_mul, ht1_eq]
        have hc1 : w.val (algebraMap BaseField K_C (ιL l1)) ≤ 1 := by
          by_cases h0 : ιL l1 = 0
          · rw [h0, map_zero, map_zero]; exact zero_le
          · rw [w.trivial _ h0]
        exact (mul_le_mul' hc1 le_rfl).trans_lt (by simpa using hx2_lt)
      have hsum_eq : w.val (mkC t1 + mkC (MvPolynomial.C (ιL l1) * x2)) = w.val (mkC t1) := by
        rw [add_comm]; exact w.val.map_add_eq_of_lt_right hl1_x2_lt
      change w.val (mkC (t1 + MvPolynomial.C (ιL l1) * x2)) < M at h1
      rw [map_add, hsum_eq, ht1_eq] at h1
      exact lt_irrefl M h1
    let badVal : Finset L := U_C.biUnion fun w =>
      if h : ∃ lam : L, badValProp w lam then {Classical.choose h} else ∅
    refine ⟨badTr ∪ badVal, fun lam hlam => ?_⟩
    have hnotTr : lam ∉ badTr := fun h => hlam (Finset.mem_union_left _ h)
    have hnotVal : lam ∉ badVal := fun h => hlam (Finset.mem_union_right _ h)
    refine ⟨fun q hq hqin => hnotTr ?_, fun w => ?_⟩
    · have hex : ∃ l : L, badTrProp l := ⟨lam, q, hq, hqin⟩
      simp only [badTr, dif_pos hex, Finset.mem_singleton]
      exact hbadTr_sub lam (Classical.choose hex) ⟨q, hq, hqin⟩ (Classical.choose_spec hex)
    · by_cases hwU : w ∈ U_C
      · have hnot : ¬ badValProp w lam := fun hbad => hnotVal <| by
          refine Finset.mem_biUnion.mpr ⟨w, hwU, ?_⟩
          have hex : ∃ l : L, badValProp w l := ⟨lam, hbad⟩
          simp only [dif_pos hex, Finset.mem_singleton]
          exact hbadVal_sub w lam (Classical.choose hex) hbad (Classical.choose_spec hex)
        exact (le_of_not_gt hnot).trans (le_max_right _ _)
      · have hle1 : ∀ x : K_C, x = mkC t1 ∨ x = mkC x2 → w.val x ≤ 1 := fun x hx => by
          by_cases hx0 : x = 0
          · rw [hx0, map_zero]; exact zero_le
          · have hxG : x ∈ G_C := Finset.mem_filter.mpr ⟨by rcases hx with rfl | rfl <;> simp, hx0⟩
            by_contra hgt; push Not at hgt
            exact hwU (hU_cov x hxG w (ne_of_gt hgt))
        exact (max_le (hle1 _ (Or.inl rfl)) (hle1 _ (Or.inr rfl))).trans (le_max_left _ _)
  choose badC hbadC using hbadC_fin
  let allBad : Finset L := badS ∪ Curves.attach.biUnion fun C => badC C.1 C.2
  haveI : Infinite L := infinite_L
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset allBad
  refine ⟨lam, fun q hq hqin => hlam (Finset.mem_union_left _ (hbadS_cov lam ⟨q, hq, hqin⟩)), ?_, ?_⟩
  · intro C hC
    have hnot : lam ∉ badC C hC := fun h => hlam (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, h⟩))
    exact (hbadC C hC lam hnot).1
  · intro C hC
    have hnot : lam ∉ badC C hC := fun h => hlam (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, h⟩))
    exact (hbadC C hC lam hnot).2

/-- Simultaneous choice of the five slice elements `(t_U, t_Y0, t_Z0, t_J0, t_K0)` for the five
extremal generators `(UClass4, Y0Class4, Z0Class4, J0Class4, K0Class4)` of `Chamber4 × ℕ`, for a
residual surface `S` and a finite family `Curves` of dominant varying-value curves `C ≥ S`,
together with a canonical centered `U`-slice place `w0 C` for every `C ∈ Curves`. -/
structure FiveSliceData (S : Ideal Poly4) [S.IsPrime] (Curves : Finset (Ideal Poly4)) where
  t : Fin 5 → Poly4
  gen : Fin 5 → Class4
  gen_eq : gen = ![UClass4, Y0Class4, Z0Class4, J0Class4, K0Class4]
  t_cap : ∀ idx : Fin 5, HasCap4 (t idx) (gen idx)
  t_trans_S : ∀ idx : Fin 5, ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (t idx) q ∉ S
  sep_S : ∀ idx : Fin 5, ∃ u : FractionRing (Poly4 ⧸ S), Separating (SliceField S (t idx)) (FractionRing (Poly4 ⧸ S)) u
  w0 : ∀ C ∈ Curves, Place (SliceField S (MvPolynomial.X 3)) (FractionRing (Poly4 ⧸ S))
  w0_le : ∀ C (hC : C ∈ Curves), ∀ f : Poly4, (w0 C hC).val (mkFrac S f) ≤ 1
  w0_lt : ∀ C (hC : C ∈ Curves), ∀ f : Poly4, (w0 C hC).val (mkFrac S f) < 1 ↔ f ∈ C
  t_trans_C : ∀ idx : Fin 5, ∀ C ∈ Curves, ∀ q : Polynomial BaseField, q ≠ 0 →
    Polynomial.eval₂ MvPolynomial.C (t idx) q ∉ C
  curveDeg_le_res : ∀ idx : Fin 5, ∀ C (hC : C ∈ Curves),
    curveDeg4 C (gen idx) ≤ (residueDegree (restrictCurvePlace (t idx) (w0 C hC) (w0_le C hC)
      (w0_lt C hC) (t_trans_C idx C hC)) : ℚ)

theorem exists_five_slice_data {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    (hguard_Y0 : mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ))
    (hguard_Z0 : mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ))
    (hguard_J0 : mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ))
    (hguard_K0 : mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ))
    (Curves : Finset (Ideal Poly4))
    (hCurves : ∀ C ∈ Curves, C.IsPrime ∧ S ≤ C ∧ DimLE4 C 1 ∧
      (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q ∉ C) ∧
      (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) q ∉ C) ∧
      curveDeg4 C UClass4 < (p7000 : ℚ)) :
    Nonempty (FiveSliceData S Curves) := by
  classical
  let ιL : L →+* BaseField := algebraMap L BaseField
  have halg_Y0 := halg_indep_Y0_of_residual hS
  have hPrimeC : ∀ C ∈ Curves, C.IsPrime := fun C hC => (hCurves C hC).1
  obtain ⟨lam1, halg_Z0, htr_Z0, hval_Z0⟩ :=
    exists_good_linear_comb (MvPolynomial.X 0) (MvPolynomial.X 1) halg_Y0 Curves hPrimeC
      (fun C hC => let h := hCurves C hC; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩)
  let tZ0 : Poly4 := MvPolynomial.X 0 + MvPolynomial.C (ιL lam1) * MvPolynomial.X 1
  obtain ⟨lam2, halg_J0, htr_J0, hval_J0⟩ :=
    exists_good_linear_comb tZ0 (MvPolynomial.X 2) halg_Z0 Curves hPrimeC
      (fun C hC => let h := hCurves C hC; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2, htr_Z0 C hC⟩)
  let tJ0 : Poly4 := tZ0 + MvPolynomial.C (ιL lam2) * MvPolynomial.X 2
  -- Build the 5th extremal slice `tK0` for `K0Class4 = ((2, 2, 1, 2), 0)` from `tZ0 ^ 2`, `X 2`, and `X 0 * X 2`:
  have halg_Z0_sq : ∀ q : MvPolynomial (Fin 2) BaseField, q ≠ 0 →
      MvPolynomial.eval₂ MvPolynomial.C ![tZ0 ^ 2, MvPolynomial.X 3] q ∉ S := by
    intro q hq hmem
    let q' : MvPolynomial (Fin 2) BaseField :=
      MvPolynomial.eval₂ MvPolynomial.C ![(MvPolynomial.X 0) ^ 2, MvPolynomial.X 1] q
    have hq'_ev_all : ∀ r : MvPolynomial (Fin 2) BaseField,
        MvPolynomial.eval₂ MvPolynomial.C ![tZ0, MvPolynomial.X 3]
          (MvPolynomial.eval₂ MvPolynomial.C ![(MvPolynomial.X 0) ^ 2, MvPolynomial.X 1] r) =
        MvPolynomial.eval₂ MvPolynomial.C ![tZ0 ^ 2, MvPolynomial.X 3] r := fun r => by
      induction r using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ha, hb]
      | mul_X a i ha =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, ha,
          MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
        fin_cases i
        · simp [MvPolynomial.eval₂_pow]
        · simp
    have hq'_ev : MvPolynomial.eval₂ MvPolynomial.C ![tZ0, MvPolynomial.X 3] q' =
        MvPolynomial.eval₂ MvPolynomial.C ![tZ0 ^ 2, MvPolynomial.X 3] q := hq'_ev_all q
    have hq'_ne : q' ≠ 0 := by
      intro h0
      obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hq
      let e0 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (2 * m0 0) + Finsupp.single (1 : Fin 2) (m0 1)
      have hc0 : q'.coeff e0 = 0 := by rw [h0]; simp
      have hq'_sum : q' = ∑ m ∈ q.support,
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (2 * m 0) + Finsupp.single (1 : Fin 2) (m 1)) (q.coeff m) := by
        dsimp only [q']
        conv_lhs => rw [q.as_sum, MvPolynomial.eval₂_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [MvPolynomial.eval₂_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
          (fun _ _ => pow_zero _), Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero, ← pow_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
      rw [hq'_sum, MvPolynomial.coeff_sum] at hc0
      simp_rw [MvPolynomial.coeff_monomial] at hc0
      rw [Finset.sum_eq_single m0] at hc0
      · rw [ite_eq_left rfl] at hc0
        exact MvPolynomial.mem_support_iff.mp hm0 hc0
      · intro m _ hne
        refine ite_eq_right fun heq => hne ?_
        ext k; fin_cases k
        · change m 0 = m0 0
          have h0' := congrArg (fun s : Fin 2 →₀ ℕ => s 0) heq
          simp [e0] at h0'; omega
        · change m 1 = m0 1
          have h1' := congrArg (fun s : Fin 2 →₀ ℕ => s 1) heq
          simpa [e0] using h1'
      · intro hnot; exact (hnot hm0).elim
    exact halg_Z0 q' hq'_ne (hq'_ev.symm ▸ hmem)
  have htr_Z0_sq : ∀ C ∈ Curves, ∀ q : Polynomial BaseField, q ≠ 0 →
      Polynomial.eval₂ MvPolynomial.C (tZ0 ^ 2) q ∉ C := by
    intro C hC q hq hmem
    let q' : Polynomial BaseField := ∑ k ∈ q.support, Polynomial.monomial (2 * k) (q.coeff k)
    have hq'_ev : Polynomial.eval₂ MvPolynomial.C tZ0 q' = Polynomial.eval₂ MvPolynomial.C (tZ0 ^ 2) q := by
      dsimp only [q']
      rw [← Polynomial.coe_eval₂RingHom, map_sum]
      conv_rhs => rw [q.as_sum_support, ← Polynomial.coe_eval₂RingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, ← pow_mul]
    have hq'_ne : q' ≠ 0 := by
      intro h0
      obtain ⟨k0, hk0⟩ := Polynomial.support_nonempty.mpr hq
      have hc0 : q'.coeff (2 * k0) = 0 := by rw [h0]; simp
      dsimp only [q'] at hc0
      rw [Polynomial.finsetSum_coeff] at hc0
      simp_rw [Polynomial.coeff_monomial_apply] at hc0
      rw [Finset.sum_eq_single k0] at hc0
      · rw [ite_eq_left rfl] at hc0
        exact Polynomial.mem_support_iff.mp hk0 hc0
      · intro k _ hne; exact ite_eq_right (by omega)
      · intro hnot; exact (hnot hk0).elim
    exact htr_Z0 C hC q' hq'_ne (hq'_ev.symm ▸ hmem)
  obtain ⟨lam3, halg_K1, htr_K1, hval_K1⟩ :=
    exists_good_linear_comb (tZ0 ^ 2) (MvPolynomial.X 2) halg_Z0_sq Curves hPrimeC
      (fun C hC => let h := hCurves C hC; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2, htr_Z0_sq C hC⟩)
  let tK1 : Poly4 := tZ0 ^ 2 + MvPolynomial.C (ιL lam3) * MvPolynomial.X 2
  obtain ⟨lam4, halg_K0, htr_K0, hval_K0⟩ :=
    exists_good_linear_comb tK1 (MvPolynomial.X 0 * MvPolynomial.X 2) halg_K1 Curves hPrimeC
      (fun C hC => let h := hCurves C hC; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2, htr_K1 C hC⟩)
  let tK0 : Poly4 := tK1 + MvPolynomial.C (ιL lam4) * (MvPolynomial.X 0 * MvPolynomial.X 2)
  have hcap_Z0 : HasCap4 tZ0 Z0Class4 :=
    hasCap4_add (hasCap4_mono (by simp [leClass4, leCap4, Y0Class4, Z0Class4, ray2]) hasCap4_X_0)
      (hasCap4_C_mul _ (hasCap4_mono (by simp [leClass4, leCap4, Z0Class4, ray2]) hasCap4_X_1))
  have hcap_J0 : HasCap4 tJ0 J0Class4 :=
    hasCap4_add (hasCap4_mono (by simp [leClass4, leCap4, Z0Class4, J0Class4, ray2]) hcap_Z0)
      (hasCap4_C_mul _ (hasCap4_mono (by simp [leClass4, leCap4, J0Class4]) hasCap4_X_2))
  have hcap_K1 : HasCap4 tK1 K0Class4 :=
    hasCap4_add
      (hasCap4_mono (by simp [leClass4, leCap4, scaleClass4, scaleCap4, Z0Class4, K0Class4, ray2, ray4])
        (hasCap4_pow hcap_Z0 2))
      (hasCap4_C_mul _ (hasCap4_mono (by simp [leClass4, leCap4, J0Class4, K0Class4, ray4]) hasCap4_X_2))
  have hcap_K0 : HasCap4 tK0 K0Class4 :=
    hasCap4_add hcap_K1
      (hasCap4_C_mul _
        (hasCap4_mono (by simp [leClass4, leCap4, addClass4, addCap4, Y0Class4, J0Class4, K0Class4, ray4])
          (hasCap4_mul hasCap4_X_0 hasCap4_X_2)))
  have hsep_Y0_U := separating_of_adjoin2_lt_char hS Y0Class4 chamber4_Y0 (MvPolynomial.X 0) hasCap4_X_0 halg_Y0 hguard_Y0
  have hsep_Z0 := separating_of_adjoin2_lt_char hS Z0Class4 chamber4_Z0 tZ0 hcap_Z0 halg_Z0 hguard_Z0
  have hsep_J0 := separating_of_adjoin2_lt_char hS J0Class4 chamber4_J0 tJ0 hcap_J0 halg_J0 hguard_J0
  have hsep_K0 := separating_of_adjoin2_lt_char hS K0Class4 chamber4_K0 tK0 hcap_K0 halg_K0 hguard_K0
  have htr_of_halg : ∀ t : Poly4,
      (∀ q : MvPolynomial (Fin 2) BaseField, q ≠ 0 → MvPolynomial.eval₂ MvPolynomial.C ![t, MvPolynomial.X 3] q ∉ S) →
      ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C t q ∉ S := fun t ht q hq => by
    let Q2 : MvPolynomial (Fin 2) BaseField := Polynomial.aeval (MvPolynomial.X 0) q
    have hQ2_ne : Q2 ≠ 0 := by
      intro hz
      have hcomp := congrArg (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial BaseField)]) hz
      rw [map_zero] at hcomp
      have heq_all : ∀ r : Polynomial BaseField,
          MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial BaseField)]
            (Polynomial.aeval (MvPolynomial.X 0) r : MvPolynomial (Fin 2) BaseField) = r := fun r => by
        induction r using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial n c =>
          rw [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, MvPolynomial.aeval_X]
          change Polynomial.C c * Polynomial.X ^ n = Polynomial.monomial n c
          exact Polynomial.C_mul_X_pow_eq_monomial
      rw [heq_all q] at hcomp; exact hq hcomp
    have heq_all : ∀ r : Polynomial BaseField,
        MvPolynomial.eval₂ MvPolynomial.C ![t, MvPolynomial.X 3]
          (Polynomial.aeval (MvPolynomial.X 0) r : MvPolynomial (Fin 2) BaseField) =
          Polynomial.eval₂ MvPolynomial.C t r := fun r => by
      induction r using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, MvPolynomial.eval₂_add, Polynomial.eval₂_add, ha, hb]
      | monomial n c =>
        rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
        change MvPolynomial.eval₂ MvPolynomial.C ![t, MvPolynomial.X 3] (MvPolynomial.C c) * _ = _
        rw [MvPolynomial.eval₂_C]; rfl
    rw [← heq_all q]; exact ht Q2 hQ2_ne
  have hex_w0 : ∀ C (hC : C ∈ Curves),
      ∃ w0 : Place (SliceField S (MvPolynomial.X 3)) (FractionRing (Poly4 ⧸ S)),
        (∀ f : Poly4, w0.val (mkFrac S f) ≤ 1) ∧ (∀ f : Poly4, w0.val (mkFrac S f) < 1 ↔ f ∈ C) :=
    fun C hC => by
      have h := hCurves C hC
      haveI : C.IsPrime := h.1
      exact exists_curve_place_U hS hguard_Y0 h.2.1 h.2.2.1 h.2.2.2.1
  choose w0 hw0_le hw0_lt using hex_w0
  let ts : Fin 5 → Poly4 := ![MvPolynomial.X 3, MvPolynomial.X 0, tZ0, tJ0, tK0]
  let gens : Fin 5 → Class4 := ![UClass4, Y0Class4, Z0Class4, J0Class4, K0Class4]
  have htr_C : ∀ idx : Fin 5, ∀ C ∈ Curves, ∀ q : Polynomial BaseField, q ≠ 0 →
      Polynomial.eval₂ MvPolynomial.C (ts idx) q ∉ C := fun idx C hC => by
    fin_cases idx
    · exact (hCurves C hC).2.2.2.1
    · exact (hCurves C hC).2.2.2.2.1
    · exact htr_Z0 C hC
    · exact htr_J0 C hC
    · exact htr_K0 C hC
  have hdom_val_all : ∀ idx : Fin 5, ∀ C (hC : C ∈ Curves),
      letI : C.IsPrime := (hCurves C hC).1
      ∀ (w : Place BaseField (FractionRing (Poly4 ⧸ C))) (u : Fin 4 →₀ ℕ),
        u ∈ Support4Cap (gens idx).1.1 (gens idx).1.2.1 (gens idx).1.2.2.1 (gens idx).1.2.2.2 (gens idx).2 →
        w.val (mkFrac C (MvPolynomial.monomial u 1)) ≤ max 1 (w.val (mkFrac C (ts idx))) := fun idx C hC => by
    letI : C.IsPrime := (hCurves C hC).1
    intro w u hu
    have hmon_X : ∀ i : Fin 4, MvPolynomial.monomial (Finsupp.single i 1) (1 : BaseField) = MvPolynomial.X i := fun i => by
      rw [MvPolynomial.X]
    fin_cases idx
    · -- `UClass4`: `u0=u1=u2=0, u3 ≤ 1`
      change u ∈ Support4Cap 0 0 0 0 1 at hu
      change w.val (mkFrac C (MvPolynomial.monomial u 1)) ≤ max 1 (w.val (mkFrac C (MvPolynomial.X 3)))
      simp only [Support4Cap, Set.mem_ofPred_eq] at hu
      rcases hu with ⟨hu3, hu2, hu12, hu122, hu012⟩
      have h0 : u 0 = 0 := by omega
      have h1 : u 1 = 0 := by omega
      have h2 : u 2 = 0 := by omega
      have h3 : u 3 ≤ 1 := hu3
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with h3' | h3'
      · have hu0 : u = 0 := by ext j; fin_cases j <;> simp [h0, h1, h2, h3']
        rw [hu0]; simp
      · have hus : u = Finsupp.single 3 1 := by ext j; fin_cases j <;> simp [h0, h1, h2, h3']
        rw [hus, hmon_X]; exact le_max_right _ _
    · -- `Y0Class4`: `u0 ≤ 1, u1=u2=u3=0`
      change u ∈ Support4Cap 1 0 0 0 0 at hu
      change w.val (mkFrac C (MvPolynomial.monomial u 1)) ≤ max 1 (w.val (mkFrac C (MvPolynomial.X 0)))
      simp only [Support4Cap, Set.mem_ofPred_eq] at hu
      rcases hu with ⟨hu3, hu2, hu12, hu122, hu012⟩
      have h1 : u 1 = 0 := by omega
      have h2 : u 2 = 0 := by omega
      have h3 : u 3 = 0 := by omega
      have h0 : u 0 ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0 with h0' | h0'
      · have hu0 : u = 0 := by ext j; fin_cases j <;> simp [h0', h1, h2, h3]
        rw [hu0]; simp
      · have hus : u = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp [h0', h1, h2, h3]
        rw [hus, hmon_X]; exact le_max_right _ _
    · -- `Z0Class4`: `u0 + u1 ≤ 1, u2 = u3 = 0`
      change u ∈ Support4Cap 1 1 0 1 0 at hu
      change w.val (mkFrac C (MvPolynomial.monomial u 1)) ≤ max 1 (w.val (mkFrac C tZ0))
      simp only [Support4Cap, Set.mem_ofPred_eq] at hu
      rcases hu with ⟨hu3, hu2, hu12, hu122, hu012⟩
      have h2 : u 2 = 0 := by omega
      have h3 : u 3 = 0 := by omega
      have h01 : u 0 + u 1 ≤ 1 := by omega
      by_cases h0 : u 0 = 1
      · have h1 : u 1 = 0 := by omega
        have hus : u = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp [h0, h1, h2, h3]
        rw [hus, hmon_X]; exact (le_max_left _ _).trans (hval_Z0 C hC w)
      · by_cases h1 : u 1 = 1
        · have h0' : u 0 = 0 := by omega
          have hus : u = Finsupp.single 1 1 := by ext j; fin_cases j <;> simp [h0', h1, h2, h3]
          rw [hus, hmon_X]; exact (le_max_right _ _).trans (hval_Z0 C hC w)
        · have hu0 : u = 0 := by ext j; fin_cases j <;> simp <;> omega
          rw [hu0]; simp
    · -- `J0Class4`: `u0 + u1 + u2 ≤ 1, u3 = 0`
      change u ∈ Support4Cap 1 1 1 2 0 at hu
      change w.val (mkFrac C (MvPolynomial.monomial u 1)) ≤ max 1 (w.val (mkFrac C tJ0))
      simp only [Support4Cap, Set.mem_ofPred_eq] at hu
      rcases hu with ⟨hu3, hu2, hu12, hu122, hu012⟩
      have h3 : u 3 = 0 := by omega
      have hZ_le_J : max 1 (w.val (mkFrac C tZ0)) ≤ max 1 (w.val (mkFrac C tJ0)) :=
        max_le (le_max_left _ _) ((le_max_left _ _).trans (hval_J0 C hC w))
      by_cases h0 : u 0 = 1
      · have hus : u = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp <;> omega
        rw [hus, hmon_X]; exact ((le_max_left _ _).trans (hval_Z0 C hC w)).trans hZ_le_J
      · by_cases h1 : u 1 = 1
        · have hus : u = Finsupp.single 1 1 := by ext j; fin_cases j <;> simp <;> omega
          rw [hus, hmon_X]; exact ((le_max_right _ _).trans (hval_Z0 C hC w)).trans hZ_le_J
        · by_cases h2 : u 2 = 1
          · have hus : u = Finsupp.single 2 1 := by ext j; fin_cases j <;> simp <;> omega
            rw [hus, hmon_X]; exact (le_max_right _ _).trans (hval_J0 C hC w)
          · have hu0 : u = 0 := by ext j; fin_cases j <;> simp <;> omega
            rw [hu0]; simp
    · -- `K0Class4 = ((2, 2, 1, 2), 0)`: `{1, X 0, X 1, X 0^2, X 0 X 1, X 1^2, X 2, X 0 X 2}`
      change u ∈ Support4Cap 2 2 1 2 0 at hu
      change w.val (mkFrac C (MvPolynomial.monomial u 1)) ≤ max 1 (w.val (mkFrac C tK0))
      simp only [Support4Cap, Set.mem_ofPred_eq] at hu
      rcases hu with ⟨hu3, hu2, hu12, hu122, hu012⟩
      have h3 : u 3 = 0 := by omega
      have hK1_le_K0 : max 1 (w.val (mkFrac C tK1)) ≤ max 1 (w.val (mkFrac C tK0)) :=
        max_le (le_max_left _ _) ((le_max_left _ _).trans (hval_K0 C hC w))
      have hZsq_le_K1 : max 1 (w.val (mkFrac C (tZ0 ^ 2))) ≤ max 1 (w.val (mkFrac C tK1)) :=
        max_le (le_max_left _ _) ((le_max_left _ _).trans (hval_K1 C hC w))
      by_cases h2 : u 2 = 1
      · have h1 : u 1 = 0 := by omega
        have h0_le : u 0 ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0_le with h0 | h0
        · have hus : u = Finsupp.single 2 1 := by ext j; fin_cases j <;> simp [h0, h1, h2, h3]
          rw [hus, hmon_X]
          exact ((le_max_right _ _).trans (hval_K1 C hC w)).trans hK1_le_K0
        · have hus : u = Finsupp.single 0 1 + Finsupp.single 2 1 := by
            ext j; fin_cases j <;> simp [h0, h1, h2, h3]
          rw [hus, show MvPolynomial.monomial (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1) (1 : BaseField) =
              MvPolynomial.X 0 * MvPolynomial.X 2 by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]]
          exact (le_max_right _ _).trans (hval_K0 C hC w)
      · have h20 : u 2 = 0 := by omega
        have h01 : u 0 + u 1 ≤ 2 := by omega
        let M := max (1 : WithZero (Multiplicative ℤ)) (w.val (mkFrac C tZ0))
        have h1M : (1 : WithZero (Multiplicative ℤ)) ≤ M := le_max_left _ _
        have hX0_le : w.val (mkFrac C (MvPolynomial.X 0)) ≤ M := (le_max_left _ _).trans (hval_Z0 C hC w)
        have hX1_le : w.val (mkFrac C (MvPolynomial.X 1)) ≤ M := (le_max_right _ _).trans (hval_Z0 C hC w)
        have hM_sq : M ^ 2 ≤ max 1 (w.val (mkFrac C (tZ0 ^ 2))) := by
          dsimp only [M]
          rcases le_total (1 : WithZero (Multiplicative ℤ)) (w.val (mkFrac C tZ0)) with hle | hle
          · rw [max_eq_right hle, map_pow, map_pow]; exact le_max_right _ _
          · rw [max_eq_left hle, one_pow]; exact le_max_left _ _
        have hpow_le : ∀ (a : WithZero (Multiplicative ℤ)) (n : ℕ), a ≤ M → a ^ n ≤ M ^ n := by
          intro a n ha
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih ha
        have hM_pow : ∀ n ≤ 2, M ^ n ≤ M ^ 2 := by
          intro n hn
          rcases Nat.le_succ_iff.mp hn with h1 | rfl
          · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl
            · simpa [pow_two] using mul_le_mul' h1M h1M
            · simpa [pow_two] using mul_le_mul' le_rfl h1M
          · exact le_rfl
        have hmon_eq : MvPolynomial.monomial u (1 : BaseField) =
            (MvPolynomial.X 0 : Poly4) ^ (u 0) * (MvPolynomial.X 1 : Poly4) ^ (u 1) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_four, h20, h3, pow_zero, pow_zero, mul_one, mul_one]
        rw [hmon_eq, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
        calc w.val (mkFrac C (MvPolynomial.X 0)) ^ u 0 * w.val (mkFrac C (MvPolynomial.X 1)) ^ u 1
            ≤ M ^ u 0 * M ^ u 1 := mul_le_mul' (hpow_le _ _ hX0_le) (hpow_le _ _ hX1_le)
          _ = M ^ (u 0 + u 1) := (pow_add M _ _).symm
          _ ≤ M ^ 2 := hM_pow (u 0 + u 1) h01
          _ ≤ max 1 (w.val (mkFrac C (tZ0 ^ 2))) := hM_sq
          _ ≤ max 1 (w.val (mkFrac C tK1)) := hZsq_le_K1
          _ ≤ max 1 (w.val (mkFrac C tK0)) := hK1_le_K0
  refine ⟨{
    t := ts
    gen := gens
    gen_eq := rfl
    t_cap := fun idx => by
      fin_cases idx <;> first | exact hasCap4_X_3 | exact hasCap4_X_0 | exact hcap_Z0 | exact hcap_J0 | exact hcap_K0
    t_trans_S := fun idx => by
      fin_cases idx
      · intro q hq; have := hS.domZ q hq; rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq] at this
      · exact htr_of_halg (MvPolynomial.X 0) halg_Y0
      · exact htr_of_halg tZ0 halg_Z0
      · exact htr_of_halg tJ0 halg_J0
      · exact htr_of_halg tK0 halg_K0
    sep_S := fun idx => by
      fin_cases idx
      · exact ⟨_, hsep_Y0_U.2⟩
      · exact ⟨_, hsep_Y0_U.1⟩
      · exact ⟨_, hsep_Z0.1⟩
      · exact ⟨_, hsep_J0.1⟩
      · exact ⟨_, hsep_K0.1⟩
    w0 := w0
    w0_le := hw0_le
    w0_lt := hw0_lt
    t_trans_C := htr_C
    curveDeg_le_res := fun idx C hC => by
      have h := hCurves C hC
      haveI : C.IsPrime := h.1
      have hch : Chamber4 (gens idx).1 := by
        fin_cases idx <;> first | exact chamber4_U | exact chamber4_Y0 | exact chamber4_Z0 | exact chamber4_J0 | exact chamber4_K0
      have hcap : HasCap4 (ts idx) (gens idx) := by
        fin_cases idx <;> first | exact hasCap4_X_3 | exact hasCap4_X_0 | exact hcap_Z0 | exact hcap_J0 | exact hcap_K0
      have hsep : ∃ u : FractionRing (Poly4 ⧸ S), Separating (SliceField S (ts idx)) (FractionRing (Poly4 ⧸ S)) u := by
        fin_cases idx
        · exact ⟨_, hsep_Y0_U.2⟩
        · exact ⟨_, hsep_Y0_U.1⟩
        · exact ⟨_, hsep_Z0.1⟩
        · exact ⟨_, hsep_J0.1⟩
        · exact ⟨_, hsep_K0.1⟩
      exact curveDeg4_le_residueDegree_restrict (gens idx) hch (ts idx) hcap h.2.1 h.2.2.1
        h.2.2.2.1 h.2.2.2.2.2 (htr_C idx C hC) (hdom_val_all idx C hC) hsep (w0 C hC) (hw0_le C hC) (hw0_lt C hC)
  }⟩

/-- Full predicate for a curve `C ∈ Curves` relative to `(F5, g)` using `data.w0 C hC`. -/
def CurveFull {S : Ideal Poly4} [S.IsPrime] {Curves : Finset (Ideal Poly4)}
    (data : FiveSliceData S Curves) (F5 : Poly5) (g : ℕ) (C : Ideal Poly4) (hC : C ∈ Curves) : Prop :=
  IsFullAt (data.w0 C hC) ((mkFrac S (MvPolynomial.X 3)) ^ p7000) (F5.map (mkFrac S).toRingHom) g

/-- Good predicate for a curve `C ∈ Curves` relative to `(F5, g)` using `data.w0 C hC`. -/
def CurveGood {S : Ideal Poly4} [S.IsPrime] {Curves : Finset (Ideal Poly4)}
    (data : FiveSliceData S Curves) (F5 : Poly5) (g : ℕ) (C : Ideal Poly4) (hC : C ∈ Curves) : Prop :=
  IsGoodAt (data.w0 C hC) ((mkFrac S (MvPolynomial.X 3)) ^ p7000) (F5.map (mkFrac S).toRingHom) g

/-- Characterization of `CurveFull` via `specFrob (hasseDeriv j F5) ∈ C`. -/
theorem curveFull_iff_forall_hasseDeriv_mem {S : Ideal Poly4} [S.IsPrime] {Curves : Finset (Ideal Poly4)}
    (data : FiveSliceData S Curves) (F5 : Poly5) (g : ℕ) (C : Ideal Poly4) (hC : C ∈ Curves) :
    CurveFull data F5 g C hC ↔ ∀ j ≤ g, specFrob (Polynomial.hasseDeriv j F5) ∈ C := by
  unfold CurveFull IsFullAt
  refine forall₂_congr fun j _ => ?_
  have heq : ((Polynomial.hasseDeriv j (F5.map (mkFrac S).toRingHom)).eval ((mkFrac S (MvPolynomial.X 3)) ^ p7000)) =
      mkFrac S (specFrob (Polynomial.hasseDeriv j F5)) := by
    rw [Polynomial.hasseDeriv_map]
    exact eval_map_mkFrac_specFrob (Polynomial.hasseDeriv j F5)
  rw [heq]; exact data.w0_lt C hC _

/-- Helper: `HasCap4` of `specFrob F5` when `F5.natDegree ≤ B` and `∀ j, HasCap4 (F5.coeff j) R_F`. -/
theorem hasCap4_specFrob {R_F : Class4} {B : ℕ} {F5 : Poly5}
    (hdeg : F5.natDegree ≤ B) (hcap : ∀ j, HasCap4 (F5.coeff j) R_F) :
    HasCap4 (specFrob F5) (addClass4 R_F (scaleClass4 (B * p7000) UClass4)) := by
  dsimp only [specFrob]; rw [Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
  refine hasCap4_sum (Finset.range (F5.natDegree + 1)) _ fun j hj => ?_
  have hjle : j ≤ B := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hdeg
  have hmul : HasCap4 (F5.coeff j * ((MvPolynomial.X 3 : Poly4) ^ p7000) ^ j)
      (addClass4 R_F (scaleClass4 (j * p7000) UClass4)) := by
    rw [← pow_mul, mul_comm p7000 j]
    exact hasCap4_mul (hcap j) (hasCap4_pow hasCap4_X_3 (j * p7000))
  refine hasCap4_mono ?_ hmul
  rcases R_F with ⟨⟨d, t, u, w⟩, a⟩
  simp only [leClass4, leCap4, addClass4, addCap4, scaleClass4, scaleCap4, UClass4]
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
  have : j * p7000 ≤ B * p7000 := Nat.mul_le_mul_right p7000 hjle
  omega

/-- Helper: `hasseDeriv r F5` has `natDegree ≤ B - r` and coefficients of class `R_F`. -/
lemma hasseDeriv_natDegree_and_cap {R_F : Class4} {B r : ℕ} {F5 : Poly5}
    (hdeg : F5.natDegree ≤ B) (hcap : ∀ j, HasCap4 (F5.coeff j) R_F) :
    (Polynomial.hasseDeriv r F5).natDegree ≤ B - r ∧
    ∀ j, HasCap4 ((Polynomial.hasseDeriv r F5).coeff j) R_F := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_, fun j => ?_⟩
  · rw [Polynomial.hasseDeriv_coeff]
    have hgt : F5.natDegree < k + r := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  · rw [Polynomial.hasseDeriv_coeff, ← MvPolynomial.C_eq_natCast]
    exact hasCap4_C_mul _ (hcap (j + r))

/-- **Surface Cycle Multiplicity Bound (`surface_cycle_mult_gen`):**
On any of the 5 generator slices `idx : Fin 5` (`U, Y0, Z0, J0, K0`), for disjoint subsets
`C_non, C_good ⊆ Curves` (where `specFrob F5 ∈ C` on `C_non`, and `CurveGood data F5 g` on `C_good`),
`∑_{C_non} curveDeg4 C (gen idx) + (g + 1) ∑_{C_good} curveDeg4 C (gen idx) ≤ mixedDeg4 ![gen idx, A_spec, unit, unit] S {0, 1}`. -/
theorem surface_cycle_mult_gen {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    {Curves : Finset (Ideal Poly4)} (data : FiveSliceData S Curves) (idx : Fin 5)
    {R_F : Class4} (hR_ch : Chamber4 R_F.1) {B g : ℕ} {F5 : Poly5}
    (hdeg : F5.natDegree ≤ B) (hcap : ∀ j, HasCap4 (F5.coeff j) R_F) (hprop : specFrob F5 ∉ S)
    {C_non C_good : Finset (Ideal Poly4)} (hsub_non : C_non ⊆ Curves) (hsub_good : C_good ⊆ Curves)
    (hdisj : Disjoint C_non C_good)
    (hnon : ∀ C ∈ C_non, specFrob F5 ∈ C)
    (hgood : ∀ C (hC : C ∈ C_good), CurveGood data F5 g C (hsub_good hC)) :
    ∑ C ∈ C_non, curveDeg4 C (data.gen idx) + ((g + 1 : ℕ) : ℚ) * ∑ C ∈ C_good, curveDeg4 C (data.gen idx) ≤
      mixedDeg4 ![data.gen idx, addClass4 R_F (scaleClass4 (B * p7000) UClass4), unitClass4, unitClass4] S {0, 1} := by
  classical
  let K_S := FractionRing (Poly4 ⧸ S)
  let mkS := mkFrac S
  let F_S : Polynomial K_S := F5.map mkS.toRingHom
  let wD (C : Ideal Poly4) (hC : C ∈ Curves) : Place (SliceField S (data.t idx)) K_S :=
    restrictCurvePlace (data.t idx) (data.w0 C hC) (data.w0_le C hC) (data.w0_lt C hC) (data.t_trans_C idx C hC)
  have hwD_inj : ∀ C1 (h1 : C1 ∈ Curves), ∀ C2 (h2 : C2 ∈ Curves), wD C1 h1 = wD C2 h2 → C1 = C2 := by
    intro C1 h1 C2 h2 heq
    ext f
    rw [← data.w0_lt C1 h1 f, ← data.w0_lt C2 h2 f]
    change (wD C1 h1).val (mkS f) < 1 ↔ (wD C2 h2).val (mkS f) < 1
    rw [heq]
  let W_non := C_non.attach.image fun C => wD C.1 (hsub_non C.2)
  let W_good := C_good.attach.image fun C => wD C.1 (hsub_good C.2)
  have hdisjW : Disjoint W_non W_good := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨⟨C1, hC1⟩, _, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨⟨C2, hC2⟩, _, heq⟩ := Finset.mem_image.mp hw2
    have hCeq := hwD_inj C2 (hsub_good hC2) C1 (hsub_non hC1) heq
    exact Finset.disjoint_left.mp hdisj hC1 (hCeq ▸ hC2)
  have heva : F_S.eval ((mkS (MvPolynomial.X 3)) ^ p7000) ≠ 0 := by
    rw [eval_map_mkFrac_specFrob F5]; exact mt (mkFrac_eq_zero_iff _).mp hprop
  have hFS_ne : F_S ≠ 0 := fun h0 => heva (by rw [h0, Polynomial.eval_zero])
  have hnonW : ∀ w ∈ W_non, w.val (F_S.eval ((mkS (MvPolynomial.X 3)) ^ p7000)) < 1 := by
    intro w hw; obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hw
    rw [eval_map_mkFrac_specFrob F5]; exact (data.w0_lt C (hsub_non hC) _).mpr (hnon C hC)
  have hgoodW : ∀ w ∈ W_good, w.val ((mkS (MvPolynomial.X 3)) ^ p7000) ≤ 1 ∧
      (∀ i, w.val (F_S.coeff i) ≤ 1) ∧ IsGoodAt w ((mkS (MvPolynomial.X 3)) ^ p7000) F_S g := by
    intro w hw; obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨by rw [map_pow]; exact pow_le_one' (data.w0_le C (hsub_good hC) (MvPolynomial.X 3)) p7000,
      fun i => by rw [Polynomial.coeff_map]; exact data.w0_le C (hsub_good hC) (F5.coeff i),
      hgood C hC⟩
  have hmult := slice1D_cycle_mult hFS_ne heva hdisjW hnonW hgoodW
  have hch_idx : Chamber4 (data.gen idx).1 := by
    rw [data.gen_eq]
    fin_cases idx <;> first | exact chamber4_U | exact chamber4_Y0 | exact chamber4_Z0 | exact chamber4_J0 | exact chamber4_K0
  have hch_spec : Chamber4 (addClass4 R_F (scaleClass4 (B * p7000) UClass4)).1 :=
    chamber4_add hR_ch (chamber4_scale chamber4_U _)
  have hpkg := (slice_package_of_linear_element hS (data.gen idx) hch_idx (data.t idx) (data.t_cap idx)
    (data.t_trans_S idx) (data.sep_S idx)).1 _ hch_spec (specFrob F5) hprop (hasCap4_specFrob hdeg hcap) (W_non ∪ W_good)
    (fun w hw f => by
      rcases Finset.mem_union.mp hw with hw' | hw'
      · obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hw'; exact data.w0_le C (hsub_non hC) f
      · obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hw'; exact data.w0_le C (hsub_good hC) f)
  have hsum_non : ∑ C ∈ C_non, curveDeg4 C (data.gen idx) ≤ ((∑ w ∈ W_non, residueDegree w : ℕ) : ℚ) := by
    have hinj : Set.InjOn (fun C : {x // x ∈ C_non} => wD C.1 (hsub_non C.2)) (C_non.attach : Set _) :=
      fun a _ b _ h => Subtype.ext (hwD_inj a.1 (hsub_non a.2) b.1 (hsub_non b.2) h)
    rw [Finset.sum_image hinj, Nat.cast_sum, ← Finset.sum_attach C_non]
    exact Finset.sum_le_sum fun C _ => data.curveDeg_le_res idx C.1 (hsub_non C.2)
  have hsum_good : ∑ C ∈ C_good, curveDeg4 C (data.gen idx) ≤ ((∑ w ∈ W_good, residueDegree w : ℕ) : ℚ) := by
    have hinj : Set.InjOn (fun C : {x // x ∈ C_good} => wD C.1 (hsub_good C.2)) (C_good.attach : Set _) :=
      fun a _ b _ h => Subtype.ext (hwD_inj a.1 (hsub_good a.2) b.1 (hsub_good b.2) h)
    rw [Finset.sum_image hinj, Nat.cast_sum, ← Finset.sum_attach C_good]
    exact Finset.sum_le_sum fun C _ => data.curveDeg_le_res idx C.1 (hsub_good C.2)
  rw [eval_map_mkFrac_specFrob F5] at hmult
  have hmult_Q : ((∑ w ∈ W_non, residueDegree w : ℕ) : ℚ) + ((g + 1 : ℕ) : ℚ) * ((∑ w ∈ W_good, residueDegree w : ℕ) : ℚ) ≤
      (zeroDegree (W_non ∪ W_good) (mkS (specFrob F5)) : ℚ) := by exact_mod_cast hmult
  calc ∑ C ∈ C_non, curveDeg4 C (data.gen idx) + ((g + 1 : ℕ) : ℚ) * ∑ C ∈ C_good, curveDeg4 C (data.gen idx)
      ≤ ((∑ w ∈ W_non, residueDegree w : ℕ) : ℚ) + ((g + 1 : ℕ) : ℚ) * ((∑ w ∈ W_good, residueDegree w : ℕ) : ℚ) :=
        add_le_add hsum_non (mul_le_mul_of_nonneg_left hsum_good (Nat.cast_nonneg _))
    _ ≤ (zeroDegree (W_non ∪ W_good) (mkS (specFrob F5)) : ℚ) := hmult_Q
    _ ≤ mixedDeg4 ![data.gen idx, addClass4 R_F (scaleClass4 (B * p7000) UClass4), unitClass4, unitClass4] S {0, 1} := hpkg

/-- **Surface `25.V` Exceptional-Full Curve Bound (`surface_25V_exc_gen`):**
On any of the 5 generator slices `idx : Fin 5`, the sum of `curveDeg4 C (gen idx)` over all
full-but-not-good curves `C ∈ C_exc` satisfies
`∑_{C_exc} curveDeg4 C (gen idx) ≤ max 1 ((2 * B - 2) / g) * mixedDeg4 ![gen idx, R_F, unit, unit] S {0, 1}`. -/
theorem surface_25V_exc_gen {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    {Curves : Finset (Ideal Poly4)} (data : FiveSliceData S Curves) (idx : Fin 5)
    {R_F : Class4} (hR_ch : Chamber4 R_F.1) {B g : ℕ} (hBp : B < p7000) (hg : 1 ≤ g)
    {F5 : Poly5} (hF_nz : ∃ j, F5.coeff j ∉ S) (hdeg : F5.natDegree ≤ B) (hcap : ∀ j, HasCap4 (F5.coeff j) R_F)
    {C_exc : Finset (Ideal Poly4)} (hsub_exc : C_exc ⊆ Curves)
    (hexc : ∀ C (hC : C ∈ C_exc), CurveFull data F5 g C (hsub_exc hC) ∧ ¬ CurveGood data F5 g C (hsub_exc hC)) :
    ∑ C ∈ C_exc, curveDeg4 C (data.gen idx) ≤
      max (1 : ℚ) (((2 * B : ℚ) - 2) / (g : ℚ)) *
        mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1} := by
  classical
  let K_S := FractionRing (Poly4 ⧸ S)
  let mkS := mkFrac S
  let F_S : Polynomial K_S := F5.map mkS.toRingHom
  let wD (C : Ideal Poly4) (hC : C ∈ Curves) : Place (SliceField S (data.t idx)) K_S :=
    restrictCurvePlace (data.t idx) (data.w0 C hC) (data.w0_le C hC) (data.w0_lt C hC) (data.t_trans_C idx C hC)
  have hwD_inj : ∀ C1 (h1 : C1 ∈ Curves), ∀ C2 (h2 : C2 ∈ Curves), wD C1 h1 = wD C2 h2 → C1 = C2 := by
    intro C1 h1 C2 h2 heq; ext f
    rw [← data.w0_lt C1 h1 f, ← data.w0_lt C2 h2 f]
    change (wD C1 h1).val (mkS f) < 1 ↔ (wD C2 h2).val (mkS f) < 1; rw [heq]
  let W_exc := C_exc.attach.image fun C => wD C.1 (hsub_exc C.2)
  have hFS_ne : F_S ≠ 0 := by
    obtain ⟨j, hj⟩ := hF_nz; intro h0
    have hc := congrArg (fun p : Polynomial K_S => p.coeff j) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
    exact hj ((mkFrac_eq_zero_iff _).mp hc)
  have hFS_deg : F_S.natDegree ≤ B := Polynomial.natDegree_map_le.trans hdeg
  have hch_idx : Chamber4 (data.gen idx).1 := by
    rw [data.gen_eq]
    fin_cases idx <;> first | exact chamber4_U | exact chamber4_Y0 | exact chamber4_Z0 | exact chamber4_J0 | exact chamber4_K0
  have hpkg := (slice_package_of_linear_element hS (data.gen idx) hch_idx (data.t idx) (data.t_cap idx)
    (data.t_trans_S idx) (data.sep_S idx)).2.1 R_F hR_ch F5 hF_nz hcap
  have : CharP (SliceField S (data.t idx)) p7000 :=
    charP_of_injective_algebraMap (algebraMap BaseField _).injective p7000
  have hmd_nn : 0 ≤ mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1} :=
    mixedDeg4_nonneg _ S {0, 1} (by simpa using hS.dim2)
  have hfl_nn : 0 ≤ Int.floor (mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1}) :=
    Int.floor_nonneg.mpr hmd_nn
  have hexcW : ∀ w ∈ W_exc, w.val (mkS (MvPolynomial.X 3)) ≤ 1 ∧ (∀ i, w.val (F_S.coeff i) ≤ 1) ∧
      IsFullAt w ((mkS (MvPolynomial.X 3)) ^ p7000) F_S g ∧ ¬ IsGoodAt w ((mkS (MvPolynomial.X 3)) ^ p7000) F_S g := by
    intro w hw; obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨data.w0_le C (hsub_exc hC) (MvPolynomial.X 3),
      fun i => by rw [Polynomial.coeff_map]; exact data.w0_le C (hsub_exc hC) (F5.coeff i),
      (hexc C hC).1, (hexc C hC).2⟩
  have h25v := slice1D_25V (data.sep_S idx) (q := p7000) (Fact.out : Nat.Prime p7000) hBp hg
    hFS_ne hFS_deg hfl_nn hpkg hexcW
  have hsum_exc : ∑ C ∈ C_exc, curveDeg4 C (data.gen idx) ≤ ((∑ w ∈ W_exc, residueDegree w : ℕ) : ℚ) := by
    have hinj : Set.InjOn (fun C : {x // x ∈ C_exc} => wD C.1 (hsub_exc C.2)) (C_exc.attach : Set _) :=
      fun a _ b _ h => Subtype.ext (hwD_inj a.1 (hsub_exc a.2) b.1 (hsub_exc b.2) h)
    rw [Finset.sum_image hinj, Nat.cast_sum, ← Finset.sum_attach C_exc]
    exact Finset.sum_le_sum fun C _ => data.curveDeg_le_res idx C.1 (hsub_exc C.2)
  have hfl_le : (Int.floor (mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1}) : ℚ) ≤
      mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1} := Int.floor_le _
  have hcoef_nn : (0 : ℚ) ≤ max (1 : ℚ) (((2 * B : ℚ) - 2) / (g : ℚ)) := le_trans (by norm_num) (le_max_left _ _)
  exact hsum_exc.trans (h25v.trans (mul_le_mul_of_nonneg_left hfl_le hcoef_nn))

/-- **Surface `26.F` Floor-Before-Frobenius Bound (`surface_26F_good_gen`):**
On any of the 5 generator slices `idx : Fin 5`, the sum of `curveDeg4 C (gen idx)` over all
good curves `C ∈ C_good` satisfies
`∑_{C_good} curveDeg4 C (gen idx) ≤ mixedDeg4 ![gen idx, R_F, unit, unit] S {0, 1} / (g + 1) + ⌊B / (g + 1)⌋ * p7000 * mixedDeg4 ![gen idx, UClass4, unit, unit] S {0, 1}`. -/
theorem surface_26F_good_gen {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    {Curves : Finset (Ideal Poly4)} (data : FiveSliceData S Curves) (idx : Fin 5)
    {R_F : Class4} (hR_ch : Chamber4 R_F.1) {B g : ℕ}
    {F5 : Poly5} (hF_nz : ∃ j, F5.coeff j ∉ S) (hdeg : F5.natDegree ≤ B)
    (hcap : ∀ j, HasCap4 (F5.coeff j) R_F) (hprop : specFrob F5 ∉ S)
    {C_good : Finset (Ideal Poly4)} (hsub_good : C_good ⊆ Curves)
    (hgood : ∀ C (hC : C ∈ C_good), CurveGood data F5 g C (hsub_good hC)) :
    ∑ C ∈ C_good, curveDeg4 C (data.gen idx) ≤
      mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1} / ((g + 1 : ℕ) : ℚ) +
        ((B / (g + 1) * p7000 : ℕ) : ℚ) * mixedDeg4 ![data.gen idx, UClass4, unitClass4, unitClass4] S {0, 1} := by
  classical
  let K_S := FractionRing (Poly4 ⧸ S)
  let mkS := mkFrac S
  let F_S : Polynomial K_S := F5.map mkS.toRingHom
  let wD (C : Ideal Poly4) (hC : C ∈ Curves) : Place (SliceField S (data.t idx)) K_S :=
    restrictCurvePlace (data.t idx) (data.w0 C hC) (data.w0_le C hC) (data.w0_lt C hC) (data.t_trans_C idx C hC)
  have hwD_inj : ∀ C1 (h1 : C1 ∈ Curves), ∀ C2 (h2 : C2 ∈ Curves), wD C1 h1 = wD C2 h2 → C1 = C2 := by
    intro C1 h1 C2 h2 heq; ext f
    rw [← data.w0_lt C1 h1 f, ← data.w0_lt C2 h2 f]
    change (wD C1 h1).val (mkS f) < 1 ↔ (wD C2 h2).val (mkS f) < 1; rw [heq]
  let W_good := C_good.attach.image fun C => wD C.1 (hsub_good C.2)
  have heva : F_S.eval ((mkS (MvPolynomial.X 3)) ^ p7000) ≠ 0 := by
    rw [eval_map_mkFrac_specFrob F5]; exact mt (mkFrac_eq_zero_iff _).mp hprop
  have hFS_ne : F_S ≠ 0 := fun h0 => heva (by rw [h0, Polynomial.eval_zero])
  have hFS_deg : F_S.natDegree ≤ B := Polynomial.natDegree_map_le.trans hdeg
  have hch_idx : Chamber4 (data.gen idx).1 := by
    rw [data.gen_eq]
    fin_cases idx <;> first | exact chamber4_U | exact chamber4_Y0 | exact chamber4_Z0 | exact chamber4_J0 | exact chamber4_K0
  have hpkg := slice_package_of_linear_element hS (data.gen idx) hch_idx (data.t idx) (data.t_cap idx)
    (data.t_trans_S idx) (data.sep_S idx)
  have hγ := hpkg.2.1 R_F hR_ch F5 hF_nz hcap
  have hmdF_nn : 0 ≤ mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1} :=
    mixedDeg4_nonneg _ S {0, 1} (by simpa using hS.dim2)
  have hflF_nn : 0 ≤ Int.floor (mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1}) :=
    Int.floor_nonneg.mpr hmdF_nn
  have hmdU_nn : 0 ≤ mixedDeg4 ![data.gen idx, UClass4, unitClass4, unitClass4] S {0, 1} :=
    mixedDeg4_nonneg _ S {0, 1} (by simpa using hS.dim2)
  let d_z : ℕ := Nat.floor (mixedDeg4 ![data.gen idx, UClass4, unitClass4, unitClass4] S {0, 1})
  have hdz : ∀ T : Finset (Place (SliceField S (data.t idx)) K_S), poleDegree T (mkS (MvPolynomial.X 3)) ≤ d_z :=
    fun T => Nat.le_floor (hpkg.2.2 T)
  have hgoodW : ∀ w ∈ W_good, w.val (mkS (MvPolynomial.X 3)) ≤ 1 ∧
      IsGoodAt w ((mkS (MvPolynomial.X 3)) ^ p7000) F_S g := by
    intro w hw; obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨data.w0_le C (hsub_good hC) (MvPolynomial.X 3), hgood C hC⟩
  have h26f := slice1D_26F (data.sep_S idx) (q := p7000) hFS_ne hFS_deg heva hflF_nn hγ hdz hgoodW
  have hsum_good : ∑ C ∈ C_good, curveDeg4 C (data.gen idx) ≤ ((∑ w ∈ W_good, residueDegree w : ℕ) : ℚ) := by
    have hinj : Set.InjOn (fun C : {x // x ∈ C_good} => wD C.1 (hsub_good C.2)) (C_good.attach : Set _) :=
      fun a _ b _ h => Subtype.ext (hwD_inj a.1 (hsub_good a.2) b.1 (hsub_good b.2) h)
    rw [Finset.sum_image hinj, Nat.cast_sum, ← Finset.sum_attach C_good]
    exact Finset.sum_le_sum fun C _ => data.curveDeg_le_res idx C.1 (hsub_good C.2)
  have hflF_le : (Int.floor (mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1}) : ℚ) ≤
      mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1} := Int.floor_le _
  have hdz_le : (d_z : ℚ) ≤ mixedDeg4 ![data.gen idx, UClass4, unitClass4, unitClass4] S {0, 1} :=
    Nat.floor_le hmdU_nn
  have hcast_r : ((g + 1 : ℕ) : ℚ) = (g : ℚ) + 1 := by push_cast; ring
  have hcast_prod : ((B / (g + 1) * p7000 * d_z : ℕ) : ℚ) = ((B / (g + 1) * p7000 : ℕ) : ℚ) * (d_z : ℚ) := by
    push_cast; ring
  calc ∑ C ∈ C_good, curveDeg4 C (data.gen idx)
      ≤ ((∑ w ∈ W_good, residueDegree w : ℕ) : ℚ) := hsum_good
    _ ≤ (Int.floor (mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1}) : ℚ) / ((g : ℚ) + 1) +
          ((B / (g + 1) * p7000 * d_z : ℕ) : ℚ) := h26f
    _ ≤ mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1} / ((g + 1 : ℕ) : ℚ) +
          ((B / (g + 1) * p7000 : ℕ) : ℚ) * mixedDeg4 ![data.gen idx, UClass4, unitClass4, unitClass4] S {0, 1} := by
        rw [hcast_r, hcast_prod]
        refine add_le_add (div_le_div_of_nonneg_right hflF_le (by positivity))
          (mul_le_mul_of_nonneg_left hdz_le (Nat.cast_nonneg _))

/-- **Non-Full Curve Shift Count (`curve_nonfull_count`):**
For any 1D prime `C ∈ Curves` that is NOT full for `(F5, g)`, every retained shift set `Γ_C ⊆ Γ`
on `C` annihilating `specFrob (hasseDeriv r F5)` for all `r ≤ g` satisfies:
- `(Γ_C.card : ℚ) ≤ curveDeg4 C (addClass4 R_F (scaleClass4 (B * p7000) UClass4))` in general (`specFrob F5 ∉ C`),
- `(Γ_C.card : ℚ) ≤ curveDeg4 C (addClass4 R_F (scaleClass4 ((B - 1) * p7000) UClass4))` when `specFrob F5 ∈ C`! -/
theorem curve_nonfull_count {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {S : Ideal Poly4} [S.IsPrime] {Curves : Finset (Ideal Poly4)}
    (data : FiveSliceData S Curves) {C : Ideal Poly4} (hC : C ∈ Curves) (hCP : C.IsPrime) (hdimC : DimLE4 C 1)
    {R_F : Class4} (hR_ch : Chamber4 R_F.1) {B g : ℕ} {F5 : Poly5}
    (hdeg : F5.natDegree ≤ B) (hcap : ∀ j, HasCap4 (F5.coeff j) R_F)
    (hnotFull : ¬ CurveFull data F5 g C hC)
    (hinj : Set.InjOn (jetPoint M F) (Γ : Set K))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (jetPoint M F γ))
    (hvan : ∀ r ≤ g, ∀ γ ∈ Γ_C, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F5)) = 0) :
    (specFrob F5 ∉ C → (Γ_C.card : ℚ) ≤ curveDeg4 C (addClass4 R_F (scaleClass4 (B * p7000) UClass4))) ∧
    (specFrob F5 ∈ C → (Γ_C.card : ℚ) ≤ curveDeg4 C (addClass4 R_F (scaleClass4 ((B - 1) * p7000) UClass4))) := by
  refine ⟨fun hnot0 => ?_, fun hmem0 => ?_⟩
  · have hvan0 : ∀ γ ∈ Γ_C, MvPolynomial.eval (jetPoint M F γ) (specFrob F5) = 0 := fun γ hγ => by
      simpa [Polynomial.hasseDeriv_zero] using hvan 0 (Nat.zero_le g) γ hγ
    exact Koala7000.StaticDiff.curve_proper_cut_count M F hCP hdimC
      (c := addClass4 R_F (scaleClass4 (B * p7000) UClass4))
      (chamber4_add hR_ch (chamber4_scale chamber4_U _)) (hasCap4_specFrob hdeg hcap) hnot0
      (jetPoint M F) hinj hsub honC hvan0
  · rw [curveFull_iff_forall_hasseDeriv_mem] at hnotFull; push Not at hnotFull
    obtain ⟨r, hr_le, hr_not⟩ := hnotFull
    have hr_pos : 1 ≤ r := by
      by_contra h0; have hz : r = 0 := by omega
      subst hz; simp [Polynomial.hasseDeriv_zero] at hr_not; exact hr_not hmem0
    obtain ⟨hdeg_r, hcap_r⟩ := hasseDeriv_natDegree_and_cap (r := r) hdeg hcap
    have hdeg_r' : (Polynomial.hasseDeriv r F5).natDegree ≤ B - 1 := hdeg_r.trans (by omega)
    exact Koala7000.StaticDiff.curve_proper_cut_count M F hCP hdimC
      (c := addClass4 R_F (scaleClass4 ((B - 1) * p7000) UClass4))
      (chamber4_add hR_ch (chamber4_scale chamber4_U _)) (hasCap4_specFrob hdeg_r' hcap_r) hr_not
      (jetPoint M F) hinj hsub honC (hvan r hr_le)

end
end Koala7000.FloorBeforeFrob
