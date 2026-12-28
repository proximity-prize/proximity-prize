import ProximityPrize.SubmissionLower.LegacyPart180
import ArkLib.ToMathlib.Polynomial.HasseTaylor.Shift
import ProximityPrize.SubmissionLower.LegacyPart174
import ProximityPrize.SubmissionLower.LegacyPart182
import ProximityPrize.SubmissionLower.Sky018
import ProximityPrize.SubmissionLower.SkyMass
import ProximityPrize.SubmissionLower.CropLocal
import ProximityPrize.SubmissionLower.LegacyPart175
import ProximityPrize.SubmissionLower.LiftOrder
import ProximityPrize.SubmissionLower.Sky022
import ProximityPrize.SubmissionLower.Sky012

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart181
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Koala7000.FloorBeforeFrob
noncomputable section
open Polynomial MvPolynomial Finset
open scoped Pointwise WithZero
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly PoleData CRTLift MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_14_2_2_7_4_4 (Place Separating residueDegree zeroOrder poleOrder zeroDegree poleDegree)
open Koala6971.Order2 (Source2 hasse2 evalAt2 sourceHasse2 coeffAt2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1 IsolatedCurve22J_7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4 zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 J0Class4 Y0Class4 ray2 leCap4 leClass4 J4 M4 I4 chamber4_zero chamber4_unit chamber4_U chamber4_J0 chamber4_ray2 chamber4_add chamber4_scale Support4Cap Support4Cap3 Support4Cap5 support4Cap5_eq_image support4Cap5_mono support4Cap5_add support4Cap5_nsmul family4 zero_mem_family4 CoversCoords4 coversCoords4_of_unit mixedDeg4 HasCap4 hasCap4_mono hasCap4_zero hasCap4_C hasCap4_neg hasCap4_add hasCap4_sub hasCap4_sum hasCap4_C_mul hasCap4_mul hasCap4_pow hasCap4_X_0 hasCap4_X_1 hasCap4_X_2 hasCap4_X_3 mixedDeg4_bot_eq_I4 mixedDeg4_nonneg properCut4_poly4 cycleComparison4_poly4 divisorBound4_poly4 mixedDeg4_pointKer4 point_component4_poly4 curveDeg4 mixedDeg4_curve_eq_curveDeg4 curveDeg4_add curveDeg4_zero curveDeg4_scale deg4Cap deg4Cap_eq_curveDeg4 cap4OfRow)
open Koala7000.Bezout3Cap (LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective ext5)
open Koala7000.StaticDiff (n7000 b7000 IsZFree isZFree_of_hasCap4 isZFree_zero isZFree_C isZFree_add isZFree_neg isZFree_sub isZFree_mul isZFree_pow zCoeff sum_zCoeff_eq mixedDeg4_comp_equiv dimLE4_pointKer4 dimLE4_iff_hilbert_le finrank_le_curveDeg4_var)
open Koala7000.StaticSurface (embedL4 isZFree_embedL4 zvCoeff4)
open scoped Polynomial BigOperators
abbrev Poly3 := MvPolynomial (Fin 3) BaseField
abbrev Poly5 := Polynomial Poly4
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
def emb34 : Poly3 →ₐ[BaseField] Poly4 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
lemma isZFree_emb34 (p : Poly3) : IsZFree (emb34 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [emb34] using isZFree_C c
  | add p q hp hq => rw [map_add]; exact isZFree_add hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine isZFree_mul hp ?_
    fin_cases i <;> (intro m hm; simp [emb34, MvPolynomial.support_X] at hm; subst hm; simp)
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
def hasseZ4 (r : ℕ) : Poly4 →ₗ[BaseField] Poly4 :=
  poly4EquivPolyZ.symm.toLinearMap.comp
    (((Polynomial.hasseDeriv r).restrictScalars BaseField).comp poly4EquivPolyZ.toLinearMap)
lemma hasseZ4_zero (f : Poly4) : hasseZ4 0 f = f := by
  simp [hasseZ4]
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
def seedToPoly5 : SeedPoly →+* Poly5 :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp (MvPolynomial.C.comp ((algebraMap (Polynomial L) BaseField).comp Polynomial.C)))
    ![Polynomial.C (MvPolynomial.X 3), Polynomial.X]
def polySeedToPoly5 : Polynomial SeedPoly →+* Poly5 :=
  Polynomial.eval₂RingHom seedToPoly5
    (Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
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
theorem isolatedCurve22J_of_minimalPrime {k : ℕ} {L0 : Cap4}
    (hChL : Chamber4 L0) (hL_pos : 1 ≤ L0.1) (heps : 1000 * lamMode1 179108 k L0 < 129 * p7000)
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
    IsolatedCurve22J_7014 179108 k L0 C := by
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
end
end Koala7000.FloorBeforeFrob
end
end UnitLegacyPart181

section UnitLegacyPart183
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7014.CascadePair
open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_4_1 (Grade)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal gradedIdeal_homogeneous diagonal_hilbert)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (n7014 lamMode1 Kcost1 IsolatedCurve22J_7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4 zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 J0Class4 Y0Class4 ray2 leCap4 leClass4 J4 M4 M4Z cap4Z I4 chamber4_zero chamber4_unit chamber4_U chamber4_J0 chamber4_ray2 chamber4_add chamber4_scale M4_diag M4_symm12 M4_symm23 M4_add_left M4_scale_left I4_symm01 I4_symm12 I4_symm23 I4_add_left I4_scale_left Support4Cap5 family4 family4_castSucc family4_last zero_mem_family4 CoversCoords4 coversCoords4_of_unit mixedDeg4 HasCap4 hasCap4_mono hasCap4_pow sumClass4 chamber4_sumClass4 mixedDeg4_bot_eq_I4 mixedDeg4_nonneg properCut4_poly4 cycleComparison4_poly4 divisorBound4_poly4 mixedDeg4_pointKer4 curveDeg4 mixedDeg4_curve_eq_curveDeg4 curveDeg4_add curveDeg4_zero curveDeg4_scale deg4Cap_eq_curveDeg4)
open Koala7000.Bezout3Cap (ext5 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7000.StaticDiff (n7000 b7000 mixedDeg4_comp_equiv dimLE4_iff_hilbert_le natDegree_ext5_principalCut one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ zCoeff)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 emb34 hasseZ4 hasseZ5 isolatedCurve22J_of_minimalPrime)
open scoped Polynomial BigOperators Pointwise
noncomputable local instance : CommRing Poly4 := inferInstance
noncomputable section
private lemma finrank_restrictSupport_mono_mod_X4' (I : Ideal Poly4) {S T : Set Exponent}
    [Finite S] [Finite T] (hsub : ∀ m ∈ S, m 4 = 0 → m ∈ T) :
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField S).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) ≤
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) := by
  have hfinT : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField T) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField T)
  haveI : Module.Finite GeoField
      ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) :=
    Module.Finite.map _ _
  refine Submodule.finrank_mono ?_
  rintro _ ⟨p, hp, rfl⟩
  let q : GeoJets5 := ∑ m ∈ p.support.filter (fun m => m 4 = 0), MvPolynomial.monomial m (p.coeff m)
  refine ⟨q, ?_, ?_⟩
  · rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    have hsup : q.support ⊆ p.support.filter (fun m => m 4 = 0) := by
      intro k hk
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hk
      obtain ⟨k', hk', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · exact heq ▸ hk'
      · exact (hne rfl).elim
    have hms := Finset.mem_filter.mp (hsup hm)
    exact hsub m (((MvPolynomial.mem_restrictSupport_iff GeoField).mp (SetLike.mem_coe.mp hp)) hms.1) hms.2
  · change Ideal.Quotient.mk (ext5 I) q = Ideal.Quotient.mk (ext5 I) p
    symm
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Koala7000.Bezout3Cap.mem_ext5_iff, map_sub]
    have hpq : Koala7000.Bezout3Cap.proj54 p = Koala7000.Bezout3Cap.proj54 q := by
      conv_lhs => rw [← p.support_sum_monomial_coeff]
      rw [map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not p.support (fun m => m 4 = 0)]
      have hzero : ∑ m ∈ p.support.filter (fun m => ¬m 4 = 0),
          Koala7000.Bezout3Cap.proj54 (MvPolynomial.monomial m (p.coeff m)) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hm4 : m 4 ≠ 0 := (Finset.mem_filter.mp hm).2
          rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
          have h4mem : (4 : Fin 5) ∈ m.support := Finsupp.mem_support_iff.mpr hm4
          rw [← Finset.mul_prod_erase _ _ h4mem, map_pow, Koala7000.Bezout3Cap.proj54_X_last,
            zero_pow hm4, zero_mul, mul_zero]
      rw [hzero, add_zero]
    rw [hpq, sub_self]; exact Submodule.zero_mem _
private lemma m4_zero_of_mem_support4Cap5_add_last' {c : Class4} {k : ℕ} {m : Exponent}
    (hm : m ∈ Support4Cap5 c + k • Koala7000.Bezout3Cap.lastSlotSet) (hm4 : m 4 = 0) :
    m ∈ Support4Cap5 c := by
  rcases hm with ⟨a, ha, b, hb, rfl⟩
  have hlast : ∀ (n : ℕ) {b : Exponent}, b ∈ n • Koala7000.Bezout3Cap.lastSlotSet → ∀ i : Fin 4, b i.castSucc = 0 := by
    intro n
    induction n with
    | zero => intro b hb i; simp only [zero_smul, Set.mem_zero] at hb; subst hb; simp
    | succ n ih =>
      intro b hb i; rw [succ_nsmul] at hb
      rcases hb with ⟨x, hx, y, hy, rfl⟩
      rw [Finsupp.add_apply, ih hx i, zero_add]
      rcases hy with rfl | rfl
      · simp
      · exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)
  have hb4 : b 4 = 0 := by rw [Finsupp.add_apply, ha.2.2.2.2.2, zero_add] at hm4; exact hm4
  have hb0 : b = 0 := by ext i; exact Fin.lastCases hb4 (fun j => hlast k hb j) i
  simpa [hb0] using ha
private lemma quad_coeff2_le_of_eventually_le {a0 b0 c0 a1 b1 c1 : ℚ} {N0 : ℕ}
    (hle : ∀ N : ℕ, N0 ≤ N → a0 * (N : ℚ) ^ 2 + b0 * N + c0 ≤ a1 * (N : ℚ) ^ 2 + b1 * N + c1) :
    a0 ≤ a1 := by
  by_contra hgt; push Not at hgt
  have hdiff : 0 < a0 - a1 := sub_pos.mpr hgt
  obtain ⟨K, hK⟩ := exists_nat_gt ((|b1 - b0| + |c1 - c0| + 1) / (a0 - a1))
  let N : ℕ := max (max N0 K) 1
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast le_max_right (max N0 K) 1
  have hNK : (K : ℚ) ≤ (N : ℚ) := by exact_mod_cast (le_max_right N0 K).trans (le_max_left _ 1)
  have hN0 : N0 ≤ N := (le_max_left N0 K).trans (le_max_left _ 1)
  have h1 := hle N hN0
  have hmul : |b1 - b0| + |c1 - c0| + 1 < (a0 - a1) * (N : ℚ) := by
    have := (div_lt_iff₀ hdiff).mp (hK.trans_le hNK)
    linarith
  have hNsq : (a0 - a1) * (N : ℚ) ^ 2 ≥ (a0 - a1) * (N : ℚ) * (N : ℚ) := by linarith [sq (N : ℚ)]
  have hb : (b1 - b0) * (N : ℚ) ≤ |b1 - b0| * (N : ℚ) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have hc : c1 - c0 ≤ |c1 - c0| * (N : ℚ) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hN1)
  nlinarith
private def grade5' (a0 a1 a2 a3 a4 : ℕ) : Grade :=
  Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3, a4]
@[simp] private lemma grade5'_0 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 0 = a0 := rfl
@[simp] private lemma grade5'_1 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 1 = a1 := rfl
@[simp] private lemma grade5'_2 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 2 = a2 := rfl
@[simp] private lemma grade5'_3 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 3 = a3 := rfl
@[simp] private lemma grade5'_4 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 4 = a4 := rfl
@[simp] private lemma grade5'_cs0 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (0 : Fin 4)) = a0 := rfl
@[simp] private lemma grade5'_cs1 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (1 : Fin 4)) = a1 := rfl
@[simp] private lemma grade5'_cs2 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (2 : Fin 4)) = a2 := rfl
@[simp] private lemma grade5'_cs3 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (3 : Fin 4)) = a3 := rfl
private lemma finset_sum_mem_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → Exponent} {S : ι → Set Exponent} (h : ∀ i ∈ s, f i ∈ S i) :
    (∑ i ∈ s, f i) ∈ ∑ i ∈ s, S i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Set.add_mem_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
private lemma diagonalExponents_family4' (cs : Fin 4 → Class4) (hc : ∀ i, Chamber4 (cs i).1)
    (t : Grade) :
    diagonalExponents (family4 cs) t =
      Support4Cap5 (scaleClass4 2 (sumClass4 cs (fun i => t i.castSucc))) +
        (t (Fin.last 4)) • Koala7000.Bezout3Cap.lastSlotSet := by
  classical
  have hsum4 : ∀ (s : Finset (Fin 4)),
      (∑ i ∈ s, (t i.castSucc) • Support4Cap5 (scaleClass4 2 (cs i))) =
        Support4Cap5 (scaleClass4 2
          ((∑ i ∈ s, t i.castSucc * (cs i).1.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.2.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.2.2),
           ∑ i ∈ s, t i.castSucc * (cs i).2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa [scaleClass4, scaleCap4, zeroClass4, zeroCap4] using Koala7014.Bezout4Cap.support4Cap5_zero.symm
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, Koala7014.Bezout4Cap.support4Cap5_nsmul (chamber4_scale (hc i) 2)]
      have hch1 : Chamber4 (scaleClass4 (t i.castSucc) (scaleClass4 2 (cs i))).1 :=
        chamber4_scale (chamber4_scale (hc i) 2) _
      have hch2 : Chamber4 (scaleClass4 2
          ((∑ j ∈ s, t j.castSucc * (cs j).1.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.2),
           ∑ j ∈ s, t j.castSucc * (cs j).2)).1 := by
        apply chamber4_scale
        refine ⟨Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).1,
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).2.1, ?_, ?_⟩
        · refine max_le (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (hc j).2.2.1)) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          calc 2 * (t j.castSucc * (cs j).1.2.2.1) = t j.castSucc * (2 * (cs j).1.2.2.1) := by ring
            _ ≤ t j.castSucc * (cs j).1.2.2.2 := Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (hc j).2.2.1)
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (hc j).2.2.2
      rw [Koala7014.Bezout4Cap.support4Cap5_add hch1 hch2]
      congr 1
      simp only [addClass4, addCap4, scaleClass4, scaleCap4, Finset.sum_insert hi]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring
  have hdiag : diagonalExponents (family4 cs) t =
      ∑ i : Fin 5, (t i) • family4 cs i := by
    ext m
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem : ∀ i : Fin 5, (∑ j : Fin (t i), u i j) ∈ (t i) • family4 cs i := by
        intro i
        have hstep : ∀ (k : ℕ) (f : Fin k → Exponent), (∀ j, f j ∈ family4 cs i) →
            (∑ j : Fin k, f j) ∈ k • family4 cs i := by
          intro k
          induction k with
          | zero => intro f _; simp
          | succ k ih =>
            intro f hf
            rw [Fin.sum_univ_castSucc, succ_nsmul]
            exact Set.add_mem_add (ih _ fun j => hf j.castSucc) (hf (Fin.last k))
        exact hstep (t i) (u i) (hu i)
      exact finset_sum_mem_sum' Finset.univ (fun i _ => hmem i)
    · intro hm
      have hex : ∀ (s : Finset (Fin 5)) {m : Exponent}, m ∈ ∑ i ∈ s, (t i) • family4 cs i →
          ∃ u : (i : Fin 5) → Fin (t i) → Exponent,
            (∀ i ∈ s, ∀ j, u i j ∈ family4 cs i) ∧ m = ∑ i ∈ s, ∑ j, u i j := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro m hm; simp only [Finset.sum_empty, Set.mem_zero] at hm; subst hm
          exact ⟨fun _ _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
        | insert i s hi ih =>
          intro m hm
          rw [Finset.sum_insert hi] at hm
          rcases hm with ⟨a, ha, b, hb, rfl⟩
          obtain ⟨u, hu, rfl⟩ := ih hb
          have h1 : ∀ (k : ℕ) {a : Exponent}, a ∈ k • family4 cs i →
              ∃ v : Fin k → Exponent, (∀ j, v j ∈ family4 cs i) ∧ a = ∑ j, v j := by
            intro k
            induction k with
            | zero =>
              intro a ha; simp only [zero_smul, Set.mem_zero] at ha; subst ha
              exact ⟨fun j => j.elim0, fun j => j.elim0, by simp⟩
            | succ k ihk =>
              intro a ha; rw [succ_nsmul] at ha
              rcases ha with ⟨a1, ha1, a2, ha2, rfl⟩
              obtain ⟨v, hv, rfl⟩ := ihk ha1
              refine ⟨Fin.snoc v a2, fun j => Fin.lastCases (by simpa using ha2) (fun j' => by simpa using hv j') j, ?_⟩
              rw [Fin.sum_univ_castSucc]; simp
          obtain ⟨v, hv, rfl⟩ := h1 (t i) ha
          refine ⟨Function.update u i v, ?_, ?_⟩
          · intro k hk j
            rcases Finset.mem_insert.mp hk with rfl | hks
            · simp [hv j]
            · have hne : k ≠ i := fun he => hi (he ▸ hks)
              simp [Function.update_of_ne hne, hu k hks j]
          · rw [Finset.sum_insert hi, Function.update_self]
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : k ≠ i := fun he => hi (he ▸ hk)
            simp [Function.update_of_ne hne]
      obtain ⟨u, hu, rfl⟩ := hex Finset.univ hm
      exact ⟨u, fun i j => hu i (Finset.mem_univ i) j, rfl⟩
  rw [hdiag, Fin.sum_univ_castSucc]
  have hcast : (∑ i : Fin 4, (t i.castSucc) • family4 cs i.castSucc) =
      ∑ i : Fin 4, (t i.castSucc) • Support4Cap5 (scaleClass4 2 (cs i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [family4_castSucc]
  rw [hcast, hsum4 Finset.univ, family4_last]
  rfl
private lemma eval_quad_ray (P : MvPolynomial (Fin 5) ℚ) (hdeg : P.totalDegree ≤ 2)
    (k c : ℕ) :
    ∃ b0 c0 : ℚ, ∀ N : ℕ,
      P.eval (fun i => ((grade5' N (k * N) c c c i : ℕ) : ℚ)) =
        (P.coeff (Finsupp.single 0 2) + P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (k : ℚ) +
          P.coeff (Finsupp.single 1 2) * (k : ℚ) ^ 2) * (N : ℚ) ^ 2 + b0 * (N : ℚ) + c0 := by
  let qN : Polynomial ℚ :=
    ∑ α ∈ P.support,
      Polynomial.C (P.coeff α * (k : ℚ) ^ α 1 * (c : ℚ) ^ (α 2 + α 3 + α 4)) *
        Polynomial.X ^ (α 0 + α 1)
  have hqN_deg : qN.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun α hα => ?_)
    have hle := (MvPolynomial.le_totalDegree hα).trans hdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five] at hle
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hqN_ev : ∀ N : ℕ, qN.eval (N : ℚ) = P.eval (fun i => ((grade5' N (k * N) c c c i : ℕ) : ℚ)) := fun N => by
    dsimp only [qN]; rw [← Polynomial.coe_evalRingHom, map_sum, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Fin.prod_univ_five,
      grade5'_0, grade5'_1, grade5'_2, grade5'_3, grade5'_4, Nat.cast_mul]
    rw [mul_pow, pow_add, pow_add, pow_add]; ring
  have hqN_c2 : qN.coeff 2 =
      P.coeff (Finsupp.single 0 2) + P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (k : ℚ) +
        P.coeff (Finsupp.single 1 2) * (k : ℚ) ^ 2 := by
    dsimp only [qN]; rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    let e20 : Fin 5 →₀ ℕ := Finsupp.single 0 2
    let e11 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let e02 : Fin 5 →₀ ℕ := Finsupp.single 1 2
    have hsub : P.support.filter (fun α => α 0 + α 1 = 2) ⊆ ({e20, e11, e02} : Finset (Fin 5 →₀ ℕ)) := by
      intro α hα
      obtain ⟨hαs, h01⟩ := Finset.mem_filter.mp hα
      have hle := (MvPolynomial.le_totalDegree hαs).trans hdeg
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five] at hle
      have h2 : α 2 = 0 := by omega
      have h3 : α 3 = 0 := by omega
      have h4 : α 4 = 0 := by omega
      have hcases : (α 0 = 2 ∧ α 1 = 0) ∨ (α 0 = 1 ∧ α 1 = 1) ∨ (α 0 = 0 ∧ α 1 = 2) := by omega
      rcases hcases with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
      · have hEq : α = e20 := by ext j; fin_cases j <;> simp [e20, ha0, ha1, h2, h3, h4]
        rw [hEq]; exact Finset.mem_insert_self _ _
      · have hEq : α = e11 := by ext j; fin_cases j <;> simp [e11, ha0, ha1, h2, h3, h4]
        rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hEq : α = e02 := by ext j; fin_cases j <;> simp [e02, ha0, ha1, h2, h3, h4]
        rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hsplit : ∑ α ∈ P.support, P.coeff α * (k : ℚ) ^ α 1 * (c : ℚ) ^ (α 2 + α 3 + α 4) *
        (if 2 = α 0 + α 1 then (1 : ℚ) else 0) =
        ∑ α ∈ P.support.filter (fun α => α 0 + α 1 = 2),
          P.coeff α * (k : ℚ) ^ α 1 * (c : ℚ) ^ (α 2 + α 3 + α 4) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : α 0 + α 1 = 2
      · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
    rw [hsplit]
    rw [Finset.sum_subset hsub (fun α _ hnot => by
      have h0 : P.coeff α = 0 := by
        by_contra hne
        have hmem : α ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
        have h01 : α 0 + α 1 = 2 := by
          rcases Finset.mem_insert.mp ‹_› with rfl | h'
          · simp [e20]
          · rcases Finset.mem_insert.mp h' with rfl | h''
            · simp [e11]
            · rw [Finset.mem_singleton.mp h'']; simp [e02]
        exact hnot (Finset.mem_filter.mpr ⟨hmem, h01⟩)
      simp [h0])]
    have hne1 : e20 ≠ e11 := fun h => by have := congrArg (fun f : Fin 5 →₀ ℕ => f 0) h; simp [e20, e11] at this
    have hne2 : e20 ≠ e02 := fun h => by have := congrArg (fun f : Fin 5 →₀ ℕ => f 0) h; simp [e20, e02] at this
    have hne3 : e11 ≠ e02 := fun h => by have := congrArg (fun f : Fin 5 →₀ ℕ => f 0) h; simp [e11, e02] at this
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
    simp only [e20, e11, e02, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, pow_zero, pow_one, mul_one]; ring
  refine ⟨qN.coeff 1, qN.coeff 0, fun N => ?_⟩
  rw [← hqN_ev N, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hqN_deg), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hqN_c2]
  simp only [pow_zero, pow_one, mul_one]; ring
theorem mixedDeg4_surf_indep {S : Ideal Poly4} (hdim : DimLE4 S 2)
    {c0 c1 p1 p2 : Class4} (hc0 : Chamber4 c0.1) (hc1 : Chamber4 c1.1)
    (hp1 : Chamber4 p1.1) (hp2 : Chamber4 p2.1)
    (hcov : leClass4 unitClass4 (addClass4 p1 p2)) :
    mixedDeg4 ![c0, c1, unitClass4, unitClass4] S {0, 1} =
      mixedDeg4 ![p1, p2, c0, c1] S {2, 3} := by
  let e : Fin 4 ≃ Fin 4 :=
    { toFun := ![2, 3, 0, 1]
      invFun := ![2, 3, 0, 1]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hswap : mixedDeg4 ![p1, p2, c0, c1] S {2, 3} = mixedDeg4 ![c0, c1, p1, p2] S {0, 1} := by
    have hcomp : (![p1, p2, c0, c1] : Fin 4 → Class4) ∘ e = ![c0, c1, p1, p2] := by
      funext i; fin_cases i <;> rfl
    have himg : ({2, 3} : Finset (Fin 4)).map e.symm.toEmbedding = {0, 1} := by decide
    have h := mixedDeg4_comp_equiv e ![p1, p2, c0, c1] S {2, 3}
    rw [hcomp, himg] at h; exact h.symm
  rw [hswap]
  let cs0 : Fin 4 → Class4 := ![c0, c1, unitClass4, unitClass4]
  let cs1 : Fin 4 → Class4 := ![c0, c1, p1, p2]
  have hch0 : ∀ i, Chamber4 (cs0 i).1 := fun i => by
    fin_cases i <;> first | exact hc0 | exact hc1 | exact chamber4_unit
  have hch1 : ∀ i, Chamber4 (cs1 i).1 := fun i => by
    fin_cases i <;> first | exact hc0 | exact hc1 | exact hp1 | exact hp2
  have hex_poly : ∀ (cs : Fin 4 → Class4),
      ∃ (P : MvPolynomial (Fin 5) ℚ) (N0 : ℕ),
        P.totalDegree ≤ 2 ∧
        mixedDeg4 cs S {0, 1} = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) / 4 ∧
        ∀ t : Grade, (∀ i, N0 ≤ t i) →
          P.eval (fun i => (t i : ℚ)) =
            (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs) t)).map
              (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap) : ℚ) := fun cs => by
    obtain ⟨P, _, hp, _, _⟩ := K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
      (Low48BentCycle.Generator (family4 cs)) (Low48BentCycle.slot (family4 cs))
      (gradedIdeal (family4 cs) (ext5 S)) (gradedIdeal (family4 cs) (ext5 S))
      (gradedIdeal_homogeneous (family4 cs) (ext5 S))
      (gradedIdeal_homogeneous (family4 cs) (ext5 S)) le_rfl
    have hdiag (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
      diagonal_hilbert (family4 cs) (zero_mem_family4 cs) (ext5 S) t n
    have hP_deg : P.totalDegree ≤ 2 :=
      Low48BentCycle.gradedIdeal_degree_le (family4 cs) (ext5 S) hdim hp hdiag
    obtain ⟨N0, hN0⟩ := hp
    have hmd_eq : mixedDeg4 cs S {0, 1} = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) / 4 := by
      unfold mixedDeg4
      rw [Low48BentCycle.mixedDegree_eq (family4 cs) (ext5 S) _ ⟨N0, hN0⟩ hdiag]
      have hcard : (({0, 1} : Finset (Fin 4)).image Fin.castSucc).card = 2 := by decide
      have hsq : K1_13_6_2_4_1.squarefree (({0, 1} : Finset (Fin 4)).image Fin.castSucc) =
          Finsupp.single 0 1 + Finsupp.single 1 1 := by
        have himg : (({0, 1} : Finset (Fin 4)).image Fin.castSucc) = ({0, 1} : Finset (Fin 5)) := by decide
        rw [himg, K1_13_6_2_4_1.squarefree, Finset.sum_pair (by decide)]; rfl
      rw [hcard, hsq]; norm_num
    refine ⟨P, N0, hP_deg, hmd_eq, fun t ht => ?_⟩
    rw [hN0 t ht]
    have h1 := diagonal_hilbert (family4 cs) (zero_mem_family4 cs) (ext5 S) t 1
    rw [one_smul] at h1
    have haff := K1_13_6_2_4_1_2.quotient_image_finrank
      (MvPolynomial.restrictTotalDegree (diagonalExponents (family4 cs) t) GeoField 1)
      (diagonalIdeal (family4 cs) (ext5 S) t) (ext5 S)
      (MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) t)) le_rfl (fun _ _ h => h)
    have hzero_d : (0 : Exponent) ∈ diagonalExponents (family4 cs) t :=
      ⟨fun _ _ => 0, fun i _ => zero_mem_family4 cs i, by simp⟩
    have himg := K1_13_6_2_4_1_2.affine_image (diagonalExponents (family4 cs) t) hzero_d 1
    rw [one_smul] at himg
    change (K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot (family4 cs)) (gradedIdeal (family4 cs) (ext5 S)) t : ℚ) = _
    rw [h1]
    change (Module.finrank GeoField
      ((MvPolynomial.restrictTotalDegree (diagonalExponents (family4 cs) t) GeoField 1).map
        (Ideal.Quotient.mkₐ GeoField (diagonalIdeal (family4 cs) (ext5 S) t)).toLinearMap) : ℚ) = _
    rw [haff, himg]
  obtain ⟨P0, N0, hdeg0, hmd0, hev0⟩ := hex_poly cs0
  obtain ⟨P1, N1, hdeg1, hmd1, hev1⟩ := hex_poly cs1
  let R := addClass4 p1 p2
  let M : ℕ := max (max R.1.1 (max R.1.2.2.2 R.2)) 1
  have hR_le : leClass4 R (scaleClass4 M unitClass4) := by
    have hchR : Chamber4 R.1 := chamber4_add hp1 hp2
    have h1 := hchR.1; have h2 := hchR.2.1; have h3 := hchR.2.2.1; have h4 := hchR.2.2.2
    simp only [leClass4, leCap4, scaleClass4, scaleCap4, unitClass4, unitCap4, M]
    omega
  let B0 : ℕ := max (max N0 N1) 1
  have hray_eq : ∀ k : ℕ, 1 ≤ k →
      P0.coeff (Finsupp.single 0 2) + P0.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (k : ℚ) +
        P0.coeff (Finsupp.single 1 2) * (k : ℚ) ^ 2 =
      P1.coeff (Finsupp.single 0 2) + P1.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (k : ℚ) +
        P1.coeff (Finsupp.single 1 2) * (k : ℚ) ^ 2 := fun k hk => by
    apply le_antisymm
    · obtain ⟨b0, d0, hq0⟩ := eval_quad_ray P0 hdeg0 k B0
      obtain ⟨b1, d1, hq1⟩ := eval_quad_ray P1 hdeg1 k (2 * B0)
      apply quad_coeff2_le_of_eventually_le (b0 := b0) (c0 := d0) (b1 := b1) (c1 := d1) (N0 := B0)
      intro N hN
      rw [← hq0 N, ← hq1 N]
      let t0 := grade5' N (k * N) B0 B0 B0
      let t1 := grade5' N (k * N) (2 * B0) (2 * B0) (2 * B0)
      have hB0_N0 : N0 ≤ B0 := (le_max_left N0 N1).trans (le_max_left _ 1)
      have hB0_N1 : N1 ≤ B0 := (le_max_right N0 N1).trans (le_max_left _ 1)
      have ht0 : ∀ i, N0 ≤ t0 i := fun i => by
        fin_cases i
        · change N0 ≤ N; omega
        · change N0 ≤ k * N; nlinarith
        · change N0 ≤ B0; omega
        · change N0 ≤ B0; omega
        · change N0 ≤ B0; omega
      have ht1 : ∀ i, N1 ≤ t1 i := fun i => by
        fin_cases i
        · change N1 ≤ N; omega
        · change N1 ≤ k * N; nlinarith
        · change N1 ≤ 2 * B0; omega
        · change N1 ≤ 2 * B0; omega
        · change N1 ≤ 2 * B0; omega
      rw [hev0 t0 ht0, hev1 t1 ht1]
      exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun m hm hm4 => by
        rw [diagonalExponents_family4' cs0 hch0 t0] at hm
        rw [diagonalExponents_family4' cs1 hch1 t1]
        have hm0 := m4_zero_of_mem_support4Cap5_add_last' hm hm4
        have hle_sum : leClass4 (scaleClass4 2 (sumClass4 cs0 fun i => t0 i.castSucc))
            (scaleClass4 2 (sumClass4 cs1 fun i => t1 i.castSucc)) := by
          have h1 := hcov.1.1; have h2 := hcov.1.2.1; have h3 := hcov.1.2.2.1
          have h4 := hcov.1.2.2.2; have h5 := hcov.2
          simp only [addClass4, addCap4, unitClass4, unitCap4] at h1 h2 h3 h4 h5
          simp only [leClass4, leCap4, scaleClass4, scaleCap4, sumClass4, Fin.sum_univ_four,
            cs0, cs1, t0, t1, unitClass4, unitCap4, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, grade5'_cs0, grade5'_cs1, grade5'_cs2, grade5'_cs3]
          refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, by nlinarith⟩
        simpa using Set.add_mem_add (Koala7014.Bezout4Cap.support4Cap5_mono hle_sum hm0)
          (Koala7000.Bezout3Cap.zero_mem_nsmul_lastSlotSet _)
    · obtain ⟨b1, d1, hq1⟩ := eval_quad_ray P1 hdeg1 k B0
      obtain ⟨b0, d0, hq0⟩ := eval_quad_ray P0 hdeg0 k (M * B0)
      apply quad_coeff2_le_of_eventually_le (b0 := b1) (c0 := d1) (b1 := b0) (c1 := d0) (N0 := B0)
      intro N hN
      rw [← hq1 N, ← hq0 N]
      let t1 := grade5' N (k * N) B0 B0 B0
      let t0 := grade5' N (k * N) (M * B0) (M * B0) (M * B0)
      have hM1 : 1 ≤ M := le_max_right _ 1
      have hB0_N0 : N0 ≤ B0 := (le_max_left N0 N1).trans (le_max_left _ 1)
      have hB0_N1 : N1 ≤ B0 := (le_max_right N0 N1).trans (le_max_left _ 1)
      have ht1 : ∀ i, N1 ≤ t1 i := fun i => by
        fin_cases i
        · change N1 ≤ N; omega
        · change N1 ≤ k * N; nlinarith
        · change N1 ≤ B0; omega
        · change N1 ≤ B0; omega
        · change N1 ≤ B0; omega
      have ht0 : ∀ i, N0 ≤ t0 i := fun i => by
        fin_cases i
        · change N0 ≤ N; omega
        · change N0 ≤ k * N; nlinarith
        · change N0 ≤ M * B0; nlinarith
        · change N0 ≤ M * B0; nlinarith
        · change N0 ≤ M * B0; nlinarith
      rw [hev1 t1 ht1, hev0 t0 ht0]
      exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun m hm hm4 => by
        rw [diagonalExponents_family4' cs1 hch1 t1] at hm
        rw [diagonalExponents_family4' cs0 hch0 t0]
        have hm0 := m4_zero_of_mem_support4Cap5_add_last' hm hm4
        have hle_sum : leClass4 (scaleClass4 2 (sumClass4 cs1 fun i => t1 i.castSucc))
            (scaleClass4 2 (sumClass4 cs0 fun i => t0 i.castSucc)) := by
          have h1 := hR_le.1.1; have h2 := hR_le.1.2.1; have h3 := hR_le.1.2.2.1
          have h4 := hR_le.1.2.2.2; have h5 := hR_le.2
          simp only [R, addClass4, addCap4, scaleClass4, scaleCap4, unitClass4, unitCap4] at h1 h2 h3 h4 h5
          simp only [leClass4, leCap4, scaleClass4, scaleCap4, sumClass4, Fin.sum_univ_four,
            cs0, cs1, t0, t1, unitClass4, unitCap4, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, grade5'_cs0, grade5'_cs1, grade5'_cs2, grade5'_cs3]
          refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, by nlinarith⟩
        simpa using Set.add_mem_add (Koala7014.Bezout4Cap.support4Cap5_mono hle_sum hm0)
          (Koala7000.Bezout3Cap.zero_mem_nsmul_lastSlotSet _)
  have h1 := hray_eq 1 (by decide)
  have h2 := hray_eq 2 (by decide)
  have h3 := hray_eq 3 (by decide)
  rw [hmd0, hmd1]
  push_cast at h1 h2 h3
  linarith
private lemma lengthAt4_pow_ge {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    {S : Ideal Poly4} (hmin : (Ideal.span {P1, P2}).IsMinimalPrime S)
    (w : ℕ) (h1 : (w : ℕ∞) ≤ LengthAt4 (Ideal.span {P1, P2}) S hmin.isPrime) :
    ∀ N : ℕ, ((N * w : ℕ) : ℕ∞) ≤ LengthAt4 (Ideal.span {P1, P2 ^ N}) S hmin.isPrime := by
  have hP1_prime : (Ideal.span {P1}).IsPrime :=
    (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
  have hP2_not : P2 ∉ Ideal.span {P1} := fun h => hndvd (Ideal.mem_span_singleton.mp h)
  intro N
  induction N with
  | zero => simp
  | succ k ih =>
    have := hmin.isPrime
    let A := Localization.AtPrime S
    let f : Poly4 →+* A := algebraMap Poly4 A
    have ha : ∀ x : Poly4, x * P2 ^ k ∈ Ideal.span {P1, P2 ^ (k + 1)} ↔ x ∈ Ideal.span {P1, P2} := fun x => by
      constructor
      · intro hx
        rw [Ideal.mem_span_pair] at hx ⊢
        obtain ⟨u, v, huv⟩ := hx
        have hmem1 : (x - v * P2) * P2 ^ k ∈ Ideal.span {P1} := by
          rw [Ideal.mem_span_singleton]
          refine ⟨u, ?_⟩
          rw [pow_succ'] at huv
          linear_combination -huv
        have hpow_not : P2 ^ k ∉ Ideal.span {P1} := fun hp => hP2_not (hP1_prime.mem_of_pow_mem k hp)
        have hsub : x - v * P2 ∈ Ideal.span {P1} := (hP1_prime.mem_or_mem hmem1).resolve_right hpow_not
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hsub
        exact ⟨w, v, by linear_combination -hw⟩
      · intro hx
        rw [Ideal.mem_span_pair] at hx ⊢
        obtain ⟨u, v, huv⟩ := hx
        refine ⟨u * P2 ^ k, v, ?_⟩
        rw [pow_succ']
        linear_combination huv * P2 ^ k
    have hsup : Ideal.span {P1, P2 ^ (k + 1)} ⊔ Ideal.span {P2 ^ k} = Ideal.span {P1, P2 ^ k} := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · rw [Ideal.span_le]; rintro g (rfl | rfl)
          · exact Ideal.subset_span (by simp)
          · rw [pow_succ']; exact Ideal.mul_mem_left _ P2 (Ideal.subset_span (by simp))
        · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span (by simp)
      · rw [Ideal.span_le]; rintro g (rfl | rfl)
        · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    have hf := K1_13_7_6_1.length_factor (K1_13_7_6_1.factor_localizes (S := A) S.primeCompl ha)
    have hlen_eq : LengthAt4 (Ideal.span {P1, P2 ^ (k + 1)}) S hmin.isPrime =
        LengthAt4 (Ideal.span {P1, P2}) S hmin.isPrime +
        LengthAt4 (Ideal.span {P1, P2 ^ k}) S hmin.isPrime := by
      change Module.length A (A ⧸ (Ideal.span {P1, P2 ^ (k + 1)}).map f) =
        Module.length A (A ⧸ (Ideal.span {P1, P2}).map f) +
        Module.length A (A ⧸ (Ideal.span {P1, P2 ^ k}).map f)
      rw [← hsup, Ideal.map_sup]
      rw [Ideal.map_span f {P2 ^ k}, Set.image_singleton]
      exact hf
    rw [hlen_eq, Nat.succ_mul, Nat.cast_add, add_comm]
    exact add_le_add h1 ih
lemma sum_surfs_weighted {x y E0 E1 : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hE0 : Chamber4 E0.1) (hE1 : Chamber4 E1.1)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    (Surfs : Finset (Ideal Poly4))
    (hSurfs : ∀ S ∈ Surfs, (Ideal.span {P1, P2}).IsMinimalPrime S)
    (W : Ideal Poly4 → ℕ)
    (hw : ∀ S, ∀ hS : S ∈ Surfs,
      (W S : ℕ∞) ≤ LengthAt4 (Ideal.span {P1, P2}) S (hSurfs S hS).isPrime) :
    ∑ S ∈ Surfs, (W S : ℚ) * mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ (I4 x y E0 E1 : ℚ) := by
  have hP1_prime : (Ideal.span {P1}).IsPrime :=
    (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
  have hP2_not : P2 ∉ Ideal.span {P1} := fun h => hndvd (Ideal.mem_span_singleton.mp h)
  have hdim_P1 : DimLE4 (Ideal.span {P1}) 3 := by
    have hr : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) P1) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
    simpa using dimLE4_after_section hr dimLE4_bot

  have hstepN : ∀ N : ℕ, 1 ≤ N →
      (N : ℚ) * (∑ S ∈ Surfs, (W S : ℚ) * mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1}) ≤
        (N : ℚ) * (I4 x y E0 E1 : ℚ) + (I4 x unitClass4 E0 E1 : ℚ) := fun N hN => by
    let yN : Class4 := addClass4 (scaleClass4 N y) unitClass4
    have hyN_ch : Chamber4 yN.1 := chamber4_add (chamber4_scale hy N) chamber4_unit
    have hcov_yN : leClass4 unitClass4 yN := by
      simp only [yN, leClass4, leCap4, addClass4, addCap4, scaleClass4, scaleCap4, unitClass4, unitCap4]; omega
    have hcov_xyN : leClass4 unitClass4 (addClass4 x yN) := by
      have h1 := hcov_yN.1.1; have h2 := hcov_yN.1.2.1; have h3 := hcov_yN.1.2.2.1
      have h4 := hcov_yN.1.2.2.2; have h5 := hcov_yN.2
      simp only [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4] at h1 h2 h3 h4 h5 ⊢; omega
    let cs : Fin 4 → Class4 := ![x, yN, E0, E1]
    have hcov_cs : CoversCoords4 cs := coversCoords4_of_unit (i := 1) hcov_yN
    have hch_cs : ∀ i, Chamber4 (cs i).1 := fun i => by
      fin_cases i <;> first | exact hx | exact hyN_ch | exact hE0 | exact hE1
    have hP2N_not : P2 ^ N ∉ Ideal.span {P1} := fun hp => hP2_not (hP1_prime.mem_of_pow_mem N hp)
    have hspan_eq : Ideal.span {P1, P2 ^ N} = Ideal.span {P1} ⊔ Ideal.span {P2 ^ N} := by
      rw [Ideal.span_insert, sup_comm]
    have hdim_12N : DimLE4 (Ideal.span {P1, P2 ^ N}) 2 := by
      rw [hspan_eq]
      have hr : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) (P2 ^ N)) :=
        IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2N_not)
      exact dimLE4_after_section hr hdim_P1
    have hmin_iff : ∀ Q : Ideal Poly4, Q.IsPrime →
        (Ideal.span {P1, P2 ^ N} ≤ Q ↔ Ideal.span {P1, P2} ≤ Q) := fun Q hQ => by
      simp only [Ideal.span_le, Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hQ.mem_of_pow_mem N h2⟩, fun ⟨h1, h2⟩ => ⟨h1, Q.pow_mem_of_mem h2 N (by omega)⟩⟩
    have hSurfsN : ∀ S ∈ Surfs, (Ideal.span {P1, P2 ^ N}).IsMinimalPrime S := fun S hS => by
      have hm := hSurfs S hS
      refine ⟨⟨hm.isPrime, (hmin_iff S hm.isPrime).mpr hm.le⟩, fun Q ⟨hQp, hQle⟩ hQS =>
        hm.2 ⟨hQp, (hmin_iff Q hQp).mp hQle⟩ hQS⟩
    have hsum_eq : (N : ℚ) * (∑ S ∈ Surfs, (W S : ℚ) * mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1}) =
        ∑ S ∈ Surfs, ((N * W S : ℕ) : ℚ) * mixedDeg4 cs S {2, 3} := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Nat.cast_mul, mul_assoc]
      congr 1
      congr 1
      exact mixedDeg4_surf_indep (dimLE4_of_le (hSurfsN S hS).le hdim_12N) hE0 hE1 hx hyN_ch hcov_xyN
    rw [hsum_eq]
    have hstep1 := cycleComparison4_poly4 hcov_cs (Ideal.span {P1, P2 ^ N}) {2, 3} (by simpa using hdim_12N)
      Surfs id (fun S => N * W S) (Set.injOn_id _)
      (fun S hS => ⟨hSurfsN S hS, lengthAt4_pow_ge hP1_irr hndvd (hSurfs S hS) (W S) (hw S hS) N⟩)
    have hP2N_cap : HasCap4 (P2 ^ N) yN := by
      have hp := hasCap4_pow hP2_cap N
      exact hasCap4_mono (by
        simp only [yN, leClass4, leCap4, addClass4, addCap4, scaleClass4, scaleCap4, unitClass4, unitCap4]; omega) hp
    have hstep2 : mixedDeg4 cs (Ideal.span {P1, P2 ^ N}) {2, 3} ≤ mixedDeg4 cs (Ideal.span {P1}) {1, 2, 3} := by
      rw [hspan_eq]
      have hr : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) (P2 ^ N)) :=
        IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2N_not)
      simpa [show insert (1 : Fin 4) ({2, 3} : Finset (Fin 4)) = {1, 2, 3} by decide] using
        properCut4_poly4 cs (Ideal.span {P1}) {2, 3} 1 (by decide) (by simpa using hdim_P1) (P2 ^ N) (by simpa [cs] using hP2N_cap) hr
    have hstep3 : mixedDeg4 cs (Ideal.span {P1}) {1, 2, 3} ≤ mixedDeg4 cs ⊥ {0, 1, 2, 3} := by
      have hr : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) P1) :=
        IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
      simpa [show insert (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4)) = {0, 1, 2, 3} by decide] using
        properCut4_poly4 cs ⊥ {1, 2, 3} 0 (by decide) (by simpa using dimLE4_bot) P1 (by simpa [cs] using hP1_cap) hr
    have hbot : mixedDeg4 cs ⊥ {0, 1, 2, 3} = (I4 x yN E0 E1 : ℚ) := by
      simpa [cs, show ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ by decide] using mixedDeg4_bot_eq_I4 cs hch_cs
    have hI4_lin : (I4 x yN E0 E1 : ℚ) = (N : ℚ) * (I4 x y E0 E1 : ℚ) + (I4 x unitClass4 E0 E1 : ℚ) := by
      have hZ : I4 x yN E0 E1 = (N : ℤ) * I4 x y E0 E1 + I4 x unitClass4 E0 E1 := by
        rw [I4_symm01 x yN, I4_add_left, I4_scale_left, I4_symm01 y x, I4_symm01 unitClass4 x]
      exact_mod_cast hZ
    dsimp only [id] at hstep1
    linarith [hstep1, hstep2, hstep3, hbot, hI4_lin]
  by_contra hgt; push Not at hgt
  set S_val := ∑ S ∈ Surfs, (W S : ℚ) * mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1}
  set diff := S_val - (I4 x y E0 E1 : ℚ)
  have hdiff_pos : 0 < diff := sub_pos.mpr hgt
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((I4 x unitClass4 E0 E1 : ℚ) / diff)
  let N := max N0 1
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast le_max_right N0 1
  have hN_gt : (I4 x unitClass4 E0 E1 : ℚ) / diff < (N : ℚ) :=
    hN0.trans_le (by exact_mod_cast le_max_left N0 1)
  have hmul : (I4 x unitClass4 E0 E1 : ℚ) < (N : ℚ) * diff := by
    have := (div_lt_iff₀ hdiff_pos).mp hN_gt; linarith
  have hbd := hstepN N (le_max_right N0 1)
  dsimp only [S_val, diff] at hmul
  linarith
lemma sum_surfs_mixedDeg4_le_I4 {x y E0 E1 : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hE0 : Chamber4 E0.1) (hE1 : Chamber4 E1.1)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    (Surfs : Finset (Ideal Poly4))
    (hSurfs : ∀ S ∈ Surfs, (Ideal.span {P1, P2}).IsMinimalPrime S) :
    ∑ S ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ (I4 x y E0 E1 : ℚ) := by
  simpa using sum_surfs_weighted hx hy hE0 hE1 hP1_irr hndvd hP1_cap hP2_cap
    Surfs hSurfs (fun _ => 1) (fun S hS => by simpa using one_le_lengthAt4 (hSurfs S hS))
lemma minimalPrime_pair_dim2 {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    {S : Ideal Poly4} (hmin : (Ideal.span {P1, P2}).IsMinimalPrime S) :
    DimLE4 S 2 ∧ ¬ DimLE4 S 1 := by
  have hP1_prime : (Ideal.span {P1}).IsPrime :=
    (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
  have hP2_not : P2 ∉ Ideal.span {P1} := fun h => hndvd (Ideal.mem_span_singleton.mp h)
  have hdeg0 : (MvPolynomial.affineHilbertPolynomial (ext5 (⊥ : Ideal Poly4))).natDegree = 4 := by
    rw [Koala7000.StaticDiff.natDegree_affineHilbertPolynomial_ext5_eq,
      MvPolynomial.natDegree_affineHilbertPolynomial_bot]
    simp
  have hmin1 : ((⊥ : Ideal Poly4) ⊔ Ideal.span {P1}).IsMinimalPrime (Ideal.span {P1}) := by
    rw [bot_sup_eq]
    exact ⟨⟨hP1_prime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
  have hbot_prime : (⊥ : Ideal Poly4).IsPrime :=
    ⟨by simp, fun {a b} h => by simpa using mul_eq_zero.mp (by simpa using h)⟩
  have hdeg1 := natDegree_ext5_principalCut hbot_prime
    (by simpa using hP1_irr.ne_zero : P1 ∉ (⊥ : Ideal Poly4)) hmin1
  have hspan_eq : Ideal.span {P1, P2} = Ideal.span {P1} ⊔ Ideal.span {P2} := by
    rw [Ideal.span_insert, sup_comm]
  rw [hspan_eq] at hmin
  have hdeg2 := natDegree_ext5_principalCut hP1_prime hP2_not hmin
  have hdegS : (MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree = 2 := by omega
  rw [dimLE4_iff_hilbert_le hmin.isPrime.ne_top, dimLE4_iff_hilbert_le hmin.isPrime.ne_top]
  omega
lemma minimalPrime_surfCut_dim1 {S C : Ideal Poly4} (hP : S.IsPrime) (hdim2 : DimLE4 S 2)
    (hnd1 : ¬ DimLE4 S 1) {D : Poly4} (hprop : D ∉ S)
    (hmin : (S ⊔ Ideal.span {D}).IsMinimalPrime C) :
    DimLE4 C 1 ∧ ¬ DimLE4 C 0 := by
  have hdegS : (MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree = 2 := by
    rw [dimLE4_iff_hilbert_le hP.ne_top] at hdim2 hnd1; omega
  have hdegC := natDegree_ext5_principalCut hP hprop hmin
  rw [dimLE4_iff_hilbert_le hmin.isPrime.ne_top, dimLE4_iff_hilbert_le hmin.isPrime.ne_top]
  omega
end
end Koala7014.CascadePair
end
end UnitLegacyPart183

section UnitSky028
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasTop71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 hasseZ5)
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}
variable {D w S A B τ v W k r i j l t : ℕ}
open Koala7000.StaticSurface (embedL4 zvCoeff4)
open Koala7000.StaticDiff (zCoeff)
open Koala7000.FloorBeforeFrob (Poly5 coeff_zCoeff zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
abbrev Index := Fin 3 →₀ ℕ
abbrev Tag := Fin 2 →₀ ℕ
abbrev Slice := MvPolynomial (Fin 4) L
abbrev Amb (D w A B k W : ℕ) := TriWeightedAmbient D w w (w/2) A B k W
def slice (P : Source2) (i j : ℕ) := zCoeff i ((sourceToPoly5 P).coeff j)
def part (x : Index) (a : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2) +
    Finsupp.single 3 a
lemma read (P : Source2) (x : Index) (a : ℕ) (u : Tag) :
    (zvCoeff4 P (u 0) (u 1)).coeff (part x a) = coeffAt2 P x a u := by
  rw [coeff_zvCoeff4]
  have he_eq : jetMon3 (part x a 0) (part x a 1) (part x a 2) = x := by
    ext k; fin_cases k <;> simp [part, jetMon3]
  have hm3 : part x a 3 = a := by simp [part]
  have hu_eq : Finsupp.single (0 : Fin 2) (u 0) + Finsupp.single 1 (u 1) = u := by
    ext k; fin_cases k <;> simp
  rw [he_eq,hm3,hu_eq]
lemma down_amb (h : W ≤ v) : Amb D w A B k W ≤ Amb D w A B k v := by
  intro P hP x a u hn
  exact hP x a u (fun hx => hn ⟨hx.1,hx.2.1,hx.2.2.trans_le (Nat.add_le_add_right h _)⟩)
lemma empty_amb (hk : 2 ≤ k) (h : P ∈ Amb D w A B k 0) : P = 0 := by
  ext x a u
  apply h
  intro hc
  have hu := Nat.mul_le_mul_left (grade2 x) hk
  have hv := hc.2.2
  unfold grade2 jetOrder2 at *
  omega
lemma tag_right {x : Index} {u : Tag} (h : P ∈ Amb D w A B k (W+1))
    (ha : coeffAt2 P x a u ≠ 0) (hb : ¬triWeightedEligible D w w (w/2) A B k W x a u) :
    u 0 ≤ A ∧ u 1 ≤ B ∧ a + grade2 x * k = W + jetOrder2 x := by
  have hh : triWeightedEligible D w w (w/2) A B k (W+1) x a u := by
    by_contra hn
    exact ha (h _ _ _ hn)
  have hn : ¬ a+grade2 x*k < W+jetOrder2 x := fun he => hb ⟨hh.1,hh.2.1,he⟩
  have hd := hh.2.2
  exact ⟨hh.2.1.1,hh.2.1.2,by omega⟩
def multi (b : Polynomial L) (r : ℕ) : Slice :=
 ∑ l ∈ range (r+1), MvPolynomial.monomial (Finsupp.single 3 l) (b.coeff l)
lemma multi_eq (b : Polynomial L) (hr : b.natDegree ≤ r) :
    embedL4 (multi b r) = MvPolynomial.C (algebraMap (Polynomial L) BaseField b) := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' b (Nat.lt_succ_of_le hr)
  unfold multi
  rw [map_sum]
  conv => rhs; rw [hh, map_sum, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Koala7000.FloorBeforeFrob.embedL4_monomial,Polynomial.C_mul_X_pow_eq_monomial]
  simp [MvPolynomial.monomial_zero']
lemma part_add (x : Index) (a : ℕ) (hl : l ≤ r) :
    part x (a+r) = part x (a+(r-l)) + Finsupp.single 3 l := by
  unfold part
  conv => rhs; rw [add_assoc, ←Finsupp.single_add, show a+(r-l)+l=a+r by omega]
lemma high_eq (x : Index) (a : ℕ) (u : Tag) (b : Polynomial L) (r : ℕ)
    (hn : ∀ t : ℕ, a < t → coeffAt2 P x t u = 0) :
    (zvCoeff4 P (u 0) (u 1) * multi b r).coeff (part x (a+r)) =
      b.coeff r * coeffAt2 P x a u := by
  rw [multi, mul_sum, MvPolynomial.coeff_sum]
  rw [sum_eq_single_of_mem r (by simp)]
  · rw [part_add x a (le_refl r), MvPolynomial.coeff_mul_monomial,read,
        Nat.sub_self, Nat.add_zero,mul_comm]
  · intro l hl hd
    replace hl := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [part_add x a hl, MvPolynomial.coeff_mul_monomial,read, hn _ (by omega), zero_mul]
lemma read_sum (T : Finset ι) (c : ι → L) (f : ι → Source2) (x : Index) (a : ℕ) (u : Tag) :
    coeffAt2 (∑ i ∈ T, c i • f i) x a u = ∑ i ∈ T, c i * coeffAt2 (f i) x a u := by
  induction T using Finset.induction_on with
  | empty => simp [Koala6971.Order2.coeffAt2_zero]
  | insert i s h ih =>
    rw [sum_insert h,sum_insert h,Koala6971.Order2.coeffAt2_add,
      Koala6971.Order2.coeffAt2_smul,ih]
variable [Fintype ι] {f : ι → Source2}
lemma relation (hf : ∀ i, f i ∈ Amb D w A B k (W+1)) (b : ι → Polynomial L)
    (hb : ∀ i, (b i).natDegree ≤ r)
    (hz : ∀ j l : ℕ, ∑ i, algebraMap (Polynomial L) BaseField (b i) • slice (f i) j l = 0) :
    (∑ i, (b i).coeff r • f i) ∈ Amb D w A B k W := by
  intro x a u hn
  rw [read_sum]
  by_cases hc : ∀ i, coeffAt2 (f i) x a u = 0
  · simp [hc]
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  obtain ⟨_ha,_hj,he⟩ := tag_right (hf i) hi hn
  have hu : ∀ i t, a < t → coeffAt2 (f i) x t u = 0 := by
    intro i t h
    apply hf i
    intro hq
    have hv := hq.2.2
    omega
  have hz' : ∑ i, zvCoeff4 (f i) (u 0) (u 1) * multi (b i) r = 0 := by
    apply embedL4_injective
    rw [map_sum, map_zero embedL4, ←hz (u 0) (u 1)]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, multi_eq _ (hb i), slice, zCoeff_coeff_sourceToPoly5,
        MvPolynomial.smul_eq_C_mul, mul_comm]
  have hn' := congrArg (fun q : Slice => q.coeff (part x (a+r))) hz'
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hn'
  refine Eq.trans ?_ hn'
  exact sum_congr rfl fun i _ => (high_eq x a u (b i) r (hu i)).symm
lemma free_layer (hf : ∀ i, f i ∈ Amb D w A B k (W+1))
    (ht : ∀ c : ι → L, (∑ i, c i • f i) ∈ Amb D w A B k W → ∀ i, c i = 0) :
    LinearIndependent BaseField (fun i (j l : ℕ) => slice (f i) j l) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  by_contra hk
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial L)) c
  simp only [IsLocalization.IsInteger, RingHom.mem_rangeS,Algebra.smul_def] at hd
  choose b hb using hd
  have hd0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  have hbk : b k ≠ 0 := by
    intro h
    have h' := hb k
    rw [h,map_zero] at h'
    exact mul_ne_zero hd0 hk h'.symm
  let S := univ.filter fun i => b i ≠ 0
  have hS : S.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _,hbk⟩⟩
  let r := S.sup fun i => (b i).natDegree
  obtain ⟨i,hi,hr⟩ := exists_mem_eq_sup S hS fun i => (b i).natDegree
  have hu : ∀ l, (b l).natDegree ≤ r := by
    intro l
    by_cases h : b l = 0
    · simp [h]
    exact le_sup (f := fun i => (b i).natDegree) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hz : ∀ j l : ℕ, ∑ i, algebraMap (Polynomial L) BaseField (b i) • slice (f i) j l = 0 := by
    intro j l
    have h' := congrFun (congrFun hc j) l
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h'
    simp_rw [hb,mul_smul]
    rw [← Finset.smul_sum,h',smul_zero]
  have he := ht _ (relation hf b hu hz) i
  change r = _ at hr
  rw [hr, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at he
  exact (mem_filter.mp hi).2 he
end
end Atlas71.Physical
end

/- AtlasLayers71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable {h i j : ℕ} {U : Submodule L Source2}
instance finite_layer (U : Submodule L Source2) (h i : ℕ) : Module.Finite L (layer U h i) := by
  unfold layer
  have hf : Module.Finite L (TriWeightedAmbient 88021 28892 28892 (28892/2) 3611999
    277199 (131071+h) (horizon h - i)) := (triWeightedAmbient_finite_and_finrank 88021 28892 28892 (28892/2) 3611999
    277199 (131071+h) (horizon h - i)).1
  exact Submodule.finiteDimensional_of_le (K:=L) (V:=Source2)
    (S₂:=TriWeightedAmbient 88021 28892 28892 (28892/2) 3611999 277199 (131071+h) (horizon h-i)) inf_le_left
theorem layer_le (hij : i ≤ j) : layer U h j ≤ layer U h i := by
  exact inf_le_inf_right _ (down_amb (Nat.sub_le_sub_left hij _))
theorem vanish (U : Submodule L Source2) (h : ℕ) : layer U h (horizon h) = ⊥ := by
  apply le_bot_iff.mp
  intro P hp
  apply (Submodule.mem_bot _).mpr
  have ht := hp.1
  rw [Nat.sub_self] at ht
  exact empty_amb (by omega) ht
def drop (U : Submodule L Source2) (h i : ℕ) :=
  finrank L (layer U h i) - finrank L (layer U h (i+1))
theorem drops (U : Submodule L Source2) (h n : ℕ) :
    (∑ i ∈ range n, drop U h i) + finrank L (layer U h n) = finrank L (layer U h 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
    exact Submodule.finrank_mono (layer_le (Nat.le_succ _))
theorem full_sum (U : Submodule L Source2) (h : ℕ) :
    ∑ i ∈ range (horizon h), drop U h i = finrank L (layer U h 0) := by
  have hx := drops U h (horizon h)
  rw [vanish, finrank_bot,add_zero] at hx
  exact hx
theorem split_basis {E M : Type} [Field E] [AddCommGroup M] [Module E M]
    (V W : Submodule E M) [Module.Finite E V] :
    ∃ (n : ℕ) (f : Fin n → M),
      finrank E V = finrank E ↥(V ⊓ W) + n ∧
      (∀ i, f i ∈ V) ∧ ∀ c : Fin n → E, (∑ i, c i • f i) ∈ W → ∀ i, c i = 0 := by
  let T := W.comap V.subtype
  obtain ⟨C,hc⟩ := T.exists_isCompl
  have hz := (Submodule.equivMapOfInjective V.subtype V.subtype_injective T).finrank_eq
  dsimp only [T] at hz
  rw [Submodule.map_comap_subtype] at hz
  let b := finBasis E C
  let f := fun i => V.subtype (C.subtype (b i))
  have hf : ∀ i, f i ∈ V := fun _ => Subtype.property _
  refine ⟨finrank E C,f,?_,hf,?_⟩
  · rw [← hz]
    exact (Submodule.finrank_add_eq_of_isCompl hc).symm
  intro c he
  apply Fintype.linearIndependent_iff.mp b.linearIndependent c
  apply C.subtype_injective
  rw [map_zero]
  apply Submodule.disjoint_def.mp hc.disjoint _ _ (Subtype.property _)
  change V.subtype (C.subtype _) ∈ W
  simp only [map_sum,map_smul]
  exact he
theorem choose_layer (hi : i < horizon h) :
    ∃ f : Fin (drop U h i) → Source2, (∀ a, f a ∈ layer U h i) ∧
      LinearIndependent BaseField (fun a (j l : ℕ) => slice (f a) j l) := by
  let W := horizon h - (i+1)
  let T := Amb 88021 28892 3611999 277199 (131071+h)
  have le : layer U h i ≤ T (W+1) := by
    rw [show W+1 = horizon h-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2) (layer U h i) (T W)
  have li := free_layer (fun a => le (hf a)) ht
  have eq : layer U h i ⊓ T W = layer U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show drop U h i = n by unfold drop; omega]
  exact ⟨f,hf,li⟩
end Atlas71.Physical
end
end

/- AtlasCap71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable {h i j : ℕ} {U : Submodule L Source2}
open Koala6971.Order2 (grade2 jetOrder2 coeffAt2)
open Koala7000.TriNodeRank (triCount)
open scoped Classical
theorem raw_bound {D w A B k W n : ℕ} {f : Fin n → Source2}
    (hf : ∀ a, f a ∈ Amb D w A B k (W+1))
    (ht : ∀ c : Fin n → L, (∑ i, c i • f i) ∈ Amb D w A B k W → ∀ i, c i = 0) :
    n ≤ triCount D w w (w/2) * ((A+1)*(B+1)) := by
  let E := triSupportFinset D w w (w/2)
  let G : Fin n → (↥E × Fin (A+1) × Fin (B+1)) → L := fun a x =>
    coeffAt2 (f a) x.1.val (W + jetOrder2 x.1.val - grade2 x.1.val*k)
      (Finsupp.single 0 x.2.1.val + Finsupp.single 1 x.2.2.val)
  have li : LinearIndependent L G := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply ht
    intro x j u hn
    rw [read_sum]
    by_cases hall : ∀ a, coeffAt2 (f a) x j u = 0
    · simp [hall]
    push Not at hall
    obtain ⟨a,ha⟩ := hall
    obtain ⟨h₀,h₁,hj⟩ := tag_right (hf a) ha hn
    have he : triWeightedEligible D w w (w/2) A B k (W+1) x j u :=
      by by_contra h; exact ha (hf a _ _ _ h)
    have hx : x ∈ E := mem_triSupportFinset.mpr he.1
    have hu : Finsupp.single (0:Fin 2) (u 0) + Finsupp.single 1 (u 1) = u := by
      ext i; fin_cases i <;> simp
    have hi := congrFun hc (⟨x,hx⟩,⟨u 0,by omega⟩,⟨u 1,by omega⟩)
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,G,hu,smul_eq_mul,
      show W + jetOrder2 x - grade2 x*k = j by omega] at hi
    exact hi
  simpa only [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,E,
    card_triSupportFinset] using li.fintype_card_le_finrank
theorem drop_cap (hi : i < horizon h) : 6 * drop U h i ≤ denominator := by
  let W := horizon h - (i+1)
  let T := Amb 88021 28892 3611999 277199 (131071+h)
  have le : layer U h i ≤ T (W+1) := by
    rw [show W+1 = horizon h-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2) (layer U h i) (T W)
  have li := raw_bound (fun a => le (hf a)) ht
  have eq : layer U h i ⊓ T W = layer U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show drop U h i = n by unfold drop; omega]
  have he : triCount 88021 28892 28892 (28892/2) = 15356474362984 := by
    exact_mod_cast count
  rw [he] at li
  unfold denominator
  omega
end Atlas71.Physical
end
end

/- AtlasSupply71 -/
section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (two_order specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h : ℕ} {w : K} {U : Submodule L Source2}
structure Supply (g : Decoders) (w : K) (t : Finset K) (h : ℕ) (U : Submodule L Source2) : Prop where
  lo : 980 ≤ h
  hi : h ≤ 5433
  rank : Atlas71.Crop.mass h ≤ (finrank L (layer U h 0) : ℤ)
  contact : ∀ i < horizon h, ∀ P ∈ layer U h i, ∀ z ∈ t,
    ∀ a b m : ℕ, (45478+h)*m + 3*h*(a+b) ≤ i →
      OrderAt (specialize (mixed a b P) (z-w)) (liftPoly (g z)) (m+1)
theorem obtain_supply (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178363 ≤ (marks r (g z)).card)
    (lo : a+980 ≤ B.natDegree) (hi : B.natDegree ≤ a+5433)
    (hlift : Atlas71.Lift.HasLift g w t (B.natDegree-a) (45478+(B.natDegree-a))
      (3*(B.natDegree-a))) :
    ∃ U, Supply g w t (B.natDegree-a) U := by
  let h := B.natDegree-a
  have hlo : 980 ≤ h := by unfold h; omega
  have hhi : h ≤ 5433 := by unfold h; omega
  obtain ⟨hₗ,hcap,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩ := hlift
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  refine ⟨allowed Crt word,hlo,hhi,Atlas71.Crop.layer_rank hlo hhi Crt word,?_⟩
  intro i ih P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
    rw [liftPoly,Polynomial.natDegree_map]
    have hh := c.degree z hz
    unfold h
    omega
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,he]
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  exact Atlas71.Lift.order_motion m₀ m₁ ha (by omega) (by omega) hp hdeg
    (marks r (g z)) (agree z hz) hit (hres z hz) hnode h₀ h₁ hsize hₗ hcap
    (ih.trans (small_height hhi)) (Nat.sub_add_cancel ih.le).le hm
def levelRank (U : Submodule L Source2) (h i : ℕ) : ℚ :=
  6 * (drop U h i : ℚ) / denominator
def Supply.layers (s : Supply g w t h U) (M : ℕ)
    (hl : M*denominator*(3*h*88024) ≤ 100000000*6*finrank L (layer U h 0)) :
    Iris71.Layers (M/100000000 : ℚ) where
  n := horizon h
  scale := (3*h*88024 : ℕ)
  R := levelRank U h
  pos := by
    exact_mod_cast (show 0 < 3*h*88024 by have := s.lo; omega)
  lower := fun i _ => by unfold levelRank; positivity
  upper := by
    intro i hi
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    apply (div_le_iff₀ hd).mpr
    rw [one_mul]
    exact_mod_cast drop_cap (U:=U) hi
  total := by
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    unfold levelRank
    rw [← Finset.sum_div,← Finset.mul_sum,← Nat.cast_sum,full_sum]
    apply (le_div_iff₀ hd).mpr
    have hq := (Nat.cast_le (α:=ℚ)).mpr hl
    push_cast at hq ⊢
    linarith only [hq]
def Supply.first (s : Supply g w t h U) : Iris71.Layers (12238600/100000000 : ℚ) :=
  s.layers 12238600 (Atlas71.Crop.level880 s.lo s.rank)
def Supply.second (s : Supply g w t h U) (h' : 1515 ≤ h) :
    Iris71.Layers (14194000/100000000 : ℚ) :=
  s.layers 14194000 (Atlas71.Crop.level1080 h' s.rank)
end Atlas71.Physical
end
end

/- AtlasPack71 -/
section
/- Transport lemmas adapted from FiveBase7044, LiftPack7049 and LiftHasse7049. -/
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ5 hasseZ4 coeff_hasseZ5 coeff_hasseZ4
  hasseZ4_zero hasseZ5_add)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7014.Bezout4Cap (HasCap4)
open scoped Classical
abbrev Jets5 := MvPolynomial (Fin 5) BaseField
variable {d t u w a b : ℕ} {F : Poly5}
def pack (K : Type*) [Field K] :
    Polynomial (MvPolynomial (Fin 4) K) ≃ₐ[K] MvPolynomial (Fin 5) K :=
  let j : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 5) K := MvPolynomial.rename Fin.castSucc
  AlgEquiv.ofAlgHom
    (Polynomial.eval₂AlgHom j (MvPolynomial.X 4) (fun _ => Commute.all _ _))
    (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
      Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3), Polynomial.X])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j])
    (by
      apply Polynomial.algHom_ext'
      · apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j]
      · simp)
lemma pack_C {K : Type*} [Field K] (p : MvPolynomial (Fin 4) K) :
    pack K (Polynomial.C p) = MvPolynomial.rename Fin.castSucc p := by simp [pack]
lemma pack_X {K : Type*} [Field K] :
    pack K Polynomial.X = MvPolynomial.X 4 := by simp [pack]
lemma box5 (hf : F.natDegree ≤ b ∧ ∀ i, HasCap4 (F.coeff i) ((d,t,u,w),a)) {r : Fin 5 →₀ ℕ}
    (hr : r ∈ (pack BaseField F).support) :
    r 0 + r 1 + r 2 ≤ d ∧ r 2 ≤ u ∧ r 1 + 2*r 2 ≤ w ∧ r 3 ≤ a ∧ r 4 ≤ b := by
  rw [F.as_sum_range_C_mul_X_pow,map_sum] at hr
  obtain ⟨i,hi,hr⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hr)
  rw [map_mul,map_pow,pack_C,pack_X,MvPolynomial.X_pow_eq_monomial] at hr
  obtain ⟨s,hs,l,hl,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hr)
  have he : l = Finsupp.single (4 : Fin 5) i := by
    simpa [MvPolynomial.support_monomial] using hl
  subst l
  have hd : i ≤ b := Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hf.1
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hs
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
  have h := hf.2 i _ hk
  have hh : ∀ j : Fin 4, (emb45Exp k + Finsupp.single (4 : Fin 5) i) j.castSucc = k j := by
    intro j
    rw [Finsupp.add_apply,emb45Exp_apply_castSucc,Finsupp.single_eq_of_ne (show j.castSucc ≠ (4:Fin 5) from Fin.castSucc_ne_last j),add_zero]
  have hj : (emb45Exp k + Finsupp.single (4 : Fin 5) i) 4 = i := by
    rw [Finsupp.add_apply,emb45Exp_apply_last,Finsupp.single_eq_same,zero_add]
  let x := emb45Exp k + Finsupp.single (4 : Fin 5) i
  change x (0:Fin 4).castSucc + x (1:Fin 4).castSucc + x (2:Fin 4).castSucc ≤ d ∧
    x (2:Fin 4).castSucc ≤ u ∧ x (1:Fin 4).castSucc + 2*x (2:Fin 4).castSucc ≤ w ∧
    x (3:Fin 4).castSucc ≤ a ∧ x 4 ≤ b
  dsimp only [x]
  simp only [hh,hj]
  exact ⟨h.2.2.2.2,h.2.1,h.2.2.2.1,h.1,hd⟩
lemma pd_last (f : Poly4) : pderiv 4 (rename Fin.castSucc f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f i hf =>
    rw [map_mul,rename_X,Derivation.leibniz,hf,pderiv_X_of_ne (show i.castSucc ≠ (4:Fin 5) from Fin.castSucc_ne_last i)]
    simp
lemma pack_v (F : Poly5) :
    pderiv 4 (pack BaseField F) = pack BaseField (Polynomial.derivative F) := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | monomial n a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
      pd_last,pderiv_pow,pderiv_X_self]
    simp [pack_C,pack_X]
lemma zstep (i : ℕ) (q : Poly4) :
    pderiv 3 (hasseZ4 i q) = (↑(i+1 : ℕ) : Poly4) * hasseZ4 (i+1) q := by
  ext m
  rw [coeff_pderiv,coeff_hasseZ4,← map_natCast (MvPolynomial.C : BaseField →+* Poly4),
    coeff_C_mul,coeff_hasseZ4,add_assoc,← Finsupp.single_add,add_comm 1 i,
    Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,add_comm 1 i,← add_assoc]
  have he : (m 3 + 1) * (m 3 + i + 1).choose i =
      (m 3 + i + 1).choose (i+1) * (i+1) := by
    have h1 := Nat.add_one_mul_choose_eq (m 3+i) i
    have h2 := Nat.choose_mul_succ_eq (m 3+i) i
    rw [show m 3 + i + 1 - i = m 3 + 1 by omega] at h2
    rw [← h1, mul_comm, ← h2,mul_comm]
  have he' := congrArg (fun n : ℕ => (n : BaseField)) he
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he'
  rw [Nat.cast_add,Nat.cast_one]
  linear_combination (q.coeff (m + Finsupp.single 3 (i+1))) * he'
lemma slice_mono (a : Poly4) (n i : ℕ) :
    hasseZ5 i (Polynomial.monomial n a) = Polynomial.monomial n (hasseZ4 i a) := by
  apply Polynomial.ext
  intro k
  rw [coeff_hasseZ5,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
  simp only [Finsupp.single_apply]; split <;> simp
lemma pack_z (i : ℕ) (H : Poly5) : pderiv 3 (pack BaseField (hasseZ5 i H)) =
    (i+1) • pack BaseField (hasseZ5 (i+1) H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg => rw [hasseZ5_add,map_add,map_add,hf,hg,hasseZ5_add,map_add]; simp only [nsmul_eq_mul,mul_add]
  | monomial n a =>
    rw [slice_mono,slice_mono,←Polynomial.C_mul_X_pow_eq_monomial,
      ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
      pderiv_pow,pderiv_X_of_ne (by decide : (4:Fin 5) ≠ 3)]
    have h := pderiv_rename (Fin.castSucc_injective 4) 3 (hasseZ4 i a)
    change pderiv 3 (rename Fin.castSucc (hasseZ4 i a)) = _ at h
    rw [h,zstep,map_mul,map_natCast,map_mul,map_pow,pack_C,pack_X,nsmul_eq_mul]
    simp only [smul_eq_mul]
    ring
lemma pack_z_iter (i : ℕ) (H : Poly5) : (pderiv 3)^[i] (pack BaseField H) =
    i.factorial • pack BaseField (hasseZ5 i H) := by
  induction i with
  | zero =>
    have h : hasseZ5 0 H = H := by ext j; rw [coeff_hasseZ5,hasseZ4_zero]
    simp [h]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,map_nsmul,pack_z,smul_smul,Nat.factorial_succ,mul_comm]
lemma pack_v_iter (j : ℕ) (H : Poly5) : (pderiv 4)^[j] (pack BaseField H) =
    j.factorial • pack BaseField (Polynomial.hasseDeriv j H) := by
  have h : (pderiv 4)^[j] (pack BaseField H) = pack BaseField ((Polynomial.derivative)^[j] H) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,pack_v,Function.iterate_succ_apply']
  rw [h,←Polynomial.factorial_smul_hasseDeriv]
  change pack BaseField (j.factorial • Polynomial.hasseDeriv j H) = _
  rw [map_nsmul]
end Atlas71.Physical
end
end

/- AtlasEntry71 -/
section
/- Physical derivative transport adapted from FullDecay7054 and FullTransport7054. -/
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
open Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 hasseZ5)
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}
private def shiftMap (S:Polynomial Geom):Row 3 →+* Row 3:=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i))
private theorem shift_partial (S:Polynomial Geom) (i:Fin 3) (P:Row 3) :
    shiftJet (MvPolynomial.pderiv i P) S = MvPolynomial.pderiv i (shiftJet P S):=by
  classical
  change shiftMap S (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (shiftMap S P)
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftMap]
  | add P Q hP hQ => simp [map_add,hP,hQ]
  | mul_X P j ih =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,
      MvPolynomial.pderiv_mul]
    by_cases hj:j = i
    · subst j
      simp [shiftMap,map_add]
    · simp [shiftMap,map_add,MvPolynomial.pderiv_X_of_ne hj]
private theorem atJet_eq_shift_constant (P : Row 3) (S : (Polynomial Geom)) :
    atJet P S = (shiftJet P S).coeff 0 := by
  let f := MvPolynomial.C (σ := Fin 3) (R := (Polynomial Geom))
  let g : Fin 3 → Row 3 := fun i => MvPolynomial.X i + MvPolynomial.C (jet S i)
  change (MvPolynomial.eval (jet S)) P =
    (MvPolynomial.constantCoeff.comp (MvPolynomial.eval₂Hom f g)) P
  congr 1
  ext <;> simp [f, g]
theorem orderAt_vanishes {P : Row 3} {S : (Polynomial Geom)} {l : ℕ}
    (hl : 0 < l) (h : OrderAt P S l) : atJet P S = 0 := by
  rw [atJet_eq_shift_constant]
  by_contra he
  have h0 := h 0 (MvPolynomial.mem_support_iff.mpr he)
  simp at h0
  omega
lemma step_vanish (i : Fin 3) {T : Row 3} {S : Polynomial Geom}
    (h : OrderAt T S (m+1)) : OrderAt (MvPolynomial.pderiv i T) S m := by
  intro t ht
  rw [shift_partial,MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at ht
  have ht' : (shiftJet T S).coeff (t + Finsupp.single i 1) ≠ 0 :=
    fun hz => ht (by simp [hz])
  have hl := h _ (MvPolynomial.mem_support_iff.mpr ht')
  rw [Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)] at hl
  omega
lemma row_partial (P : Source2) (i : Fin 3) (z : K) :
    specialize (MvPolynomial.pderiv i P) z = MvPolynomial.pderiv i (specialize P z) := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f j ih =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,MvPolynomial.pderiv_mul]
    by_cases hj : j = i
    · subst j; simp
    · simp [MvPolynomial.pderiv_X_of_ne hj]
lemma zero_at (P : Source2) (z : K) (σ : Polynomial K)
    (h : OrderAt (specialize P z) (liftPoly σ) 1) : evalAt2 P z σ = 0 := by
  have h0 := orderAt_vanishes (by decide) h
  rwa [atJet_eq] at h0
abbrev entry (P : Source2) : Jets5 := pack BaseField (sourceToPoly5 P)
lemma label_z (P : Source2) :
    MvPolynomial.pderiv 3 (entry P) = entry (src 0 P) := by
  have h := pack_z_iter 1 (sourceToPoly5 P)
  rw [← sourceToPoly5_hasseZ,hasse_seed] at h
  simpa [entry] using h
lemma label_v (P : Source2) :
    MvPolynomial.pderiv 4 (entry P) = entry (src 1 P) := by
  have h := pack_v_iter 1 (sourceToPoly5 P)
  rw [← sourceToPoly5_hasseV,hasse_seed] at h
  simpa [entry] using h
def head3 (i : Fin 3) : Fin 5 := i.castSucc.castSucc
lemma on_seed (i : Fin 3) (u : SeedPoly) :
    MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 u)) = 0 := by
  induction u using MvPolynomial.induction_on with
  | C c => simp [seedToPoly5,pack_C]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,add_zero]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 (MvPolynomial.X j))) = 0 := by
      fin_cases j <;> fin_cases i <;>
        simp [seedToPoly5,pack_X,pack_C,head3,MvPolynomial.pderiv_X]
    rw [map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he]
    simp
lemma on_coefficient (i : Fin 3) (v : Polynomial SeedPoly) :
    MvPolynomial.pderiv (head3 i) (pack BaseField (polySeedToPoly5 v)) = 0 := by
  induction v using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,add_zero]
  | monomial m r =>
    have hc : polySeedToPoly5 (Polynomial.C r) = seedToPoly5 r := by simp [polySeedToPoly5]
    have hx : polySeedToPoly5 Polynomial.X =
        Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)) :=
      by simp [polySeedToPoly5]
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
      MvPolynomial.pderiv_mul,on_seed,pack_C]
    simp [MvPolynomial.pderiv_pow]
lemma head_entry (j : Fin 3) : entry (MvPolynomial.X j) = MvPolynomial.X (head3 j) := by
  fin_cases j <;> simp [entry,head3,sourceToPoly5,pack_C]
lemma head_partial (i : Fin 3) (P : Source2) :
    MvPolynomial.pderiv (head3 i) (entry P) = entry (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa [entry,sourceToPoly5] using on_coefficient i r
  | add f g hf hg =>
    unfold entry at *
    rw [map_add,map_add,map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head3 i) (entry (MvPolynomial.X j)) =
        entry (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      rw [head_entry]
      by_cases h : j = i
      · subst j;simp [entry]
      have hj : head3 j ≠ head3 i := fun eq => h (Fin.castSucc_injective 3 (Fin.castSucc_injective 4 eq))
      rw [MvPolynomial.pderiv_X_of_ne h,MvPolynomial.pderiv_X_of_ne hj]
      simp [entry]
    unfold entry at *
    rw [map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he,MvPolynomial.pderiv_mul,map_add,
      map_add,map_mul,map_mul,map_mul,map_mul]
end
end Atlas71.Physical
end

/- AtlasPhysicalEntry71 -/
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
open Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 hasseZ5)
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}
open Koala73.Slices Koala73.Slices.Orbit
open Koala7000.FloorBeforeFrob (coeff_zCoeff sourceToPoly5_caps)
open Iris71.Geo (slots physicalPoint)
variable {U : Submodule L Source2} {i : ℕ}
theorem entry_independent {f : Fin n → Source2}
    (hf : LinearIndependent BaseField (fun a (j l : ℕ) => slice (f a) j l)) :
    LinearIndependent BaseField (entry ∘ f) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc
  have he := congrArg (pack BaseField).symm hc
  simp only [map_sum,map_smul,Function.comp_apply,entry,AlgEquiv.symm_apply_apply,map_zero] at he
  apply hf
  funext j l
  ext u
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul,slice,coeff_zCoeff,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero]
  split_ifs with hu
  · have h' := congrArg (fun F : Koala7000.FloorBeforeFrob.Poly5 =>
      (F.coeff l).coeff (u + Finsupp.single (3 : Fin 4) j)) he
    simpa only [Polynomial.finsetSum_coeff,Polynomial.coeff_smul,MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul,Polynomial.coeff_zero,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero] using h'
  · simp
theorem entry_box (hp : P ∈ layer U h i) :
    entry P ∈ boxSpace slots BaseField 88021 28892 ![3611999,277199] := by
  have hh := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hp.1)
  apply (mem_restrictSupport_iff _).mpr
  intro r hr
  obtain ⟨hd,_,hw,ha,hb⟩ := box5 (d:=88021) (w:=28892) (t:=28892)
    (u:=28892/2) (a:=3611999) (b:=277199) hh hr
  refine ⟨hd,hw,?_⟩
  intro j; fin_cases j
  · exact ha
  · exact hb
abbrev emb := algebraMap (Polynomial L) BaseField
theorem eval_seed_at (u : SeedPoly) (v : L) (n : ℕ) (a b c : BaseField) :
    MvPolynomial.aeval ![a,b,c,emb (Polynomial.C v),(emb (Polynomial.C v))^n]
      (pack BaseField (seedToPoly5 u)) =
      emb (Polynomial.C (MvPolynomial.aeval (R:=L) ![v,v^n] u)) := by
  induction u using MvPolynomial.induction_on with
  | C x => simp [seedToPoly5,pack_C,emb]
  | add f j hf hj => simp only [map_add,hf,hj]
  | mul_X f j hf =>
    rw [map_mul,map_mul,map_mul,hf,map_mul,map_mul,map_mul]
    congr 1
    fin_cases j <;> simp [seedToPoly5,pack_C,pack_X]
theorem eval_seed (g : Decoders) (w z : K) (u : SeedPoly) :
    aeval (physicalPoint g w z) (pack BaseField (seedToPoly5 u)) =
      emb (Polynomial.C (evalSeedAt (z-w) u)) := by
  have hh := eval_seed_at u (algebraMap K L (z-w)) p
    (emb (liftPoly (g z))) (emb (liftPoly (g z)).derivative)
    (emb (Polynomial.hasseDeriv 2 (liftPoly (g z))))
  unfold physicalPoint evalSeedAt seedPair
  rw [show Iris71.Geo.p7000 = p by rfl]
  exact hh
theorem eval_coefficient (g : Decoders) (w z : K) (u : Polynomial SeedPoly) :
    aeval (physicalPoint g w z) (pack BaseField (polySeedToPoly5 u)) =
      emb (u.map (evalSeedAt (z-w))) := by
  induction u using Polynomial.induction_on' with
  | add f j hf hj => simp only [map_add,hf,hj,Polynomial.map_add]
  | monomial n r =>
    have hc : polySeedToPoly5 (Polynomial.C r) = seedToPoly5 r := by simp [polySeedToPoly5]
    have hx : polySeedToPoly5 Polynomial.X =
        Polynomial.C (MvPolynomial.C (emb Polynomial.X)) := by simp [polySeedToPoly5,emb]
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
      map_mul,map_pow,eval_seed,pack_C,rename_C,MvPolynomial.aeval_C,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,map_mul,map_pow]
    rfl
theorem eval_entry (g : Decoders) (w z : K) (P : Source2) :
    aeval (physicalPoint g w z) (entry P) = emb (evalAt2 P (z-w) (g z)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [Koala6971.Order2.evalAt2_C]
    simpa only [entry,sourceToPoly5,MvPolynomial.eval₂Hom_C] using eval_coefficient g w z c
  | add f j hf hj => simp only [entry,map_add,Koala6971.Order2.evalAt2_add] at *;rw [hf,hj]
  | mul_X f j hf =>
    rw [Koala6971.Order2.evalAt2_mul,map_mul]
    have h : entry (f * MvPolynomial.X j) = entry f * entry (MvPolynomial.X j) := by simp [entry]
    rw [h,map_mul,hf,head_entry,MvPolynomial.aeval_X]
    congr 1
    fin_cases j <;> simp [physicalPoint,head3,evalAt2,hasse2,emb]
end
end Atlas71.Physical
end

/- AtlasContact71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m a b : ℕ} {U : Submodule L Source2} {P : Source2}
variable {g : Decoders} {t : Finset K} {w z : K} {d : Fin 5 →₀ ℕ}
def headSize (d : Fin 5 →₀ ℕ) := d 0 + d 1 + d 2
def tailSize (d : Fin 5 →₀ ℕ) := d 3 + d 4
theorem remove_support {x : Fin 5 → BaseField} {j : Fin 5} {F : Jets5}
    (hd : d ∈ (around x F).support) (hp : 0 < d j) (hc : d j < p7000) :
    d - Finsupp.single j 1 ∈ (around x (pderiv j F)).support := by
  rw [around_partial]
  exact support_remove hd hp fun hh => (not_le.mpr hc)
    (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff BaseField p7000 _).mp hh))
theorem jet_support (hz : tailSize d = 0) (he : headSize d = m) (hm : m < p7000)
    (ho : OrderAt (specialize P (z-w)) (liftPoly (g z)) (m+1))
    (hd : d ∈ (around (physicalPoint g w z) (entry P)).support) : False := by
  induction m generalizing P d with
  | zero =>
    have h₀ : d = 0 := by
      unfold headSize at he
      unfold tailSize at hz
      ext j
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [Finsupp.zero_apply] <;> omega
    rw [h₀,mem_support_iff,around_eval,eval_entry,zero_at P (z-w) (g z) ho,map_zero] at hd
    exact hd rfl
  | succ m ih =>
    have hex : ∃ j : Fin 3, 0 < d (head3 j) := by
      unfold headSize at he
      have : 0 < d 0 ∨ 0 < d 1 ∨ 0 < d 2 := by omega
      rcases this with h|h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    obtain ⟨j,hj⟩ := hex
    have h₀ : head3 j = 0 ∨ head3 j = 1 ∨ head3 j = 2 := by
      fin_cases j <;> decide
    have hc : d (head3 j) < p7000 := by
      unfold headSize at he;rcases h₀ with h|h|h <;> rw [h] <;> omega
    have hd' := remove_support hd hj hc
    rw [head_partial] at hd'
    refine ih ?_ ?_ (by omega) ?_ hd'
    · rcases h₀ with h|h|h <;> simpa [tailSize,h] using hz
    · unfold headSize at he
      rcases h₀ with h|h|h <;> rw [h] at hj <;> simp [headSize,h] <;> omega
    · rw [row_partial]
      exact step_vanish _ ho
theorem z_mixed (P : Source2) (a b : ℕ) :
    pderiv 3 (entry (mixed a b P)) = entry (mixed (a+1) b P) := by
  rw [label_z,Koala7054.Contact.mixed,Koala7054.Contact.mixed,(seed_comm 0 1).iterate_right b _,Function.iterate_succ_apply']
theorem v_mixed (P : Source2) (a b : ℕ) :
    pderiv 4 (entry (mixed a b P)) = entry (mixed a (b+1) P) := by
  rw [label_v,Koala7054.Contact.mixed,Koala7054.Contact.mixed,Function.iterate_succ_apply']
theorem Supply.tag_support (s : Supply g w t h U) (hi : i < horizon h) (hp : P ∈ layer U h i)
    (hz : z ∈ t) (ht : tailSize d = m)
    (hm : (45478+h)*headSize d + 3*h*(m+a+b) ≤ i)
    (hd : d ∈ (around (physicalPoint g w z) (entry (mixed a b P))).support) : False := by
  have hx : i < 6*p7000 := hi.trans (small_height s.hi)
  have hh : 6 ≤ 3*h := by have := s.lo;omega
  induction m generalizing a b d with
  | zero =>
    have hm' : headSize d < p7000 := by
      have h₀ := Nat.mul_le_mul_right (headSize d) (by omega : 6 ≤ 45478+h)
      omega
    exact jet_support ht rfl hm' (s.contact i hi P hp z hz a b _ (by simpa using hm)) hd
  | succ m ih =>
    have hc : m+1 < p7000 := by
      have h₀ := Nat.mul_le_mul_left (3*h) (by omega : m+1 ≤ m+1+a+b)
      have h₁ := Nat.mul_le_mul_right (m+1) hh
      omega
    unfold tailSize at ht
    by_cases hz₃ : 0 < d 3
    · have hd' := remove_support hd hz₃ (by omega)
      rw [z_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize];omega
      · simp [headSize] at hm ⊢
        rw [show m+(a+1)=m+1+a by omega];exact hm
    · have hd' := remove_support hd (by omega : 0 < d 4) (by omega)
      rw [v_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize];omega
      · simp [headSize] at hm ⊢
        rw [show m+a+(b+1)=m+1+a+b by omega];exact hm
def loadWeights (G C : ℕ) : Fin 5 → ℕ := ![G,G,G,C,C]
theorem weight_formula (G C : ℕ) (d : Fin 5 →₀ ℕ) :
    Finsupp.weight (loadWeights G C) d = G*headSize d + C*tailSize d := by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_five,loadWeights,headSize,tailSize]
  ring
theorem Supply.level_order (s : Supply g w t h U) (hi : i < horizon h) (hp : P ∈ layer U h i)
    (hz : z ∈ t) :
    WOrd (loadWeights (45478+h) (3*h)) (physicalPoint g w z) (entry P) (i+1) := by
  intro d hd
  rw [weight_formula]
  by_contra! hc
  exact s.tag_support (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end Atlas71.Physical
end
end

/- AtlasFiltration71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ ι K L : Type} [Field K] [Field L]
local notation "R" => MvPolynomial σ K
variable {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
variable {I J : Ideal (MvPolynomial σ K)}
variable (e : (Fin 3 ⊕ ι) ≃ σ) (A : ι → ℕ) (Γ : Set (σ → K))
def sections (w : σ → ℕ) (t : ℕ) : Submodule K R where
  carrier := {f | f ∈ boxSpace e K 88021 28892 A ∧ ∀ x ∈ Γ, WOrd w x f t}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => WOrd.zero _ _ _⟩
  add_mem' hf hg := ⟨Submodule.add_mem _ hf.1 hg.1,fun x hx => (hf.2 x hx).add (hg.2 x hx)⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1,fun x hx => (hf.2 x hx).smul c⟩
theorem sections_le (w : σ → ℕ) (t : ℕ) :
    sections e A Γ w t ≤ boxSpace e K 88021 28892 A := fun _ hf => hf.1
instance finite_sections [Fintype σ] [Fintype ι] (w : σ → ℕ) (t : ℕ) :
    Module.Finite K (sections e A Γ w t) := by
  have := (box_good e K 88021 28892 A).2
  exact Submodule.finiteDimensional_of_le (sections_le e A Γ w t)
def filtration (T : ℕ) (hw : ∀ i, 0 < w i) : Net K σ where
  w := w
  T := T
  V := sections e A Γ w
  initial := ⟨box_one e,fun _ _ _ _ => Nat.zero_le _⟩
  nested := fun _ _ h _ hf => ⟨hf.1,fun x hx => (hf.2 x hx).lower h⟩
  derive := fun _ _ hf i => ⟨box_partial e hf.1 i,fun x hx => (hf.2 x hx).partial i⟩
  bound := hw
theorem sample_top {x : σ → K} (hx : x ∈ Γ) (T : ℕ) (hw : ∀ i, 0 < w i) :
    (filtration e A Γ T hw).top (RingHom.ker ((aeval x : MvPolynomial σ K →ₐ[K] K))) = 0 := by
  let N := filtration e A Γ T hw
  let I := RingHom.ker ((aeval x : MvPolynomial σ K →ₐ[K] K))
  have hh : I ≠ ⊤ := by
    intro h
    have h₁ : aeval x (1 : R) = 0 := (Ideal.eq_top_iff_one I).mp h
    simp at h₁
  obtain ⟨f,hf,hn⟩ := N.attain hh
  exact Nat.eq_zero_of_not_pos fun ht => hn ((hf.2 x hx).vanish ht)
theorem sections_rank [Fintype σ] [Fintype ι] [Algebra L K] (ord : MonomialOrder σ)
    (n : ℕ) (p : Fin n → MvPolynomial σ L)
    (li : LinearIndependent L p) (hb : ∀ j, p j ∈ boxSpace e L 88021 28892 A)
    (ho : ∀ j x, x ∈ Γ → ∃ y : σ → L, algebraMap L K ∘ y = x ∧ WOrd w y (p j) t) :
    n ≤ Module.finrank K (sections e A Γ w t) := by
  let V := Submodule.span L (Set.range p)
  have hn : n = Module.finrank L V := by
    simpa [V] using (finrank_span_eq_card li).symm
  rw [hn]
  have : Module.Finite L V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  apply larger_rank K ord
  have h : V ≤ ((sections e A Γ w t).restrictScalars L).comap
      (MvPolynomial.mapAlgHom (Algebra.ofId L K)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change MvPolynomial.map (algebraMap L K) (p j) ∈ sections e A Γ w t
    refine ⟨(mem_restrictSupport_iff _).mpr
      (Set.Subset.trans (support_map_subset _ _) ((mem_restrictSupport_iff _).mp (hb j))),?_⟩
    intro x hx
    obtain ⟨y,rfl,hy⟩ := ho j x hx
    exact hy.map _
  exact fun f hf => h hf
end Atlas71.Multi
end
end
end UnitSky028

section UnitSky029
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasSchedule71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m a b : ℕ} {U : Submodule L Source2} {P : Source2}
variable {g : Decoders} {t : Finset K} {w z : K} {d : Fin 5 →₀ ℕ}
open Module
def limits : Fin 2 → ℕ := ![3611999,277199]
def marks5 (g : Decoders) (w : K) (t : Finset K) := point g w '' (t : Set K)
structure Scale (h a b : ℕ) : Prop where
  low : 980 ≤ h
  high : h ≤ 5433
  pos : 0 < b
  heavy : b < a
  cover : b*(45478+h) ≤ 3*h*a
theorem scale_first (lo : 980 ≤ h) (hi : h ≤ 5433) : Scale h 15803 1000 :=
  ⟨lo,hi,by decide,by decide,by omega⟩
theorem scale_second (lo : 1515 ≤ h) (hi : h ≤ 5433) : Scale h 404 27 :=
  ⟨by omega,hi,by decide,by decide,by omega⟩
def weights (h a b : ℕ) := loadWeights (3*h*a) (3*h*b)
theorem Scale.dominates (s : Scale h a b) (j : Fin 5) :
    b * loadWeights (45478+h) (3*h) j ≤ weights h a b j := by
  fin_cases j <;> simp [weights,loadWeights] <;> first | exact s.cover | exact (mul_comm _ _).le
theorem Scale.le (s : Scale h a b) (j : Fin 5) : 3*h*b ≤ weights h a b j := by
  fin_cases j <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ s.heavy.le
theorem Scale.positive (s : Scale h a b) (j : Fin 5) : 0 < weights h a b j := by
  have := s.pos
  have := s.low
  exact lt_of_lt_of_le (by positivity) (s.le j)
def Scale.net (s : Scale h a b) (g : Decoders) (w : K) (t : Finset K) : Net Ω (Fin 5) :=
  filtration slots limits (marks5 g w t) (b*horizon h) s.positive
theorem Scale.valid (s : Scale h a b) : (s.net g w t).Valid p7000 := by
  intro j
  have hq : horizon h ≤ p7000*(3*h) := by
    have := s.low
    unfold horizon
    change _ ≤ 2130706433*(3*h)
    omega
  refine le_trans ?_ (Nat.mul_le_mul_left p7000 (s.le j))
  change b*horizon h ≤ _
  rw [mul_comm b,mul_assoc p7000 _ b |>.symm]
  exact Nat.mul_le_mul_right b hq
theorem Scale.sample (s : Scale h a b) (hz : z ∈ t) :
    (s.net g w t).top (RingHom.ker (aeval (R:=Ω) (point g w z))) = 0 :=
  sample_top slots limits (marks5 g w t) ⟨z,hz,rfl⟩ (b*horizon h) s.positive
theorem Supply.rank_at (s : Supply g w t h U) (r : Scale h a b)
    (hi : i < horizon h) :
    drop U h i ≤ finrank Ω ((r.net g w t).V (b*(i+1))) := by
  obtain ⟨p,hp,li⟩ := choose_layer (U:=U) hi
  refine sections_rank slots limits (marks5 g w t) MonomialOrder.lex _ (entry ∘ p)
    (entry_independent li) (fun j => entry_box (hp j)) ?_
  rintro j _ ⟨z,hz,rfl⟩
  exact ⟨physicalPoint g w z,rfl,(s.level_order hi (hp j) hz).raise b r.dominates⟩
end Atlas71.Physical
end
end

/- AtlasFrames71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m a b : ℕ} {U : Submodule L Source2} {P : Source2}
variable {g : Decoders} {t : Finset K} {w z : K} {d : Fin 5 →₀ ℕ}
open Module
def threeSlots : (Fin 3 ⊕ Fin 0) ≃ Fin 3 := finSumFinEquiv
def fourSlots : (Fin 3 ⊕ Fin 1) ≃ Fin 4 := finSumFinEquiv
def orderBoth : (Fin 0 ⊕ Fin 2) ≃ Fin 2 := finSumFinEquiv
def orderT : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := finSumFinEquiv
def orderS : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := orderT.trans (Equiv.swap 0 1)
theorem alignBoth : Aligned slots threeSlots slots orderBoth :=
  ⟨by intro j;fin_cases j <;> rfl,fun j => Fin.elim0 j,by intro j;fin_cases j <;> rfl⟩
theorem alignT : Aligned slots fourSlots slotsT orderT :=
  ⟨by intro j;fin_cases j <;> rfl,by intro j;fin_cases j;rfl,by intro j;fin_cases j;rfl⟩
theorem alignS : Aligned slots fourSlots slotsS orderS :=
  ⟨by intro j;fin_cases j <;> rfl,by intro j;fin_cases j;rfl,by intro j;fin_cases j;rfl⟩
abbrev full (r : Scale h a b) (g : Decoders) (w : K) (t : Finset K) (i : ℕ) :=
  sections slots limits (marks5 g w t) (weights h a b) (b*(i+1))
theorem Supply.bound_at (s : Supply g w t h U) (r : Scale h a b) (hi : i < horizon h) :
    levelRank U h i ≤ 6 * (finrank Ω (full r g w t i):ℚ) /
      (92151602049024 * ∏ j, ((limits j:ℚ)+1)) := by
  have hx : (92151602049024 * ∏ j, ((limits j:ℚ)+1)) = (denominator:ℚ) := by
    norm_num [limits,Fin.prod_univ_two,denominator]
  rw [hx,levelRank]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.rank_at r hi)) (by norm_num)
theorem Supply.five (s : Supply g w t h U) (r : Scale h a b) (hi : i < horizon h)
    (hr : 0 < levelRank U h i) :
    ∃ d, LayerData slots limits (full r g w t i) 5 (levelRank U h i) d := by
  have hv := s.bound_at r hi
  refine data_exists MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) ?_ hv
  intro hz
  rw [hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hv
  exact not_lt_of_ge hv hr
theorem Supply.three (s : Supply g w t h U) (r : Scale h a b) (hi : i < horizon h)
    (hr : 0 < levelRank U h i) :
    ∃ d, LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (full r g w t i)) 3 (levelRank U h i) d :=
  alignBoth.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (s.bound_at r hi)
theorem Supply.fourS (s : Supply g w t h U) (r : Scale h a b) (hi : i < horizon h)
    (hr : 0 < levelRank U h i) :
    ∃ d, LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (full r g w t i)) 4 (levelRank U h i) d :=
  alignS.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (s.bound_at r hi)
theorem Supply.fourT (s : Supply g w t h U) (r : Scale h a b) (hi : i < horizon h)
    (hr : 0 < levelRank U h i) :
    ∃ d, LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (full r g w t i)) 4 (levelRank U h i) d :=
  alignT.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (s.bound_at r hi)
end Atlas71.Physical
end
end

/- AtlasPay71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable [Finite τ] {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable {D : Submodule F (MvPolynomial τ F)} {S : List (Ideal (MvPolynomial τ F))} [Infinite F]
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)} {m : ι → ℕ} {v : ι → ℚ}
theorem Probe.prime (P : Probe N π J n b) : J.IsPrime := P.center ▸ P.T.prime
theorem Probe.squared (P : Probe N π J (n+2) b) (hd : dim J = n)
    (hS : Removed (discount (enlarge (liftSystem F π (N.V t))) x) n S)
    (ht : t ≤ N.T) (hf : f ≠ 0) (he : π f = x*y) :
    ((t - N.top (J.comap π) - van N (J.comap π) f : ℕ) : ℚ)^2 ≤
      (S.map (P.T.mass n)).sum := by
  let l := t - N.top (J.comap π) - van N (J.comap π) f
  have ho := P.removed t ht x y f he hf
  by_cases hl : 0 < l
  · have h := hS.localTest P.T (by rw [P.center,hd])
      (by rw [P.center]; exact Ideal.span_le.mpr fun g hg => P.vanish _ _ (ho g hg) hl) l ho
    rwa [P.initial,mul_one] at h
  · change ((l : ℚ)^2) ≤ _
    rw [Nat.eq_zero_of_not_pos hl,Nat.cast_zero,zero_pow (by decide)]
    apply List.sum_nonneg
    intro q hq
    obtain ⟨Q,hh,rfl⟩ := List.mem_map.mp hq
    exact P.T.nonneg (hS.has Q hh).2.2.le
theorem paid_squares
    (hD : Good D) (hd : ∀ i ∈ U, dim (J' i) = n)
    (hj : Set.InjOn J' U)
    (P : ∀ i, Probe N π (J' i) (n+2) (m i))
    (hw : ∀ i ∈ U, 0 ≤ v i) (hm : ∀ i ∈ U, v i * m i ≤ deg (J' i) D)
    (hS : Removed (discount (enlarge (liftSystem F π (N.V t))) x) n S)
    (ht : t ≤ N.T) (hf : f ≠ 0) (he : π f = x*y) :
    (∑ i ∈ U, v i * ((t - N.top ((J' i).comap π) - van N ((J' i).comap π) f : ℕ) : ℚ)^2) ≤
      fee D S := by
  refine collect (T:=fun i => (P i).T) (v:=v) (n:=n) hD
    (fun Q hQ => ⟨(hS.has Q hQ).1,(hS.has Q hQ).2.2⟩) ?_ ?_ ?_ ?_
  · intro i hi;rw [(P i).center,hd i hi]
  · intro i hi j hk he
    change (P i).T.center = (P j).T.center at he
    rw [(P i).center,(P j).center] at he
    exact hj hi hk he
  · intro i hi
    rw [(P i).center]
    have hb := (P i).bound
    rw [hd i hi] at hb
    exact (mul_le_mul_of_nonneg_left hb (hw i hi)).trans (hm i hi)
  · exact fun i hi => mul_le_mul_of_nonneg_left
      ((P i).squared (hd i hi) hS ht hf he) (hw i hi)
end Atlas71.Multi
end
end

/- AtlasCascade71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K ι : Type} [Field K] [Finite σ] [Infinite K]
local notation "A" => MvPolynomial σ K
variable {I J P : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)}
variable {n m r j t : ℕ} {S : List (Ideal (MvPolynomial σ K))}
variable {U : Finset ι} {T : ι → JetTest σ K}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
def spreadCost (U : Finset ι) (T : ι → JetTest σ K) (v : ℕ → ι → ℚ) (j : ℕ) (P : Ideal A) :=
  ∑ i ∈ U, v j i * (T i).mass j P
structure Cascade (D : Submodule K A) (U : Finset ι) (T : ι → JetTest σ K)
    (v : ℕ → ι → ℚ) (n : ℕ) : Prop where
  good : Good D
  nonneg : ∀ j ≤ n, ∀ i ∈ U, 0 ≤ v j i
  nested : ∀ i ∈ U, ∀ k ∈ U, (T i).center ≤ (T k).center → i = k
  single : ∀ i ∈ U, let j := dim (T i).center
    v j i * (T i).mass j (T i).center ≤ deg (T i).center D
  choose : ∀ j < n, ∀ P : Ideal A, P.IsPrime → dim P = j+1 → (∃ i ∈ U, P < (T i).center) →
    ∃ x ∈ D, x ∉ P ∧ ∀ i ∈ U, P < (T i).center →
      ∃ t : ℕ, (T i).order x t ∧ v (j+1) i ≤ v j i * t
omit [Infinite K] in
theorem Cascade.list (_h : Cascade D U T v n)
    (hS : ∀ Q ∈ S, Q.IsPrime ∧ dim Q = j) (_hj : j ≤ n)
    (h₀ : ∀ Q : Ideal A, Q.IsPrime → dim Q = j → spreadCost U T v j Q ≤ deg Q D) :
    (∑ i ∈ U, v j i * (S.map ((T i).mass j)).sum) ≤ fee D S :=
  list_bound (g:=fun P => deg P D) (m:=fun i => (T i).mass j) fun Q hQ =>
    h₀ Q (hS Q hQ).1 (hS Q hQ).2
theorem Cascade.bound (h : Cascade D U T v n) (hj : j ≤ n)
    (hp : P.IsPrime) (hd : dim P = j) : spreadCost U T v j P ≤ deg P D := by
  induction j generalizing P
  all_goals
    by_cases hx : ∃ i ∈ U, (T i).center = P
    · obtain ⟨i,hi,rfl⟩ := hx
      rw [spreadCost,sum_eq_single_of_mem i hi]
      · simpa [hd] using h.single i hi
      intro k hk hn
      have he : ¬ (T i).center ≤ (T k).center := fun ht => hn (h.nested i hi k hk ht).symm
      rw [(T k).away he,mul_zero]
    by_cases hi : ∃ i ∈ U, P < (T i).center
    rotate_left
    · rw [spreadCost,sum_eq_zero]
      · exact deg_nonneg h.good _
      intro i hu
      have he : ¬ P ≤ (T i).center := by
        intro hl
        rcases hl.eq_or_lt with he|he
        · exact hx ⟨i,hu,he.symm⟩
        exact hi ⟨i,hu,he⟩
      rw [(T i).away he,mul_zero]
  next =>
    obtain ⟨i,_,hi⟩ := hi
    have := dim_strict hp hi (T i).prime.ne_top
    omega
  next j ih =>
    obtain ⟨x,hx',hx₀,hs⟩ := h.choose j hj P hp hd hi
    obtain ⟨S,hS⟩ := proper_cut hp hx₀ hd
    have hu := hS.globals (List.replicate j D) D (ProperList.replicate h.good j)
      (by simp) h.good hx'
    rw [← fee_eq (fun Q hQ => (hS.has Q hQ).2.2.2)] at hu
    have hh : fee D S ≤ deg P D := by rw [deg,hd,List.replicate_succ];exact hu
    have hc := h.list (S:=S) (fun Q hQ => ⟨(hS.has Q hQ).1,(hS.has Q hQ).2.2.2⟩)
      (by omega) (fun Q hQ hQ' => ih (by omega) hQ hQ')
    apply le_trans _ (hc.trans hh)
    apply sum_le_sum
    intro i hU
    by_cases he : P ≤ (T i).center
    · obtain ⟨t,ht,hv⟩ := hs i hU (lt_of_le_of_ne he (fun h => hx ⟨i,hU,h.symm⟩))
      calc
        _ ≤ v j i * t * (T i).mass (j+1) P :=
          mul_le_mul_of_nonneg_right hv ((T i).nonneg hd.le)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hS.germs _ _ ht) (h.nonneg _ (by omega) i hU)
    rw [(T i).away he,mul_zero]
    apply mul_nonneg (h.nonneg _ (by omega) i hU)
    apply List.sum_nonneg
    intro q hq
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hq
    exact (T i).nonneg (hS.has Q hQ).2.2.2.le
end Atlas71.Multi
end
end

/- AtlasFlow71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K ι : Type} [Field K] [Finite σ] [Infinite K]
local notation "A" => MvPolynomial σ K
variable {I J P : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)}
variable {n m r j t : ℕ} {S : List (Ideal (MvPolynomial σ K))}
variable {U : Finset ι} {T : ι → JetTest σ K}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
def reserve (b : ℕ → ℚ) : ℕ → (ℕ → ℕ) → ℚ
| 0, _ => 0
| n+1, d => b n * ((d 0 : ℚ) - (d 1 : ℚ)) + reserve b n (fun i => d (i+1))
structure Flow (D E : Submodule K A) (U : Finset ι) (T : ι → JetTest σ K)
    (v : ℕ → ι → ℚ) (c b : ℕ → ℚ) (n : ℕ) : Prop extends Cascade D U T v n where
  sub : E ≤ D
  scale : ∀ j ≤ n, 0 ≤ c j
  price : ∀ j < n, 0 ≤ b j
  through : ∀ i ∈ U, ∀ x ∈ E, x ∈ (T i).center
  level : ∀ j < n, ∀ i ∈ U, dim (T i).center ≤ j →
    ∃ t : ℕ, (∀ x ∈ E, (T i).order x t) ∧ c (j+1) * v (j+1) i ≤ c j * v j i * t
  incident : ∀ j < n, ∀ P : Ideal A, P.IsPrime → dim P = j → hull E ≤ P →
    (∃ i ∈ U, P ≤ (T i).center) → c j ≤ b j
theorem Flow.fee_le (h : Flow D E U T v c b n) (hj : j < n)
    (hs : ∀ P ∈ S, P.IsPrime ∧ dim P = j ∧ hull E ≤ P) :
    (∑ i ∈ U, c j * v j i * (S.map ((T i).mass j)).sum) ≤ b j * fee D S := by
  have he : b j * fee D S = (S.map (fun P => b j * deg P D)).sum := by
    simp [fee,List.sum_map_mul_left]
  rw [he]
  apply list_bound (m:=fun i => (T i).mass j)
  intro P hP
  obtain ⟨hp,hd,hx⟩ := hs P hP
  by_cases hi : ∃ i ∈ U, P ≤ (T i).center
  · have hu := h.toCascade.bound hj.le hp hd
    have hl := h.incident _ hj P hp hd hx hi
    calc
      _ = c j * spreadCost U T v j P := by simp only [spreadCost,mul_sum,mul_assoc]
      _ ≤ c j * deg P D := mul_le_mul_of_nonneg_left hu (h.scale j hj.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (deg_nonneg h.good _)
  rw [sum_eq_zero]
  · exact mul_nonneg (h.price j hj) (deg_nonneg h.good _)
  intro i hi'
  rw [(T i).away (fun h => hi ⟨i,hi',h⟩),mul_zero]
theorem Flow.zero (h : Flow D E U T v c b n) (p : Stage D E I j d)
    (i : ι) (hi : i ∈ U) (hd : j ≤ dim (T i).center) : (T i).mass j I = 0 := by
  obtain ⟨x,hx,hn⟩ := p.free
  exact hn.mass_zero _ (h.through i hi _ hx) p.dim_le hd
theorem Flow.piece (h : Flow D E U T v c b n) (p : Stage D E I (j+1) d)
    (hj : j < n) (s : OrbitStep D E I J j S) (i : ι) (hi : i ∈ U) :
    c (j+1) * v (j+1) i * (T i).mass (j+1) I ≤
    c j * v j i * (S.map ((T i).mass j)).sum + c j * v j i * (T i).mass j J := by
  have hv := mul_nonneg (h.scale j hj.le) (h.nonneg j hj.le i hi)
  rw [← mul_add]
  rcases lt_or_ge j (dim (T i).center) with hd|hd
  · rw [h.zero p i hi hd,mul_zero]
    apply mul_nonneg hv
    refine add_nonneg (List.sum_nonneg ?_) ((T i).nonneg s.dim_le)
    intro q hq
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hq
    exact (T i).nonneg (s.has Q hQ).2.2.2.le
  obtain ⟨t,ht,hv'⟩ := h.level j hj i hi hd
  apply le_trans (mul_le_mul_of_nonneg_right hv' ((T i).nonneg p.dim_le))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.germs _ _ ht) hv
theorem Flow.bound (h : Flow D E U T v c b n) (p : Stage D E I j d) (hj : j ≤ n) :
    c j * spreadCost U T v j I ≤ reserve b j d := by
  induction j generalizing I d with
  | zero =>
    rw [spreadCost,sum_eq_zero,mul_zero,reserve]
    intro i hi;rw [h.zero p i hi (Nat.zero_le _),mul_zero]
  | succ j ih =>
    obtain ⟨J,S,hs,p'⟩ := p.next
    have h₁ := h.fee_le (S:=S) hj (fun P hP =>
      ⟨(hs.has _ hP).1,(hs.has _ hP).2.2.2,(hs.has _ hP).2.2.1⟩)
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (p.budget hs h.sub) (h.price _ hj))
    have h₃ := ih p' (by omega)
    have hu := sum_le_sum (h.piece p hj hs)
    rw [sum_add_distrib] at hu
    rw [reserve]
    simp only [spreadCost,mul_sum,← mul_assoc] at h₃ ⊢
    exact hu.trans (add_le_add h₂ h₃)
end Atlas71.Multi
end
end

/- AtlasStream71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K ι : Type} [Field K] [Finite σ] [Infinite K]
local notation "A" => MvPolynomial σ K
variable {I J P : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)}
variable {n m r j t : ℕ} {S : List (Ideal (MvPolynomial σ K))}
variable {U : Finset ι} {T : ι → JetTest σ K}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ}
def stream (b : ℕ → ℚ) : ℕ → (ℕ → ℚ) → ℚ
| 0, _ => 0
| n+1, d => b n * (d 0 - d 1) + stream b n (fun i => d (i+1))
theorem reserve_div (b : ℕ → ℚ) (n : ℕ) (d : ℕ → ℕ) (w : ℚ) :
    reserve b n d / w = stream b n (fun i => (d i:ℚ) / w) := by
  induction n generalizing d with
  | zero => rw [reserve,stream,zero_div]
  | succ n ih =>
    rw [reserve,stream,add_div,ih,mul_div_assoc,sub_div]
def scaledCash (n : ℕ) (Λ W : ℚ) (v : ℕ → ι → ℚ) (j : ℕ) (i : ι) :=
  v j i * W / Λ^(n-j)
theorem scaled_transfer (hΛ : 0 < Λ) (hW : 0 ≤ W)
    (hj : j < n) {a z : ℚ} {i : ι}
    (hc : z * v (j+1) i ≤ a * v j i * (t/Λ)) :
    z * scaledCash n Λ W v (j+1) i ≤ a * scaledCash n Λ W v j i * t := by
  rw [scaledCash,scaledCash,show n-j = (n-(j+1))+1 by omega,pow_succ]
  have ht := mul_le_mul_of_nonneg_right hc (div_nonneg hW (pow_pos hΛ (n-(j+1))).le)
  convert ht using 1 <;> ring
theorem Flow.stream_cost (h : Flow D E U T (scaledCash n Λ (d 0) v) c b n)
    (p : Stage D E ⊥ n d) (hc : c n = 1) (ht : ∀ i ∈ U, (T i).mass n ⊥ = 1) :
    ∑ i ∈ U, v n i ≤ stream b n (ratio d) := by
  have hh := h.bound p le_rfl
  rw [hc,one_mul,spreadCost] at hh
  simp only [scaledCash,Nat.sub_self,pow_zero,div_one] at hh
  unfold ratio
  rw [← reserve_div]
  apply (le_div_iff₀ (by exact_mod_cast p.positive 0 (Nat.zero_le _))).mpr
  rw [sum_mul]
  apply le_trans _ hh
  apply sum_le_sum
  intro i hi
  rw [ht _ hi,mul_one]
end Atlas71.Multi
end
end

/- AtlasClip71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable [Finite τ] {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
def Net.clip (N : Net K σ) (c : ℕ) (hc : 0 < c) : Net K σ where
  T := 0
  w i := min (N.w i) c
  V _ := ⊤
  initial := Submodule.mem_top
  nested := fun _ _ _ => le_rfl
  derive := fun _ _ _ _ => Submodule.mem_top
  bound := fun i => lt_min (N.bound i) hc
theorem Net.clipped (N : Net K σ) (hc : 0 < c) (hf : f ≠ 0) :
    min (van N I f) c ≤ van (N.clip c hc) I f := by
  by_cases hi : I.IsPrime
  case neg => simp [van,hi]
  rw [van_eq _ hi,van_eq _ hi,orderAt_iff hf]
  intro d hd
  have hh := ((orderAt_iff (δ:=geomPoint I) (w:=N.w) hf).mp le_rfl) _ hd
  by_cases h : ∃ i ∈ d.support, c ≤ N.w i
  · obtain ⟨i,hi,he⟩ := h
    refine (min_le_right _ _).trans ?_
    rw [Finsupp.weight_eq_sum]
    refine le_trans ?_ (single_le_sum (f:=fun j => d j • (N.clip c hc).w j)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
    rw [smul_eq_mul,show (N.clip c hc).w i = c from min_eq_right he]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  push Not at h
  have he : Finsupp.weight (N.clip c hc).w d = Finsupp.weight N.w d := by
    simp only [Finsupp.weight_apply,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (N.clip c hc).w i = N.w i from min_eq_left (h _ hi).le]
  rw [he]
  exact (min_le_left _ _).trans hh
theorem probe_one [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hπ : Restriction π) (hj : J.IsPrime) (ha : N.Valid p)
    (hf : f ∈ J.comap π) {i : σ} (hi : pderiv i f ∉ J.comap π)
    (hb : ∀ j, N.w j ≤ c) (hd : dim (J.comap π) + 2 = Fintype.card σ)
    (hn : dim J+r = dim (J.comap π)) (hn' : Fintype.card σ = n+r) :
    Nonempty (Probe N π J n (N.w i * c)) := by
  have he : (univ.erase i).card = Fintype.card σ - 1 := by simp
  refine get_probe (u:=univ.erase i) hπ hj ha ?_ (fun j _ => hb j) (by omega) hn hn' ?_
  · letI := hj.comap π
    apply solves_one (f:=f) N.bound
    · rwa [ker_geomPoint]
    · rwa [ker_geomPoint]
  · rw [normalProduct_erase _ (mem_univ i),show normalProduct N.w univ = 1 by
      simp [normalProduct],one_mul,show (univ.erase i).card - dim (J.comap π) = 1 by omega,pow_one]
theorem probe_two [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hπ : Restriction π) (hj : J.IsPrime) (ha : N.Valid p)
    (hf : f ∈ J.comap π) (hg : g ∈ J.comap π) {i j : σ} (hij : i ≠ j)
    (hi : pderiv i f * pderiv j g - pderiv j f * pderiv i g ∉ J.comap π)
    (hb : ∀ j, N.w j ≤ c) (hd : dim (J.comap π) + 2 + b = Fintype.card σ)
    (hn : dim J+r = dim (J.comap π)) (hn' : Fintype.card σ = n+r) :
    Nonempty (Probe N π J n (N.w i * N.w j * c^b)) := by
  have hm : j ∈ (univ.erase i) := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have he : ((univ.erase i).erase j).card = Fintype.card σ - 1 - 1 := by
    rw [card_erase_of_mem hm,card_erase_of_mem (mem_univ _),card_univ]
  refine get_probe (u:=(univ.erase i).erase j) hπ hj ha ?_ (fun k _ => hb k) (by omega) hn hn' ?_
  · letI := hj.comap π
    apply solves_two (f:=f) (g:=g) N.bound _ _ hij
    all_goals rwa [ker_geomPoint]
  · rw [normalProduct_erase _ hm,normalProduct_erase _ (mem_univ i),
      show normalProduct N.w univ = 1 by simp [normalProduct],one_mul,
      show ((univ.erase i).erase j).card - dim (J.comap π) = b by omega]
end Atlas71.Multi
end
end

/- AtlasCopies71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ k ι : Type} [Field k] [Finite σ]
local notation "R" => MvPolynomial σ k
variable {I P : Ideal (MvPolynomial σ k)}
variable {D : Submodule k (MvPolynomial σ k)}
variable {n : ℕ} {S : List (Ideal (MvPolynomial σ k))}
variable {U : Finset ι} {T : ι → JetTest σ k}
variable {v b : ι → ℚ} {g : Ideal (MvPolynomial σ k) → ℚ}
variable [Infinite k] {J : ι → Ideal (MvPolynomial σ k)} {x y : MvPolynomial σ k}
variable {E : Submodule k (MvPolynomial σ k)}
def copies (S : List (Ideal R)) (P : Ideal R) :=
  (S.map (fun Q => if Q = P then (1:ℚ) else 0)).sum
theorem copies_nonneg (S : List (Ideal R)) (P : Ideal R) : 0 ≤ copies S P := by
  induction S with
  | nil => simp [copies]
  | cons Q S ih =>
    simp only [copies,List.map_cons,List.sum_cons] at *
    exact add_nonneg (by split <;> norm_num) ih
theorem copies_tally (T : JetTest σ k) (hd : dim T.center = n)
    (hs : ∀ P ∈ S, P.IsPrime ∧ dim P = n) :
    (S.map (T.mass n)).sum = copies S T.center * T.mass n T.center := by
  induction S with
  | nil => simp [copies]
  | cons Q S ih =>
    have ht := hs Q (by simp)
    have hq : T.mass n Q = (if Q = T.center then (1:ℚ) else 0) * T.mass n T.center := by
      split
      · next he => rw [he,one_mul]
      next he =>
        rw [zero_mul];exact T.away fun h => he
          (prime_eq_of_dim ht.1 T.prime.ne_top h (by rw [hd,ht.2]))
    rw [List.map_cons,List.sum_cons,ih (fun P hp => hs _ (by simp [hp])),hq]
    simp [copies,add_mul]
theorem Joint.tally (H : Joint I n S) (T : JetTest σ k) (hd : dim T.center = n) :
    T.mass n I ≤ copies S T.center * T.mass n T.center :=
  (H.germs T).trans_eq (copies_tally T hd fun P hP => ⟨(H.has P hP).1,(H.has P hP).2.2⟩)
theorem copies_collect (hD : Good D)
    (hinj : Set.InjOn J U) :
    (∑ i ∈ U, copies S (J i) * deg (J i) D) ≤ fee D S := by
  induction S with
  | nil => simp [copies,fee]
  | cons P S ih =>
    have h : (∑ i ∈ U, (if P = J i then (1:ℚ) else 0) * deg (J i) D) ≤ deg P D := by
      by_cases he : ∃ i ∈ U, P = J i
      · obtain ⟨i,hi,rfl⟩ := he
        rw [sum_eq_single_of_mem i hi]
        · simp
        intro j hj hne
        rw [if_neg (fun he => hne (hinj hj hi he.symm)),zero_mul]
      push Not at he
      rw [sum_eq_zero fun i hi => by rw [if_neg (he i hi),zero_mul]]
      exact deg_nonneg hD _
    simp only [copies,fee,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at *
    exact add_le_add h ih
theorem Joint.total (H : Joint I n S) (hD : Good D) :
    fee D S ≤ mixed I (List.replicate n D) := by
  rw [fee_eq (n:=n) (fun P hp => (H.has P hp).2.2),mixed_list,mixed]
  exact Int.cast_le.mpr (H.budget _ (ProperList.replicate hD n) (by simp))
def pairIdeal (x y : R) := Ideal.span {x} ⊔ Ideal.span {y}
theorem pair_total (hD : Good D) (hE : Good E)
    (hd : dim (⊥ : Ideal R) ≤ n+2) (hx : x ≠ 0) (hy : NZ (Ideal.span {x}) y)
    (hx' : x ∈ E) (hy' : y ∈ E) :
    ∃ S, Joint (pairIdeal x y) n S ∧
      fee D S ≤ mixed ⊥ (E :: E :: List.replicate n D) := by
  have h₁ := (NZ.bot hx).cut_dim hd
  rw [bot_sup_eq] at h₁
  obtain ⟨S,hs⟩ := weighted_cycle _ (hy.cut_dim h₁)
  refine ⟨S,hs,(hs.total hD).trans ?_⟩
  have hl := ProperList.replicate hD n
  refine (hy.mixed_cut hl (by simpa using h₁) hE hy').trans ?_
  have hf := (NZ.bot hx).mixed_cut (hl.cons hE) (by simpa using hd) hE hx'
  rwa [bot_sup_eq] at hf
theorem Joint.pair_local (H : Joint (pairIdeal x y) n S)
    (hd : dim (⊥ : Ideal R) ≤ n+2) (hx : x ≠ 0) (hy : NZ (Ideal.span {x}) y)
    (T : JetTest σ k) (ht : dim T.center = n) (hi : T.mass (n+2) ⊥ = 1)
    {a b : ℕ} (ha : T.order x a) (hb : T.order y b) :
    (a:ℚ)*b ≤ copies S T.center * T.mass n T.center := by
  have h₁ := (NZ.bot hx).cut_dim hd
  have hu := T.cut_mass ha hd h₁
  rw [bot_sup_eq] at h₁ hu
  rw [hi,mul_one] at hu
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
    ((T.cut_mass hb h₁ (hy.cut_dim h₁)).trans (H.tally T ht))
end Atlas71.Multi
end
end

/- AtlasLight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable [Finite τ] {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Infinite F] {S : List (Ideal (MvPolynomial τ F))} {i : σ}
theorem Probe.pair (P : Probe N π J (n+2) b)
    (hp : Restriction π) (hd : dim J = n) (hd' : dim (⊥ : Ideal B) ≤ n+2)
    (H : Joint (pairIdeal (π f) (π (pderiv i f))) n S)
    (hf : f ≠ 0) (hi : pderiv i f ≠ 0) (hy : NZ (Ideal.span {π f}) (π (pderiv i f))) :
    (van N (J.comap π) f:ℚ) * ((van N (J.comap π) f - N.w i : ℕ):ℚ) ≤
      copies S J * b := by
  have h₁ := (map_ne_zero_iff π hp.1).mpr hf
  have ht := H.pair_local hd' h₁ hy P.T (by rw [P.center,hd]) P.initial
    (P.direct _ hf) (P.direct _ hi)
  rw [P.center] at ht
  have hm := P.bound
  rw [hd] at hm
  have hv := van_partial N ((P.center ▸ P.T.prime : J.IsPrime).comap π) hf hi
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) (Nat.cast_nonneg _)).trans
    (ht.trans (mul_le_mul_of_nonneg_left hm (copies_nonneg _ _)))
theorem light_pair (p : ℕ) [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hp : Restriction π) (hj : J.IsPrime) (hd : dim J = n) (hd' : dim (⊥ : Ideal B) ≤ n+2)
    (H : Joint (pairIdeal (π f) (π (pderiv i f))) n S)
    (hf : f ≠ 0) (hi : pderiv i f ≠ 0) (hy : NZ (Ideal.span {π f}) (π (pderiv i f)))
    (hg : g ∈ J.comap π) {j : σ} (hjg : pderiv j g ∉ J.comap π) (he : N.w j = N.w i)
    (hc : dim (J.comap π)+2 = Fintype.card σ)
    (hn : dim J+r = dim (J.comap π)) :
    (van N (J.comap π) f:ℚ) - N.w i ≤ copies S J * N.w i := by
  let a := van N (J.comap π) f
  by_cases ha : 0 < a
  case neg =>
    change (a:ℚ) - _ ≤ _
    rw [Nat.eq_zero_of_not_pos ha,Nat.cast_zero]
    exact (sub_nonpos.mpr (Nat.cast_nonneg _)).trans (mul_nonneg (copies_nonneg _ _) (Nat.cast_nonneg _))
  let N' := N.clip a ha
  obtain ⟨P⟩ := probe_one (p:=p) (n:=n+2) (N:=N') (c:=a) hp hj
    (fun _ => Nat.zero_le _) hg hjg (fun k => min_le_right _ _) hc hn (by omega)
  have h := P.pair hp hd hd' H hf hi hy
  have hx : a ≤ van N' (J.comap π) f := by
    have hh := N.clipped (I:=J.comap π) ha hf
    exact (min_eq_right (le_refl a)).symm.le.trans hh
  have hw : N'.w i ≤ N.w i := min_le_left _ _
  have h' : a - N.w i ≤ van N' (J.comap π) f - N'.w i := by omega
  have hk : N'.w j ≤ N.w i := (min_le_left _ _).trans_eq he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ha : (0:ℚ) < a)
  have hh : (a:ℚ) - N.w i ≤ ((a - N.w i:ℕ):ℚ) := by
    rw [sub_le_iff_le_add];exact_mod_cast (show a ≤ a - N.w i + N.w i by omega)
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
    ((mul_le_mul (Nat.cast_le.mpr hx) (Nat.cast_le.mpr h') (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)).trans (h.trans ?_))
  rw [Nat.cast_mul]
  change _ ≤ (a:ℚ) * _
  rw [mul_comm (a:ℚ),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)) (copies_nonneg _ _)
end Atlas71.Multi
end
end

/- AtlasIncident71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι K : Type} [Field K] [Fintype τ] [Fintype ι]
variable (e : (τ ⊕ ι) ≃ σ)
variable {A : ι → ℕ} {F : Set (σ →₀ ℕ)} {H : Set (τ →₀ ℕ)}
variable {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ (Param K ι)
local notation "π" => generic e K
variable {J : Ideal (MvPolynomial τ (Param K ι))} {g : MvPolynomial σ K} {i : σ}
theorem incident_independent (hj : J ≠ ⊤) (hf : π f ∈ J) :
    independent e (Ideal.span {f}) := by
  unfold independent
  apply bot_unique
  intro a ha
  have hinc : Ideal.span {f} ≤ J.comap π :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show f ∈ J.comap π from hf))
  have hx : aeval (R:=K) (seedPoly e K) a ∈ J.comap π :=
    hinc (show aeval (R:=K) (seedPoly e K) a ∈ Ideal.span {f} from ha)
  rw [Ideal.mem_comap] at hx
  have he : π (aeval (R:=K) (seedPoly e K) a) =
      C (σ:=τ) (coeffMap K ι a) := by
    change MvPolynomial.map (coeffMap K ι).toRingHom (splitEquiv e K
      (aeval (R:=K) (seedPoly e K) a)) = _
    rw [split_coeff,map_C] <;> rfl
  rw [he] at hx
  apply Ideal.mem_bot.mpr
  by_contra hh
  have hn := (map_ne_zero_iff (coeffMap K ι) (IsFractionRing.injective _ _)).mpr hh
  exact hj (Ideal.eq_top_of_isUnit_mem _ hx ((isUnit_iff_ne_zero.mpr hn).map C))
theorem incident_prime (hp : Prime f) (hj : J ≠ ⊤) (hf : π f ∈ J) :
    (Ideal.span {π f}).IsPrime ∧ (Ideal.span {π f}).comap π = Ideal.span {f} := by
  have h := generic_prime e (Ideal.isPrime_span_singleton_of_prime hp)
    (incident_independent e hj hf)
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h
theorem incident_dvd (hp : Prime f) (hj : J ≠ ⊤) (hf : π f ∈ J) (h : π f ∣ π g) :
    f ∣ g := by
  rw [← Ideal.mem_span_singleton,← (incident_prime e hp hj hf).2,Ideal.mem_comap,
    Ideal.mem_span_singleton]
  exact h
theorem incident_nz (hp : Prime f) (hj : J ≠ ⊤) (hf : π f ∈ J) (hi : pderiv i f ≠ 0) :
    NZ (Ideal.span {π f}) (π (pderiv i f)) := by
  intro a ha
  refine ((incident_prime e hp hj hf).1.mem_or_mem ha).resolve_left ?_
  intro he
  have h := incident_dvd e hp hj hf (Ideal.mem_span_singleton.mp he)
  exact (partial_smaller hi).not_ge (totalDegree_le_of_dvd_of_isDomain h hi)
theorem change_enlarged (F : Type) [Field F] [Algebra K F] {π' : A →ₐ[K] MvPolynomial τ F}
    (hf : f ∈ V) : π' f ∈ enlarge (liftSystem F π' V) := by
  have h := enlarged (change_mem F π' hf) (e:=0) (by simp)
  simpa using h
theorem incident_factor (hv : V ≠ ⊥) (hp : Prime f) (hj : J ≠ ⊤) (hf : π f ∈ J)
    (hi : ∀ g ∈ enlarge (liftSystem (Param K ι) π V), π f ∣ g) :
    ∃ g ∈ V, g ≠ 0 ∧ f ∣ g := by
  obtain ⟨g,hg,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  exact ⟨g,hg,hn,incident_dvd e hp hj hf (hi _ (change_enlarged _ hg))⟩
end Atlas71.Multi
end
end

/- AtlasRoute71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
def panel (N : Net K σ) (π : A →ₐ[K] B) (t : ℕ) := enlarge (liftSystem F π (N.V t))
def height (N : Net K σ) (π : A →ₐ[K] B) (Λ : ℚ) (P : Ideal B) : ℚ :=
  (N.top (P.comap π):ℚ) / Λ
structure Route (N : Net K σ) (π : A →ₐ[K] B) (U : Finset ι) (T : ι → JetTest τ F)
    (D : Submodule F B) (Λ W : ℚ) (n : ℕ) (z : ι → ℚ) (low : ι → ℕ → ℚ) : Prop where
  unit : 0 < Λ
  vol : 0 < W
  good : Good D
  cap : ∀ j ≤ N.T, panel N π j ≤ D
  nested : ∀ i ∈ U, ∀ k ∈ U, (T i).center ≤ (T k).center → i = k
  initial : ∀ i ∈ U, (T i).mass n ⊥ = 1
  ceiling : ∀ i ∈ U, height N π Λ (T i).center ≤ z i
  depth : ∀ i ∈ U, ∀ P : Ideal B, P.IsPrime → P < (T i).center → dim P ≤ n →
    low i (dim P) ≤ height N π Λ P
  order : ∀ i ∈ U, ∀ t ≤ N.T, ∀ x ∈ panel N π t, (T i).order x (t-N.top ((T i).center.comap π))
  vanish : ∀ i ∈ U, ∀ t ≤ N.T, z i < (t:ℚ)/Λ → ∀ x ∈ panel N π t, x ∈ (T i).center
structure Rates (U : Finset ι) (T : ι → JetTest τ F) (D : Submodule F B)
    (Λ W : ℚ) (n : ℕ) (z : ι → ℚ) (low : ι → ℕ → ℚ) (v : ℕ → ι → ℚ) : Prop where
  nonneg : ∀ j ≤ n, ∀ i ∈ U, 0 ≤ v j i
  base : ∀ i ∈ U, let k := dim (T i).center
    scaledCash n Λ W v k i * (T i).mass k (T i).center ≤ deg (T i).center D
  rise : ∀ i ∈ U, ∀ j < n, dim (T i).center ≤ j → v (j+1) i ≤ v j i * (low i (j+1) - z i)
structure Shift (U : Finset ι) (T : ι → JetTest τ F) (n : ℕ) (z : ι → ℚ)
    (low : ι → ℕ → ℚ) (v : ℕ → ι → ℚ) (a : ℚ) (c b : ℕ → ℚ) : Prop where
  one : c n = 1
  scale : ∀ j ≤ n, 0 ≤ c j
  price : ∀ j < n, 0 ≤ b j
  active : ∀ i ∈ U, z i < a
  shift : ∀ i ∈ U, ∀ j < n, dim (T i).center ≤ j →
    c (j+1) * v (j+1) i ≤ c j * v j i * (a - z i)
  post : ∀ i ∈ U, ∀ j < n, dim (T i).center ≤ j → (dim (T i).center = j ∨ low i j < a) → c j ≤ b j
theorem division_gap {a b : ℚ} {k m : ℕ} (hΛ : 0 < Λ)
    (hk : a ≤ (k:ℚ)/Λ) (hm : (m:ℚ)/Λ ≤ b) : a-b ≤ ((k-m:ℕ):ℚ)/Λ := by
  refine (sub_le_sub hk hm).trans ?_
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hΛ.le
  rcases le_total m k with h|h
  · rw [Nat.cast_sub h]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  exact sub_nonpos.mpr (Nat.cast_le.mpr h)
theorem Route.cascade (h : Route N π U T D Λ W n z low)
    (q : Rates U T D Λ W n z low v) :
    Cascade D U T (scaledCash n Λ W v) n := by
  refine ⟨h.good,?_,h.nested,q.base,?_⟩
  · intro j hj i hi
    exact div_nonneg (mul_nonneg (q.nonneg _ hj i hi) h.vol.le) (pow_pos h.unit _).le
  intro j hj P hp hd _
  let s := N.top (P.comap π)
  have hs := N.top_le (P.comap π)
  obtain ⟨f,hf,h₀⟩ := N.witness hp le_rfl
  have he : π f ∈ panel N π s := change_enlarged F hf
  refine ⟨π f,h.cap s hs he,h₀,?_⟩
  intro i hi hP
  have hu := h.depth i hi P hp hP (by omega)
  rw [hd] at hu
  have hv := q.rise i hi j hj (by have := dim_strict hp hP (T i).prime.ne_top;omega)
  refine ⟨_,h.order i hi _ hs _ he,?_⟩
  have hx := hv.trans (mul_le_mul_of_nonneg_left
    (division_gap h.unit hu (h.ceiling i hi)) (q.nonneg _ hj.le i hi))
  have ho := scaled_transfer (a:=1) (z:=1) (v:=v) (i:=i) (t:=s-N.top ((T i).center.comap π))
    h.unit h.vol.le hj (by simpa only [one_mul] using hx)
  simpa only [one_mul] using ho
end Atlas71.Multi
end
end

/- AtlasCircuit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
theorem panel_before (hp : P.IsPrime) (he : hull (panel N π t) ≤ P) :
    N.top (P.comap π) < t := by
  by_contra! hn
  obtain ⟨f,hf,hg⟩ := N.witness hp hn
  exact hg (he (Ideal.subset_span (show π f ∈ panel N π t from change_enlarged F hf)))
theorem Route.flow (h : Route N π U T D Λ W n z low) (ht : t ≤ N.T)
    (q : Rates U T D Λ W n z low v) (s : Shift U T n z low v (t/Λ) c b) :
    Flow D (panel N π t) U T (scaledCash n Λ W v) c b n := by
  refine ⟨h.cascade q,h.cap _ ht,s.scale,s.price,fun i hi => h.vanish i hi _ ht (s.active i hi),?_,?_⟩
  · intro j hj i hi hd
    have hu := s.shift i hi j hj hd
    have hx := hu.trans (mul_le_mul_of_nonneg_left
      (division_gap h.unit le_rfl (h.ceiling i hi))
      (mul_nonneg (s.scale j hj.le) (q.nonneg _ hj.le _ hi)))
    exact ⟨_,h.order i hi t ht,scaled_transfer h.unit h.vol.le hj hx⟩
  intro j hj P hp hd he hh
  obtain ⟨i,hi,hP⟩ := hh
  refine s.post i hi j hj ((dim_anti hP).trans hd.le) ?_
  rcases hP.eq_or_lt with rfl|hP
  · exact .inl hd
  right
  rw [← hd]
  apply lt_of_le_of_lt (h.depth i hi P hp hP (by omega))
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (panel_before hp he)) h.unit
theorem Route.bound [Infinite F] (h : Route N π U T D Λ (d 0) n z low)
    (ht : t ≤ N.T) (p : Stage D (panel N π t) ⊥ n d)
    (q : Rates U T D Λ (d 0) n z low v) (s : Shift U T n z low v (t/Λ) c b) :
    (∑ i ∈ U, v n i) ≤ stream b n (ratio d) :=
  (h.flow ht q s).stream_cost p s.one h.initial
theorem Route.cut [Infinite F] (h : Route N π U T D Λ W n z low)
    (hp : P.IsPrime) (hd : dim P = j) (hj : j ≤ n)
    (q : Rates U T D Λ W n z low v) :
    (∑ i ∈ U, scaledCash n Λ W v j i * (T i).mass j P) ≤ deg P D :=
  (h.cascade q).bound hj hp hd
variable {m₀ : ι → ℕ} {J' : ι → Ideal (MvPolynomial τ F)}
theorem make_route (P : ∀ i, Probe N π (J' i) n (m₀ i))
    (hu : 0 < Λ) (hv : 0 < W) (hD : Good D)
    (hcap : ∀ j ≤ N.T, panel N π j ≤ D)
    (hn : ∀ i ∈ U, ∀ k ∈ U, J' i ≤ J' k → i = k)
    (hc : ∀ i ∈ U, height N π Λ (J' i) ≤ z i)
    (hd : ∀ i ∈ U, ∀ Q : Ideal B, Q.IsPrime → Q < J' i → dim Q ≤ n →
      low i (dim Q) ≤ height N π Λ Q) :
    Route N π U (fun i => (P i).T) D Λ W n z low := by
  refine ⟨hu,hv,hD,hcap,?_,fun i _ => (P i).initial,?_,?_,?_,?_⟩
  · intro i hi k hk;rw [(P i).center,(P k).center];exact hn _ hi _ hk
  · intro i hi;rw [(P i).center];exact hc _ hi
  · intro i hi Q hq;rw [(P i).center];exact hd _ hi Q hq
  · intro i hi j hj x hx;rw [(P i).center];exact (P i).level j hj x hx
  intro i hi j hj hz x hx
  rw [(P i).center]
  have hv' := (hc i hi).trans_lt hz
  have hs := (Nat.cast_lt (α:=ℚ)).mp ((div_lt_div_iff_of_pos_right hu).mp hv')
  exact (P i).vanish _ _ ((P i).level j hj x hx) (Nat.sub_pos_of_lt hs)
end Atlas71.Multi
end
end

/- AtlasBalances71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
def rise (a x : ℚ) (y : ℕ → ℚ) (q : ℚ) (l : ℕ) : ℕ → ℚ
| 0 => q
| j+1 => if l ≤ j then rise a x y q l j * (min a (y (j+1)) - x) else q
def gains (a : ℚ) (z : ι → ℚ) (low : ι → ℕ → ℚ) (q : ι → ℚ) (k : ι → ℕ) (j : ℕ) (i : ι) :=
  rise a (z i) (low i) (q i) (k i) j
structure BaseRates (U : Finset ι) (T : ι → JetTest τ F) (D : Submodule F B)
    (Λ W : ℚ) (n : ℕ) (z : ι → ℚ) (low : ι → ℕ → ℚ) (q : ι → ℚ) (k : ι → ℕ) : Prop where
  nonneg : ∀ i ∈ U, 0 ≤ q i
  size : ∀ i ∈ U, dim (T i).center = k i
  base : ∀ i ∈ U, q i * W / Λ^(n-k i) * (T i).mass (k i) (T i).center ≤ deg (T i).center D
  deep : ∀ i ∈ U, ∀ j < n, k i ≤ j → z i ≤ low i (j+1)
structure Balance (n : ℕ) (a x : ℚ) (y : ℕ → ℚ) (l : ℕ) (c b : ℕ → ℚ) : Prop where
  active : x < a
  shift : ∀ j < n, l ≤ j → c (j+1) * (min a (y (j+1)) - x) ≤ c j * (a-x)
  post : ∀ j < n, l ≤ j → (l = j ∨ y j < a) → c j ≤ b j
structure Factors (n : ℕ) (c b : ℕ → ℚ) : Prop where
  one : c n = 1
  scale : ∀ j ≤ n, 0 ≤ c j
  price : ∀ j < n, 0 ≤ b j
theorem rise_init (a x : ℚ) (y : ℕ → ℚ) (w : ℚ) (l : ℕ) : rise a x y w l l = w := by
  cases l with
  | zero => rfl
  | succ l => rw [rise,ite_eq_right (by omega)]
theorem BaseRates.gain_nonneg (s : BaseRates U T D Λ W n z low q k)
    {i : ι} (hi : i ∈ U) (ha : z i ≤ a) (hj : j ≤ n) : 0 ≤ gains a z low q k j i := by
  unfold gains
  induction j with
  | zero => exact s.nonneg i hi
  | succ j ih =>
    rw [rise]
    split
    next hk => exact mul_nonneg (ih (by omega)) (sub_nonneg.mpr (le_min ha (s.deep i hi j hj hk)))
    exact s.nonneg i hi
theorem BaseRates.rates (s : BaseRates U T D Λ W n z low q k)
    (ha : ∀ i ∈ U, z i ≤ a) : Rates U T D Λ W n z low (gains a z low q k) := by
  refine ⟨fun j hj i hi => s.gain_nonneg hi (ha i hi) hj,?_,?_⟩
  · intro i hi;dsimp only
    rw [s.size _ hi,scaledCash,gains,rise_init]
    exact s.base _ hi
  intro i hi j hj hk
  rw [s.size _ hi] at hk
  rw [gains,rise,ite_eq_left hk]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (min_le_right _ _) le_rfl) (s.gain_nonneg hi (ha i hi) hj.le)
theorem BaseRates.shift (s : BaseRates U T D Λ W n z low q k)
    (h : Factors n c b) (ha : ∀ i ∈ U, Balance n a (z i) (low i) (k i) c b) :
    Shift U T n z low (gains a z low q k) a c b := by
  refine ⟨h.one,h.scale,h.price,fun i hi => (ha i hi).active,?_,?_⟩
  · intro i hi j hj hk
    rw [s.size _ hi] at hk
    rw [gains,rise,ite_eq_left hk]
    have hu := mul_le_mul_of_nonneg_right ((ha i hi).shift j hj hk)
      (s.gain_nonneg hi (ha i hi).active.le hj.le)
    unfold gains at hu ⊢
    linarith only [hu]
  intro i hi j hj hk hu
  rw [s.size _ hi] at hk hu
  exact (ha i hi).post j hj hk hu
theorem Route.sum_bound [Infinite F] (h : Route N π U T D Λ (d 0) n z low)
    (ht : t ≤ N.T) (p : Stage D (panel N π t) ⊥ n d) (he : (t:ℚ)/Λ = a)
    (s : BaseRates U T D Λ (d 0) n z low q k)
    (hc : Factors n c b) (ha : ∀ i ∈ U, Balance n a (z i) (low i) (k i) c b) :
    (∑ i ∈ U, rise a (z i) (low i) (q i) (k i) n) ≤ stream b n (ratio d) := by
  have hh := s.shift hc ha
  rw [← he] at hh
  subst a
  exact h.bound ht p (s.rates (fun i hi => (ha i hi).active.le)) hh
end Atlas71.Multi
end
end

/- AtlasQuad71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {a b s r z x u y q l m : ℚ} {j : ℕ} {d : ℕ → ℕ}
def run4 (a b c : ℚ) : ℕ → ℚ
| 0 => c
| 1 => b
| 2 => a
| _ => 1
def fee4 (a b c u s : ℚ) : ℕ → ℚ
| 3 => if u ≤ s then 0 else 1
| j => run4 a b c j
theorem run4_pos {c : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (u s : ℚ) :
    Factors 4 (run4 a b c) (fee4 a b c u s) := by
  refine ⟨rfl,?_,?_⟩
  · intro j hj
    interval_cases j <;> simp [run4,ha,hb,hc]
  intro j hj
  interval_cases j <;> simp [fee4,run4,ha,hb,hc]
  split <;> norm_num
theorem run4_post {c : ℚ} {L : ℕ → ℚ} {k : ℕ}
    (hk : k ≤ 2) (hl : z+s ≤ L 3)
    (hj : j < 4) (h : k = j ∨ L j < z+u) :
    run4 a b c j ≤ fee4 a b c u s j := by
  interval_cases j <;> try exact le_rfl
  rcases h with h|h
  · omega
  rw [fee4,ite_eq_right (by linarith)]
  exact le_rfl
def clip (u s : ℚ) := min u s / u
theorem clip_eq (hu : 0 < u) (hs : u ≤ s) : clip u s = 1 := by
  rw [clip,min_eq_left hs,div_self hu.ne']
theorem clip_pos (hu : 0 < u) (hs : 0 < s) : 0 < clip u s :=
  div_pos (lt_min hu hs) hu
theorem clip_shift (hu : 0 < u) (hb : 0 ≤ b) :
    clip u s ≤ clip (u+b) (s+b) := by
  rw [clip,clip,min_add_add_right,div_le_div_iff₀ hu (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (min_le_left u s) hb]
theorem clip_scale (hu : 0 < u) (hs : 0 ≤ x) :
    min u s - x ≤ clip u s * (u-x) := by
  rw [clip,div_mul_eq_mul_div]
  apply (le_div_iff₀ hu).mpr
  linarith only [mul_le_mul_of_nonneg_right (min_le_left u s) hs]
theorem clip_mul (hu : 0 < u) (s : ℚ) : clip u s * u = min u s := by
  rw [clip,div_mul_cancel₀ _ hu.ne']
def parentFloor (a z s : ℚ) : ℕ → ℚ
| 3 => z+s
| _ => a
theorem parent_shift (hu : 0 < u) (hx : z ≤ x) (ha : x < z+u) (s : ℚ) :
    Balance 4 (z+u) x (parentFloor (z+u) z s) 2
      (run4 (clip u s) 0 0) (fee4 (clip u s) 0 0 u s) := by
  refine ⟨ha,?_,fun _ hj _ hh => run4_post (by decide : 2 ≤ 2) le_rfl hj hh⟩
  intro j hj hk
  interval_cases j
  · simp only [run4,parentFloor,one_mul]
    rw [min_add_add_left]
    linarith only [clip_scale (x:=x-z) (s:=s) hu (by linarith)]
  simp [run4,parentFloor]
theorem parent_rise (a x z s q : ℚ) :
    rise a x (parentFloor a z s) q 2 4 = q * ((a-x) * (min a (z+s)-x)) := by
  simp [rise,parentFloor];ring
end Atlas71.Multi
end
end

/- AtlasTerminal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {a b s r z x u y q m : ℚ} {j l : ℕ} {d : ℕ → ℕ}
def childFloor (a z s r : ℚ) : ℕ → ℚ
| 3 => z+s
| 2 => z+r
| 1 => z
| _ => a
def band (u s b : ℚ) := clip (u+b) (s+b)
def childBand (u s b : ℚ) :=
  band u (if u ≤ s then s else Iris71.childCap s) b
def endRun (u s b : ℚ) := run4 (band u s b) (band u s b * childBand u s b) (band u s b * childBand u s b * (b/(u+b)))
def endFee (u s b : ℚ) := fee4 (band u s b) (band u s b * childBand u s b) (band u s b * childBand u s b * (b/(u+b))) u s
theorem band_pos (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ b) : 0 < band u s b :=
  clip_pos (by positivity) (by positivity)
theorem childBand_pos (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ b) : 0 < childBand u s b :=
  band_pos hu (by split; exact hs; exact Iris71.childCap_pos hs) hb
theorem end_factors (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ b) :
    Factors 4 (endRun u s b) (endFee u s b) := by
  have := band_pos hu hs hb
  have hd := childBand_pos hu hs hb
  exact run4_pos this.le (mul_pos this hd).le (by positivity) _ _
theorem band_bound (hu : 0 < u) (hs : r ≤ s) (hx : z-b ≤ x) (hz : x ≤ z) :
    min (z+u) (z+r) - x ≤ band u s b * (z+u-x) := by
  have hb : 0 ≤ b := by linarith only [hx,hz]
  have h := clip_scale (s:=s+b) (x:=x-(z-b)) (add_pos_of_pos_of_nonneg hu hb) (by linarith only [hx])
  rw [min_add_add_right] at h
  rw [band,min_add_add_left]
  linarith only [h,min_le_min_left u hs]
theorem end_bound (hu : 0 < u) (hx : z-b ≤ x) (hz : x ≤ z) :
    z-x ≤ b/(u+b) * (z+u-x) := by
  have hb : 0 ≤ b := by linarith only [hx,hz]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hx hu.le]
theorem child_shift (hu : 0 < u) (hs : 0 < s)
    (hx : z-b ≤ x) (hz : x ≤ z) (hl : l ≤ 1) (hr : r ≤ Iris71.childCap s) :
    Balance 4 (z+u) x (childFloor (z+u) z s r) l (endRun u s b) (endFee u s b) := by
  have hb : 0 ≤ b := by linarith
  have ha := band_pos hu hs hb
  have hd := childBand_pos hu hs hb
  have hrc : r ≤ (if u ≤ s then s else Iris71.childCap s) := by
    split
    · exact hr.trans (Iris71.childCap_le s)
    exact hr
  refine ⟨by linarith,?_,fun _ hj _ hh => run4_post (by omega : l ≤ 2) le_rfl hj hh⟩
  intro j hj _
  interval_cases j
  · simp only [endRun,run4,childFloor,min_eq_right (show z ≤ z+u by linarith)]
    rw [mul_assoc (band u s b * childBand u s b) (b/(u+b))]
    exact mul_le_mul_of_nonneg_left (end_bound hu hx hz) (mul_pos ha hd).le
  · simp only [endRun,run4,childFloor,mul_assoc]
    exact mul_le_mul_of_nonneg_left (band_bound hu hrc hx hz) ha.le
  · simp only [endRun,run4,childFloor,one_mul]
    exact band_bound hu le_rfl hx hz
  simp [endRun,run4,childFloor]
theorem surface_rise (z u s r q : ℚ) :
    rise (z+u) z (childFloor (z+u) z s r) q 1 4 = q*u*min u s*min u r := by
  simp [rise,childFloor,min_add_add_left]
  ring
theorem curve_rise (hu : 0 < u) (z s b r q : ℚ) :
    rise (z+u) (z-b) (childFloor (z+u) z s r) q 0 4 =
      q*(u+b)*min (u+b) (s+b)*b*min (u+b) (r+b) := by
  have hl : z ≤ z+u := by linarith only [hu]
  simp only [rise,childFloor,Nat.zero_le,↓reduceIte,min_self,min_add_add_left,min_add_add_right,
    min_eq_right hl]
  ring
end Atlas71.Multi
end
end

/- AtlasStreamFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {a b s r z x u y q m : ℚ} {j l : ℕ} {d : ℕ → ℕ}
variable {σ κ K : Type} [Fintype σ] [Fintype κ] [Field K]
variable {E : (Fin 3 ⊕ κ) ≃ σ} {A : κ → ℕ} {V : Submodule K (MvPolynomial σ K)}
variable {R : ℚ}
theorem stream_four (a b c u s : ℚ) (f : ℕ → ℚ) :
    stream (fee4 a b c u s) 4 f =
    (if u ≤ s then 0 else 1) * (f 0 - f 1) + a * (f 1-f 2) +
      b * (f 2-f 3) + c * (f 3-f 4) := by
  simp [stream,fee4,run4,add_assoc]
theorem LayerData.stream_terminal (p : LayerData E A V 4 R d) (hu : 0 < u) (hb : 0 ≤ b) (s : ℚ) :
    stream (endFee u s b) 4 (ratio d) =
    if u ≤ s then p.four.pre (b/(u+b)) else p.four.post ((s+b)/(u+b)) ((Iris71.childCap s+b)/(u+b)) (b/(u+b)) := by
  rw [endFee,stream_four,p.unit]
  simp only [Iris71.Residual4.pre,Iris71.Residual4.post,LayerData.four,LayerData.three]
  split
  next hs =>
    rw [childBand, if_pos hs, band,clip_eq (show 0 < u+b by positivity) (by linarith only [hs])]
    ring
  next hs =>
    have hcs := Iris71.childCap_le s
    simp only [childBand, if_neg hs, band,clip,
      min_eq_right (by linarith only [hs] : s+b ≤ u+b),
      min_eq_right (by linarith only [hs,hcs] : Iris71.childCap s+b ≤ u+b)]
    ring
theorem LayerData.stream_parents (p : LayerData E A V 4 R d) (hu : 0 < u) (s : ℚ) :
    stream (fee4 (clip u s) 0 0 u s) 4 (ratio d) =
    if u ≤ s then p.four.r₁ - p.four.r₂ else (1-p.four.r₁)+(s/u)*(p.four.r₁-p.four.r₂) := by
  rw [stream_four,p.unit]
  simp only [LayerData.four,LayerData.three]
  split
  next hs => rw [clip_eq hu hs];ring
  next hs => rw [clip,min_eq_right (le_of_not_ge hs)];ring
end Atlas71.Multi
end
end

/- AtlasSite71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
structure Site (N : Net K σ) (π : A →ₐ[K] B) (D : Submodule F B)
    (Λ W : ℚ) (n : ℕ) (P : Ideal B) (x q : ℚ) (k : ℕ) (y : ℕ → ℚ) : Prop where
  size : dim P = k
  nonneg : 0 ≤ q
  probe : ∃ m : ℕ, Nonempty (Probe N π P n m) ∧ q * W / Λ^(n-k) * m ≤ deg P D
  ceiling : height N π Λ P ≤ x
  depth : ∀ Q : Ideal B, Q.IsPrime → Q < P → dim Q < n → y (dim Q) ≤ height N π Λ Q
structure Clocked (N : Net K σ) (π : A →ₐ[K] B) (D : Submodule F B) (Λ : ℚ) : Prop where
  unit : 0 < Λ
  cap : ∀ j ≤ N.T, panel N π j ≤ D
variable [Infinite F]
theorem Site.prime (h : Site N π D Λ W n P x a l y) : P.IsPrime := by
  obtain ⟨_,⟨p⟩,_⟩ := h.probe
  exact p.prime
theorem Stage.high (p : Stage D (panel N π t) ⊥ n d) (ht : t ≤ N.T) :
    t ≤ N.top ((⊥ : Ideal B).comap π) := by
  by_contra! hh
  obtain ⟨x,hx,hn⟩ := p.free
  have he : x ∈ (⊥ : Ideal B) := N.avoids (show (⊥ : Ideal B).IsPrime from inferInstance) hh ht (Ideal.subset_span hx)
  have hv := hn.dim_lt (le_refl (⊥ : Ideal B)) he (show (⊥ : Ideal B).IsPrime from inferInstance).ne_top
  exact lt_irrefl _ hv
theorem Site.ready (h : Site N π D Λ W n P x a l y) (hu : 0 < Λ)
    (p : Stage D (panel N π t) ⊥ n d) (ht : t ≤ N.T) (hy : y n ≤ (t:ℚ)/Λ)
    (Q : Ideal B) (hp : Q.IsPrime) (hq : Q < P) (hd : dim Q ≤ n) :
    y (dim Q) ≤ height N π Λ Q := by
  rcases hd.lt_or_eq with hd|hd
  · exact h.depth Q hp hq hd
  have he := prime_eq_of_dim (show (⊥ : Ideal B).IsPrime from inferInstance) hp.ne_top bot_le (p.dim_le.trans hd.ge)
  rw [hd,← he]
  exact hy.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (p.high ht)) hu.le)
theorem Clocked.sum (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : Stage D (panel N π t) ⊥ n d) (he : (t:ℚ)/Λ = a)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ (d 0) n (L i) (z i) (q i) (k i) (low i))
    (hd : ∀ i ∈ U, ∀ j < n, k i ≤ j → z i ≤ low i (j+1))
    (hy : ∀ i ∈ U, low i n ≤ a)
    (hc : Factors n c b) (ha : ∀ i ∈ U, Balance n a (z i) (low i) (k i) c b) :
    (∑ i ∈ U, rise a (z i) (low i) (q i) (k i) n) ≤ stream b n (ratio d) := by
  choose m hp hm using fun i : U => (hh i i.property).probe
  let P := fun i : U => (hp i).some
  have hW : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.positive _ (Nat.zero_le _))
  have hr := make_route (U:=U.attach) (z:=fun i => z i) (low:=fun i => low i)
    P H.unit hW p.good H.cap
    (fun i _ j _ h => Subtype.ext (hn i i.property j j.property h))
    (fun i _ => (hh i i.property).ceiling)
    (fun i _ => (hh i i.property).ready H.unit p ht (he.symm ▸ hy i i.property))
  have hs : BaseRates U.attach (fun i => (P i).T) D Λ (d 0) n
      (fun i => z i) (fun i => low i) (fun i => q i) (fun i => k i) := by
    refine ⟨fun i _ => (hh i i.property).nonneg,?_,?_,fun i _ => hd i i.property⟩
    · intro i _;rw [(P i).center];exact (hh i i.property).size
    intro i _
    rw [(P i).center]
    have hu := (P i).bound
    rw [(hh i i.property).size] at hu
    refine le_trans (mul_le_mul_of_nonneg_left hu ?_) (hm i)
    exact div_nonneg (mul_nonneg (hh i i.property).nonneg hW.le) (pow_pos H.unit _).le
  rw [← Finset.sum_attach]
  exact hr.sum_bound ht p he hs hc (fun i _ => ha i i.property)
end Atlas71.Multi
end
end
end UnitSky029

section UnitNorth045
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCut -/
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Curve
noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators
open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)
def onPlane : Poly4 →ₐ[BaseField] Poly4 := aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,MvPolynomial.X 3]
lemma onPlane_fixed {P : Poly4} (hP : P.degreeOf 2 = 0) : onPlane P = P := by
  classical
  have hmem : ∀ m ∈ P.support, m 2 = 0 := by
    intro m hm
    rw [degreeOf_eq_sup] at hP
    exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun t : Fin 4 →₀ ℕ => t 2) hm).trans hP.le)
  conv_lhs => rw [P.as_sum,map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_four,hmem _ hm]
  simp [onPlane,algebraMap_eq]
lemma van_plane (P : Poly4) : MvPolynomial.X 2 ∣ P - onPlane P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [onPlane]
  | add p q hp hq => rw [map_add,add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p k hp =>
    have hk : (MvPolynomial.X 2 : Poly4) ∣ MvPolynomial.X k - onPlane (MvPolynomial.X k) := by
      fin_cases k <;> simp [onPlane]
    rw [map_mul]
    convert dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X k))
      (dvd_mul_of_dvd_right hk (onPlane p)) using 1
    ring
def surface (f : Poly4) := Ideal.span {MvPolynomial.X 2,f}
lemma surface_mem {f : Poly4} (hplane : onPlane f = f) (Q : Poly4) :
    Q ∈ surface f ↔ f ∣ onPlane Q := by
  have he : surface f = Ideal.span {MvPolynomial.X 2} ⊔ Ideal.span {f} := by
    rw [surface,Ideal.span_insert,sup_comm]
  rw [he]
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hb
    have hv : onPlane (MvPolynomial.X 2) = 0 := by simp [onPlane]
    rw [map_add,map_mul,map_mul,hv,hplane,zero_mul,zero_add]
    exact dvd_mul_right _ _
  · intro h
    have h1 := Ideal.mem_span_singleton.mpr (van_plane Q)
    have h2 := Ideal.mem_span_singleton.mpr h
    exact Submodule.mem_sup.mpr ⟨_,h1,_,h2,sub_add_cancel _ _⟩
lemma surface_prime {f : Poly4} (hf : Irreducible f) (hplane : onPlane f = f) :
    (surface f).IsPrime := by
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  constructor
  · intro htop
    have hu := (surface_mem hplane 1).mp (by rw [htop]; trivial)
    rw [map_one] at hu
    exact hf.not_isUnit (isUnit_of_dvd_one hu)
  · intro a b hab
    rw [surface_mem hplane,map_mul] at hab
    rw [surface_mem hplane,surface_mem hplane]
    exact hp.dvd_or_dvd hab
lemma surface_min {f : Poly4} (hf : Irreducible f) (hplane : onPlane f = f) :
    (Ideal.span {MvPolynomial.X 2,f}).IsMinimalPrime (surface f) :=
  ⟨⟨surface_prime hf hplane,le_rfl⟩,fun _ h _ => h.2⟩
lemma surface_proper {f : Poly4} (hf : f ≠ 0) (hplane : onPlane f = f) :
    ¬ MvPolynomial.X 2 ∣ f := by
  rintro ⟨a,ha⟩
  apply hf
  calc
    f = onPlane f := hplane.symm
    _ = 0 := by rw [ha,map_mul];simp [onPlane]
lemma surface_cut_degrees {f g : Poly4} (hf : Irreducible f)
    (hplane : onPlane f = f) (hg : g ∉ surface f) {x y : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1)
    (hfx : HasCap4 f x) (hgy : HasCap4 g y)
    (T : Finset (Ideal Poly4))
    (hT : ∀ C ∈ T, (surface f ⊔ Ideal.span {g}).IsMinimalPrime C)
    (v : Class4) (hv : Chamber4 v.1) :
    ∑ C ∈ T, curveDeg4 C v ≤ (I4 x y J0Class4 v : ℚ) := by
  let P := surface f
  have hP := surface_prime hf hplane
  have hmin := surface_min hf hplane
  have hir : Irreducible (MvPolynomial.X 2 : Poly4) := prime_X.irreducible
  have hn := surface_proper hf.ne_zero hplane
  obtain ⟨hd,hnd⟩ := minimalPrime_pair_dim2 hir hn hmin
  let cs : Fin 4 → Class4 := ![v,y,unitClass4,unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 2) (by simp [cs,leClass4,leCap4])
  have hc : ∀ i, Chamber4 (cs i).1 := fun i => by
    fin_cases i <;> first | exact hv | exact hy | exact chamber4_unit
  have hdiv := divisorBound4_poly4 hcov P {0} 1 hP (by decide) (by simpa using hd)
    g (by simpa [cs] using hgy) hg T id (fun _ => 1) (Set.injOn_id _)
    (fun C hC => ⟨hT C hC, one_le_lengthAt4 (hT C hC)⟩)
  have hsum : ∑ C ∈ T, ((1 : ℕ) : ℚ) * mixedDeg4 cs C {0} = ∑ C ∈ T, curveDeg4 C v := by
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Nat.cast_one, one_mul]
    have hdim := (minimalPrime_surfCut_dim1 hP hd hnd hg (hT C hC)).1
    exact mixedDeg4_curve_eq_curveDeg4 hdim hc
      (by simp [cs,leClass4,leCap4,addClass4,addCap4,unitClass4,unitCap4])
  dsimp only [id] at hdiv
  rw [hsum,show insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0,1} by decide] at hdiv
  have hb := sum_surfs_mixedDeg4_le_I4 chamber4_J0 hx hv hy hir hn hasCap4_X_2 hfx
    {P} (fun S hS => by rw [Finset.mem_singleton.mp hS]; exact hmin)
  rw [Finset.sum_singleton,I4_symm01,I4_symm23,I4_symm12] at hb
  exact hdiv.trans hb
lemma coordinate_free {C : Ideal Poly4} (hC : C.IsPrime)
    {a b : Fin 4 → BaseField} (ha : C ≤ pointKer4 a) (hb : C ≤ pointKer4 b)
    {i : Fin 4} (hab : a i ≠ b i) :
    ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X i) f ∉ C := by
  intro f
  induction hdeg : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    intro hf h
    have hev : f.eval (a i) = 0 := by
      have h0 := RingHom.mem_ker.mp (ha h)
      have he : MvPolynomial.eval a (Polynomial.aeval (MvPolynomial.X i) f) = f.eval (a i) := by
        clear hdeg ih hf h h0 n
        induction f using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add,hp,hq]
        | monomial n r => simp [Polynomial.eval_monomial]
      rwa [he] at h0
    obtain ⟨g,hg⟩ := Polynomial.dvd_iff_isRoot.mpr hev
    rw [hg,map_mul] at h
    rcases hC.mem_or_mem h with h1|h2
    · have hb0 := RingHom.mem_ker.mp (hb h1)
      simp only [map_sub,Polynomial.aeval_X,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,
        MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at hb0
      exact hab hb0.symm
    · have hg0 : g ≠ 0 := fun he => hf (by rw [hg,he,mul_zero])
      have hd := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (a i)) hg0
      rw [← hg,Polynomial.natDegree_X_sub_C] at hd
      exact ih g.natDegree (by omega) g rfl hg0 h2
theorem selZ_inj (keep : Keep) (M : Model) {Γ : Finset K} (F : Family M Γ) :
    Function.Injective fun γ => selectedJet keep M F γ 3 := by
  intro a b he
  have hm : M.label a = M.label b := by
    apply (algebraMap K L).injective
    apply Polynomial.C_injective
    exact IsFractionRing.injective (Polynomial L) BaseField he
  exact sub_left_inj.mp hm
lemma selY_inj (keep : Keep) (M : Model) {Γ : Finset K} (F : Family M Γ) :
    Set.InjOn (fun γ => selectedJet keep M F γ 0) (Γ : Set K) := by
  intro a ha b hb he
  apply F.distinct ha hb
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField he
  exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
def charge (x y : Class4) (l : Cap4) (R : ℕ) : ℤ :=
  10000 * I4 x y J0Class4 J0Class4 + 10000 * I4 x y J0Class4 UClass4 +
  (R : ℤ) * I4 x y J0Class4 (l,0)
theorem curve_count (keep : Keep) (hk₂ : keep.second = false) (M : Model) {Γ : Finset K}
    (F : Family M Γ) (hlo : 0 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {f g : Poly4} (hf : Irreducible f) (hp : onPlane f = f) (hg : onPlane g = g) (hnd : ¬f ∣ g)
    {x y : Class4} (hx : Chamber4 x.1) (hy : Chamber4 y.1)
    (hfx : HasCap4 f x) (hgy : HasCap4 g y)
    {l : Cap4} (hkeep : Admissible keep l) (hch : Chamber4 l) (hpos : 1 ≤ l.1)
    {R : ℕ} (heps : 1000 * lamMode1 178363 (131071 + M.overhead.toNat) l < 129 * p7000)
    (hk : Kcost1 178363 (131071 + M.overhead.toNat) l ≤ R)
    (h1 : x.1.1 + y.1.1 ≤ l.1 + 2)
    (h2 : x.1.2.1 + y.1.2.1 ≤ l.2.1 + 1)
    (h3 : x.1.2.2.1 + y.1.2.2.1 = 0)
    (h4 : x.1.2.2.2 + y.1.2.2.2 ≤ l.2.2.2 + 1)
    (hU : I4 x y J0Class4 UClass4 < (p7000 : ℤ))
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hvf : ∀ γ ∈ Δ, eval (selectedJet keep M F γ) f = 0)
    (hvg : ∀ γ ∈ Δ, eval (selectedJet keep M F γ) g = 0) :
    10000 * (Δ.card : ℤ) ≤ charge x y l R := by
  have hP := surface_prime hf hp
  have hir : Irreducible (MvPolynomial.X 2 : Poly4) := prime_X.irreducible
  have hgP : g ∉ surface f := by rw [surface_mem hp,hg];exact hnd
  obtain ⟨hdim,hndim⟩ := minimalPrime_pair_dim2 hir (surface_proper hf.ne_zero hp) (surface_min hf hp)
  let J := surface f ⊔ Ideal.span {g}
  let Q (γ : K) := selectedJet keep M F γ
  let pts (C : Ideal Poly4) := Δ.filter fun γ => C ≤ pointKer4 (Q γ)
  let T := J.minimalPrimesFinset.filter fun C => (pts C).Nonempty
  have hmin : ∀ C ∈ T, J.IsMinimalPrime C := fun C hC =>
    Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
  have hall : Δ ⊆ T.biUnion pts := by
    intro γ hγ
    have he : J ≤ pointKer4 (Q γ) := by
      refine sup_le ?_ (by rw [Ideal.span_singleton_le_iff_mem]; exact RingHom.mem_ker.mpr (hvg γ hγ))
      rw [surface,Ideal.span_le]
      rintro P (rfl|rfl)
      · apply RingHom.mem_ker.mpr
        rw [MvPolynomial.eval_X]
        simp [Q,selectedJet,hk₂]
      · exact RingHom.mem_ker.mpr (hvf γ hγ)
    have : (pointKer4 (Q γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨C, hm, hle⟩ := Ideal.exists_minimalPrimes_le he
    have hγC : γ ∈ pts C := Finset.mem_filter.mpr ⟨hγ,hle⟩
    exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hm,γ,hγC⟩,hγC⟩
  have hdv := surface_cut_degrees hf hp hgP hx hy hfx hgy T hmin
  let k := 131071 + M.overhead.toNat
  have hone : ∀ C ∈ T,
      10000 * ((pts C).card : ℚ) ≤ 10000 * curveDeg4 C J0Class4 + 10000 * curveDeg4 C UClass4 +
        (R : ℚ) * curveDeg4 C (l,0) := by
    intro C hC
    have hc := hmin C hC
    obtain ⟨hc1,hc0⟩ := minimalPrime_surfCut_dim1 hP hdim hndim hgP hc
    have hnonneg (v : Class4) : 0 ≤ curveDeg4 C v :=
      mixedDeg4_nonneg _ C {0} (by simpa using hc1)
    have hJ := hnonneg J0Class4
    have hV := hnonneg UClass4
    have hL := hnonneg (l,0)
    have hRL := mul_nonneg (Nat.cast_nonneg (α := ℚ) R) hL
    by_cases hsingle : (pts C).card ≤ 1
    · have hb : ((pts C).card : ℚ) ≤ 1 := by exact_mod_cast hsingle
      obtain ⟨γ,hγ⟩ := (Finset.mem_filter.mp hC).2
      have ha : C ≤ pointKer4 (Q γ) := (Finset.mem_filter.mp hγ).2
      by_cases hx3 : MvPolynomial.X 3 - MvPolynomial.C (Q γ 3) ∈ C
      · linarith [one_le_curveDeg4_J0_of_vertical hc.isPrime hc1 hc0 ha hx3]
      · linarith [one_le_curveDeg4_U_of_domZ hc.isPrime hc1 ha hx3]
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (lt_of_not_ge hsingle)
    have hxa : C ≤ pointKer4 (Q a) := (Finset.mem_filter.mp ha).2
    have hxb : C ≤ pointKer4 (Q b) := (Finset.mem_filter.mp hb).2
    have hsub : pts C ⊆ Γ := (Finset.filter_subset _ _).trans hs
    have hz := coordinate_free hc.isPrime hxa hxb
      (show Q a 3 ≠ Q b 3 from fun h => hab (selZ_inj keep M F h))
    have hy0 := coordinate_free hc.isPrime hxa hxb
      (show Q a 0 ≠ Q b 0 from fun h => hab (selY_inj keep M F (hsub ha) (hsub hb) h))
    have hdeg : curveDeg4 C UClass4 < (p7000 : ℚ) := by
      have h := surface_cut_degrees hf hp hgP hx hy hfx hgy {C}
        (fun t ht => (Finset.mem_singleton.mp ht).symm ▸ hc) UClass4 chamber4_U
      rw [Finset.sum_singleton] at h
      exact h.trans_lt (by exact_mod_cast hU)
    have he : J = Ideal.span {MvPolynomial.X 2, f, g} := by
      unfold J surface;rw [Ideal.span_insert,Ideal.span_insert,Ideal.span_insert]
      ac_rfl
    rw [he] at hc
    have hi := isolatedCurve22J_of_minimalPrime (k := 0) (L0 := l)
      hch hpos (by
        change 1000 * (0 * (l.1 - l.2.1) + 235368 + 0 * l.2.1) < 274861129857
        simp) hc.isPrime hc1 hz hy0 hdeg
      chamber4_J0 hx hy
      (by change 1 + _ + _ ≤ l.1 + 3;omega)
      (by change 1 + _ + _ ≤ l.2.1 + 2;omega)
      (by change 1 + _ + _ ≤ l.2.2.1 + 1;omega)
      (by change 2 + _ + _ ≤ l.2.2.2 + 3;omega)
      hasCap4_X_2 hfx hgy hc
    have hi' := selected_jet keep M F hlo hhi l C hkeep (retune (T' := 178363) (k' := 131071 + M.overhead.toNat) hi heps)
      (pts C) hsub (fun γ hγ f hf => by
        have h0 : C ≤ pointKer4 (Q γ) := (Finset.mem_filter.mp hγ).2
        exact RingHom.mem_ker.mp (h0 hf))
    rw [deg4Cap_eq_curveDeg4 hc1 hch] at hi'
    push_cast at hi'
    have hkk : (Kcost1 178363 k l : ℚ) ≤ (R : ℚ) := by exact_mod_cast hk
    have hll := mul_le_mul_of_nonneg_right hkk hL
    unfold k at hll
    linarith
  have hb : (Δ.card : ℚ) ≤ ∑ C ∈ T, ((pts C).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hall).trans (Finset.card_biUnion_le)
  have ht := Finset.sum_le_sum hone
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at ht
  have hc : 10000 * (Δ.card : ℚ) ≤ (charge x y l R : ℚ) := by
    unfold charge
    push_cast
    linarith [hdv J0Class4 chamber4_J0,hdv UClass4 chamber4_U,mul_le_mul_of_nonneg_left (hdv (l,0) hch) (Nat.cast_nonneg (α := ℚ) R)]
  exact_mod_cast hc
end
end Quartz71.Curve
end
end UnitNorth045

section UnitNorth046
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzScalar -/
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
open scoped Classical
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Koala7014.Bezout4Cap
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
namespace Curve
variable {d e l R : ℕ} {P : Poly4}
theorem value_class (h₁ : P.degreeOf 1 = 0) (h₂ : P.degreeOf 2 = 0)
    (hd : P.degreeOf 0 ≤ d) (he : P.degreeOf 3 ≤ e) :
    HasCap4 P ((d,0,0,0),e) := by
  intro m hm
  have h0 := (le_degreeOf_of_mem_support 0 hm).trans hd
  have h1 := (le_degreeOf_of_mem_support 1 hm).trans h₁.le
  have h2 := (le_degreeOf_of_mem_support 2 hm).trans h₂.le
  have h3 := (le_degreeOf_of_mem_support 3 hm).trans he
  exact ⟨h3,h2,by omega,by omega,by change m 0 + m 1 + m 2 ≤ d; omega⟩
theorem value_proper (hp : P ≠ 0) (h₁ : P.degreeOf 1 = 0) : ¬ MvPolynomial.X 1 ∣ P := by
  rintro ⟨f,hf⟩
  have hn : f ≠ 0 := fun h => hp (hf.trans (by rw [h,mul_zero]))
  rw [hf,degreeOf_mul_eq (X_ne_zero _) hn,degreeOf_X] at h₁
  simp at h₁
theorem value_charge (d e l R : ℕ) :
    charge (ray2,0) ((d,0,0,0),e) (l,0,0,0) R =
      10000 * (d : ℤ) + 10000 * (e : ℤ) + (R : ℤ) * l * e := by
  simp [charge,I4,M4,M4Z,cap4Z,ray2,J0Class4,UClass4]
  ring
theorem value_plane (M : Model) (G : Family M t) (hlo : 0 ≤ M.overhead)
    (hhi : M.overhead ≤ 5433) (hΓ : Γ ⊆ t) (hp : P ≠ 0)
    (h₁ : P.degreeOf 1 = 0) (h₂ : P.degreeOf 2 = 0) (hd : P.degreeOf 0 ≤ d)
    (he : P.degreeOf 3 ≤ e) (hp0 : 1 ≤ l) (hl : d ≤ l + 1) (hdp : d < p7000)
    (heps : 1000 * lamMode1 178363 (131071 + M.overhead.toNat) (l,0,0,0) < 129 * p7000)
    (hk : Kcost1 178363 (131071 + M.overhead.toNat) (l,0,0,0) ≤ R)
    (hv : ∀ z ∈ Γ, eval (selectedJet value M G z) P = 0) :
    10000 * Γ.card ≤ 10000 * d + 10000 * e + R * l * e := by
  have hir : Irreducible (MvPolynomial.X 1 : Poly4) := prime_X.irreducible
  have hy : Chamber4 (((d,0,0,0),e) : Class4).1 := by simp [Chamber4]
  have hfix : onPlane (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [onPlane]
  have hkeep : Admissible value (l,0,0,0) := ⟨Or.inr rfl,Or.inr rfl⟩
  have hu : I4 (ray2,0) ((d,0,0,0),e) J0Class4 UClass4 < (p7000 : ℤ) := by
    simpa [I4,M4,M4Z,cap4Z,ray2,J0Class4,UClass4] using hdp
  have hx : Chamber4 ((ray2,0) : Class4).1 := chamber4_ray2
  have hv' : ∀ z ∈ Γ, eval (selectedJet value M G z) (MvPolynomial.X 1) = 0 := by
    intro z _
    rw [eval_X]
    rfl
  have h := curve_count value rfl M G hlo hhi hir hfix (onPlane_fixed h₂)
    (value_proper hp h₁) hx hy hasCap4_X_1 (value_class h₁ h₂ hd he) hkeep
    (by simp [Chamber4]) hp0 heps hk (by change 1+d ≤ l+2;omega)
    (by change 1+0 ≤ 0+1;decide) (by change 0+0=0;decide) (by change 1+0 ≤ 0+1;decide) hu hΓ hv' hv
  rw [value_charge] at h
  exact_mod_cast h
end Curve
end Quartz71
end
end

/- QuartzLinear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
section Transfer
open Matrix
variable {R E D ι : Type*} [CommRing R] [Field E] [Field D] [Fintype ι] [DecidableEq ι]
theorem specialize_kernel {j : R →+* E} (hj : Function.Injective j) (ρ : R →+* D)
    (A : Matrix ι ι R) {v : ι → E} (hne : v ≠ 0) (hv : (A.map j) *ᵥ v = 0) :
    ∃ w ≠ 0, (A.map ρ) *ᵥ w = 0 := by
  have hd := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hne,hv⟩
  apply Matrix.exists_mulVec_eq_zero_iff.mpr
  have hz := hj (((j.map_det A).trans hd).trans (map_zero j).symm)
  exact (ρ.map_det A).symm.trans (by rw [hz,map_zero])
end Transfer
section Linear
variable {k : ℕ}
private abbrev Grid (k : ℕ) := Fin k ⊕ Fin k
private def rows {R : Type*} [CommRing R] (s y : Grid k → R) :
    Matrix (Grid k) (Grid k) R :=
  Matrix.of fun i => Sum.elim
    (fun j : Fin k => y i * s i ^ j.val)
    (fun j : Fin k => s i ^ j.val)
private theorem rows_map {R E : Type*} [CommRing R] [CommRing E]
    (s y : Grid k → R) (j : R →+* E) :
    (rows s y).map j = rows (j ∘ s) (j ∘ y) := by
  ext i b
  cases b <;> simp only [Matrix.map_apply,rows,Matrix.of_apply,Sum.elim_inl,
    Sum.elim_inr,Function.comp_apply,map_mul,map_pow]
private theorem rows_mul {R : Type*} [CommRing R] (s y v : Grid k → R) (i : Grid k) :
    (rows s y).mulVec v i =
      y i * (∑ j : Fin k, s i ^ j.val * v (.inl j)) +
        ∑ j : Fin k, s i ^ j.val * v (.inr j) := by
  rw [Matrix.mulVec_apply,dotProduct,Fintype.sum_sum_type,mul_sum]
  simp only [Matrix.row,rows,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,mul_assoc]
private theorem rows_injective {E : Type*} [Field E] {s y v : Grid k → E} {d : E}
    (hl : Function.Injective (fun j : Fin k => s (.inl j)))
    (hr : Function.Injective (fun j : Fin k => s (.inr j)))
    (he : ∀ j, y (.inl j) = d) (hne : ∀ j, y (.inr j) ≠ d)
    (hv : (rows s y).mulVec v = 0) : v = 0 := by
  have ha : (fun j : Fin k => d * v (.inl j) + v (.inr j)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hl
    intro i
    have h := congrFun hv (.inl i)
    rw [rows_mul,he,mul_sum] at h
    simp only [mul_add,sum_add_distrib]
    simpa only [Pi.zero_apply,mul_left_comm d] using h
  have hb : (fun j : Fin k => v (.inl j)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hr
    intro i
    have h := congrFun hv (.inr i)
    rw [rows_mul,Pi.zero_apply] at h
    have hc : ∑ j : Fin k, s (.inr i) ^ j.val * (d * v (.inl j) + v (.inr j)) = 0 := by
      simp only [show ∀ j : Fin k, d * v (.inl j) + v (.inr j) = 0 from fun j => congrFun ha j,
        mul_zero,sum_const_zero]
    simp only [mul_add,sum_add_distrib,← mul_left_comm d,← mul_sum] at hc
    apply (mul_eq_zero.mp (show (y (.inr i) - d) *
        (∑ j : Fin k, s (.inr i) ^ j.val * v (.inl j)) = 0 by
      rw [sub_mul]
      exact sub_eq_zero.mpr (add_right_cancel (h.trans hc.symm)))).resolve_left
    exact sub_ne_zero.mpr (hne i)
  ext j
  cases j with
  | inl j => exact congrFun hb j
  | inr j =>
    have h : d * v (.inl j) + v (.inr j) = 0 := congrFun ha j
    simpa only [show v (.inl j) = 0 from congrFun hb j,mul_zero,zero_add,Pi.zero_apply] using h
private theorem rows_kernel {E : Type*} [Field E] {s y : Grid k → E}
    {P Q : Polynomial E} (hp : P.natDegree < k) (hq : Q.natDegree < k)
    (hn : P ≠ 0 ∨ Q ≠ 0)
    (hv : ∀ j, y j * P.eval (s j) + Q.eval (s j) = 0) :
    ∃ v ≠ 0, (rows s y).mulVec v = 0 := by
  let v : Grid k → E := Sum.elim (fun j => P.coeff j.val) (fun j => Q.coeff j.val)
  refine ⟨v,?_,?_⟩
  · intro h
    rcases hn with hn|hn
    · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inl ⟨_,hp⟩))
    · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inr ⟨_,hq⟩))
  · funext i
    rw [rows_mul,Pi.zero_apply]
    have h := hv i
    rw [eval_eq_sum_range' hp,eval_eq_sum_range' hq,← Fin.sum_univ_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range] at h
    simpa only [v,Sum.elim_inl,Sum.elim_inr,mul_comm ((s i)^_)] using h
private theorem choose_distinct {Γ : Finset K} (h : k ≤ Γ.card) :
    ∃ f : Fin k → K, Function.Injective f ∧ ∀ i, f i ∈ Γ := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card Γ by simpa using h)
  exact ⟨fun i => (f i).val,Subtype.val_injective.comp f.injective,fun i => (f i).property⟩
theorem linear_split {e : ℕ} {P Q : Polynomial XField}
    (hP : P.natDegree ≤ e) (hQ : Q.natDegree ≤ e) (hn : P ≠ 0 ∨ Q ≠ 0)
    (hv : ∀ z ∈ Γ, physical (g z) * P.eval (seed z) + Q.eval (seed z) = 0) :
    SplitAt r g Γ e := by
  intro i
  by_contra! hbad
  obtain ⟨l,hl,hleft⟩ := choose_distinct (k := e+1) hbad.1
  obtain ⟨m,hm,hright⟩ := choose_distinct (k := e+1) hbad.2
  let z : Grid (e+1) → K := Sum.elim l m
  have hz (j) : z j ∈ Γ := by
    cases j with
    | inl j => exact (mem_filter.mp (hleft j)).1
    | inr j => exact (mem_filter.mp (hright j)).1
  let s (j) := C (algebraMap K L (z j))
  let y (j) := liftPoly (g (z j))
  let ρ := evalRingHom (algebraMap K L (P1.node i))
  let ι := algebraMap (Polynomial L) XField
  have hs : ι ∘ s = seed ∘ z := by
    funext j
    exact RatFunc.algebraMap_C _
  obtain ⟨v,hv₀,hv₁⟩ := rows_kernel (s := seed ∘ z) (y := ι ∘ y)
    (Nat.lt_succ_iff.mpr hP) (Nat.lt_succ_iff.mpr hQ) hn (fun j => hv (z j) (hz j))
  rw [← hs,← rows_map] at hv₁
  obtain ⟨u,hu₀,hu₁⟩ := specialize_kernel (RatFunc.algebraMap_injective L) ρ (rows s y) hv₀ hv₁
  rw [rows_map] at hu₁
  have hse (j) : (ρ ∘ s) j = algebraMap K L (z j) := eval_C
  have hye (j) : (ρ ∘ y) j = algebraMap K L ((g (z j)).eval (P1.node i)) :=
    eval_map_apply _ _
  refine hu₀ (rows_injective (d := algebraMap K L (r i)) ?_ ?_ ?_ ?_ hu₁)
  · intro x y h
    simp only [hse] at h
    exact hl ((algebraMap K L).injective h)
  · intro x y h
    simp only [hse] at h
    exact hm ((algebraMap K L).injective h)
  · intro j
    rw [hye]
    exact congrArg (algebraMap K L) (mem_filter.mp (hleft j)).2
  · intro j h
    rw [hye] at h
    exact (mem_filter.mp (hright j)).2 ((algebraMap K L).injective h)
theorem Input.linear_value (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {e : ℕ} (he : 1 ≤ e) {P Q : Polynomial XField}
    (hP : P.natDegree ≤ e) (hQ : Q.natDegree ≤ e) (hn : P ≠ 0 ∨ Q ≠ 0)
    (hv : ∀ z ∈ Γ, physical (g z) * P.eval (seed z) + Q.eval (seed z) = 0) :
    Γ.card < 7 * e :=
  h.lt_seven hΓ he (linear_split hP hQ hn hv)
end Linear
end Quartz71
end
end

/- QuartzSlices -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {d : Fin 4 →₀ ℕ} {i j : ℕ}
theorem seed_frob (z : K) : seed (σ z) = seed z ^ p := by
  change seed (z ^ p) = seed z ^ p
  simp only [seed,map_pow]
def tag (d : Fin 4 →₀ ℕ) : ℕ := d 2 + p * d 3
def seedDegree (H : Law) : ℕ := degreeOf 2 H + p * degreeOf 3 H
def sliceSupport (H : Law) (i j : ℕ) :=
  H.support.filter fun d => d 0 = i ∧ d 1 = j
def slice (H : Law) (i j : ℕ) : Polynomial XField :=
  ∑ d ∈ sliceSupport H i j, Polynomial.monomial (tag d) (H.coeff d)
theorem slice_degree (H : Law) (i j : ℕ) : (slice H i j).natDegree ≤ seedDegree H := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hs : d ∈ H.support := (mem_filter.mp hd).1
  exact (Polynomial.natDegree_monomial_le _).trans
    (Nat.add_le_add (le_degreeOf_of_mem_support 2 hs)
      (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hs)))
theorem tag_inj (h : degreeOf 2 H < p) : Set.InjOn tag (sliceSupport H i j) := by
  intro u hu v hv he
  obtain ⟨hu,hu₀,hu₁⟩ := mem_filter.mp hu
  obtain ⟨hv,hv₀,hv₁⟩ := mem_filter.mp hv
  have hu₂ := (le_degreeOf_of_mem_support 2 hu).trans_lt h
  have hv₂ := (le_degreeOf_of_mem_support 2 hv).trans_lt h
  unfold tag at he
  unfold Soft.Twist.p at hu₂ hv₂ he
  ext k
  fin_cases k
  · exact hu₀.trans hv₀.symm
  · exact hu₁.trans hv₁.symm
  · change u 2 = v 2
    omega
  · change u 3 = v 3
    omega
theorem slice_coeff (h : degreeOf 2 H < p) (hd : d ∈ sliceSupport H i j) :
    (slice H i j).coeff (tag d) = H.coeff d := by
  rw [slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hd,Polynomial.coeff_monomial_same]
  intro u hu hne
  exact Polynomial.coeff_monomial_of_ne _ (fun he => hne (tag_inj h hd hu he).symm)
theorem slice_ne (h : degreeOf 2 H < p) (hd : d ∈ H.support) :
    slice H (d 0) (d 1) ≠ 0 := by
  have hc := slice_coeff (i := d 0) (j := d 1) h (mem_filter.mpr ⟨hd,rfl,rfl⟩)
  intro hz
  rw [hz,Polynomial.coeff_zero] at hc
  exact (mem_support_iff.mp hd) hc.symm
theorem slice_zero_bound (h : degreeOf 2 H < p) (hd : d ∈ H.support)
    (hv : ∀ z ∈ Γ, (slice H (d 0) (d 1)).eval (seed z) = 0) :
    Γ.card ≤ seedDegree H :=
  (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (slice_ne h hd)
    seed_injective.injOn hv).trans (slice_degree ..)
def jetIndex (d : Fin 4 →₀ ℕ) := (d 0,d 1)
theorem eval_slices (S : Finset (ℕ × ℕ)) (hs : ∀ d ∈ H.support, jetIndex d ∈ S)
    (u v : XField) (z : K) :
    eval ![u,v,seed z,seed (σ z)] H =
      ∑ k ∈ S, u ^ k.1 * v ^ k.2 * (slice H k.1 k.2).eval (seed z) := by
  rw [eval_eq',← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun k _ => ?_
  rw [slice,Polynomial.eval_finsetSum,mul_sum]
  have he : (H.support.filter fun d => jetIndex d = k) = sliceSupport H k.1 k.2 := by
    cases k
    ext d
    simp only [mem_filter,sliceSupport,jetIndex,Prod.mk.injEq]
  rw [he]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨_,hd₀,hd₁⟩ := mem_filter.mp hd
  rw [Polynomial.eval_monomial,Fin.prod_univ_four,hd₀,hd₁]
  change H.coeff d * (u ^ k.1 * v ^ k.2 * seed z ^ d 2 * seed (σ z) ^ d 3) = _
  rw [seed_frob,tag,pow_add,pow_mul]
  ac_rfl
theorem eval_linear_slices (hu : degreeOf 0 H ≤ 1) (hv : degreeOf 1 H = 0)
    (g : Decoders) (z : K) :
    eval (point g z) H =
      physical (g z) * (slice H 1 0).eval (seed z) + (slice H 0 0).eval (seed z) := by
  have hs : ∀ d ∈ H.support, jetIndex d ∈ ({(1,0),(0,0)} : Finset (ℕ × ℕ)) := by
    intro d hd
    have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
    have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv.le
    simp only [jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
    omega
  rw [point,eval_slices _ hs]
  simp
theorem Input.linear_law (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) (hn : H ≠ 0)
    (hu : degreeOf 0 H ≤ 1) (hv : degreeOf 1 H = 0) (hm : degreeOf 2 H < p)
    (he : 1 ≤ seedDegree H) (hh : Counts g Γ H) :
    Γ.card < 7 * seedDegree H := by
  refine h.linear_value hΓ he (slice_degree H 1 0) (slice_degree H 0 0) ?_ ?_
  · obtain ⟨d,hd⟩ := support_nonempty.mpr hn
    have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
    have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv.le
    have hc := slice_ne hm hd
    rw [show d 1 = 0 by omega] at hc
    rcases show d 0 = 1 ∨ d 0 = 0 by omega with h₀|h₀
    · exact .inl (h₀ ▸ hc)
    · exact .inr (h₀ ▸ hc)
  · intro z hz
    rw [← eval_linear_slices hu hv]
    exact hh z hz
end Quartz71
end
end

/- QuartzValue -/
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
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
namespace Curve
def toBase : Law →+* Poly4 := MvPolynomial.map baseFieldEquivRatFunc.symm.toRingHom
def scalarPoint (g : Decoders) (z : K) : Fin 4 → XField := ![physical (g z),0,0,seed z]
theorem toBase_support (H : Law) : (toBase H).support = H.support :=
  support_map_of_injective _ baseFieldEquivRatFunc.symm.toRingHom.injective
theorem toBase_ne {H : Law} (h : H ≠ 0) : toBase H ≠ 0 := by
  rw [← support_nonempty,toBase_support]
  exact support_nonempty.mpr h
theorem toBase_degree (H : Law) (i : Fin 4) : degreeOf i (toBase H) = degreeOf i H := by
  rw [degreeOf_eq_sup,degreeOf_eq_sup,toBase_support]
theorem toBase_point (g : Decoders) (z : K) :
    baseFieldEquivRatFunc.symm.toRingHom ∘ scalarPoint g z = point4 value g z := by
  funext i
  apply baseFieldEquivRatFunc.injective
  change baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  fin_cases i
  · exact (baseFieldEquivRatFunc_algebraMap _).symm
  · exact (map_zero baseFieldEquivRatFunc).symm
  · exact (map_zero baseFieldEquivRatFunc).symm
  · change seed z = baseFieldEquivRatFunc
      (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L z)))
    rw [baseFieldEquivRatFunc_algebraMap,RatFunc.algebraMap_C]
    rfl
theorem toBase_eval (h : Input r g t B V F a w) (H : Law) (z : K)
    (hv : eval (scalarPoint g z) H = 0) :
    eval (selectedJet value _ (fromInput h) z) (toBase H) = 0 := by
  rw [fromInput_jet,← toBase_point,toBase,← map_eval,hv,map_zero]
end Curve
open Quartz71.Curve
variable {H : Law} {d e l R : ℕ}
theorem Input.scalar_cost (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hp : H ≠ 0) (h₁ : H.degreeOf 1 = 0) (h₂ : H.degreeOf 2 = 0)
    (hd : H.degreeOf 0 ≤ d) (he : H.degreeOf 3 ≤ e) (hp0 : 1 ≤ l)
    (hl : d ≤ l + 1) (hdp : d < p7000)
    (heps : 1000 * lamMode1 178363 (131071 + (B.natDegree-a)) (l,0,0,0) < 129 * p7000)
    (hk : Kcost1 178363 (131071 + (B.natDegree-a)) (l,0,0,0) ≤ R)
    (hv : ∀ z ∈ Γ, eval (scalarPoint g z) H = 0) :
    10000 * Γ.card ≤ 10000 * d + 10000 * e + R * l * e := by
  have ht : (model r (B.natDegree-a)).overhead ≤ 5433 := by
    have := h.upper
    simp only [model]
    omega
  have h₁' := (toBase_degree H 1).trans h₁
  have h₂' := (toBase_degree H 2).trans h₂
  have hd' := (toBase_degree H 0).le.trans hd
  have he' := (toBase_degree H 3).le.trans he
  have hm : (model r (B.natDegree-a)).overhead.toNat = B.natDegree-a := by simp [model]
  exact value_plane _ (fromInput h) (by simp [model]) ht hΓ (toBase_ne hp)
    h₁' h₂' hd' he' hp0 hl hdp (by rw [hm]; exact heps) (by rw [hm]; exact hk)
    (fun z hz => toBase_eval h H z (hv z hz))
theorem Input.scalar_small (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hp : H ≠ 0) (h₁ : H.degreeOf 1 = 0) (h₂ : H.degreeOf 2 = 0)
    (hd : H.degreeOf 0 ≤ d) (he : H.degreeOf 3 ≤ e) (hlo : 2 ≤ d) (hhi : d ≤ 448)
    (hv : ∀ z ∈ Γ, eval (scalarPoint g z) H = 0) :
    10000 * Γ.card ≤ 10000 * d + 10000 * e + 89000 * (d-1) * e := by
  have hb := h.upper
  obtain ⟨heps,hk⟩ := value_cost (d := d-1) (k := 131071 + (B.natDegree-a))
    (by omega) (by omega)
  exact h.scalar_cost hΓ hp h₁ h₂ hd he (by omega) (by omega) (hhi.trans_lt (by decide))
    heps hk hv
end Quartz71
end
end
end UnitNorth046

section UnitNorth050
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCompress -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
abbrev Exp4 := Fin 4 →₀ ℕ
def reindex (H : Law) (S : Finset Exp4) (f : Exp4 → Exp4) : Law :=
  ∑ d ∈ S, monomial (f d) (H.coeff d)
variable {H : Law} {S : Finset Exp4} {f : Exp4 → Exp4} {d : Exp4} {i : Fin 4} {k : ℕ}
theorem reindex_coeff (hf : Set.InjOn f S) (hd : d ∈ S) :
    (reindex H S f).coeff (f d) = H.coeff d := by
  rw [reindex,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
  intro u hu hne
  rw [coeff_monomial,ite_eq_right (fun he => hne (hf hu hd he))]
theorem reindex_ne (hf : Set.InjOn f S) (hd : d ∈ S) (hh : d ∈ H.support) :
    reindex H S f ≠ 0 := by
  have hc := reindex_coeff (H := H) hf hd
  intro hz
  simp only [hz,AddMonoidAlgebra.coeff_zero] at hc
  exact (mem_support_iff.mp hh) hc.symm
theorem reindex_degree (hc : ∀ d ∈ S, f d i ≤ k) : degreeOf i (reindex H S f) ≤ k := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le_iff.mpr
  intro u hu
  unfold reindex at hu
  obtain ⟨d,hd,he⟩ := mem_biUnion.mp (support_sum hu)
  rw [support_monomial] at he
  split at he
  · exact (notMem_empty _ he).elim
  · rw [mem_singleton] at he
    exact he ▸ hc d hd
theorem reindex_eval (H : Law) (S : Finset Exp4) (f : Exp4 → Exp4) (P : Fin 4 → XField) :
    eval P (reindex H S f) =
      ∑ d ∈ S, H.coeff d * (P 0 ^ f d 0 * P 1 ^ f d 1 * P 2 ^ f d 2 * P 3 ^ f d 3) := by
  rw [reindex,map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
def packExp (d : Exp4) : Exp4 :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 3 (tag d)
@[simp] theorem packExp0 (d : Exp4) : packExp d 0 = d 0 := by simp [packExp]
@[simp] theorem packExp1 (d : Exp4) : packExp d 1 = d 1 := by simp [packExp]
@[simp] theorem packExp2 (d : Exp4) : packExp d 2 = 0 := by simp [packExp]
@[simp] theorem packExp3 (d : Exp4) : packExp d 3 = tag d := by simp [packExp]
def pack (H : Law) : Law := reindex H H.support packExp
theorem pack_ne (hm : degreeOf 2 H < p) (hn : H ≠ 0) : pack H ≠ 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  refine reindex_ne ?_ hd hd
  intro u hu v hv he
  have hs (j : Fin 4) := DFunLike.congr_fun he j
  have h₀ := hs 0
  have h₁ := hs 1
  have h₃ := hs 3
  simp only [packExp0,packExp1,packExp3] at h₀ h₁ h₃
  exact tag_inj (i := v 0) (j := v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
    (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem pack_degree0 (H : Law) : degreeOf 0 (pack H) ≤ degreeOf 0 H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp0]
  exact le_degreeOf_of_mem_support 0 hd
theorem pack_degree1 (H : Law) : degreeOf 1 (pack H) ≤ degreeOf 1 H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp1]
  exact le_degreeOf_of_mem_support 1 hd
theorem pack_degree2 (H : Law) : degreeOf 2 (pack H) = 0 := by
  exact Nat.eq_zero_of_le_zero (reindex_degree fun d _ => (packExp2 d).le)
theorem pack_degree3 (H : Law) : degreeOf 3 (pack H) ≤ seedDegree H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp3]
  exact Nat.add_le_add (le_degreeOf_of_mem_support 2 hd)
    (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hd))
theorem pack_eval (H : Law) (u v : XField) (z : K) :
    eval ![u,v,0,seed z] (pack H) = eval ![u,v,seed z,seed (σ z)] H := by
  rw [pack,reindex_eval,eval_eq' _ H]
  refine sum_congr rfl fun d hd => ?_
  rw [Fin.prod_univ_four,packExp0,packExp1,packExp2,packExp3,pow_zero,mul_one]
  change H.coeff d * (u ^ d 0 * v ^ d 1 * seed z ^ tag d) =
    H.coeff d * (u ^ d 0 * v ^ d 1 * seed z ^ d 2 * seed (σ z) ^ d 3)
  rw [seed_frob,tag,pow_add,pow_mul,mul_assoc (u ^ d 0 * v ^ d 1)]
theorem pack_scalar (hv : degreeOf 1 H = 0) (g : Decoders) (z : K) :
    eval (Curve.scalarPoint g z) (pack H) = eval (point g z) H := by
  rw [Curve.scalarPoint,pack_eval,eval_eq',eval_eq']
  refine sum_congr rfl fun d hd => ?_
  have h := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
  rw [Fin.prod_univ_four,Fin.prod_univ_four,h,pow_zero,pow_zero]
  rfl
theorem Input.value_small (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) (hn : H ≠ 0)
    {D E : ℕ} (hd : degreeOf 0 H ≤ D) (hv : degreeOf 1 H = 0)
    (hm : degreeOf 2 H < p) (he : seedDegree H ≤ E) (hlo : 2 ≤ D) (hhi : D ≤ 448)
    (hh : Counts g Γ H) :
    10000 * Γ.card ≤ 10000 * D + 10000 * E + 89000 * (D-1) * E := by
  refine h.scalar_small hΓ (pack_ne hm hn)
    (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le)) (pack_degree2 H)
    ((pack_degree0 H).trans hd) ((pack_degree3 H).trans he) hlo hhi ?_
  intro z hz
  rw [pack_scalar hv]
  exact hh z hz
end Quartz71
end
end

/- QuartzTwist -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {d : Fin 4 →₀ ℕ} {z : K}
theorem jet_index (hd : d ∈ H.support) : d 0 + d 1 ≤ jetDegree H := by
  have h : Finsupp.weight ![1,1,0,0] d ≤ jetDegree H := Finset.le_sup hd
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at h
  simpa using h
def atom (H : Law) (i j : ℕ) (z : K) : XField := (slice H i j).eval (seed z)
theorem atom_sum (H : Law) (i j : ℕ) (z : K) :
    atom H i j z = ∑ d ∈ sliceSupport H i j, H.coeff d *
      (seed z ^ d 2 * seed (σ z) ^ d 3) := by
  simp only [atom,slice,Polynomial.eval_finsetSum,Polynomial.eval_monomial,tag,pow_add,
    pow_mul,seed_frob]
end Quartz71
end
end
end UnitNorth050
