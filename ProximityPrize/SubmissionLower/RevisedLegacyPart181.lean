import ProximityPrize.SubmissionLower.LegacyPart169
import ProximityPrize.SubmissionLower.LegacyPart180
import ArkLib.ToMathlib.Polynomial.HasseTaylor.Shift
import ProximityPrize.SubmissionLower.LegacyPart174
import ProximityPrize.SubmissionLower.LegacyPart182
import ProximityPrize.SubmissionLower.RevisedSky012

set_option linter.all false
set_option Elab.async false

section UnitRevisedLegacyPart181
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Koala7000.RevisedFloor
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
open Koala7014.RevisedJet22J (lamMode1 Kcost1 IsolatedCurve22J_7014)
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
end Koala7000.RevisedFloor
end
end UnitRevisedLegacyPart181

section UnitRevisedLegacyPart183
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7014.RevisedPair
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
open Koala7014.RevisedJet22J (n7014 lamMode1 Kcost1 IsolatedCurve22J_7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4 zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 J0Class4 Y0Class4 ray2 leCap4 leClass4 J4 M4 M4Z cap4Z I4 chamber4_zero chamber4_unit chamber4_U chamber4_J0 chamber4_ray2 chamber4_add chamber4_scale M4_diag M4_symm12 M4_symm23 M4_add_left M4_scale_left I4_symm01 I4_symm12 I4_symm23 I4_add_left I4_scale_left Support4Cap5 family4 family4_castSucc family4_last zero_mem_family4 CoversCoords4 coversCoords4_of_unit mixedDeg4 HasCap4 hasCap4_mono hasCap4_pow sumClass4 chamber4_sumClass4 mixedDeg4_bot_eq_I4 mixedDeg4_nonneg properCut4_poly4 cycleComparison4_poly4 divisorBound4_poly4 mixedDeg4_pointKer4 curveDeg4 mixedDeg4_curve_eq_curveDeg4 curveDeg4_add curveDeg4_zero curveDeg4_scale deg4Cap_eq_curveDeg4)
open Koala7000.Bezout3Cap (ext5 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7000.StaticDiff (n7000 b7000 mixedDeg4_comp_equiv dimLE4_iff_hilbert_le natDegree_ext5_principalCut one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ zCoeff)
open Koala7000.RevisedFloor (Poly3 Poly5 emb34 hasseZ4 hasseZ5 isolatedCurve22J_of_minimalPrime)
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
end Koala7014.RevisedPair
end
end UnitRevisedLegacyPart183

section UnitRevisedNorth045
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCut -/
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Quartz72.Curve
noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators
open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.RevisedPair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open Koala7014.RevisedJet22J (Kcost1 lamMode1)
open Koala7000.RevisedFloor (isolatedCurve22J_of_minimalPrime)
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
    (F : Family M Γ) (hlo : 0 ≤ M.overhead) (hhi : M.overhead ≤ 5516)
    {f g : Poly4} (hf : Irreducible f) (hp : onPlane f = f) (hg : onPlane g = g) (hnd : ¬f ∣ g)
    {x y : Class4} (hx : Chamber4 x.1) (hy : Chamber4 y.1)
    (hfx : HasCap4 f x) (hgy : HasCap4 g y)
    {l : Cap4} (hkeep : Admissible keep l) (hch : Chamber4 l) (hpos : 1 ≤ l.1)
    {R : ℕ} (heps : 1000 * lamMode1 178315 (131071 + M.overhead.toNat) l < 129 * p7000)
    (hk : Kcost1 178315 (131071 + M.overhead.toNat) l ≤ R)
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
        change 1000 * (0 * (l.1 - l.2.1) + (if 1000 ≤ l.1-l.2.1 then 114103 else 140851) + 0 * l.2.1) < 274861129857
        split <;> simp) hc.isPrime hc1 hz hy0 hdeg
      chamber4_J0 hx hy
      (by change 1 + _ + _ ≤ l.1 + 3;omega)
      (by change 1 + _ + _ ≤ l.2.1 + 2;omega)
      (by change 1 + _ + _ ≤ l.2.2.1 + 1;omega)
      (by change 2 + _ + _ ≤ l.2.2.2 + 3;omega)
      hasCap4_X_2 hfx hgy hc
    have hi' := selected_jet keep M F hlo hhi l C hkeep (retune (T' := 178315) (k' := 131071 + M.overhead.toNat) hi heps)
      (pts C) hsub (fun γ hγ f hf => by
        have h0 : C ≤ pointKer4 (Q γ) := (Finset.mem_filter.mp hγ).2
        exact RingHom.mem_ker.mp (h0 hf))
    rw [deg4Cap_eq_curveDeg4 hc1 hch] at hi'
    push_cast at hi'
    have hkk : (Kcost1 178315 k l : ℚ) ≤ (R : ℚ) := by exact_mod_cast hk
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
end Quartz72.Curve
end
end UnitRevisedNorth045

section UnitRevisedNorth046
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
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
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
    (hhi : M.overhead ≤ 5516) (hΓ : Γ ⊆ t) (hp : P ≠ 0)
    (h₁ : P.degreeOf 1 = 0) (h₂ : P.degreeOf 2 = 0) (hd : P.degreeOf 0 ≤ d)
    (he : P.degreeOf 3 ≤ e) (hp0 : 1 ≤ l) (hl : d ≤ l + 1) (hdp : d < p7000)
    (heps : 1000 * lamMode1 178315 (131071 + M.overhead.toNat) (l,0,0,0) < 129 * p7000)
    (hk : Kcost1 178315 (131071 + M.overhead.toNat) (l,0,0,0) ≤ R)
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
end Quartz72
end
end

/- QuartzLinear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSlices -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzValue -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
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
open Quartz72.Curve
variable {H : Law} {d e l R : ℕ}
theorem Input.scalar_cost (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hp : H ≠ 0) (h₁ : H.degreeOf 1 = 0) (h₂ : H.degreeOf 2 = 0)
    (hd : H.degreeOf 0 ≤ d) (he : H.degreeOf 3 ≤ e) (hp0 : 1 ≤ l)
    (hl : d ≤ l + 1) (hdp : d < p7000)
    (heps : 1000 * lamMode1 178315 (131071 + (B.natDegree-a)) (l,0,0,0) < 129 * p7000)
    (hk : Kcost1 178315 (131071 + (B.natDegree-a)) (l,0,0,0) ≤ R)
    (hv : ∀ z ∈ Γ, eval (scalarPoint g z) H = 0) :
    10000 * Γ.card ≤ 10000 * d + 10000 * e + R * l * e := by
  have ht : (model r (B.natDegree-a)).overhead ≤ 5516 := by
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
end Quartz72
end
end
end UnitRevisedNorth046

section UnitRevisedNorth050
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
namespace Quartz72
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
end Quartz72
end
end

/- QuartzTwist -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end
end UnitRevisedNorth050

section UnitRevisedNorth051
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzResultant -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H J : Law} {i : Fin 4} {d : Exp4} {x y u v s q D E : ℕ}
theorem pderiv_index (hd : d ∈ (pderiv i H).support) :
    d + Finsupp.single i 1 ∈ H.support := by
  rw [mem_support_iff,coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
theorem jetDegree_le (hd : ∀ d ∈ H.support, d 0 + d 1 ≤ x) :
    jetDegree H ≤ x := by
  apply Finset.sup_le_iff.mpr
  intro d h
  change Finsupp.weight ![1,1,0,0] d ≤ x
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four]
  simpa using hd d h
theorem jetDegree_pderiv (i : Fin 4) (H : Law) :
    jetDegree (pderiv i H) ≤ jetDegree H := by
  apply jetDegree_le
  intro d hd
  have h := jet_index (pderiv_index hd)
  simp only [Finsupp.add_apply] at h
  omega
theorem degree0_jetDegree (H : Law) : degreeOf 0 H ≤ jetDegree H := by
  rw [degreeOf_eq_sup]
  exact Finset.sup_le_iff.mpr fun d hd => (Nat.le_add_right _ _).trans (jet_index hd)
theorem slope_degree (H : Law) : degreeOf 0 (pderiv 1 H) ≤ jetDegree H - 1 := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le_iff.mpr
  intro d hd
  have h := jet_index (pderiv_index hd)
  simp at h
  omega
theorem degree_contra (hn : J ≠ 0) (hlt : degreeOf i J < degreeOf i H) : ¬ H ∣ J := by
  rintro ⟨T,rfl⟩
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hlt
  omega
theorem pderiv_ne {H : Law} (h₀ : 0 < degreeOf i H) (h₁ : degreeOf i H < p) :
    pderiv i H ≠ 0 := by
  apply pderiv_ne_zero_of_natCast_ne_zero
  rw [Ne,CharP.cast_eq_zero_iff XField K1.p]
  intro hd
  exact h₁.not_ge (Nat.le_of_dvd h₀ hd)
theorem pderiv_proper (h₀ : 0 < degreeOf i H) (h₁ : degreeOf i H < p) :
    ¬ H ∣ pderiv i H := by
  exact degree_contra (pderiv_ne h₀ h₁)
    ((degreeOf_pderiv_le_sub_one i H).trans_lt (by omega))
def eliminate (H J : Law) : Law := pderiv 1 H * J - pderiv 1 J * H
theorem eliminate_ne (hir : Irreducible H) (hv : degreeOf 1 H = 1)
    (hnd : ¬ H ∣ J) : eliminate H J ≠ 0 := by
  have hp := pderiv_proper (i := 1) (H := H) (by omega) (by rw [hv]; decide)
  intro he
  have hdiv : H ∣ pderiv 1 H * J := by
    rw [sub_eq_zero.mp he]
    exact dvd_mul_left ..
  exact hnd ((hir.prime.dvd_or_dvd hdiv).resolve_left hp)
theorem slope_omit (hv : degreeOf 1 H ≤ 1) : degreeOf 1 (pderiv 1 H) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 H).trans (by omega))
theorem eliminate_omit (hv : degreeOf 1 H ≤ 1) (hw : degreeOf 1 J ≤ 1) :
    degreeOf 1 (eliminate H J) = 0 := by
  have h : degreeOf 1 (eliminate H J) ≤ 1 := by
    unfold eliminate
    refine (degreeOf_sub_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))
    · rw [slope_omit hv,zero_add]; exact hw
    · rw [slope_omit hw,zero_add]; exact hv
  by_contra hne
  apply pderiv_ne (Nat.pos_of_ne_zero hne) (h.trans_lt (by decide))
  rw [eliminate,map_sub,pderiv_mul,pderiv_mul,
    pderiv_eq_zero_of_degreeOf_eq_zero (slope_omit hv),
    pderiv_eq_zero_of_degreeOf_eq_zero (slope_omit hw)]
  ring
theorem eliminate_degree (H J : Law) (i : Fin 4) :
    degreeOf i (eliminate H J) ≤ degreeOf i H + degreeOf i J := by
  unfold eliminate
  refine (degreeOf_sub_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))
  · exact Nat.add_le_add_right (degreeOf_pderiv_le ..) _
  · rw [Nat.add_comm (degreeOf i H)]
    exact Nat.add_le_add_right (degreeOf_pderiv_le ..) _
theorem eliminate_degree0 (hx : jetDegree H ≤ x) (hy : jetDegree J ≤ y)
    (hp : 1 ≤ x) (hq : 1 ≤ y) : degreeOf 0 (eliminate H J) ≤ x + y - 1 := by
  unfold eliminate
  have h₁ := slope_degree H
  have h₂ := slope_degree J
  have h₃ := degree0_jetDegree H
  have h₄ := degree0_jetDegree J
  exact (degreeOf_sub_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans (by omega)))
theorem eliminate_height (H J : Law) :
    seedDegree (eliminate H J) ≤ seedDegree H + seedDegree J := by
  have h₂ := eliminate_degree H J 2
  have h₃ := Nat.mul_le_mul_left p (eliminate_degree H J 3)
  rw [Nat.mul_add] at h₃
  unfold seedDegree
  omega
theorem eliminate_counts (hH : Counts g Γ H) (hJ : Counts g Γ J) :
    Counts g Γ (eliminate H J) := by
  intro z hz
  rw [eliminate,map_sub,map_mul,map_mul,hH z hz,hJ z hz,mul_zero,mul_zero,sub_zero]
end Quartz72
end
end

/- QuartzPlan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
abbrev d₀ : ℕ := 131071
abbrev sites : ℕ := 262144
abbrev target : ℕ := 178315
abbrev misses : ℕ := 192
abbrev slack : ℕ := 47052
abbrev cap : ℕ := 309234
abbrev far : ℕ := 215092
def cols (B w : ℕ) := ∑ l ∈ range (B+1), (min l w + 1)
def weights (B w : ℕ) := ∑ l ∈ range (B+1), l * (min l w + 1)
def area (B w m : ℕ) := ∑ l ∈ range (B+1),
  ∑ j ∈ range (min l w + 1), (m + min l w - l - 2*j)
def active (B w : ℕ) (limit : ℤ) :=
  ∑ l ∈ range (B+1), ((min l w + 1 : ℕ) : ℤ) * max 0 (limit - d₀ * (l : ℤ))
structure Plan where
  B : ℕ
  w : ℕ
  m : ℕ
  u : ℕ
  k : ℕ
  deriving DecidableEq
namespace Plan
variable (p : Plan)
def degree := p.B + 2*p.w
def time (t : ℤ) : ℤ := p.m * (target : ℤ) + p.u * (t-misses)
def big (t : ℤ) : ℤ :=
  cols p.B p.w * p.time t - d₀ * (weights p.B p.w : ℤ) -
    ((sites-t) * area p.B p.w p.m + t * area p.B p.w (p.m+p.u))
def small (x t : ℤ) : ℤ :=
  active (p.B-3) (p.w-1) (p.time t - 3*(d₀:ℤ) - x)
def bill (x t n : ℤ) : ℤ :=
  (sites-n) * area (p.B-3) (p.w-1) (p.m-1) +
    (n-x) * area (p.B-3) (p.w-1) (p.m-2) +
    (x-t) * area (p.B-3) (p.w-1) (p.m-3) +
    t * area (p.B-3) (p.w-1) (p.m+p.u-4)
def merit (r x t n : ℤ) : ℤ := p.k * p.big t - r * (p.small x t - p.bill x t n)
def regular : Prop := 3 ≤ p.B ∧ p.B ≤ 36 ∧ 1 ≤ p.w ∧ p.w ≤ 7 ∧ p.w ≤ p.B ∧
  17 ≤ p.m ∧ p.m ≤ 26 ∧ p.m+p.u = p.B+p.w ∧ 2 ≤ p.k ∧ p.k ≤ 26 ∧
  (10 + 89*(p.degree-1)) * (p.k+p.w) ≤ 79090
instance : Decidable p.regular := by unfold regular; infer_instance
end Plan
def interpolate (a b x y z : ℤ) : Prop := (a+b)*z = a*x+b*y
variable {a b x₀ x₁ x₂ t₀ t₁ t₂ n₀ n₁ n₂ : ℤ}
theorem interpolate.const (a b c : ℤ) : interpolate a b c c c := by
  unfold interpolate
  ring
theorem interpolate.sub (hx : interpolate a b x₀ x₁ x₂) (ht : interpolate a b t₀ t₁ t₂) :
    interpolate a b (x₀-t₀) (x₁-t₁) (x₂-t₂) := by
  unfold interpolate at *
  linear_combination hx - ht
theorem interpolate.add (hx : interpolate a b x₀ x₁ x₂) (ht : interpolate a b t₀ t₁ t₂) :
    interpolate a b (x₀+t₀) (x₁+t₁) (x₂+t₂) := by
  unfold interpolate at *
  linear_combination hx + ht
theorem interpolate.mul (hx : interpolate a b x₀ x₁ x₂) (c : ℤ) :
    interpolate a b (c*x₀) (c*x₁) (c*x₂) := by
  unfold interpolate at *
  linear_combination c * hx
theorem interpolate.mulR (hx : interpolate a b x₀ x₁ x₂) (c : ℤ) :
    interpolate a b (x₀*c) (x₁*c) (x₂*c) := by
  unfold interpolate at *
  linear_combination c * hx
theorem active_convex (B w : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : interpolate a b x₀ x₁ x₂) :
    (a+b)*active B w x₂ ≤ a*active B w x₀ + b*active B w x₁ := by
  rw [active,active,active,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  let k : ℤ := d₀ * (l : ℤ)
  have hu := hx.sub (interpolate.const a b k)
  have hh : (a+b) * max 0 (x₂-k) ≤ a * max 0 (x₀-k) + b * max 0 (x₁-k) := by
    by_cases h : 0 ≤ x₂-k
    · rw [max_eq_right h,show (a+b)*(x₂-k) = _ from hu]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) ha)
        (mul_le_mul_of_nonneg_left (le_max_right ..) hb)
    · rw [max_eq_left (le_of_not_ge h),mul_zero]
      exact add_nonneg (mul_nonneg ha (le_max_left ..)) (mul_nonneg hb (le_max_left ..))
  rw [mul_left_comm (a+b),mul_left_comm a,mul_left_comm b,← mul_add]
  exact mul_le_mul_of_nonneg_left hh (by positivity)
end Pressure
end Quartz72
end
end

/- QuartzPanel -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
abbrev Panel := MvPolynomial (Fin 4) L
abbrev Exp := Fin 4 →₀ ℕ
abbrev uVar : Panel := MvPolynomial.X 0
abbrev vVar : Panel := MvPolynomial.X 1
abbrev xVar : Panel := MvPolynomial.X 2
abbrev zVar : Panel := MvPolynomial.X 3
def jdeg (P : Panel) := weightedTotalDegree ![1,1,0,0] P
def ht (P : Panel) := weightedTotalDegree ![d₀,d₀,1,0] P
def grade (d : Exp) := d₀*(d 0 + d 1) + d 2
variable {P Q : Panel} {d : Exp} {i : Fin 4} {m n : ℕ}
theorem exp_weight (w : Fin 4 → ℕ) (d : Exp) :
    Finsupp.weight w d = d 0*w 0 + d 1*w 1 + d 2*w 2 + d 3*w 3 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four]
  simp only [smul_eq_mul]
theorem jdeg_le : jdeg P ≤ m ↔ ∀ d ∈ P.support, d 0 + d 1 ≤ m := by
  rw [jdeg,weightedTotalDegree,Finset.sup_le_iff]
  simp [exp_weight]
theorem ht_le : ht P ≤ m ↔ ∀ d ∈ P.support, grade d ≤ m := by
  rw [ht,weightedTotalDegree,Finset.sup_le_iff]
  simp [exp_weight,grade,Nat.add_mul,Nat.mul_comm d₀]
theorem jdeg_index (hd : d ∈ P.support) : d 0 + d 1 ≤ jdeg P := jdeg_le.mp le_rfl d hd
theorem height_index (hd : d ∈ P.support) : grade d ≤ ht P := ht_le.mp le_rfl d hd
theorem degree0 (P : Panel) : degreeOf 0 P ≤ jdeg P := by
  rw [degreeOf_eq_sup]
  exact Finset.sup_le_iff.mpr fun _ hd => (Nat.le_add_right ..).trans (jdeg_index hd)
theorem degree1 (P : Panel) : degreeOf 1 P ≤ jdeg P := by
  rw [degreeOf_eq_sup]
  exact Finset.sup_le_iff.mpr fun _ hd => (Nat.le_add_left ..).trans (jdeg_index hd)
theorem wt_var (w : Fin 4 → ℕ) (i : Fin 4) : weightedTotalDegree w (MvPolynomial.X i : Panel) =
    w i := by
  rw [MvPolynomial.X,weightedTotalDegree_monomial _ _ _ one_ne_zero,exp_weight]
  fin_cases i <;> simp
theorem wt_add (w : Fin 4 → ℕ) (P Q : Panel) :
    weightedTotalDegree w (P+Q) ≤ max (weightedTotalDegree w P) (weightedTotalDegree w Q) := by
  apply Finset.sup_le_iff.mpr
  intro d hd
  rcases mem_union.mp (support_add hd) with h|h
  · exact le_max_of_le_left (Finset.le_sup h)
  · exact le_max_of_le_right (Finset.le_sup h)
theorem wt_sum {ι : Type} (w : Fin 4 → ℕ) (s : Finset ι) (f : ι → Panel)
    (hf : ∀ i ∈ s, weightedTotalDegree w (f i) ≤ m) :
    weightedTotalDegree w (∑ i ∈ s, f i) ≤ m := by
  apply Finset.sup_le_iff.mpr
  intro d hd
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp (support_sum hd)
  exact (Finset.le_sup he).trans (hf i hi)
theorem monomial4 (d : Exp) (a : L) : monomial d a =
    MvPolynomial.C a * (uVar^(d 0) * vVar^(d 1) * xVar^(d 2) * zVar^(d 3)) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
theorem subst_monomial (f : Fin 4 → Panel) (d : Exp) (a : L) :
    bind₁ f (monomial d a) = MvPolynomial.C a *
      (f 0^(d 0) * f 1^(d 1) * f 2^(d 2) * f 3^(d 3)) := by
  simp only [monomial4,uVar,vVar,xVar,zVar,map_mul,map_pow,bind₁_C_right,bind₁_X_right]
theorem wt_subst (w : Fin 4 → ℕ) (P : Panel) (f : Fin 4 → Panel)
    (hf : ∀ d ∈ P.support,
      d 0 * weightedTotalDegree w (f 0) + d 1 * weightedTotalDegree w (f 1) +
      d 2 * weightedTotalDegree w (f 2) + d 3 * weightedTotalDegree w (f 3) ≤ m) :
    weightedTotalDegree w (bind₁ f P) ≤ m := by
  rw [P.as_sum,map_sum]
  apply wt_sum
  intro d hd
  rw [subst_monomial]
  refine (weightedTotalDegree_mul_le ..).trans ?_
  rw [weightedTotalDegree_C,zero_add]
  exact (weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
    ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
      ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
        (weightedTotalDegree_pow_le ..) (weightedTotalDegree_pow_le ..)))
      (weightedTotalDegree_pow_le ..))) (weightedTotalDegree_pow_le ..)).trans (hf d hd))
theorem derivative_index (hd : d ∈ (pderiv i P).support) :
    d + Finsupp.single i 1 ∈ P.support := by
  rw [mem_support_iff,coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
theorem jdeg_partial (i : Fin 4) (hi : i = 0 ∨ i = 1) (P : Panel) :
    jdeg (pderiv i P) ≤ jdeg P - 1 := by
  apply jdeg_le.mpr
  intro d hd
  have h := jdeg_index (derivative_index hd)
  rcases hi with rfl|rfl <;> simp at h <;> omega
theorem ht_partial (i : Fin 4) (hi : i = 0 ∨ i = 1) (P : Panel) :
    ht (pderiv i P) ≤ ht P - d₀ := by
  apply ht_le.mpr
  intro d hd
  have h := height_index (derivative_index hd)
  unfold grade at *
  rcases hi with rfl|rfl <;> simp at h <;> unfold d₀ at * <;> omega
end Pressure
end Quartz72
end
end

/- QuartzGrade -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {d : Exp} {i : Fin 4} {m n : ℕ}
theorem divide_iff : xVar^n ∣ P ↔ ∀ d ∈ P.support, n ≤ d 2 := by
  constructor
  · rintro ⟨Q,rfl⟩ d hd
    obtain ⟨a,ha,b,_,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
    rw [xVar,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
    rw [ha,Finsupp.add_apply,Finsupp.single_eq_same]
    exact Nat.le_add_right ..
  · intro h
    rw [P.as_sum]
    refine Finset.dvd_sum fun d hd => ?_
    rw [monomial4]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (h d hd)) _) _) _
theorem coeff_zero_of_divide (h : xVar^n ∣ P) (hd : d 2 < n) : P.coeff d = 0 := by
  by_contra he
  exact hd.not_ge (divide_iff.mp h d (mem_support_iff.mpr he))
theorem divide_partial (hi : i ≠ 2) (h : xVar^n ∣ P) : xVar^n ∣ pderiv i P := by
  refine divide_iff.mpr fun d hd => ?_
  have ht := divide_iff.mp h _ (derivative_index hd)
  simpa [hi] using ht
theorem divide_mul (h : xVar^m ∣ P) (h' : xVar^n ∣ Q) : xVar^(m+n) ∣ P*Q := by
  rw [pow_add]
  exact mul_dvd_mul h h'
theorem divide_cancel (h : xVar^(m+n) ∣ xVar^m*P) : xVar^n ∣ P := by
  rw [pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero _))).mp h
theorem divide_x (h : xVar^(n+1) ∣ xVar*P) : xVar^n ∣ P := by
  rw [add_comm n 1] at h
  exact divide_cancel (m := 1) (by rw [pow_one]; exact h)
theorem divide_product (h : xVar^n ∣ P) (hn : ¬xVar^(n+1) ∣ P)
    (hh : xVar^m ∣ P*Q) : xVar^(m-n) ∣ Q := by
  obtain ⟨R,rfl⟩ := h
  have hr : ¬ xVar ∣ R := by
    intro hc
    exact hn (by rw [pow_succ]; exact mul_dvd_mul_left _ hc)
  rcases le_total n m with he|he
  · apply (prime_X (i := (2 : Fin 4))).pow_dvd_of_dvd_mul_left _ hr
    apply divide_cancel (m := n)
    rw [Nat.add_sub_of_le he,← mul_assoc]
    exact hh
  · rw [Nat.sub_eq_zero_of_le he,pow_zero]
    exact one_dvd _
theorem divide_constant (c : L) (hc : c ≠ 0)
    (h : xVar^n ∣ MvPolynomial.C c * P) : xVar^n ∣ P := by
  have he : P = MvPolynomial.C c⁻¹ * (MvPolynomial.C c * P) := by
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
  rw [he]
  exact dvd_mul_of_dvd_right h _
def curtain (n : ℕ) : Submodule L Panel := (Ideal.span ({xVar^n} : Set Panel)).restrictScalars L
theorem mem_curtain : P ∈ curtain n ↔ xVar^n ∣ P := Ideal.mem_span_singleton
def trim (n : ℕ) : Panel →ₗ[L] Panel ⧸ curtain n := (curtain n).mkQ
theorem trim_zero : trim n P = 0 ↔ xVar^n ∣ P :=
  (Submodule.Quotient.mk_eq_zero _).trans mem_curtain
theorem trim_add (h : xVar^n ∣ P-Q) : trim n P = trim n Q :=
  sub_eq_zero.mp ((map_sub (trim n) P Q).symm.trans (trim_zero.mpr h))
end Pressure
end Quartz72
end
end

/- QuartzChart -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
structure Frame where
  α : L
  c₀ : L
  c₁ : L
namespace Frame
variable (A : Frame)
def center : Panel := MvPolynomial.C A.c₀ + MvPolynomial.C A.c₁ * zVar
def c (z : L) := A.c₀ + A.c₁*z
def fromHere : Fin 4 → Panel := ![A.center + xVar*uVar,uVar + xVar*vVar,
  xVar + MvPolynomial.C A.α,zVar]
def shift : Panel →ₐ[L] Panel := bind₁ A.fromHere
@[simp] theorem shift_C (a : L) : A.shift (MvPolynomial.C a) = MvPolynomial.C a := bind₁_C_right ..
@[simp] theorem shift_X (i : Fin 4) : A.shift (MvPolynomial.X i) = A.fromHere i := bind₁_X_right ..
@[simp] theorem shift_u : A.shift uVar = A.center + xVar*uVar := A.shift_X _
@[simp] theorem shift_v : A.shift vVar = uVar + xVar*vVar := A.shift_X _
@[simp] theorem shift_x : A.shift xVar = xVar + MvPolynomial.C A.α := A.shift_X _
@[simp] theorem shift_z : A.shift zVar = zVar := A.shift_X _
@[simp] theorem shift_center : A.shift A.center = A.center := by
  rw [center,map_add,map_mul,shift_C,shift_C,shift_z]
theorem shift_shape (P : Panel) :
    pderiv 0 (A.shift P) =
      xVar * A.shift (pderiv 0 P) + A.shift (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [shift_C,pderiv_C,map_zero,mul_zero,zero_add]
  | add P Q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X P j hp =>
    have ha : pderiv 0 (A.shift (MvPolynomial.X j)) =
        xVar * A.shift (pderiv 0 (MvPolynomial.X j)) + A.shift (pderiv 1 (MvPolynomial.X j)) := by
      fin_cases j <;>
        simp [fromHere,center,xVar,uVar,vVar,zVar,pderiv_X]
    rw [map_mul,pderiv_mul,pderiv_mul,pderiv_mul,hp,ha]
    simp only [map_add,map_mul]
    ring
theorem shift_slope (P : Panel) : pderiv 1 (A.shift P) = xVar * A.shift (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [shift_C,pderiv_C,map_zero,mul_zero]
  | add P Q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X P j hp =>
    have ha : pderiv 1 (A.shift (MvPolynomial.X j)) =
        xVar * A.shift (pderiv 1 (MvPolynomial.X j)) := by
      fin_cases j <;>
        simp [fromHere,center,xVar,uVar,vVar,zVar,pderiv_X]
    rw [map_mul,pderiv_mul,pderiv_mul,hp,ha]
    simp only [map_add,map_mul]
    ring
theorem shift₂ {P : Panel} (hv : pderiv 1 (pderiv 1 P) = 0) :
    pderiv 0 (pderiv 0 (A.shift P)) =
      xVar^2 * A.shift (pderiv 0 (pderiv 0 P)) +
      2*xVar * A.shift (pderiv 0 (pderiv 1 P)) := by
  have hx : pderiv 0 xVar = 0 := by simp [xVar,pderiv_X]
  rw [shift_shape,map_add,pderiv_mul,hx,shift_shape,shift_shape,hv,map_zero,pderiv_comm 1 0 P]
  ring
theorem shift₃ {P : Panel} (hv : pderiv 1 (pderiv 1 P) = 0) :
    pderiv 0 (pderiv 0 (pderiv 0 (A.shift P))) =
      xVar^3 * A.shift (pderiv 0 (pderiv 0 (pderiv 0 P))) +
      3*xVar^2 * A.shift (pderiv 0 (pderiv 0 (pderiv 1 P))) := by
  have hx : pderiv 0 xVar = 0 := by simp [xVar,pderiv_X]
  have hh : pderiv 0 (2 : Panel) = 0 := by
    have hc : (MvPolynomial.C (2:L) : Panel) = 2 := map_ofNat _ _
    rw [← hc,pderiv_C]
  rw [A.shift₂ hv,map_add,pderiv_mul,pderiv_pow,hx,pderiv_mul,pderiv_mul,hx,hh,
    shift_shape,shift_shape,pderiv_comm 1 0 (pderiv 0 P),pderiv_comm 1 0 P,
    pderiv_comm 1 0 (pderiv 1 P),hv,map_zero,map_zero]
  ring
end Frame
end Pressure
end Quartz72
end
end

/- QuartzMove -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def scale : Panel →ₐ[L] Panel := bind₁ ![xVar*uVar,uVar+xVar*vVar,xVar,zVar]
@[simp] theorem scale_C (a : L) : scale (MvPolynomial.C a) = MvPolynomial.C a := bind₁_C_right ..
@[simp] theorem scale_X (i : Fin 4) :
    scale (MvPolynomial.X i) = ![xVar*uVar,uVar+xVar*vVar,xVar,zVar] i := bind₁_X_right ..
@[simp] theorem scale_u : scale uVar = xVar*uVar := scale_X _
@[simp] theorem scale_v : scale vVar = uVar+xVar*vVar := scale_X _
@[simp] theorem scale_x : scale xVar = xVar := scale_X _
@[simp] theorem scale_z : scale zVar = zVar := scale_X _
namespace Frame
variable (A : Frame)
def move : Panel →ₐ[L] Panel := bind₁ ![uVar+A.center,vVar,xVar+MvPolynomial.C A.α,zVar]
@[simp] theorem move_C (a : L) : A.move (MvPolynomial.C a) = MvPolynomial.C a := bind₁_C_right ..
@[simp] theorem move_X (i : Fin 4) :
    A.move (MvPolynomial.X i) = ![uVar+A.center,vVar,xVar+MvPolynomial.C A.α,zVar] i := bind₁_X_right ..
@[simp] theorem move_u : A.move uVar = uVar+A.center := A.move_X _
@[simp] theorem move_v : A.move vVar = vVar := A.move_X _
@[simp] theorem move_x : A.move xVar = xVar + MvPolynomial.C A.α := A.move_X _
@[simp] theorem move_z : A.move zVar = zVar := A.move_X _
@[simp] theorem move_center (B : Frame) : A.move B.center = B.center := by
  rw [center,map_add,map_mul,move_C,move_C,move_z]
def reverse : Frame := ⟨-A.α,-A.c₀,-A.c₁⟩
@[simp] theorem reverse_reverse : A.reverse.reverse = A := by simp [reverse]
@[simp] theorem reverse_center : A.reverse.center = -A.center := by
  simp [reverse,center,neg_mul,add_comm]
@[simp] theorem move_back (P : Panel) : A.reverse.move (A.move P) = P := by
  have he : A.reverse.move.comp A.move = AlgHom.id L Panel := by
    ext i : 1
    fin_cases i <;> simp [reverse,center,uVar,vVar,xVar,zVar] <;> ring
  exact DFunLike.congr_fun he _
theorem shift_scale (P : Panel) : A.shift P = scale (A.move P) := by
  have he : A.shift = scale.comp A.move := by
    ext i : 1
    fin_cases i <;> simp [fromHere,center,uVar,vVar,xVar,zVar] <;> ring
  exact DFunLike.congr_fun he _
theorem move_wt (w : Fin 4 → ℕ) (P : Panel) {m : ℕ}
    (h : ∀ d ∈ P.support, d 0 * max (w 0) (w 3) + d 1*w 1 + d 2*w 2 + d 3*w 3 ≤ m) :
    weightedTotalDegree w (A.move P) ≤ m := by
  have hc : weightedTotalDegree w A.center ≤ w 3 := by
    refine (wt_add ..).trans (max_le ?_ ?_)
    · rw [weightedTotalDegree_C]; exact Nat.zero_le _
    · refine (weightedTotalDegree_mul_le ..).trans ?_
      rw [weightedTotalDegree_C,zero_add,wt_var]
  have hu : weightedTotalDegree w (uVar + A.center) ≤ max (w 0) (w 3) := by
    refine (wt_add ..).trans (max_le_max ?_ hc)
    rw [wt_var]
  have hx : weightedTotalDegree w (xVar + MvPolynomial.C A.α) ≤ w 2 := by
    refine (wt_add ..).trans ?_
    rw [wt_var,weightedTotalDegree_C,max_eq_left (Nat.zero_le _)]
  apply wt_subst
  intro d hd
  have hv : weightedTotalDegree w vVar ≤ w 1 := le_of_eq (wt_var ..)
  have hz : weightedTotalDegree w zVar ≤ w 3 := le_of_eq (wt_var ..)
  exact le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv))
    (Nat.mul_le_mul_left _ hx)) (Nat.mul_le_mul_left _ hz)) (h d hd)
theorem move_jdeg (P : Panel) : jdeg (A.move P) ≤ jdeg P := by
  apply A.move_wt
  intro d hd
  simpa using jdeg_index hd
theorem move_slope (P : Panel) : degreeOf 1 (A.move P) ≤ degreeOf 1 P := by
  rw [← weightedTotalDegree_piSingle]
  apply A.move_wt
  intro d hd
  have hh : d 1 ≤ degreeOf 1 P := degreeOf_le_iff.mp le_rfl _ hd
  simpa [Pi.single_apply] using hh
theorem move_seed (P : Panel) : degreeOf 3 (A.move P) ≤ degreeOf 3 P + jdeg P := by
  rw [← weightedTotalDegree_piSingle]
  apply A.move_wt
  intro d hd
  have hh : d 3 ≤ degreeOf 3 P := degreeOf_le_iff.mp le_rfl _ hd
  have hu := jdeg_index hd
  simp
  omega
end Frame
end Pressure
end Quartz72
end
end

/- QuartzRise -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def rise (d : Exp) := d + Finsupp.single 2 (d 0+d 1)
theorem rise_inj : Function.Injective rise := by
  intro d e h
  have h₀ := DFunLike.congr_fun h 0
  have h₁ := DFunLike.congr_fun h 1
  simp [rise] at h₀ h₁
  unfold rise at h
  rw [h₀,h₁] at h
  exact add_right_cancel h
def stretch (P : Panel) := ∑ d ∈ P.support, monomial (rise d) (P.coeff d)
def high (P : Panel) := ∑ d ∈ P.support, d 1 • monomial (rise d) (P.coeff d)
variable {P : Panel} {d : Exp} {n : ℕ}
theorem coeff_stretch (hd : d ∈ P.support) : (stretch P).coeff (rise d) = P.coeff d := by
  rw [stretch,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
  intro e _ he
  rw [coeff_monomial,ite_eq_right (rise_inj.ne he)]
theorem coeff_high (hd : d ∈ P.support) (h : d 1 = 1) :
    (high P).coeff (rise d) = P.coeff d := by
  rw [high,coeff_sum,sum_eq_single_of_mem d hd,h,one_smul,coeff_monomial,ite_eq_left rfl]
  intro e _ he
  rw [coeff_smul,coeff_monomial,ite_eq_right (rise_inj.ne he),smul_zero]
theorem scale_mono (h : d 1 ≤ 1) (c : L) :
    vVar * pderiv 1 (scale (monomial d c)) = d 1 • monomial (rise d) c ∧
    xVar * monomial (rise d) c =
      xVar * scale (monomial d c) - uVar * pderiv 1 (scale (monomial d c)) := by
  rw [rise,monomial_add_single,monomial4]
  simp only [map_mul,map_pow,scale_C,scale_u,scale_v,scale_x,scale_z]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hd|hd <;>
    simp [hd,vVar,uVar,xVar,zVar,pderiv_X,pow_add,mul_pow] <;>
    (try constructor) <;> ring
theorem scale_top (h : degreeOf 1 P ≤ 1) :
    vVar * pderiv 1 (scale P) = high P ∧
    xVar * stretch P = xVar * scale P - uVar * pderiv 1 (scale P) := by
  have he : scale P = ∑ d ∈ P.support, scale (monomial d (P.coeff d)) := by
    rw [← map_sum,← P.as_sum]
  rw [he,map_sum,high,stretch,mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  constructor
  · exact sum_congr rfl fun d hd => (scale_mono (degreeOf_le_iff.mp h d hd) _).1
  · exact sum_congr rfl fun d hd => (scale_mono (degreeOf_le_iff.mp h d hd) _).2
theorem scale_bottom (h : degreeOf 1 P ≤ 1) (hq : xVar^(n+1) ∣ scale P)
    (hd : d ∈ P.support) :
    n ≤ d 2+d 0+d 1 ∧ (d 1 = 1 → n ≤ d 2+d 0) := by
  obtain ⟨ha,hb⟩ := scale_top h
  have hp := divide_partial (i := 1) (by decide) hq
  have hs : xVar^n ∣ stretch P :=
    divide_x (hb.symm ▸ dvd_sub (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _))
  have hh : xVar^(n+1) ∣ high P := ha ▸ dvd_mul_of_dvd_right hp _
  constructor
  · have he : rise d ∈ (stretch P).support :=
      mem_support_iff.mpr ((coeff_stretch hd).symm ▸ mem_support_iff.mp hd)
    simpa [rise,add_assoc] using divide_iff.mp hs _ he
  · intro hv
    have he : rise d ∈ (high P).support :=
      mem_support_iff.mpr ((coeff_high hd hv).symm ▸ mem_support_iff.mp hd)
    have hb' := divide_iff.mp hh _ he
    simp [rise,hv] at hb'
    omega
end Pressure
end Quartz72
end
end

/- QuartzContact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def mixed (P : Panel) := pderiv 0 (pderiv 1 P)
def tip (P : Panel) := pderiv 0 (mixed P)
theorem flat {P : Panel} (hv : degreeOf 1 P ≤ 1) : pderiv 1 (pderiv 1 P) = 0 :=
  pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
    ((degreeOf_pderiv_le_sub_one 1 P).trans (by omega)))
theorem mixed_ht (P : Panel) : ht (mixed P) ≤ ht P - 2*d₀ := by
  have h₀ := ht_partial 0 (.inl rfl) (pderiv 1 P)
  have h₁ := ht_partial 1 (.inr rfl) P
  rw [show 2*d₀ = d₀ + d₀ by ring, ← Nat.sub_sub]
  exact h₀.trans (Nat.sub_le_sub_right h₁ _)
theorem tip_ht (P : Panel) : ht (tip P) ≤ ht P - 3*d₀ := by
  have h₀ := ht_partial 0 (.inl rfl) (mixed P)
  have h₁ := mixed_ht P
  rw [show 3*d₀ = 2*d₀ + d₀ by ring, ← Nat.sub_sub]
  exact h₀.trans (Nat.sub_le_sub_right h₁ _)
theorem mixed_deg (P : Panel) : jdeg (mixed P) ≤ jdeg P - 2 := by
  have h₀ := jdeg_partial 0 (.inl rfl) (pderiv 1 P)
  have h₁ := jdeg_partial 1 (.inr rfl) P
  unfold mixed
  omega
theorem tip_deg (P : Panel) : jdeg (tip P) ≤ jdeg P - 3 := by
  have h₀ := jdeg_partial 0 (.inl rfl) (mixed P)
  have h₁ := mixed_deg P
  unfold tip
  omega
namespace Frame
variable {A : Frame} {P : Panel}
theorem mixed_dvd₂ (hv : degreeOf 1 P ≤ 1) (hq : xVar^2 ∣ A.shift P) :
    xVar^1 ∣ A.shift (mixed P) := by
  have hh := divide_partial (i := 0) (by decide) (divide_partial (i := 0) (by decide) hq)
  rw [A.shift₂ (flat hv)] at hh
  have hu := (dvd_add_right (dvd_mul_right _ _)).mp hh
  rw [mul_comm (2 : Panel),mul_assoc] at hu
  have hc : (2 : L) ≠ 0 := by
    change ((2 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  refine divide_constant _ hc ?_
  rw [show (MvPolynomial.C (2:L) : Panel) = 2 from map_ofNat _ _]
  exact divide_x hu
theorem tip_dvd₃ (hv : degreeOf 1 P ≤ 1) (hq : xVar^3 ∣ A.shift P) :
    xVar^1 ∣ A.shift (tip P) := by
  have hh := divide_partial (i := 0) (by decide)
    (divide_partial (i := 0) (by decide) (divide_partial (i := 0) (by decide) hq))
  rw [A.shift₃ (flat hv)] at hh
  have hu := (dvd_add_right (dvd_mul_right _ _)).mp hh
  rw [mul_comm (3 : Panel),mul_assoc] at hu
  have hc : (3 : L) ≠ 0 := by
    change ((3 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  refine divide_constant _ hc ?_
  rw [show (MvPolynomial.C (3:L) : Panel) = 3 from map_ofNat _ _]
  exact divide_cancel (m := 2) hu
theorem mixed_dvd₄ (hv : degreeOf 1 P ≤ 1) (hq : xVar^4 ∣ A.shift P) :
    xVar^2 ∣ A.shift (mixed P) := by
  have hh := divide_partial (i := 1) (by decide) hq
  rw [shift_slope] at hh
  have hu := divide_partial (i := 0) (by decide) (divide_x (n := 3) hh)
  rw [shift_shape,flat hv,map_zero,add_zero] at hu
  exact divide_x hu
end Frame
end Pressure
end Quartz72
end
end

/- QuartzSheet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Row := MvPolynomial (Fin 2) L
abbrev Ex := Fin 2 →₀ ℕ
def powers (n : ℕ × ℕ) : Ex := Finsupp.equivFunOnFinite.symm ![n.1,n.2]
@[simp] theorem powers₀ (a : ℕ × ℕ) : powers a 0 = a.1 := rfl
@[simp] theorem powers₁ (a : ℕ × ℕ) : powers a 1 = a.2 := rfl
theorem powers_inj : Function.Injective powers := by
  intro x y h
  exact Prod.ext (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
def points (u v : ℕ) : Finset Ex := ((range u) ×ˢ (range v)).image powers
variable {u v w n : ℕ} {d : Ex} {P Q : Row}
theorem mem_points : d ∈ points u v ↔ d 0 < u ∧ d 1 < v := by
  simp only [points,mem_image,mem_product,mem_range]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ha
  · intro h
    refine ⟨(d 0,d 1),h,?_⟩
    ext i
    fin_cases i <;> rfl
def rect (u v : ℕ) : Submodule L Row := restrictSupport L ↑(points u v)
theorem mem_rect : P ∈ rect u v ↔ ∀ d ∈ P.support, d 0 < u ∧ d 1 < v := by
  simp only [rect,mem_restrictSupport_iff,Set.subset_def,mem_coe,mem_points]
instance rect_finite (u v : ℕ) : Module.Finite L (rect u v) := by
  exact MvPolynomial.restrictSupport_finite (points u v).finite_toSet
theorem rect_finrank (u v : ℕ) : finrank L (rect u v) = u * v := by
  rw [rect,finrank_restrictSupport_finset,points,card_image_of_injective _ powers_inj,
    card_product,card_range,card_range]
theorem rect_of_degree (h₀ : degreeOf 0 P < u) (h₁ : degreeOf 1 P < v) : P ∈ rect u v :=
  mem_rect.mpr fun _ hd => ⟨(le_degreeOf_of_mem_support 0 hd).trans_lt h₀,
    (le_degreeOf_of_mem_support 1 hd).trans_lt h₁⟩
theorem degree_of_rect (h : P ∈ rect u v) (hp : P ≠ 0) :
    degreeOf 0 P < u ∧ degreeOf 1 P < v := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  obtain ⟨a,b⟩ := mem_rect.mp h m hm
  rw [degreeOf_eq_sup,degreeOf_eq_sup]
  exact ⟨(Finset.sup_lt_iff ((Nat.zero_le _).trans_lt a)).mpr fun d hd => (mem_rect.mp h d hd).1,
    (Finset.sup_lt_iff ((Nat.zero_le _).trans_lt b)).mpr fun d hd => (mem_rect.mp h d hd).2⟩
theorem rect_mul (h : P ∈ rect u v) (h₀ : u = 0 ∨ degreeOf 0 Q + u ≤ w)
    (h₁ : v = 0 ∨ degreeOf 1 Q + v ≤ n) : Q * P ∈ rect w n := by
  by_cases hp : P = 0
  · simp [hp]
  obtain ⟨a,b⟩ := degree_of_rect h hp
  refine rect_of_degree ((degreeOf_mul_le ..).trans_lt ?_) ((degreeOf_mul_le ..).trans_lt ?_)
  · omega
  · omega
variable {T : Type} [AddCommGroup T] [Module L T]
structure Clause (T : Type) [AddCommGroup T] [Module L T] where
  width : ℕ
  height : ℕ
  cols : ℕ
  rows : ℕ
  factor : Row
  ne : factor ≠ 0
  horizontal : cols = 0 ∨ degreeOf 0 factor + cols ≤ width
  vertical : rows = 0 ∨ degreeOf 1 factor + rows ≤ height
  lhs : T →ₗ[L] Row
  shape : ∀ a, lhs a ∈ rect width height
namespace Clause
def cost (c : Clause T) := c.width * c.height - c.cols * c.rows
abbrev source (c : Clause T) := ↥(rect c.cols c.rows)
abbrev target (c : Clause T) := ↥(rect c.width c.height)
variable {ι : Type}
def combine (C : ι → Clause T) :
    (T × ((i : ι) → (C i).source)) →ₗ[L] ((i : ι) → (C i).target) where
  toFun p i := ⟨(C i).lhs p.1 - (C i).factor * (p.2 i).val,
    Submodule.sub_mem _ ((C i).shape _)
      (rect_mul (p.2 i).property (C i).horizontal (C i).vertical)⟩
  map_add' p q := by
    ext i : 1
    apply Subtype.ext
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add,mul_add]
    abel
  map_smul' a p := by
    ext i : 1
    apply Subtype.ext
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,map_smul,
      RingHom.id_apply,smul_sub,mul_smul_comm]
theorem select [Fintype ι] [Module.Finite L T] (C : ι → Clause T)
    (hc : ∑ i, (C i).cost < finrank L T) :
    ∃ a : T, a ≠ 0 ∧ ∀ i, (C i).factor ∣ (C i).lhs a := by
  have hd : finrank L ((i : ι) → (C i).target) <
      finrank L (T × ((i : ι) → (C i).source)) := by
    rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
    simp only [target,source,rect_finrank]
    refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold cost; omega
  obtain ⟨⟨a,b⟩,hab,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := combine C) hd)
  have he (i : ι) : (C i).lhs a = (C i).factor * (b i).val := by
    have := congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hab) i)
    exact sub_eq_zero.mp this
  refine ⟨a,?_,fun i => ⟨(b i).val,he i⟩⟩
  intro ha
  apply hn
  refine Prod.ext ha ?_
  funext i
  apply Subtype.ext
  exact (mul_eq_zero.mp ((he i).symm.trans (ha ▸ map_zero _))).resolve_left (C i).ne
end Clause
end Sheet
end Quartz72
end
end

/- QuartzSeries -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Ix (B C : ℕ) := Fin (B+1) × Fin (C+1)
abbrev Series (B C D h : ℕ) :=
  (i : Ix B C) → ↥(Polynomial.degreeLT L (h - D * (i.1 : ℕ)))
instance finite_lt (n : ℕ) : Module.Finite L (Polynomial.degreeLT L n) :=
  Module.Finite.equiv (Polynomial.degreeLTEquiv L n).symm
variable {B C D h : ℕ}
theorem dimension (B C D h : ℕ) :
    finrank L (Series B C D h) =
      (C+1) * ∑ j : Fin (B+1), (h-D*(j:ℕ)) := by
  rw [finrank_pi_fintype,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv L _),finrank_pi,Fintype.card_fin,
    sum_const,card_univ,smul_eq_mul]
def read (Q : Series B C D h) (u : Polynomial L) (z : L) : Polynomial L :=
  ∑ i, (Q i).val * u ^ (i.1 : ℕ) * Polynomial.C z ^ (i.2 : ℕ)
theorem read_degree (Q : Series B C D h) {u : Polynomial L} (z : L) (hu : u.natDegree ≤ D) :
    (read Q u z).degree < h := by
  rw [← Polynomial.mem_degreeLT]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Polynomial.mem_degreeLT]
  by_cases hz : (Q i).val = 0
  · simp [hz]
  have hr := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
    (Polynomial.mem_degreeLT.mp (Q i).property)
  have h₁ := Polynomial.natDegree_mul_le (p := (Q i).val) (q := u ^ (i.1 : ℕ))
  rw [Polynomial.natDegree_pow] at h₁
  have h₂ := Nat.mul_le_mul_left (i.1 : ℕ) hu
  rw [Nat.mul_comm _ D] at h₂
  refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  have hn := Polynomial.natDegree_mul_le (p := (Q i).val * u ^ (i.1 : ℕ))
    (q := Polynomial.C z ^ (i.2 : ℕ))
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_C] at hn
  omega
def key (i : Ix B C) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm
  ![(i.1 : ℕ),0,0,(i.2 : ℕ)]
theorem key_inj : Function.Injective (key (B := B) (C := C)) := by
  intro x y hxy
  exact Prod.ext (Fin.ext (DFunLike.congr_fun hxy 0)) (Fin.ext (DFunLike.congr_fun hxy 3))
def law (Q : Series B C D h) : Law :=
  ∑ i, monomial (key i) (algebraMap (Polynomial L) XField (Q i).val)
theorem law_ne {Q : Series B C D h} (hQ : Q ≠ 0) : law Q ≠ 0 := by
  intro he
  apply hQ
  funext i
  apply Subtype.ext
  apply RatFunc.algebraMap_injective L
  have hc := congrArg (fun P : Law => P.coeff (key i)) he
  change (law Q).coeff (key i) = (0 : Law).coeff (key i) at hc
  rw [law,coeff_sum,sum_eq_single_of_mem i (mem_univ _),coeff_monomial,ite_eq_left rfl] at hc
  · change algebraMap (Polynomial L) XField (Q i).val = algebraMap (Polynomial L) XField 0
    rw [map_zero]
    exact hc
  · intro j hj hne
    rw [coeff_monomial,ite_eq_right (fun h => hne (key_inj h))]
theorem law_lim (Q : Series B C D h) (j : Fin 4) (n : ℕ)
    (hk : ∀ i : Ix B C, key i j ≤ n) : degreeOf j (law Q) ≤ n := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i _ => ?_)
  by_cases hn : algebraMap (Polynomial L) XField (Q i).val = 0
  · simp [hn]
  · rw [degreeOf_monomial_eq _ _ hn]
    exact hk i
theorem law_degree (Q : Series B C D h) :
    degreeOf 0 (law Q) ≤ B ∧ degreeOf 1 (law Q) = 0 ∧ degreeOf 2 (law Q) = 0 ∧
    degreeOf 3 (law Q) ≤ C :=
  ⟨law_lim Q _ _ fun i => Nat.le_of_lt_succ i.1.isLt,
    Nat.eq_zero_of_le_zero (law_lim Q _ _ fun _ => le_rfl),
    Nat.eq_zero_of_le_zero (law_lim Q _ _ fun _ => le_rfl),
    law_lim Q _ _ fun i => Nat.le_of_lt_succ i.2.isLt⟩
theorem law_eval (Q : Series B C D h) (g : Decoders) (z : K) :
    eval (Curve.scalarPoint g z) (law Q) =
      algebraMap (Polynomial L) XField (read Q (liftPoly (g z)) (algebraMap K L z)) := by
  rw [law,read,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four,
    map_mul,map_mul,map_pow,map_pow,RatFunc.algebraMap_C]
  change _ * (physical (g z) ^ (i.1 : ℕ) * (0 : XField) ^ 0 * 0 ^ 0 *
    seed z ^ (i.2 : ℕ)) = _
  rw [pow_zero,mul_one,mul_one,← mul_assoc]
  rfl
end Sheet
end Quartz72
end
end

/- QuartzBand -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Wall := Polynomial Row
def Band (s u v : ℕ) (P : Wall) : Prop :=
  ∀ j, degreeOf 0 (P.coeff j) ≤ u + s*j ∧ degreeOf 1 (P.coeff j) ≤ v
variable {s u v w n : ℕ} {P Q : Wall}
theorem Band.mono (hP : Band s u v P) (hu : u ≤ w) (hv : v ≤ n) : Band s w n P :=
  fun j => ⟨(hP j).1.trans (Nat.add_le_add_right hu _),(hP j).2.trans hv⟩
theorem Band.add (hP : Band s u v P) (hQ : Band s u v Q) : Band s u v (P+Q) := by
  intro j
  rw [Polynomial.coeff_add]
  exact ⟨(degreeOf_add_le ..).trans (max_le (hP j).1 (hQ j).1),
    (degreeOf_add_le ..).trans (max_le (hP j).2 (hQ j).2)⟩
theorem Band.sum {ι : Type} (S : Finset ι) (f : ι → Wall)
    (hF : ∀ i ∈ S, Band s u v (f i)) : Band s u v (∑ i ∈ S, f i) := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact ⟨(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => (hF i hi j).1),
    (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => (hF i hi j).2)⟩
theorem Band.mul (hP : Band s u v P) (hQ : Band s w n Q) :
    Band s (u+w) (v+n) (P*Q) := by
  intro j
  rw [Polynomial.coeff_mul]
  constructor
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => ?_)
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (hP i.1).1 (hQ i.2).1).trans ?_)
    rw [← mem_antidiagonal.mp hi,Nat.mul_add]
    omega
  · exact (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i _ =>
      (degreeOf_mul_le ..).trans (Nat.add_le_add (hP i.1).2 (hQ i.2).2))
theorem Band.C {R : Row} (h₀ : degreeOf 0 R ≤ u) (h₁ : degreeOf 1 R ≤ v) :
    Band s u v (Polynomial.C R) := by
  intro j
  cases j with
  | zero => simpa using And.intro h₀ h₁
  | succ j => simp
theorem Band.pow (hP : Band s u v P) (e : ℕ) : Band s (u*e) (v*e) (P^e) := by
  induction e with
  | zero =>
    rw [pow_zero,mul_zero,mul_zero,← map_one Polynomial.C]
    exact Band.C (by simp) (by simp)
  | succ j ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ]
    exact ih.mul hP
def axis : Wall := Polynomial.C (MvPolynomial.X 0)
def label : Wall := Polynomial.C (MvPolynomial.X 1)
def tangent (c : L) : Wall := Polynomial.C (MvPolynomial.C c) + axis * Polynomial.X
theorem axis_band : Band s 1 0 axis :=
  Band.C (R := MvPolynomial.X 0) (degreeOf_X_self 0).le
    (degreeOf_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)).le
theorem label_band : Band s 0 1 label :=
  Band.C (R := MvPolynomial.X 1)
    (degreeOf_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)).le (degreeOf_X_self 1).le
theorem tangent_band (c : L) : Band 1 0 0 (tangent c) := by
  refine Band.add (Band.C (by simp) (by simp)) ?_
  intro j
  rw [axis,Polynomial.coeff_C_mul_X]
  by_cases hj : j = 1
  · rw [ite_eq_left hj,hj,degreeOf_X_self,degreeOf_X_of_ne (by decide)]
    exact ⟨le_rfl,le_rfl⟩
  · simp [hj]
theorem scalar_band (s : ℕ) (P : Polynomial L) : Band s 0 0 (P.map MvPolynomial.C) := by
  intro j
  simp [Polynomial.coeff_map]
end Sheet
end Quartz72
end
end

/- QuartzWall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h : ℕ}
def site (α : L) (u : Wall) (Q : Series B C D h) : Wall :=
  ∑ i, ((Polynomial.taylor α (Q i).val).map MvPolynomial.C) *
    u ^ (i.1 : ℕ) * label ^ (i.2 : ℕ)
theorem site_band {u : Wall} {s v : ℕ} (hu : Band s v 0 u)
    (α : L) (Q : Series B C D h) : Band s (v*B) C (site α u Q) := by
  refine Band.sum _ _ fun i _ => ?_
  refine Band.mono (((scalar_band s (Polynomial.taylor α (Q i).val)).mul
    (hu.pow (i.1 : ℕ))).mul (label_band.pow (i.2 : ℕ))) ?_ ?_
  · simpa only [zero_mul,zero_add,add_zero] using Nat.mul_le_mul_left v (Nat.le_of_lt_succ i.1.isLt)
  · simpa only [zero_mul,zero_add,one_mul] using Nat.le_of_lt_succ i.2.isLt
def row (α : L) (u : Wall) (j : ℕ) : Series B C D h →ₗ[L] Row where
  toFun Q := (site α u Q).coeff j
  map_add' P Q := by
    simp only [site,Pi.add_apply,Submodule.coe_add,map_add,Polynomial.map_add,
      add_mul,sum_add_distrib,Polynomial.coeff_add]
  map_smul' a Q := by
    simp only [site,Pi.smul_apply,Submodule.coe_smul,map_smul,RingHom.id_apply]
    simp only [Polynomial.smul_eq_C_mul,Polynomial.map_mul,Polynomial.map_C,mul_assoc]
    rw [← mul_sum,Polynomial.coeff_C_mul,MvPolynomial.smul_eq_C_mul]
theorem row_slope (α c : L) (j : ℕ) (Q : Series B C D h) :
    row α (tangent c) j Q ∈ rect (j+1) (C+1) := by
  have ha := site_band (tangent_band c) α Q j
  simp only [zero_mul,zero_add,add_zero,one_mul] at ha
  exact rect_of_degree (Nat.lt_succ_of_le ha.1) (Nat.lt_succ_of_le ha.2)
theorem row_value (α : L) (j : ℕ) (Q : Series B C D h) :
    row α axis j Q ∈ rect (B+1) (C+1) := by
  have ha := site_band (s := 0) axis_band α Q j
  simp only [zero_mul,zero_add,add_zero,one_mul] at ha
  exact rect_of_degree (Nat.lt_succ_of_le ha.1) (Nat.lt_succ_of_le ha.2)
end Sheet
end Quartz72
end
end
end UnitRevisedNorth051

section UnitRevisedNorth052
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzPour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h : ℕ}
def fall (u : Polynomial L) (z : L) : Row →+* Polynomial L :=
  eval₂Hom Polynomial.C ![u,Polynomial.C z]
def pour (u : Polynomial L) (z : L) : Wall →+* Polynomial L :=
  Polynomial.eval₂RingHom (fall u z) Polynomial.X
theorem pour_C (u : Polynomial L) (z : L) (R : Row) :
    pour u z (Polynomial.C R) = fall u z R := Polynomial.eval₂_C ..
theorem pour_X (u : Polynomial L) (z : L) :
    pour u z Polynomial.X = Polynomial.X := Polynomial.eval₂_X ..
theorem pour_axis (u : Polynomial L) (z : L) : pour u z axis = u := by
  rw [axis,pour_C,fall,eval₂Hom_X']
  rfl
theorem pour_label (u : Polynomial L) (z : L) : pour u z label = Polynomial.C z := by
  rw [label,pour_C,fall,eval₂Hom_X']
  rfl
theorem pour_tangent (u : Polynomial L) (z c : L) :
    pour u z (tangent c) = Polynomial.C c + u * Polynomial.X := by
  rw [tangent,map_add,map_mul,pour_axis,pour_X,pour_C,fall,eval₂Hom_C]
theorem pour_scalar (u : Polynomial L) (z : L) (P : Polynomial L) :
    pour u z (P.map MvPolynomial.C) = P := by
  have hh : (fall u z).comp MvPolynomial.C = Polynomial.C :=
    RingHom.ext fun a => eval₂Hom_C ..
  rw [pour,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_map,hh,Polynomial.eval₂_C_X]
theorem pour_site (Q : Series B C D h) (u f : Polynomial L) (z α : L) (t : Wall)
    (ht : pour u z t = Polynomial.taylor α f) :
    pour u z (site α t Q) = Polynomial.taylor α (read Q f z) := by
  rw [site,read,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_mul,map_pow,map_pow,pour_label,pour_scalar,ht,
    Polynomial.taylor_mul,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_pow,
    Polynomial.taylor_C]
theorem fall_base (u : Polynomial L) (z : L) (P : Row) :
    (fall u z P).eval 0 = eval ![u.eval 0,z] P := by
  have ht : (Polynomial.evalRingHom (0:L)).comp Polynomial.C = RingHom.id L :=
    RingHom.ext fun a => Polynomial.eval_C
  have hw : (fun i => Polynomial.evalRingHom (0:L) (![u,Polynomial.C z] i)) =
      ![u.eval 0,z] := by
    funext i
    fin_cases i
    · rfl
    · exact Polynomial.eval_C
  change (Polynomial.evalRingHom (0:L)) (fall u z P) = _
  rw [fall,map_eval₂Hom,ht,hw]
  rfl
theorem fall_dvd {u : Polynomial L} {z : L} {P : Row}
    (hh : eval ![u.eval 0,z] P = 0) : Polynomial.X ∣ fall u z P := by
  rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,fall_base]
  exact hh
theorem pour_order {u : Polynomial L} {z : L} {m : ℕ} {P : Wall}
    (ht : ∀ j < m, Polynomial.X ^ (m-j) ∣ fall u z (P.coeff j)) :
    Polynomial.X ^ m ∣ pour u z P := by
  rw [P.as_sum_range_C_mul_X_pow,map_sum]
  refine Finset.dvd_sum fun j _ => ?_
  rw [map_mul,map_pow,pour_C,pour_X]
  by_cases hj : j < m
  · have he := mul_dvd_mul (ht j hj) (dvd_refl (Polynomial.X ^ j))
    rwa [← pow_add,Nat.sub_add_cancel hj.le] at he
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (le_of_not_gt hj)) _
end Sheet
end Quartz72
end
end

/- QuartzStation -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e s r : ℕ}
structure Station (s r e : ℕ) where
  x : L
  y : L
  slope : Bool
  G : Row
  nz : G ≠ 0
  dx : degreeOf 0 G ≤ if slope then s else r
  dz : degreeOf 1 G ≤ e
def offset (y : L) : Row := MvPolynomial.X 0 - MvPolynomial.C y
theorem offset_ne (y : L) : offset y ≠ 0 := by
  intro he
  have h : (MvPolynomial.X 0 : Row) = MvPolynomial.C y := sub_eq_zero.mp he
  have ht := degreeOf_X_self (R := L) (0 : Fin 2)
  rw [h,degreeOf_C] at ht
  exact Nat.zero_ne_one ht
theorem offset_deg₀ (y : L) : degreeOf 0 (offset y) ≤ 1 := by
  exact (degreeOf_sub_le ..).trans (max_le (degreeOf_X_self _).le (by simp))
theorem offset_deg₁ (y : L) : degreeOf 1 (offset y) ≤ 0 := by
  exact (degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne (by decide)).le (by simp))
namespace Station
variable (A : Station s r e)
def covers (f : Polynomial L) (z : L) : Prop :=
  if A.slope then
    f.eval A.x = A.y → eval ![f.derivative.eval A.x,z] A.G = 0
  else
    f.eval A.x ≠ A.y → eval ![f.eval A.x,z] A.G = 0
def extra (v : ℕ) : ℕ := if A.slope then 0 else v
def orders (m v : ℕ) := m + A.extra v
def width (B j : ℕ) := if A.slope then j + 1 else B + 1
def power (m v j : ℕ) := if A.slope then m-j else v-j
def charge (m v j : ℕ) :=
  if A.slope then s*(m-j) else (m+v-j)+r*(v-j)
def factor (m v j : ℕ) : Row :=
  if A.slope then A.G ^ (m-j) else offset A.y ^ (m+v-j) * A.G ^ (v-j)
theorem factor_ne (m v j : ℕ) : A.factor m v j ≠ 0 := by
  unfold factor
  split
  · exact pow_ne_zero _ A.nz
  · exact mul_ne_zero (pow_ne_zero _ (offset_ne A.y)) (pow_ne_zero _ A.nz)
theorem factor_degree0 (m v j : ℕ) :
    degreeOf 0 (A.factor m v j) ≤ A.charge m v j := by
  unfold factor charge
  have ha := A.dx
  split
  · rename_i hA
    rw [ite_eq_left hA] at ha
    exact (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ ha).trans_eq (Nat.mul_comm ..))
  · rename_i hA
    rw [ite_eq_right hA] at ha
    refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_ ?_)
    · exact (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ (offset_deg₀ A.y)).trans_eq
        (Nat.mul_one _))
    · exact (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ ha).trans_eq (Nat.mul_comm ..))
theorem factor_degree1 (m v j : ℕ) :
    degreeOf 1 (A.factor m v j) ≤ A.power m v j * e := by
  unfold factor power
  split
  · exact (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.dz)
  · refine (degreeOf_mul_le ..).trans ?_
    have hv := (degreeOf_pow_le 1 (offset A.y) (m+v-j)).trans
      (Nat.mul_le_mul_left _ (offset_deg₁ A.y))
    rw [mul_zero] at hv
    exact (Nat.add_le_add hv ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.dz))).trans_eq
      (Nat.zero_add _)
def base : Wall := if A.slope then tangent A.y else axis
def clause (B C D h m v j : ℕ) : Clause (Series B C D h) where
  width := A.width B j
  height := C + 1
  cols := A.width B j - A.charge m v j
  rows := C + 1 - A.power m v j * e
  factor := A.factor m v j
  ne := A.factor_ne m v j
  horizontal := by have := A.factor_degree0 m v j; omega
  vertical := by have := A.factor_degree1 m v j; omega
  lhs := row A.x A.base j
  shape := by
    intro Q
    unfold base width
    split
    · exact row_slope _ _ _ _
    · exact row_value _ _ _
def satisfies (m v : ℕ) (Q : Series B C D h) : Prop :=
  ∀ j < A.orders m v, A.factor m v j ∣ (site A.x A.base Q).coeff j
end Station
end Sheet
end Quartz72
end
end

/- QuartzOrder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e s r : ℕ}
theorem remove_taylor {f : Polynomial L} {x : L}
    (hd : Polynomial.X^m ∣ Polynomial.taylor x f) :
    (Polynomial.X - Polynomial.C x)^m ∣ f := by
  obtain ⟨g,hg⟩ := hd
  refine ⟨Polynomial.taylor (-x) g,Polynomial.taylor_injective x ?_⟩
  rw [Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
    Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero]
  exact hg
theorem taylor_slope {f : Polynomial L} {x y : L} (h : f.eval x = y) :
    ∃ u : Polynomial L, Polynomial.C y + u * Polynomial.X = Polynomial.taylor x f ∧
      u.eval 0 = f.derivative.eval x := by
  have hd : Polynomial.X ∣ Polynomial.taylor x f - Polynomial.C y := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.taylor_coeff_zero,
      Polynomial.coeff_C_zero,h,sub_self]
  obtain ⟨u,hu⟩ := hd
  rw [mul_comm] at hu
  refine ⟨u,?_,?_⟩
  · rw [← hu,add_sub_cancel]
  · have hh := congrArg (fun P : Polynomial L => P.coeff 1) hu
    change (Polynomial.taylor x f - Polynomial.C y).coeff 1 = (u * Polynomial.X).coeff 1 at hh
    rw [Polynomial.coeff_sub,Polynomial.taylor_coeff_one,Polynomial.coeff_C,
      Polynomial.coeff_mul_X,Polynomial.coeff_zero_eq_eval_zero] at hh
    simpa using hh.symm
theorem taylor_0 (x : L) (f : Polynomial L) : (Polynomial.taylor x f).eval 0 = f.eval x := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.taylor_coeff_zero]
namespace Station
variable {A : Station s r e} {Q : Series B C D h} {f : Polynomial L} {z : L}
theorem slope_hit (hs : A.slope = true) (ht : A.covers f z)
    (hq : A.satisfies m v Q) (hh : f.eval A.x = A.y) :
    (Polynomial.X - Polynomial.C A.x)^m ∣ read Q f z := by
  obtain ⟨u,hu,hv⟩ := taylor_slope hh
  have hp : pour u z A.base = Polynomial.taylor A.x f := by
    rw [base,ite_eq_left hs,pour_tangent]
    exact hu
  have hc : Polynomial.X ∣ fall u z A.G := by
    apply fall_dvd
    rw [hv]
    rw [covers,ite_eq_left hs] at ht
    exact ht hh
  apply remove_taylor
  rw [← pour_site Q u f z A.x A.base hp]
  apply pour_order
  intro j hj
  have he := hq j (by simpa [orders,extra,hs] using hj)
  rw [factor,ite_eq_left hs] at he
  have hm := map_dvd (fall u z) he
  rw [map_pow] at hm
  exact (pow_dvd_pow_of_dvd hc _).trans hm
theorem value_hit (hs : A.slope = false) (hq : A.satisfies m v Q) (hh : f.eval A.x = A.y)
    (z : L) :
    (Polynomial.X - Polynomial.C A.x)^(m+v) ∣ read Q f z := by
  let u := Polynomial.taylor A.x f
  have hp : pour u z A.base = Polynomial.taylor A.x f := by
    simp only [base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
  have hc : Polynomial.X ∣ fall u z (offset A.y) := by
    apply fall_dvd
    rw [offset,map_sub,eval_X,eval_C]
    change u.eval 0 - A.y = 0
    exact sub_eq_zero.mpr ((taylor_0 _ _).trans hh)
  apply remove_taylor
  rw [← pour_site Q u f z A.x A.base hp]
  apply pour_order
  intro j hj
  have he := hq j (by simpa [orders,extra,hs] using hj)
  simp only [factor,hs,Bool.false_eq_true,ite_false] at he
  have hm := map_dvd (fall u z) he
  rw [map_mul,map_pow] at hm
  exact (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _).trans hm
theorem value_miss (hs : A.slope = false) (ht : A.covers f z)
    (hq : A.satisfies m v Q) (hh : f.eval A.x ≠ A.y) :
    (Polynomial.X - Polynomial.C A.x)^v ∣ read Q f z := by
  let u := Polynomial.taylor A.x f
  have hp : pour u z A.base = Polynomial.taylor A.x f := by
    simp only [base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
  have hc : Polynomial.X ∣ fall u z A.G := by
    apply fall_dvd
    rw [show u.eval 0 = f.eval A.x from taylor_0 ..]
    simp only [covers,hs,Bool.false_eq_true,ite_false] at ht
    exact ht hh
  apply remove_taylor
  rw [← pour_site Q u f z A.x A.base hp]
  apply pour_order
  intro j hj
  have he := hq j (by simp only [orders,extra,hs,Bool.false_eq_true,ite_false]; omega)
  simp only [factor,hs,Bool.false_eq_true,ite_false] at he
  have hm := map_dvd (fall u z) he
  rw [map_mul,map_pow,map_pow] at hm
  exact (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hc _) _).trans hm
def contact (A : Station s r e) (m v : ℕ) (f : Polynomial L) :=
  (if f.eval A.x = A.y then m else 0) + A.extra v
theorem vanish (ht : A.covers f z) (hq : A.satisfies m v Q) :
    (Polynomial.X - Polynomial.C A.x)^(A.contact m v f) ∣ read Q f z := by
  unfold contact extra
  cases hs : A.slope <;> by_cases hh : f.eval A.x = A.y
  · simpa only [hh,ite_true,Bool.false_eq_true,ite_false] using value_hit hs hq hh z
  · simpa only [hh,ite_false,zero_add,Bool.false_eq_true] using value_miss hs ht hq hh
  · simpa only [hh,ite_true,add_zero] using slope_hit hs ht hq hh
  · simp [hh]
end Station
end Sheet
end Quartz72
end
end

/- QuartzSample -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def insert (u v : Polynomial L) (z : L) : Panel →+* Polynomial L :=
  eval₂Hom Polynomial.C ![u,v,Polynomial.X,Polynomial.C z]
def sample (f : Polynomial L) (z : L) := insert f f.derivative z
theorem insert_monomial (u v : Polynomial L) (z : L) (d : Exp) (a : L) :
    insert u v z (monomial d a) = Polynomial.C a *
      (u^(d 0) * v^(d 1) * Polynomial.X^(d 2) * Polynomial.C z^(d 3)) := by
  rw [insert,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
  rfl
theorem insert_C (u v : Polynomial L) (z a : L) :
    insert u v z (MvPolynomial.C a) = Polynomial.C a := eval₂Hom_C ..
theorem insert_X (u v : Polynomial L) (z : L) :
    insert u v z xVar = Polynomial.X := eval₂Hom_X' ..
theorem insert_Z (u v : Polynomial L) (z : L) :
    insert u v z zVar = Polynomial.C z := eval₂Hom_X' ..
theorem insert_U (u v : Polynomial L) (z : L) : insert u v z uVar = u := eval₂Hom_X' ..
theorem insert_V (u v : Polynomial L) (z : L) : insert u v z vVar = v := eval₂Hom_X' ..
theorem sample_degree {f : Polynomial L} (hf : f.natDegree ≤ d₀) (z : L) (P : Panel) :
    (sample f z P).natDegree ≤ ht P := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [sample,insert_monomial]
  refine (Polynomial.natDegree_C_mul_le ..).trans
    (Polynomial.natDegree_mul_le.trans (le_trans ?_ (height_index hd)))
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_C,mul_zero,add_zero,grade]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_X_pow]
  refine Nat.add_le_add_right (Polynomial.natDegree_mul_le.trans ?_) _
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow,Nat.mul_add,Nat.mul_comm d₀,
    Nat.mul_comm d₀]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.mul_le_mul_left _
    ((Polynomial.natDegree_derivative_le f).trans ((Nat.sub_le ..).trans hf)))
theorem sample_fixed {P : Panel} (hp : jdeg P = 0) (f g : Polynomial L) (z : L) :
    sample f z P = sample g z P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := (jdeg_index hd).trans hp.le
  rw [sample,sample,insert_monomial,insert_monomial,show d 0 = 0 by omega,show d 1 = 0 by omega]
  simp
namespace Frame
variable (A : Frame)
def hit (f : Polynomial L) (z : L) := f.eval A.α = A.c z
theorem insert_center (u v : Polynomial L) (z : L) :
    insert u v z A.center = Polynomial.C (A.c z) := by
  rw [center,c,map_add,map_mul,insert_C,insert_C,insert_Z,map_add,map_mul]
theorem at_hit {f : Polynomial L} {z : L} (hh : A.hit f z) :
    ∃ u v : Polynomial L, ∀ P : Panel,
      insert u v z (A.shift P) = Polynomial.taylor A.α (sample f z P) := by
  obtain ⟨u,hu,_⟩ := Sheet.taylor_slope (show f.eval A.α = A.c z from hh)
  let v := u.derivative
  have hv : u + Polynomial.X * v = Polynomial.taylor A.α f.derivative := by
    rw [Polynomial.taylor_derivative,← hu,map_add,Polynomial.derivative_C,
      Polynomial.derivative_mul,Polynomial.derivative_X,mul_one,zero_add,add_comm,mul_comm]
  have he : (insert u v z).comp A.shift.toRingHom =
      (Polynomial.taylorAlgHom A.α).toRingHom.comp (sample f z) := by
    apply ringHom_ext
    · intro a
      change insert u v z (A.shift (MvPolynomial.C a)) =
        Polynomial.taylor A.α (sample f z (MvPolynomial.C a))
      rw [shift_C,insert_C,sample,insert_C,Polynomial.taylor_C]
    · intro i
      change insert u v z (A.shift (MvPolynomial.X i)) = Polynomial.taylor A.α (sample f z (MvPolynomial.X i))
      fin_cases i
      · change insert u v z (A.shift uVar) = Polynomial.taylor A.α (sample f z uVar)
        rw [shift_u,map_add,map_mul,insert_center,insert_X,insert_U,sample,insert_U,mul_comm,hu]
      · change insert u v z (A.shift vVar) = Polynomial.taylor A.α (sample f z vVar)
        rw [shift_v,map_add,map_mul,insert_U,insert_X,insert_V,sample,insert_V,hv]
      · change insert u v z (A.shift xVar) = Polynomial.taylor A.α (sample f z xVar)
        rw [shift_x,map_add,insert_X,insert_C,sample,insert_X,Polynomial.taylor_X]
      · change insert u v z (A.shift zVar) = Polynomial.taylor A.α (sample f z zVar)
        rw [shift_z,insert_Z,sample,insert_Z,Polynomial.taylor_C]
  exact ⟨u,v,fun P => DFunLike.congr_fun he P⟩
theorem contact_at {f : Polynomial L} {z : L} (hh : A.hit f z) {P : Panel} {m : ℕ}
    (hp : xVar^m ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^m ∣ sample f z P := by
  obtain ⟨u,v,hu⟩ := A.at_hit hh
  apply Sheet.remove_taylor
  rw [← hu]
  have hm := map_dvd (insert u v z) hp
  rwa [map_pow,insert_X] at hm
theorem contact_fixed {f : Polynomial L} {z : L} {P : Panel} {m : ℕ}
    (hp : xVar^m ∣ A.shift P) (hj : jdeg P = 0) :
    (Polynomial.X - Polynomial.C A.α)^m ∣ sample f z P := by
  rw [sample_fixed hj f (Polynomial.C (A.c z))]
  exact A.contact_at Polynomial.eval_C hp
end Frame
end Pressure
end Quartz72
end
end

/- QuartzMerit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Plan
variable {a b x₀ x₁ x₂ t₀ t₁ t₂ n₀ n₁ n₂ r : ℤ} (p : Plan)
theorem time_i (ht : interpolate a b t₀ t₁ t₂) :
    interpolate a b (p.time t₀) (p.time t₁) (p.time t₂) :=
  (interpolate.const ..).add ((ht.sub (interpolate.const ..)).mul _)
theorem big_i (ht : interpolate a b t₀ t₁ t₂) :
    interpolate a b (p.big t₀) (p.big t₁) (p.big t₂) :=
  (((p.time_i ht).mul _).sub (interpolate.const ..)).sub
    ((((interpolate.const ..).sub ht).mulR _).add (ht.mulR _))
theorem bill_i (hx : interpolate a b x₀ x₁ x₂) (ht : interpolate a b t₀ t₁ t₂)
    (hn : interpolate a b n₀ n₁ n₂) :
    interpolate a b (p.bill x₀ t₀ n₀) (p.bill x₁ t₁ n₁) (p.bill x₂ t₂ n₂) :=
  (((((interpolate.const ..).sub hn).mulR _).add ((hn.sub hx).mulR _)).add
    ((hx.sub ht).mulR _)).add (ht.mulR _)
theorem small_c (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : interpolate a b x₀ x₁ x₂)
    (ht : interpolate a b t₀ t₁ t₂) :
    (a+b)*p.small x₂ t₂ ≤ a*p.small x₀ t₀ + b*p.small x₁ t₁ :=
  active_convex _ _ ha hb (((p.time_i ht).sub (interpolate.const ..)).sub hx)
theorem pass {p : Plan} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b)
    (hx : interpolate a b x₀ x₁ x₂) (ht : interpolate a b t₀ t₁ t₂)
    (hn : interpolate a b n₀ n₁ n₂)
    (h₀ : 100 ≤ p.merit r x₀ t₀ n₀) (h₁ : 100 ≤ p.merit r x₁ t₁ n₁) :
    100 ≤ p.merit r x₂ t₂ n₂ := by
  have hu := (p.big_i ht).mul p.k
  have hv := (p.bill_i hx ht hn).mul r
  have hw := mul_le_mul_of_nonneg_left (p.small_c ha hb hx ht) hr
  apply le_of_mul_le_mul_left _ hab
  have hq := add_le_add (mul_le_mul_of_nonneg_left h₀ ha) (mul_le_mul_of_nonneg_left h₁ hb)
  unfold merit at hq ⊢
  unfold interpolate at hu hv
  linarith only [hu,hv,hw,hq]
theorem area_mono {B w m n : ℕ} (h : m ≤ n) : area B w m ≤ area B w n :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => by omega
theorem merit_mono (hr : 0 ≤ r) {x t j k : ℤ} (hk : j ≤ k) :
    p.merit r x t k ≤ p.merit r x t j := by
  unfold merit
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ hr
  apply sub_le_sub_left
  have hh : area (p.B-3) (p.w-1) (p.m-2) ≤ area (p.B-3) (p.w-1) (p.m-1) :=
    area_mono (by omega)
  have ht := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (sub_nonneg.mpr hk)
  unfold bill
  linarith only [ht]
theorem between {l u z : ℤ} : interpolate (u-z) (z-l) l u z := by
  unfold interpolate
  ring
def ends (p : Plan) (r x : ℤ) : Prop :=
  100 ≤ p.merit r x 0 (min sites (far+x)) ∧ 100 ≤ p.merit r x x far ∧
    (slack ≤ x → 100 ≤ p.merit r x (x-slack) sites)
instance (r x : ℤ) : Decidable (p.ends r x) := by unfold ends; infer_instance
theorem ends_pass (hr : 0 ≤ r) {l u x : ℤ} (hl : l ≤ x) (hu : x ≤ u)
    (hs : u ≤ slack ∨ slack ≤ l) (ha : p.ends r l) (hb : p.ends r u) : p.ends r x := by
  by_cases he : l = u
  · rwa [show x = u by omega]
  have hp : 0 < u-x+(x-l) := by omega
  have main {a b c : ℤ} (ht : interpolate (u-x) (x-l) a b c) {e f g : ℤ}
      (hn : interpolate (u-x) (x-l) e f g) :=
    pass (p := p) hr (sub_nonneg.mpr hu) (sub_nonneg.mpr hl) hp
      (between (l := l) (u := u) (z := x)) ht hn
  have hmid := main between (interpolate.const _ _ far) ha.2.1 hb.2.1
  rcases hs with hs|hs
  · have h₀ := main (interpolate.const _ _ 0) ((interpolate.const _ _ far).add between)
    have h₁ := ha.1
    have h₂ := hb.1
    rw [min_eq_right (by unfold sites far slack at *; omega)] at h₁ h₂
    refine ⟨?_,hmid,?_⟩
    · rw [min_eq_right (by unfold sites far slack at *; omega)]
      exact h₀ h₁ h₂
    · intro hx
      rw [show x = u by omega]
      exact hb.2.2 (by omega)
  · have h₀ := main (interpolate.const _ _ 0) (interpolate.const _ _ sites)
    have h₁ := ha.1
    have h₂ := hb.1
    rw [min_eq_left (by unfold sites far slack at *; omega)] at h₁ h₂
    refine ⟨?_,hmid,fun _ => ?_⟩
    · rw [min_eq_left (by unfold sites far slack at *; omega)]
      exact h₀ h₁ h₂
    · exact main (between.sub (interpolate.const _ _ slack)) (interpolate.const _ _ sites)
        (ha.2.2 hs) (hb.2.2 (by omega))
end Plan
end Pressure
end Quartz72
end
end

/- QuartzVertices -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Plan
variable {x t n r : ℤ} {p : Plan}
theorem ends.pass_t (hr : 0 ≤ r) (he : p.ends r x) (ht : 0 ≤ t) (hx : t ≤ x)
    (hn : n ≤ sites) (hb : n+t ≤ far+x) : 100 ≤ p.merit r x t n := by
  have zero : 100 ≤ p.merit r x 0 n := he.1.trans (p.merit_mono hr (le_min hn (by omega)))
  by_cases ht₀ : t = 0
  · exact ht₀.symm ▸ zero
  have heq : (far : ℤ) + slack = sites := by decide
  by_cases h : x ≤ slack
  · refine le_trans (b := p.merit r x t (far+x-t)) ?_ (p.merit_mono hr (by omega))
    refine pass hr (show 0 ≤ x-t by omega) (show 0 ≤ t-0 by omega) (by omega)
      (interpolate.const ..) between ?_ he.1 he.2.1
    rw [min_eq_right (by omega)]
    unfold interpolate
    ring
  have hm := he.2.2 (by omega)
  by_cases h' : t ≤ x-slack
  · refine le_trans (b := p.merit r x t sites) ?_ (p.merit_mono hr hn)
    have h₀ := he.1
    rw [min_eq_left (by omega)] at h₀
    exact pass hr (show 0 ≤ x-slack-t by omega) (show 0 ≤ t-0 by omega) (by omega)
      (interpolate.const ..) between (interpolate.const ..) h₀ hm
  · refine le_trans (b := p.merit r x t (far+x-t)) ?_ (p.merit_mono hr (by omega))
    refine pass hr (show 0 ≤ x-t by omega) (show 0 ≤ t-(x-slack) by omega) (by
      unfold slack; omega) (interpolate.const ..) between ?_ hm he.2.1
    rw [← heq]
    unfold interpolate
    ring
def checked (p : Plan) (x : ℤ) := p.ends (p.k-1 : ℤ) x ∧ p.ends p.k x
instance (x : ℤ) : Decidable (p.checked x) := by unfold checked; infer_instance
theorem checked_pass {l u : ℤ} (hp : p.regular) (hl : l ≤ x) (hu : x ≤ u)
    (hs : u ≤ slack ∨ slack ≤ l) (ha : p.checked l) (hb : p.checked u) : p.checked x := by
  have hk := hp.2.2.2.2.2.2.2.2.1
  exact ⟨p.ends_pass (by omega) hl hu hs ha.1 hb.1,p.ends_pass (by omega) hl hu hs ha.2 hb.2⟩
theorem checked.margin (hc : p.checked x) (hp : p.regular)
    (ht : 0 ≤ t) (hx : t ≤ x) (hn : n ≤ sites) (hb : n+t ≤ far+x)
    {E R : ℤ} (hE : 0 ≤ E) (hr₀ : (p.k-1 : ℤ)*E ≤ R) (hr₁ : R ≤ p.k * E) :
    100*E ≤ (p.k*E) * p.big t - R * (p.small x t - p.bill x t n) := by
  have hk := hp.2.2.2.2.2.2.2.2.1
  have h₀ := mul_le_mul_of_nonneg_right (hc.1.pass_t (by omega) ht hx hn hb) hE
  have h₁ := mul_le_mul_of_nonneg_right (hc.2.pass_t (by omega) ht hx hn hb) hE
  unfold merit at h₀ h₁
  by_cases hu : 0 ≤ p.small x t - p.bill x t n
  · have hh := mul_le_mul_of_nonneg_right hr₁ hu
    linarith only [h₁,hh]
  · have hh := mul_le_mul_of_nonpos_right hr₀ (le_of_not_ge hu)
    linarith only [h₀,hh]
def first : Plan := ⟨36,7,26,17,11⟩
def second : Plan := ⟨32,5,22,15,16⟩
def third : Plan := ⟨28,4,19,13,21⟩
def middle170 : Plan := ⟨31,4,21,14,19⟩
theorem middle170_ok : middle170.regular := by decide
def fourth : Plan := ⟨25,3,17,11,26⟩
theorem first_ok : first.regular := by decide
theorem second_ok : second.regular := by decide
theorem third_ok : third.regular := by decide
theorem fourth_ok : fourth.regular := by decide
end Plan
end Pressure
end Quartz72
end
end

/- QuartzCertificate -/
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Plan
def middle146 : Plan := ⟨31,6,21,16,15⟩
theorem middle146_ok : middle146.regular := by decide
theorem middle146_lo : middle146.checked 145000 := by decide +kernel
theorem middle146_hi : middle146.checked 150000 := by decide +kernel
theorem first_0 : first.checked 0 := by decide +kernel
theorem first_slack : first.checked slack := by decide +kernel
theorem first_115 : first.checked 113330 := by decide +kernel
theorem second_115 : second.checked 113330 := by decide +kernel
theorem second_155 : second.checked 145000 := by decide +kernel
theorem third_155 : third.checked 150000 := by decide +kernel
theorem third_180 : third.checked 170000 := by decide +kernel
theorem mid_low : middle170.checked 170000 := by decide +kernel
theorem mid_high : middle170.checked 180000 := by decide +kernel
theorem fourth_180 : fourth.checked 180000 := by decide +kernel
theorem fourth_cap : fourth.checked cap := by decide +kernel
theorem choose {x : ℤ} (hx : 0 ≤ x) (hc : x ≤ cap) : ∃ p : Plan, p.regular ∧ p.checked x := by
  by_cases h₀ : x ≤ slack
  · exact ⟨first,first_ok,checked_pass first_ok hx h₀ (.inl le_rfl) first_0 first_slack⟩
  by_cases h₁ : x ≤ 113330
  · exact ⟨first,first_ok,checked_pass first_ok (le_of_not_ge h₀) h₁
      (.inr le_rfl) first_slack first_115⟩
  by_cases h₂ : x ≤ 145000
  · exact ⟨second,second_ok,checked_pass second_ok (le_of_not_ge h₁) h₂
      (.inr (by decide)) second_115 second_155⟩
  by_cases hm : x ≤ 150000
  · exact ⟨middle146,middle146_ok,checked_pass middle146_ok (le_of_not_ge h₂) hm
      (.inr (by decide)) middle146_lo middle146_hi⟩
  by_cases h₃ : x ≤ 170000
  · exact ⟨third,third_ok,checked_pass third_ok (le_of_not_ge hm) h₃
      (.inr (by decide)) third_155 third_180⟩
  by_cases h₄ : x ≤ 180000
  · exact ⟨middle170,middle170_ok,checked_pass middle170_ok (le_of_not_ge h₃) h₄
      (.inr (by decide)) mid_low mid_high⟩
  exact ⟨fourth,fourth_ok,checked_pass fourth_ok (le_of_not_ge h₄) hc
    (.inr (by decide)) fourth_180 fourth_cap⟩
end Plan
end Pressure
end Quartz72
end
end

/- QuartzTally -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def cnt (q : I → ℕ) (n : ℕ) := (univ.filter fun i => n ≤ q i).card
theorem indicator (q : I → ℕ) (n : ℕ) (j : ℤ) :
    (∑ i, if n ≤ q i then j else 0) = cnt q n * j := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl
theorem area_bound (B w m : ℕ) : area B w m ≤ (B+1)*((w+1)*m) := by
  calc
    _ ≤ ∑ _l ∈ range (B+1), (w+1)*m := by
      refine sum_le_sum fun l _ => ?_
      calc
        _ ≤ ∑ _j ∈ range (min l w+1), m := sum_le_sum fun j _ => by omega
        _ ≤ _ := by
          rw [sum_const,smul_eq_mul,card_range]
          exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [sum_const,smul_eq_mul,card_range]
namespace Plan
variable (p : Plan) (q : I → ℕ)
def timeNat (t : ℕ) := p.m*target + p.u*t - p.u*misses
def need (d : ℕ) := if 4 ≤ d then p.m+p.u else p.m
def fullFee (q : I → ℕ) := ∑ i, area p.B p.w (p.need (q i))
def subFee (q : I → ℕ) := ∑ i, area (p.B-3) (p.w-1) (p.need (q i)-q i)
theorem limits (hp : p.regular) : p.B ≤ 36 ∧ p.w ≤ 7 ∧ p.u ≤ 26 ∧ 17 ≤ p.m ∧ p.m+p.u ≤ 43 := by
  unfold regular at hp
  omega
theorem time_nat (hp : p.regular) (t : ℕ) : (p.timeNat t : ℤ) = p.time t := by
  obtain ⟨_,_,hu,hm,_⟩ := p.limits hp
  have hv : p.u*misses ≤ p.m*target + p.u*t := by unfold misses target; omega
  rw [timeNat,Int.ofNat_sub hv,time]
  push_cast
  ring
theorem upper_helper (hp : p.regular) {ι : Type} [Fintype ι] (q : ι → ℕ)
    (hc : Fintype.card ι = 262144) :
    (∑ i, area p.B p.w (p.need (q i))) ≤ 3336568832 ∧
    (∑ i, area (p.B-3) (p.w-1) (p.need (q i)-q i)) ≤ 3336568832 := by
  have bound (f : ι → ℕ) (hf : ∀ i, f i ≤ 37*(8*43)) : ∑ i, f i ≤ 3336568832 := by
    have h₀ := sum_le_sum (s := univ) (fun i _ => hf i)
    rw [sum_const,card_univ,hc,smul_eq_mul] at h₀
    exact h₀
  obtain ⟨hb,hw,_,_,hu⟩ := p.limits hp
  have hn (v : ℕ) : p.need v ≤ 43 := by unfold need; split <;> omega
  constructor
  · refine bound _ fun i => (area_bound p.B p.w (p.need (q i))).trans ?_
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (hn _))
  · refine bound _ fun i => (area_bound (p.B-3) (p.w-1) (p.need (q i)-q i)).trans ?_
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (hn _)))
theorem fee_upper (hp : p.regular) :
    p.fullFee q ≤ 3336568832 ∧ p.subFee q ≤ 3336568832 :=
  p.upper_helper hp q (by rw [IRSProfile.card_index])
theorem full_sum :
    (p.fullFee q : ℤ) =
    (sites - (cnt q 4 : ℤ)) * area p.B p.w p.m +
      (cnt q 4 : ℤ) * area p.B p.w (p.m+p.u) := by
  let a : ℤ := area p.B p.w p.m
  let b : ℤ := area p.B p.w (p.m+p.u)
  have hs (i : I) : (area p.B p.w (p.need (q i)) : ℤ) =
      a + (if 4 ≤ q i then b-a else 0) := by
    unfold need
    split <;> simp [a,b]
  rw [fullFee,Nat.cast_sum]
  simp_rw [hs]
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,nsmul_eq_mul,indicator]
  unfold a b sites
  ring
theorem sub_lower (hq : ∀ i, q i ≤ 4) :
    p.bill (cnt q 3) (cnt q 4) (cnt q 2) ≤ (p.subFee q : ℤ) := by
  let a : ℤ := area (p.B-3) (p.w-1) (p.m-1)
  let b : ℤ := area (p.B-3) (p.w-1) (p.m-2)
  let c : ℤ := area (p.B-3) (p.w-1) (p.m-3)
  let d : ℤ := area (p.B-3) (p.w-1) (p.m+p.u-4)
  have hs (i : I) : a + (if 2 ≤ q i then b-a else 0) + (if 3 ≤ q i then c-b else 0) +
      (if 4 ≤ q i then d-c else 0) ≤ (area (p.B-3) (p.w-1) (p.need (q i)-q i) : ℤ) := by
    rcases show q i = 0 ∨ q i = 1 ∨ q i = 2 ∨ q i = 3 ∨ q i = 4 by
      have := hq i; omega with h|h|h|h|h
    · simp only [h,need,show ¬4 ≤ 0 by decide,show ¬2 ≤ 0 by decide,show ¬3 ≤ 0 by decide,
        ite_false,add_zero,Nat.sub_zero]
      exact Int.ofNat_le.mpr (area_mono (by omega))
    · simp [h,need,a]
    · simp [h,need,b]
    · simp [h,need,c]
    · simp [h,need,d]
  have ht := sum_le_sum (s := univ) (fun i _ => hs i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,
    IRSProfile.card_index,nsmul_eq_mul,indicator,indicator,indicator] at ht
  rw [subFee,Nat.cast_sum]
  unfold a b c d at ht
  unfold bill sites
  push_cast at ht ⊢
  linarith only [ht]
end Plan
end Pressure
end Quartz72
end
end

/- QuartzCount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def layers (B w L₀ : ℕ) := ∑ l ∈ range (B+1), (min l w+1)*(L₀-d₀*l)
theorem layers_eq (B w L₀ gap : ℕ) :
    (layers B w (L₀-gap) : ℤ) = active B w ((L₀:ℤ)-gap) := by
  rw [layers,Nat.cast_sum,active]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul]
  congr 1
  have hd : ((d₀*i : ℕ) : ℤ) = (d₀:ℤ)*i := Nat.cast_mul ..
  omega
theorem layers_lower (B w L₀ : ℕ) :
    (cols B w : ℤ)*L₀ - (d₀ : ℤ)*weights B w ≤ layers B w L₀ := by
  rw [cols,weights,layers,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,sum_mul,mul_sum,
    ← sum_sub_distrib]
  refine sum_le_sum fun l _ => ?_
  have hu : (L₀ : ℤ) - d₀*(l:ℤ) ≤ ((L₀-d₀*l : ℕ) : ℤ) := by
    have : ((d₀*l : ℕ) : ℤ) = (d₀:ℤ)*l := by norm_cast
    omega
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ ((min l w+1 : ℕ):ℤ) by positivity)
  rw [Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
namespace Plan
variable (p : Plan) {q : I → ℕ}
theorem bill_mono {x y t n : ℤ} (h : y ≤ x) : p.bill x t n ≤ p.bill y t n := by
  have hh : area (p.B-3) (p.w-1) (p.m-3) ≤ area (p.B-3) (p.w-1) (p.m-2) :=
    area_mono (by omega)
  have ht := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (sub_nonneg.mpr h)
  unfold bill
  linarith only [ht]
theorem small_fee (hq : ∀ i, q i ≤ 4) {x : ℕ} (hx : cnt q 3 ≤ x) :
    p.bill x (cnt q 4) (cnt q 2) ≤ (p.subFee q : ℤ) :=
  (p.bill_mono (Int.ofNat_le.mpr hx)).trans (p.sub_lower q hq)
theorem big_fee (hp : p.regular) (q : I → ℕ) :
    p.big (cnt q 4) ≤ (layers p.B p.w (p.timeNat (cnt q 4)) : ℤ) - p.fullFee q := by
  rw [big,← p.time_nat hp,← p.full_sum]
  exact sub_le_sub (layers_lower ..) le_rfl
theorem small_fee_exact (hp : p.regular) (x t : ℕ) :
    p.small x t = (layers (p.B-3) (p.w-1) (p.timeNat t - (3*d₀+x)) : ℤ) := by
  rw [layers_eq,small,p.time_nat hp]
  push_cast
  rw [sub_add_eq_sub_sub]
end Plan
end Pressure
end Quartz72
end
end

/- QuartzBalance -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Plan
variable {E R x : ℕ} {p : Plan} {q : I → ℕ}
theorem checked.balance (hp : p.regular) (hc : p.checked x) (hq : ∀ i, q i ≤ 4)
    (hn : cnt q 2 + cnt q 4 ≤ far+x) (hx : cnt q 3 ≤ x)
    (hE : 42614129160 ≤ E) (hr : (p.k-1)*E ≤ R) (hR : R ≤ p.k*E) :
    R*layers (p.B-3) (p.w-1) (p.timeNat (cnt q 4) - (3*d₀+x)) +
      (p.k*E+p.B)*p.fullFee q <
    p.k*E*layers p.B p.w (p.timeNat (cnt q 4)) + (R-p.B)*p.subFee q := by
  have hx' : cnt q 4 ≤ x := by
    refine le_trans (b := cnt q 3) ?_ hx
    apply card_le_card
    intro i hi
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h₀,le_trans (by decide : 3 ≤ 4) h₁⟩
  have hc₂ : cnt q 2 ≤ sites := by
    refine le_trans (card_filter_le ..) ?_
    rw [card_univ,IRSProfile.card_index]
  have hk := hp.2.2.2.2.2.2.2.2.1
  have hkb : (p.k:ℤ)-1 = (↑(p.k-1):ℤ) := by omega
  have hrg : R ≥ p.B := by
    have hu : p.B ≤ 36 := hp.2.1
    have ht := Nat.mul_le_mul_right E (show 1 ≤ p.k-1 by omega)
    rw [one_mul] at ht
    omega
  have hmar := hc.margin hp (t := (cnt q 4 : ℤ)) (n := (cnt q 2 : ℤ))
    (E := (E:ℤ)) (R := (R:ℤ)) (by positivity) (by exact_mod_cast hx')
    (by exact_mod_cast hc₂) (by exact_mod_cast hn) (by positivity)
    (by rw [hkb]; exact_mod_cast hr) (by exact_mod_cast hR)
  rw [p.small_fee_exact hp] at hmar
  have hbig := mul_le_mul_of_nonneg_left (p.big_fee hp q)
    (show 0 ≤ (p.k:ℤ)*E by positivity)
  have hs := mul_le_mul_of_nonneg_left (p.small_fee hq hx) (Int.natCast_nonneg R)
  have hpay : (p.B:ℤ)*(p.fullFee q + (p.subFee q:ℤ)) < 100*E := by
    obtain ⟨h₀,h₁⟩ := p.fee_upper q hp
    have hb := hp.2.1
    have ht : p.B * (p.fullFee q + p.subFee q) < 100*E :=
      (Nat.mul_le_mul hb (Nat.add_le_add h₀ h₁)).trans_lt (by omega)
    exact_mod_cast ht
  apply Int.ofNat_lt.mp
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Int.ofNat_sub hrg]
  linarith only [hmar,hbig,hs,hpay]
end Plan
end Pressure
end Quartz72
end
end

/- QuartzPlanCost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
theorem cnt_le (q : I → ℕ) (j : ℕ) : cnt q j ≤ sites := by
  refine le_trans (card_filter_le ..) ?_
  rw [card_univ,IRSProfile.card_index]
theorem layers_mono {B w h₁ h₂ : ℕ} (h : h₁ ≤ h₂) : layers B w h₁ ≤ layers B w h₂ :=
  sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by omega)
theorem admissible_plan {E e s : ℕ} {q : I → ℕ}
    (hE : 42614129160 ≤ E) (he : e ≤ E) (hq : ∀ i, q i ≤ 4)
    (hn : cnt q 2 + cnt q 4 ≤ far+s) (hx : cnt q 3 ≤ s) :
    ∃ p : Plan, p.regular ∧
      let L₀ := p.timeNat (cnt q 4)
      let S := p.k*E
      let R := S-e
      R*layers (p.B-3) (p.w-1) (L₀ - (3*d₀+s)) + (S+p.B)*p.fullFee q <
        S*layers p.B p.w L₀ + (R-p.B)*p.subFee q := by
  let x := min s cap
  obtain ⟨p,hp,hc⟩ := Plan.choose (x := x) (by positivity)
    (Int.ofNat_le.mpr (min_le_right ..))
  refine ⟨p,hp,?_⟩
  have hn' : cnt q 2 + cnt q 4 ≤ far+x := by
    have := cnt_le q 2
    have := cnt_le q 4
    unfold x sites far cap at *
    omega
  have hx' : cnt q 3 ≤ x := le_min hx ((cnt_le q 3).trans (by decide))
  have hk := hp.2.2.2.2.2.2.2.2.1
  have hr : (p.k-1)*E ≤ p.k*E-e := by rw [Nat.sub_mul,one_mul]; omega
  have ht := hc.balance hp hq hn' hx' hE hr (Nat.sub_le ..)
  have hl : p.timeNat (cnt q 4) - (3*d₀+s) ≤ p.timeNat (cnt q 4) - (3*d₀+x) :=
    Nat.sub_le_sub_left (Nat.add_le_add_left (min_le_left ..) _) _
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ (layers_mono hl)) _) ht
namespace Plan
theorem regular.degree_limits {p : Plan} (hp : p.regular) : 2 ≤ p.degree ∧ p.degree ≤ 50 := by
  unfold degree regular at *
  omega
theorem regular.price {p : Plan} (hp : p.regular) {E M : ℕ}
    (hE : 42614129160 ≤ E) (hc : 10000*M ≤ 10000*p.degree +
      10000*((p.k+p.w)*E+p.degree)+89000*(p.degree-1)*((p.k+p.w)*E+p.degree)) :
    M ≤ 7910*E := by
  have hh := hp.degree_limits
  have ht := hp.2.2.2.2.2.2.2.2.2.2
  have hu := Nat.mul_le_mul_right E ht
  have hv : (10+89*(p.degree-1))*p.degree ≤ (10+89*49)*50 :=
    Nat.mul_le_mul (by omega) hh.2
  linarith only [hc,hu,hv,hh.2,hE]
end Plan
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem count_resultant (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {p : Plan} (hp : p.regular) {E : ℕ} (hE : 42614129160 ≤ E) {R : Law}
    (hn : R ≠ 0) (hv : degreeOf 1 R = 0) (hc : degreeOf 2 R = 0)
    (hu : degreeOf 0 R ≤ p.degree) (hz : degreeOf 3 R ≤ (p.k+p.w)*E+p.degree)
    (he : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) R = 0) : Γ.card ≤ 7910*E :=
  hp.price hE (h.scalar_small hΓ hn hv hc hu hz hp.degree_limits.1
    (hp.degree_limits.2.trans (by decide)) he)
end Pressure
end Quartz72
end
end

/- QuartzMarks -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
structure Profile (A : I → Frame) (P : Panel) (q : I → ℕ) : Prop where
  cap : ∀ i, q i ≤ 4
  vanish : ∀ i, xVar^(q i) ∣ (A i).shift P
  exactOrder : ∀ i, ¬ xVar^(q i+1) ∣ (A i).shift P
def score (A : I → Frame) (f : Polynomial L) (z : L) :=
  (univ.filter fun i => (A i).hit f z).card
def lost (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :=
  (univ.filter fun i => 4 ≤ q i ∧ ¬(A i).hit f z).card
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : Polynomial L} {z : L}
theorem degree_floor (ha : Function.Injective fun i => (A i).α) (hf : f.natDegree ≤ d₀)
    (hn : sample f z P ≠ 0) (m : I → ℕ)
    (hm : ∀ i, (Polynomial.X - Polynomial.C (A i).α)^(m i) ∣ sample f z P) :
    ∑ i, m i ≤ ht P := by
  let b (i : I) := (Polynomial.X - Polynomial.C (A i).α)^m i
  have hd : (∏ i, b i) ∣ sample f z P :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
  have hd' := (Polynomial.natDegree_le_of_dvd hd hn).trans (sample_degree hf _ _)
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)] at hd'
  simpa only [b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hd'
theorem tip_cap (hh : Profile A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (tip P) ≠ 0)
    (hx : jdeg P ≤ 3) (hv : degreeOf 1 P ≤ 1) :
    cnt q 3 ≤ ht P - 3*d₀ := by
  have hz := Nat.eq_zero_of_le_zero ((tip_deg P).trans (by omega))
  refine le_trans ?_ (tip_ht P)
  unfold cnt
  rw [Finset.card_filter]
  apply degree_floor ha hf hn
  intro i
  split
  · rename_i hi
    exact (A i).contact_fixed ((A i).tip_dvd₃ hv
      ((pow_dvd_pow _ hi).trans (hh.vanish i))) hz
  · rw [pow_zero]
    exact one_dvd _
def strength (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) (i : I) :=
  if (A i).hit f z then (if 2 ≤ q i then 1 else 0) + (if 4 ≤ q i then 1 else 0) else 0
theorem strength_generic {ι : Type} [Fintype ι] (q : ι → ℕ) (h : ι → Prop)
    [DecidablePred h] :
    (univ.filter fun i => 2 ≤ q i).card + (univ.filter fun i => 4 ≤ q i).card +
    (univ.filter h).card ≤
    (∑ i, if h i then (if 2 ≤ q i then 1 else 0) + (if 4 ≤ q i then 1 else 0) else 0) +
    Fintype.card ι + (univ.filter fun i => 4 ≤ q i ∧ ¬h i).card := by
  have ht : Fintype.card ι = (∑ _ : ι, 1 : ℕ) := by rw [sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,Finset.card_filter,ht,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : h i <;>
    simp only [hi,not_true_eq_false,not_false_eq_true,and_false,and_true,↓reduceIte] <;>
    split_ifs <;> omega
theorem strength_sum (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :
    cnt q 2 + cnt q 4 + score A f z ≤ (∑ i, strength A f z q i) + sites + lost A f z q := by
  have he := strength_generic q (fun i => (A i).hit f z)
  rw [IRSProfile.card_index] at he
  exact he
theorem mixed_cap (hh : Profile A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (mixed P) ≠ 0)
    (hv : degreeOf 1 P ≤ 1) (hs : target ≤ score A f z) (hl : lost A f z q ≤ misses) :
    cnt q 2 + cnt q 4 ≤ far + (ht P - 3*d₀) := by
  have hu : ∑ i, strength A f z q i ≤ ht (mixed P) := by
    apply degree_floor ha hf hn
    intro i
    by_cases hi : (A i).hit f z
    · refine (A i).contact_at hi ?_
      rw [strength,ite_eq_left hi]
      by_cases h₄ : 4 ≤ q i
      · rw [ite_eq_left (show 2 ≤ q i by omega),ite_eq_left h₄]
        exact (A i).mixed_dvd₄ hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
      · rw [ite_eq_right h₄,add_zero]
        split
        · rename_i h₂
          exact (A i).mixed_dvd₂ hv ((pow_dvd_pow _ h₂).trans (hh.vanish i))
        · rw [pow_zero]; exact one_dvd _
    · rw [strength,ite_eq_right hi,pow_zero]; exact one_dvd _
  have he := strength_sum A f z q
  have hm := hu.trans (mixed_ht P)
  unfold d₀ sites target misses far at *
  omega
end Pressure
end Quartz72
end
end

/- QuartzBoundary -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {d : Exp}
theorem deg_dvd (i : Fin 4) (h : P ∣ Q) (hn : Q ≠ 0) : degreeOf i P ≤ degreeOf i Q := by
  obtain ⟨R,rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right ..
namespace Frame
variable (A : Frame)
theorem move_nonzero (hn : P ≠ 0) : A.move P ≠ 0 := by
  intro hh
  have he := congrArg A.reverse.move hh
  rw [A.move_back,map_zero] at he
  exact hn he
theorem boundary (hi : Irreducible P) (hv : degreeOf 1 P = 1) :
    ∃ d ∈ (A.move P).support, d 2 = 0 := by
  by_contra! hn
  have hh : xVar ^ 1 ∣ A.move P := divide_iff.mpr fun d hd => Nat.pos_of_ne_zero (hn d hd)
  rw [pow_one] at hh
  have hc := map_dvd A.reverse.move hh
  rw [A.move_back] at hc
  rcases hi.dvd_iff.mp hc with hu|hu
  · have hx := hu.map A.move
    have he : A.move (A.reverse.move xVar) = xVar := by
      simpa only [reverse_reverse] using A.reverse.move_back xVar
    rw [he] at hx
    exact (prime_X (i := (2 : Fin 4))).not_isUnit hx
  · have hz := (deg_dvd 1 hu.dvd (A.reverse.move_nonzero (X_ne_zero 2))).trans
      (A.reverse.move_slope xVar)
    rw [hv,xVar] at hz
    simp [degreeOf_X] at hz
theorem boundary_order {n : ℕ} (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1)
    (hq : xVar^(n+1) ∣ A.shift P) (hd : d ∈ (A.move P).support) (hx : d 2 = 0) :
    n ≤ d 0 + d 1 ∧ (d 1 = 1 → n ≤ d 0) ∧ d 0 + d 1 ≤ 3 ∧ d 1 ≤ 1 := by
  have hs := (A.move_slope P).trans hv.le
  rw [A.shift_scale] at hq
  obtain ⟨h₀,h₁⟩ := scale_bottom hs hq hd
  rw [hx,zero_add] at h₀ h₁
  exact ⟨h₀,h₁,(jdeg_index hd).trans ((A.move_jdeg P).trans hu),degreeOf_le_iff.mp hs _ hd⟩
theorem order_cap (hi : Irreducible P) (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1) :
    ¬xVar^5 ∣ A.shift P := by
  intro hh
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have h := A.boundary_order (n := 4) hu hv hh hd hx
  omega
theorem boundary_cubic (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1) (hq : xVar^4 ∣ A.shift P)
    (hd : d ∈ (A.move P).support) (hx : d 2 = 0) : d 0 = 3 ∧ d 1 = 0 := by
  have h := A.boundary_order (n := 3) hu hv hq hd hx
  omega
end Frame
theorem exists_profile (A : I → Frame) (hi : Irreducible P) (hu : jdeg P ≤ 3)
    (hv : degreeOf 1 P = 1) : ∃ q, Profile A P q := by
  have hh (i : I) : ∃ n, ¬xVar^(n+1) ∣ (A i).shift P := ⟨4,(A i).order_cap hi hu hv⟩
  refine ⟨fun i => Nat.find (hh i),fun i => Nat.find_min' (hh i) ((A i).order_cap hi hu hv),?_,
    fun i => Nat.find_spec (hh i)⟩
  intro i
  cases he : Nat.find (hh i) with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n => exact not_not.mp (Nat.find_min (hh i) (show n < Nat.find (hh i) by omega))
end Pressure
end Quartz72
end
end

/- QuartzEdge -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Frame
variable (A : Frame) {P : Panel} {d : Exp} {f : Polynomial L} {z : L}
def layer (P : Panel) := (A.move P).support.filter fun d => d 2 = 0
def edge (P : Panel) := ∑ d ∈ A.layer P, Polynomial.monomial (d 3) ((A.move P).coeff d)
theorem edge_degree (P : Panel) : (A.edge P).natDegree ≤ degreeOf 3 P + jdeg P := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  exact (Polynomial.natDegree_monomial_le _).trans
    ((le_degreeOf_of_mem_support 3 (mem_filter.mp hd).1).trans (A.move_seed P))
theorem edge_ne (hi : Irreducible P) (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1)
    (hq : xVar^4 ∣ A.shift P) : A.edge P ≠ 0 := by
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have hb := A.boundary_cubic hu hv hq hd hx
  have hc : (A.edge P).coeff (d 3) = (A.move P).coeff d := by
    have hh : d ∈ A.layer P := mem_filter.mpr ⟨hd,hx⟩
    rw [edge,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hh,
      Polynomial.coeff_monomial_same]
    intro e he hne
    obtain ⟨he,hy⟩ := mem_filter.mp he
    have hg := A.boundary_cubic hu hv hq he hy
    apply Polynomial.coeff_monomial_of_ne
    intro heq
    apply hne
    ext i
    fin_cases i
    · exact hg.1.trans hb.1.symm
    · exact hg.2.trans hb.2.symm
    · exact hy.trans hx.symm
    · exact heq.symm
  intro hz
  rw [hz,Polynomial.coeff_zero] at hc
  exact mem_support_iff.mp hd hc.symm
theorem edge_eval (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1) (hq : xVar^4 ∣ A.shift P)
    (u v z : L) : eval ![u,v,0,z] (A.move P) = u^3 * (A.edge P).eval z := by
  rw [eval_eq',edge,layer,Polynomial.eval_finsetSum,mul_sum,Finset.sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [Fin.prod_univ_four]
  by_cases hx : d 2 = 0
  · obtain ⟨h₀,h₁⟩ := A.boundary_cubic hu hv hq hd hx
    simp [h₀,h₁,hx,Polynomial.eval_monomial]
    ring
  · simp [hx,zero_pow hx]
def reader (f : Polynomial L) (z : L) : Fin 4 → L :=
  ![f.eval A.α - A.c z,f.derivative.eval A.α,0,z]
theorem read_sample (P : Panel) (f : Polynomial L) (z : L) :
    eval (A.reader f z) (A.move P) = (sample f z P).eval A.α := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [move_C,eval_C,sample,insert_C,Polynomial.eval_C]
  | add P Q hP hQ =>
    rw [map_add,map_add,hP,hQ,map_add,Polynomial.eval_add]
  | mul_X P i hP =>
    rw [map_mul,map_mul,hP,map_mul,Polynomial.eval_mul]
    congr 1
    fin_cases i <;> simp [reader,move_X,center,c,vVar,zVar,xVar,uVar,sample,insert]
theorem edge_miss (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1) (hq : xVar^4 ∣ A.shift P)
    (hf : sample f z P = 0) (hh : ¬A.hit f z) : (A.edge P).eval z = 0 := by
  have he := A.read_sample P f z
  rw [hf,Polynomial.eval_zero,reader,A.edge_eval hu hv hq] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hh))
end Frame
end Pressure
end Quartz72
end
end

/- QuartzLoss -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
theorem charge_generic {ι β : Type} [Fintype ι] (Γ : Finset β)
    (R : β → ι → Prop) [∀ z, DecidablePred (R z)] [∀ i, DecidablePred fun z => R z i]
    {m E : ℕ} (hb : ∀ i, (Γ.filter fun z => R z i).card ≤ E) :
    (m+1)*(Γ.filter fun z => m < (univ.filter (R z)).card).card ≤ Fintype.card ι * E := by
  let S := Γ.filter fun z => m < (univ.filter (R z)).card
  calc
    _ = ∑ _ ∈ S, (m+1) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ z ∈ S, (univ.filter (R z)).card :=
      sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ Γ, (univ.filter (R z)).card :=
      sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ i, (Γ.filter fun z => R z i).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ : ι, E := sum_le_sum fun i _ => hb i
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ]
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
    {Γ : Finset K} {E : ℕ}
abbrev label : K →+* L := algebraMap K L
def bad (A : I → Frame) (q : I → ℕ) (f : K → Polynomial L) (Γ : Finset K) :=
  Γ.filter fun z => misses < lost A (f z) (label z) q
theorem bad_price (hh : Profile A P q) (hi : Irreducible P) (hu : jdeg P ≤ 3)
    (hv : degreeOf 1 P = 1) (he : degreeOf 3 P + 3 ≤ E)
    (hf : ∀ z ∈ Γ, sample (f z) (label z) P = 0) :
    (bad A q f Γ).card ≤ 1359*E := by
  let R (z : K) (i : I) := 4 ≤ q i ∧ ¬(A i).hit (f z) (label z)
  have hbound (i : I) : (Γ.filter fun z => R z i).card ≤ E := by
    by_cases hq : 4 ≤ q i
    · have hc := (pow_dvd_pow _ hq).trans (hh.vanish i)
      refine le_trans (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
        ((A i).edge_ne hi hu hv hc) label.injective.injOn ?_)
        (((A i).edge_degree P).trans ((Nat.add_le_add_left hu _).trans he))
      intro z hz
      obtain ⟨hz,_,hm⟩ := mem_filter.mp hz
      exact (A i).edge_miss hu hv hc (hf z hz) hm
    · simp [R,hq]
  have hl : (misses+1)*(bad A q f Γ).card ≤ Fintype.card I * E :=
    charge_generic Γ R hbound
  rw [IRSProfile.card_index] at hl
  unfold misses at hl
  omega
theorem need_generic {ι : Type} [Fintype ι] (h : ι → Prop) [DecidablePred h] (q : ι → ℕ)
    (p : Plan) :
    p.m * (univ.filter h).card + p.u*(univ.filter fun i => 4 ≤ q i).card =
      (∑ i, if h i then p.need (q i) else 0) +
        p.u*(univ.filter fun i => 4 ≤ q i ∧ ¬h i).card := by
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : h i <;> by_cases hq : 4 ≤ q i <;> simp [Plan.need,hi,hq]
theorem need_floor {f : Polynomial L} {z : L} (hs : target ≤ score A f z)
    (hl : lost A f z q ≤ misses) (p : Plan) :
    p.timeNat (cnt q 4) ≤ ∑ i, if (A i).hit f z then p.need (q i) else 0 := by
  have hh := need_generic (fun i => (A i).hit f z) q p
  have he := Nat.mul_le_mul_left p.m hs
  have hc := Nat.mul_le_mul_left p.u hl
  unfold Plan.timeNat cnt
  unfold score at he
  unfold lost at hc
  omega
end Pressure
end Quartz72
end
end

/- QuartzSlots -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def vector (u v x z : ℕ) : Exp := Finsupp.equivFunOnFinite.symm ![u,v,x,z]
@[simp] theorem vector₀ (u v x z : ℕ) : vector u v x z 0 = u := rfl
@[simp] theorem vector₁ (u v x z : ℕ) : vector u v x z 1 = v := rfl
@[simp] theorem vector₂ (u v x z : ℕ) : vector u v x z 2 = x := rfl
@[simp] theorem vector₃ (u v x z : ℕ) : vector u v x z 3 = z := rfl
def depth (h l _j : ℕ) := h - d₀*l
def spanAt (w m l j : ℕ) := m + min l w - l - 2*j
@[ext] structure Slot (B w S : ℕ) (f : ℕ → ℕ → ℕ) where
  l : ℕ
  j : ℕ
  a : ℕ
  k : ℕ
  hl : l ≤ B
  hj : j ≤ min l w
  ha : a < f l j
  hk : k < S
abbrev Global (B w S h : ℕ) := Slot B w S (depth h)
abbrev Local (B w S m : ℕ) := Slot B w S (spanAt w m)
namespace Slot
variable {B w S h m : ℕ} {f : ℕ → ℕ → ℕ}
def bundle (B w S : ℕ) (f : ℕ → ℕ → ℕ) :
    Slot B w S f ≃ ((l : Fin (B+1)) × (j : Fin (min l.val w+1)) × Fin (f l j) × Fin S) where
  toFun i := ⟨⟨i.l,Nat.lt_succ_of_le i.hl⟩,⟨i.j,Nat.lt_succ_of_le i.hj⟩,⟨i.a,i.ha⟩,⟨i.k,i.hk⟩⟩
  invFun i := ⟨i.1,i.2.1,i.2.2.1,i.2.2.2,Nat.le_of_lt_succ i.1.isLt,
    Nat.le_of_lt_succ i.2.1.isLt,i.2.2.1.isLt,i.2.2.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance (B w S : ℕ) (f : ℕ → ℕ → ℕ) : Fintype (Slot B w S f) :=
  Fintype.ofEquiv _ (bundle B w S f).symm
theorem card (B w S : ℕ) (f : ℕ → ℕ → ℕ) : Fintype.card (Slot B w S f) =
    S*(∑ l ∈ range (B+1), ∑ j ∈ range (min l w+1), f l j) := by
  rw [Fintype.card_congr (bundle B w S f)]
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,← sum_mul]
  rw [mul_comm S]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => Fin.sum_univ_eq_sum_range _ _
theorem global_card (B w S h : ℕ) : Fintype.card (Global B w S h) = S*layers B w h := by
  rw [card,layers]
  simp [depth]
theorem local_card (B w S m : ℕ) : Fintype.card (Local B w S m) = S*area B w m :=
  card B w S (spanAt w m)
def jet (i : Slot B w S f) := vector (i.l-i.j) i.j i.a i.k
theorem jl (i : Slot B w S f) : i.j ≤ i.l := i.hj.trans (min_le_left ..)
theorem jw (i : Slot B w S f) : i.j ≤ w := i.hj.trans (min_le_right ..)
theorem jet_inj : Function.Injective (jet (B := B) (w := w) (S := S) (f := f)) := by
  intro i j he
  have h₀ := DFunLike.congr_fun he 0
  have h₁ := DFunLike.congr_fun he 1
  simp only [jet,vector₀,vector₁] at h₀ h₁
  have := i.jl
  have := j.jl
  exact Slot.ext (by omega) h₁ (DFunLike.congr_fun he 2) (DFunLike.congr_fun he 3)
theorem mem_global {d : Exp} :
    d ∈ Set.range (jet : Global B w S h → Exp) ↔
    d 0+d 1 ≤ B ∧ d 1 ≤ w ∧ d 3 < S ∧ grade d < h := by
  constructor
  · rintro ⟨i,rfl⟩
    simp only [jet,vector₀,vector₁,vector₂,vector₃,grade,Nat.sub_add_cancel i.jl]
    refine ⟨i.hl,i.jw,i.hk,?_⟩
    have he := i.ha
    unfold depth at he
    omega
  · rintro ⟨hu,hv,hz,hx⟩
    unfold grade at hx
    refine ⟨⟨d 0+d 1,d 1,d 2,d 3,hu,le_min (Nat.le_add_left ..) hv,?_,hz⟩,?_⟩
    · unfold depth; omega
    · ext i
      fin_cases i <;> simp [jet]
end Slot
end Pressure
end Quartz72
end
end
end UnitRevisedNorth052
