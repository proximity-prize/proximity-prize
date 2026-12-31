import ProximityPrize.SubmissionLower.RevisedSkyQuartz
import ProximityPrize.SubmissionLower.LegacyPart180
import ArkLib.ToMathlib.Polynomial.HasseTaylor.Shift
import ProximityPrize.SubmissionLower.LegacyPart178
import ProximityPrize.SubmissionLower.LegacyPart182

section PackRevisedLegacyPart181
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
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
end PackRevisedLegacyPart181

section PackRevisedLegacyPart183
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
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
end PackRevisedLegacyPart183
