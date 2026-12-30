import ProximityPrize.SubmissionLower.LegacyPart104
import ProximityPrize.SubmissionLower.LegacyPart135
import ProximityPrize.SubmissionLower.ChartSection
import ProximityPrize.SubmissionLower.LegacyPart144

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart146
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace K1_14_2_3
noncomputable section
open K1 K1_14 K1_14_2 MvPolynomial
open scoped Polynomial
open scoped BigOperators
private theorem constantCoefficients_apply (a : L) :
    constantCoefficients a = algebraMap L FX a := by
  rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX]
  rfl
theorem constant_map_degree (Q : MvPolynomial (Fin 2) L) :
    (MvPolynomial.map constantCoefficients Q).totalDegree = Q.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective Q (fun a b hab => (algebraMap L FX).injective
    (by simpa only [constantCoefficients_apply] using hab))]
private theorem constant_equation (C : Seeds) (hC : C ≠ 0) :
    ∃ Q : MvPolynomial (Fin 2) L, Q ≠ 0 ∧ Q.totalDegree ≤ C.totalDegree ∧
      ∀ x : Fin 2 → L, MvPolynomial.eval (constantCoefficients ∘ x) C = 0 →
        MvPolynomial.eval x Q = 0 := by
  classical
  let b := Module.Free.chooseBasis L FX
  obtain ⟨e, he⟩ := support_nonempty.mpr hC
  have he' : C.coeff e ≠ 0 := mem_support_iff.mp he
  have hrepr : b.repr (C.coeff e) ≠ 0 := fun hz => he' (b.repr.injective
    (hz.trans (map_zero b.repr).symm))
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hrepr
  let ℓ := b.coord j
  have hℓ : ℓ (C.coeff e) ≠ 0 := Finsupp.mem_support_iff.mp hj
  let Q : MvPolynomial (Fin 2) L := ∑ m ∈ C.support, monomial m (ℓ (C.coeff m))
  have hcoeff (m : Fin 2 →₀ ℕ) : Q.coeff m = ℓ (C.coeff m) := by
    by_cases hm : m ∈ C.support
    · rw [show Q = ∑ n ∈ C.support, monomial n (ℓ (C.coeff n)) from rfl, coeff_sum,
        Finset.sum_eq_single_of_mem m hm]
      · simp
      · intro n _ hnm
        simp [coeff_monomial, Finsupp.single_apply, hnm]
    · rw [notMem_support_iff.mp hm, map_zero]
      change (∑ n ∈ C.support, monomial n (ℓ (C.coeff n))).coeff m = 0
      rw [coeff_sum]
      apply Finset.sum_eq_zero
      intro n hn
      have hnm : n ≠ m := fun h => hm (h ▸ hn)
      simp [coeff_monomial, Finsupp.single_apply, hnm]
  refine ⟨Q, fun hz => hℓ (by simpa [hz] using (hcoeff e).symm), ?_, ?_⟩
  · apply Finset.sup_le
    intro m hm
    apply Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.degree)
    apply mem_support_iff.mpr
    intro hz
    exact (mem_support_iff.mp hm) (by rw [hcoeff, hz, map_zero])
  · intro x hx
    have hx' : MvPolynomial.eval (constantCoefficients ∘ x) C =
        ∑ m ∈ C.support, C.coeff m * constantCoefficients (m.prod fun i k => x i ^ k) := by
      conv_lhs => rw [C.as_sum]
      simp only [map_sum, eval_monomial, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    have heval : MvPolynomial.eval x Q = ℓ (MvPolynomial.eval (constantCoefficients ∘ x) C) := by
      simp only [Q, hx', map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [eval_monomial, constantCoefficients_apply, mul_comm (C.coeff m), ← Algebra.smul_def,
        map_smul, smul_eq_mul, mul_comm]
    rw [heval, hx, map_zero]
private theorem plane_intersection {k : Type} [Field k]
    (A B : MvPolynomial (Fin 2) k) (hA : Irreducible A)
    (hB : B ∉ Ideal.span {A}) (S : Finset (Fin 2 → k))
    (hzero : ∀ x ∈ S, MvPolynomial.eval x A = 0 ∧ MvPolynomial.eval x B = 0) :
    S.card ≤ A.totalDegree * B.totalDegree := by
  let P : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {A}
  let J := P ⊔ Ideal.span {B}
  have : UniqueFactorizationMonoid k := PrincipalIdealRing.to_uniqueFactorizationMonoid
  have : UniqueFactorizationMonoid (MvPolynomial (Fin 2) k) :=
    MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  have hprime : Prime A := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA
  have hp : P.IsPrime := (Ideal.span_singleton_prime hA.ne_zero).mpr hprime
  have hdim : (affineHilbertPolynomial P).natDegree = 1 := by
    have h := natDegree_affineHilbertPolynomial_span_singleton_add_one hA.ne_zero hp.ne_top
    change (affineHilbertPolynomial P).natDegree + 1 = Nat.card (Fin 2) at h
    simpa [Nat.card_eq_fintype_card] using h
  have hcut := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hp hB (b := B.totalDegree) le_rfl
  have hjdim : (affineHilbertPolynomial J).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa only [hdim, Nat.sub_self] using hcut.1)
  have hlead : (affineHilbertPolynomial P).leadingCoeff = (A.totalDegree : ℚ) := by
    have h := affineDegree_span_singleton hA.ne_zero
    change affineDegree P = _ at h
    simpa [affineDegree, hdim] using h
  have hcoeff : (affineHilbertPolynomial J).coeff 0 ≤ (B.totalDegree : ℚ) * (A.totalDegree : ℚ) := by
    simpa only [hdim, Nat.sub_self, Nat.cast_one, mul_one, hlead] using hcut.2
  have hsub : (S : Set (Fin 2 → k)) ⊆ zeroLocus k J := by
    intro x hx
    apply mem_zeroLocus_iff_le_ker_aeval.mpr
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hzero x hx).1))
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hzero x hx).2))
  have hf := finite_zeroLocus_and_ncard_le_affineDegree (K := k) J hjdim
  have hs := Set.ncard_le_ncard hsub hf.1
  rw [Set.ncard_coe_finset] at hs
  have hs' : (S.card : ℚ) ≤ ((zeroLocus k J).ncard : ℚ) := by exact_mod_cast hs
  have hout := hs'.trans (hf.2.trans ((affineDegree_of_natDegree_eq_zero hjdim).le.trans hcoeff))
  rw [mul_comm] at hout
  exact_mod_cast hout
theorem moving_count (C : Seeds) (hC : Irreducible C)
    (hmoving : ¬ DefinedOverConstants (Ideal.span {C})) (marks : Finset (Fin 2 → L))
    (hmarks : ∀ x ∈ marks, MvPolynomial.eval (constantCoefficients ∘ x) C = 0) :
    marks.card ≤ C.totalDegree ^ 2 := by
  classical
  obtain ⟨Q, hQ, hdeg, hprotect⟩ := constant_equation C hC.ne_zero
  let B := MvPolynomial.map constantCoefficients Q
  have hBno : B ≠ 0 := by
    intro hz
    apply hQ
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin 2) constantCoefficients) :=
      MvPolynomial.map_injective _ (fun a b h => (algebraMap L FX).injective
        (by simpa only [constantCoefficients_apply] using h))
    exact hinj (by simpa [B] using hz)
  have hBdeg : B.totalDegree ≤ C.totalDegree := (constant_map_degree Q).trans_le hdeg
  have hB : B ∉ (Ideal.span {C} : Ideal Seeds) := by
    intro hin
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hin
    have hrne : r ≠ 0 := fun hz => hBno (by simp [hr, hz])
    have hdeg' : r.totalDegree = 0 := by
      rw [hr, totalDegree_mul_of_isDomain hC.ne_zero hrne] at hBdeg
      omega
    have hunit : IsUnit r := by
      rw [totalDegree_eq_zero_iff_eq_C.mp hdeg']
      refine (isUnit_iff_ne_zero.mpr ?_).map MvPolynomial.C
      intro hz
      exact hrne (by rw [totalDegree_eq_zero_iff_eq_C.mp hdeg', hz, map_zero])
    have hAssoc : Associated C B := by
      obtain ⟨v, hv⟩ := hunit
      exact ⟨v, by simpa only [hv] using hr.symm⟩
    have hirrB : Irreducible B := hAssoc.irreducible hC
    have hirrQ : Irreducible Q := by
      refine ⟨fun h => hirrB.not_isUnit (h.map (MvPolynomial.map constantCoefficients)), ?_⟩
      intro u v huv
      have hcases := hirrB.isUnit_or_isUnit (show B = MvPolynomial.map constantCoefficients u *
          MvPolynomial.map constantCoefficients v by simp [B, huv])
      refine hcases.imp (fun hu => ?_) (fun hv => ?_)
      · rw [isUnit_iff_totalDegree_of_isReduced] at hu
        rw [constant_map_degree] at hu
        rw [totalDegree_eq_zero_iff_eq_C.mp hu.2]
        refine (isUnit_iff_ne_zero.mpr fun hz => hu.1.ne_zero ?_).map MvPolynomial.C
        simp [coeff_map, hz]
      · rw [isUnit_iff_totalDegree_of_isReduced] at hv
        rw [constant_map_degree] at hv
        rw [totalDegree_eq_zero_iff_eq_C.mp hv.2]
        refine (isUnit_iff_ne_zero.mpr fun hz => hv.1.ne_zero ?_).map MvPolynomial.C
        simp [coeff_map, hz]
    exact hmoving ⟨Q, hirrQ, Ideal.span_singleton_eq_span_singleton.mpr hAssoc⟩
  let embed (x : Fin 2 → L) : Fin 2 → FX := constantCoefficients ∘ x
  have hinj : Function.Injective embed := by
    intro a b hab
    funext i
    apply (algebraMap L FX).injective
    simpa only [embed, Function.comp_apply, constantCoefficients_apply] using congrFun hab i
  have hcount := plane_intersection C B hC hB (marks.image embed) (by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨hmarks x hx, ?_⟩
    have hzQ := hprotect x (hmarks x hx)
    change MvPolynomial.eval (constantCoefficients ∘ x) (MvPolynomial.map constantCoefficients Q) = 0
    rw [eval_map, ← eval₂_comp, hzQ, map_zero])
  rw [Finset.card_image_of_injective _ hinj] at hcount
  exact hcount.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ hBdeg)
end
end K1_14_2_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace K1_14_2_3
noncomputable section
open K1 K1_14 K1_14_2
open scoped BigOperators Classical
def c1 : Prop :=
  ∀ I : Ideal Ambient, SeedSlice I →
    ∃ C : Seeds, Irreducible C ∧ seedImage I = Ideal.span {C} ∧
      0 < C.totalDegree ∧ C.totalDegree ≤ seedLength I
def c2 : Prop :=
  ∀ (I : Ideal Ambient) (C : MvPolynomial (Fin 2) L), SeedSlice I →
    Module.Finite SeedField (JetYSection I) → Irreducible C →
    seedImage I = Ideal.span {MvPolynomial.map constantCoefficients C} →
    ∃ g : ℕ, 0 < g ∧ SmallRootCurve (rootImage I) g (yLength I) ∧
      C.totalDegree * g ≤ seedLength I
private theorem eval_root_image (a b y v : FX) (q : RootAmbient) :
    MvPolynomial.eval ![a,b,y,v] (rootIncl q) = MvPolynomial.eval ![a,b,y] q := by
  change MvPolynomial.eval ![a,b,y,v] (MvPolynomial.rename (Fin.castLE (by decide : 3 ≤ 4)) q) = _
  rw [MvPolynomial.eval_rename]
  have hv : ![a,b,y,v] ∘ Fin.castLE (by decide : 3 ≤ 4) = ![a,b,y] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
private theorem eval_seed_image (a b y : FX) (C : Seeds) :
    MvPolynomial.eval ![a,b,y] (rootSeeds C) = MvPolynomial.eval ![a,b] C := by
  change MvPolynomial.eval ![a,b,y] (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3)) C) = _
  rw [MvPolynomial.eval_rename]
  have hv : ![a,b,y] ∘ Fin.castLE (by decide : 2 ≤ 3) = ![a,b] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
theorem on_root {I : Ideal Ambient} {z : K} {S : Polynomial K}
    (h : OnJet I z S) : OnRoot (rootImage I) z S := by
  intro q hq
  have heval : jetMarkHom z S (rootIncl q) = rootMarkHom z S q :=
    eval_root_image (seedEmbedding z) (seedEmbedding z ^ p) (atX S) (atX S.derivative) q
  exact RingHom.mem_ker.mpr (heval.symm.trans (RingHom.mem_ker.mp (h hq)))
theorem on_seed {I : Ideal Ambient} {z : K} {S : Polynomial K}
    (h : OnJet I z S) {C : Seeds} (hC : C ∈ seedImage I) : graphEval z C = 0 := by
  have heval : rootMarkHom z S (rootSeeds C) = graphEval z C :=
    eval_seed_image (seedEmbedding z) (seedEmbedding z ^ p) (atX S) C
  exact heval.symm.trans (RingHom.mem_ker.mp (on_root h hC))
theorem moving_graph_count (n : ℕ) (C : Seeds) (hC : Irreducible C)
    (hmoving : ¬ DefinedOverConstants (Ideal.span {C})) (labels : Finset K)
    (hlabels : ∀ z ∈ labels, MvPolynomial.eval ![seedEmbedding z, (seedEmbedding z)^n] C = 0) :
    labels.card ≤ C.totalDegree ^ 2 := by
  let point (z : K) : Fin 2 → L := ![algebraMap K L z, (algebraMap K L z)^n]
  have hinj : Function.Injective point := by
    intro a b hab
    exact (algebraMap K L).injective (congrFun hab 0)
  have hgraph (z : K) : constantCoefficients ∘ point z =
      ![seedEmbedding z, (seedEmbedding z)^n] := by
    funext i
    fin_cases i
    · rfl
    · change constantCoefficients ((algebraMap K L z)^n) = (seedEmbedding z)^n
      exact map_pow constantCoefficients _ n
  have hc := moving_count C hC hmoving (labels.image point) (by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rw [hgraph]
    exact hlabels z hz)
  simpa only [Finset.card_image_of_injective _ hinj] using hc
theorem seed_graph_count (C : Seeds) (hC : C ≠ 0) (hdeg : C.totalDegree < p)
    (labels : Finset K) (hlabels : ∀ z ∈ labels, graphEval z C = 0) :
    labels.card ≤ (p+1) * C.totalDegree := by
  classical
  have hc := frobenius_coefficient_exception_count p C.totalDegree C.totalDegree (by decide)
    C hC (C.degreeOf_le_totalDegree 0) hdeg (C.degreeOf_le_totalDegree 1)
    (labels.image seedEmbedding) (by
      intro a ha
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
      exact hlabels z hz)
  simpa only [Finset.card_image_of_injective _ seedEmbedding.injective, Nat.add_mul, Nat.one_mul,
    Nat.add_comm C.totalDegree] using hc
theorem equal_image_degree (C : Seeds) (hC : C ≠ 0) (Q : MvPolynomial (Fin 2) L)
    (h : Ideal.span {C} = Ideal.span {MvPolynomial.map constantCoefficients Q}) :
    C.totalDegree = Q.totalDegree := by
  have ha := Ideal.span_singleton_eq_span_singleton.mp h
  have hQ : MvPolynomial.map constantCoefficients Q ≠ 0 := by
    obtain ⟨v, hv⟩ := ha
    exact fun hz => mul_ne_zero hC (Units.ne_zero v) (hv.trans hz)
  rw [← constant_map_degree Q]
  exact (MvPolynomial.totalDegree_le_of_dvd_of_isDomain ha.dvd_dvd.1 hQ).antisymm
    (MvPolynomial.totalDegree_le_of_dvd_of_isDomain ha.dvd_dvd.2 hC)
theorem union_card_le {ι : Type*} (s : Finset ι) (W : ι → Finset K) :
    ((s.biUnion W).card : ℚ) ≤ ∑ i ∈ s, ((W i).card : ℚ) := by
  exact_mod_cast (Finset.card_biUnion_le (s := s) (t := W))
end
end K1_14_2_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_3_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3 Polynomial
open scoped Polynomial BigOperators
def lineValues {R : Type} [CommRing R] (s t : R) : Fin 2 → (Polynomial R) :=
  ![Polynomial.C t - Polynomial.C s * (Polynomial.X : (Polynomial R)), Polynomial.X]
def eliminate : MvPolynomial (Fin 2) SeedField →ₐ[SeedField] (Polynomial SeedField) :=
  MvPolynomial.aeval (lineValues (generic 0) (generic 1))
def lineRestriction : Seeds →+* (Polynomial SeedField) :=
  eliminate.toRingHom.comp (MvPolynomial.map (algebraMap FX SeedField))
private theorem fin_two_sum (e : Fin 2 →₀ ℕ) : e.sum (fun _ m => m) = e 0 + e 1 := by
  simp [Finsupp.sum_of_support_subset e (Finset.subset_univ e.support)]
private def integralRestriction : Seeds →+* (Polynomial Seeds) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : FX →+* Seeds))
    (lineValues (MvPolynomial.X 0) (MvPolynomial.X 1))
private theorem restriction_map :
    (mapRingHom (algebraMap Seeds SeedField)).comp integralRestriction = lineRestriction := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [integralRestriction, lineRestriction, eliminate, Polynomial.algebraMap_eq, RingHom.comp_apply]
    rfl
  · intro k
    fin_cases k <;>
      simp [integralRestriction, lineRestriction, eliminate, lineValues, RingHom.comp_apply, generic]
private theorem lineValue_natDegree {R : Type} [CommRing R] (s t : R) :
    (lineValues s t 0).natDegree ≤ 1 := by
  change (Polynomial.C t - Polynomial.C s * (Polynomial.X : (Polynomial R))).natDegree ≤ 1
  have hs : (Polynomial.C s * (Polynomial.X : (Polynomial R))).natDegree ≤ 1 := by
    simpa only [pow_one] using natDegree_C_mul_X_pow_le s 1
  exact (natDegree_sub_le _ _).trans (max_le (by simp) hs)
private theorem coeff_integralRestriction_monomial (e : Fin 2 →₀ ℕ) (a : FX) (d : ℕ)
    (he : e 0 + e 1 ≤ d) :
    (integralRestriction (MvPolynomial.monomial e a)).coeff d =
      if e 0 + e 1 = d then MvPolynomial.C a * (-MvPolynomial.X 0) ^ e 0 else 0 := by
  let q : (Polynomial Seeds) := lineValues (MvPolynomial.X 0) (MvPolynomial.X 1) 0
  have hq : q.natDegree ≤ 1 := lineValue_natDegree _ _
  have hcoeff : q.coeff 1 = -(MvPolynomial.X 0 : Seeds) := by simp [q, lineValues, coeff_sub]
  have hpow : (q ^ e 0).natDegree ≤ e 0 := by simpa using natDegree_pow_le_of_le (e 0) hq
  have hXpow : ((Polynomial.X : (Polynomial Seeds)) ^ e 1).natDegree ≤ e 1 := by simp
  have hqpow : (q ^ e 0).coeff (e 0) = (-(MvPolynomial.X 0 : Seeds)) ^ e 0 := by
    simpa [hcoeff] using (coeff_pow_of_natDegree_le (m := e 0) hq)
  rw [MvPolynomial.monomial_fin_two, map_mul, map_mul, map_pow, map_pow]
  simp only [integralRestriction, lineValues, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change ((Polynomial.C (MvPolynomial.C a) * q ^ e 0) * Polynomial.X ^ e 1).coeff d = _
  rw [mul_assoc, coeff_C_mul]
  split_ifs with heq
  · rw [← heq, coeff_mul_add_eq_of_natDegree_le hpow hXpow, hqpow, coeff_X_pow_self]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
    exact (natDegree_mul_le_of_le hpow hXpow).trans_lt (lt_of_le_of_ne he heq)
theorem totalDegree_lineRestriction (F : Seeds) : (lineRestriction F).natDegree = F.totalDegree := by
  classical
  have hu : (lineRestriction F).natDegree ≤ F.totalDegree := by
    change (eliminate (MvPolynomial.map (algebraMap FX SeedField) F)).natDegree ≤ F.totalDegree
    have hvar (i : Fin 2) : (lineValues (generic 0) (generic 1) i).natDegree ≤ 1 := by
      fin_cases i
      · exact lineValue_natDegree _ _
      · simp [lineValues]
    have h := MvPolynomial.natDegree_aeval_le_weightedTotalDegree_of_le (1 : Fin 2 → ℕ)
      _ (MvPolynomial.map (algebraMap FX SeedField) F) hvar
    simpa [eliminate, MvPolynomial.weightedTotalDegree_one,
      MvPolynomial.support_map_of_injective _ (RingHom.injective (algebraMap FX SeedField)), MvPolynomial.totalDegree]
      using h
  refine hu.antisymm ?_
  by_cases hF : F = 0
  · simp [hF]
  let d := F.totalDegree
  obtain ⟨e, he, hde⟩ := Finset.exists_mem_eq_sup F.support
    (MvPolynomial.support_nonempty.mpr hF) (fun e => e.sum (fun _ m => m))
  change d = e.sum (fun _ m => m) at hde
  rw [fin_two_sum] at hde
  have htop : (integralRestriction F).coeff d ≠ 0 := by
    have hh (e' : Fin 2 →₀ ℕ) (he' : e' ∈ F.support) : e' 0 + e' 1 ≤ d := by
      rw [← fin_two_sum]
      exact MvPolynomial.le_totalDegree he'
    have hexp :
        (integralRestriction F).coeff d =
          ∑ e' ∈ F.support with e' 0 + e' 1 = d,
            MvPolynomial.C (F.coeff e') * (-MvPolynomial.X 0) ^ e' 0 := by
      conv_lhs => rw [F.as_sum]
      rw [map_sum, finsetSum_coeff, Finset.sum_filter]
      exact Finset.sum_congr rfl (fun e' he' =>
        coeff_integralRestriction_monomial e' (F.coeff e') d (hh e' he'))
    have hcoef (a : FX) (k m : ℕ) :
        (MvPolynomial.C a * (-(MvPolynomial.X 0 : Seeds)) ^ k).coeff (Finsupp.single 0 m)
          = if k = m then a * (-1)^k else 0 := by
      have hneg : (MvPolynomial.C (-1 : FX) : Seeds) = -1 :=
        (map_neg (MvPolynomial.C : FX →+* Seeds) 1).trans
          (congrArg Neg.neg (map_one (MvPolynomial.C : FX →+* Seeds)))
      have hn : -(MvPolynomial.X 0 : Seeds) = MvPolynomial.C (-1 : FX) * MvPolynomial.X 0 :=
        (neg_one_mul (MvPolynomial.X 0 : Seeds)).symm.trans
          (congrArg (fun z => z * (MvPolynomial.X 0 : Seeds)) hneg.symm)
      rw [hn, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      by_cases hk : k = m
      · simp [hk]
      · have hs : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single 0 m := by
          intro h
          exact hk (by simpa using DFunLike.congr_fun h 0)
        simp [hk, hs]
    intro ht
    have hz := congrArg (fun f : Seeds => f.coeff (Finsupp.single 0 (e 0))) ht
    rw [hexp] at hz
    simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, hcoef] at hz
    rw [Finset.sum_eq_single e] at hz
    · have hz' : F.coeff e * (-1 : FX) ^ e 0 = 0 := by simpa using hz
      exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp he)
        (pow_ne_zero (e 0) (neg_ne_zero.mpr one_ne_zero))) hz'
    · intro e' he' hne
      have hdiff : e' 0 ≠ e 0 := by
        intro h0
        have h1 : e' 1 = e 1 := by
          have := (Finset.mem_filter.mp he').2
          omega
        exact hne (Finsupp.ext (by intro i; fin_cases i <;> assumption))
      simp [hdiff]
    · exact fun h => False.elim (h (Finset.mem_filter.mpr ⟨he, hde.symm⟩))
  apply le_natDegree_of_ne_zero
  have hr : lineRestriction F = (integralRestriction F).map (algebraMap Seeds SeedField) :=
    (RingHom.congr_fun restriction_map F).symm
  rw [hr, coeff_map]
  exact fun h => htop (IsFractionRing.injective Seeds SeedField (h.trans (map_zero _).symm))
end
end K1_14_2_3_1
end
section
set_option autoImplicit false
namespace K1_14_2_2_2_6
noncomputable section
open K1_14 K1_14_2 K1_14_2_2
def seedParameters : SeedField →+* SectionField :=
  let indices : Fin 2 → Fin 4 := ![0, 2]
  let rename : Seeds →+* MvPolynomial (Fin 4) FX :=
    (MvPolynomial.rename indices).toRingHom
  let g : Seeds →+* SectionField :=
    (algebraMap (MvPolynomial (Fin 4) FX) SectionField).comp rename
  have hi : Function.Injective indices := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [indices]
  IsFractionRing.lift (K := SeedField) (g := g)
    ((IsFractionRing.injective (MvPolynomial (Fin 4) FX) SectionField).comp
      (MvPolynomial.rename_injective indices hi))
def mixedSeedRestriction (f : Seeds) : Polynomial SectionField :=
  (K1_14_2_3_1.lineRestriction f).map seedParameters
end
end K1_14_2_2_2_6
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_2_6
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_3
def c1 : Prop :=
  ∀ I : Ideal Ambient, I.IsPrime → ringKrullDim (CoordinateRing I) = 2 →
    Module.Finite SectionField (OverMixed I) →
    ∀ f : Seeds, f ≠ 0 → seedImage I = Ideal.span {f} →
      ∃ e : (Polynomial SectionField ⧸ Ideal.span {mixedSeedRestriction f}) →ₐ[SectionField]
          OverMixed I, Function.Injective e
def c2 : Prop :=
  ∀ I : Ideal Ambient, I.IsPrime → ringKrullDim (CoordinateRing I) = 2 →
    (seedImage I).IsMaximal → Module.Finite SeedField (OverJets I) →
    (∃ (z : K) (R : Polynomial K), OnJet I z R) → 0 < sectionDegree I 3
private abbrev seedIncl : Seeds →+* Ambient := rootIncl.comp rootSeeds
private theorem seedImage_prime (I : Ideal Ambient) [I.IsPrime] : (seedImage I).IsPrime :=
  (inferInstance : I.IsPrime).comap seedIncl
private theorem eval_seed_rename {k : Type} [CommRing k] (a b y v : k)
    (f : MvPolynomial (Fin 2) k) :
    MvPolynomial.eval ![a, b, y, v]
      (MvPolynomial.rename (Fin.castLE (by decide : 3 ≤ 4))
        (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3)) f)) =
      MvPolynomial.eval ![a, b] f := by
  let cast34 := Fin.castLE (by decide : 3 ≤ 4)
  let cast23 := Fin.castLE (by decide : 2 ≤ 3)
  rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
  have he : (![a, b, y, v] ∘ cast34) ∘ cast23 = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
private theorem seed_image_eval {I : Ideal Ambient} {z : K} {R : Polynomial K}
    (h : OnJet I z R) : seedImage I ≤ RingHom.ker (graphEval z) := by
  intro f hf
  have hmem : seedIncl f ∈ I := hf
  have he : jetMarkHom z R (seedIncl f) = graphEval z f :=
    eval_seed_rename (seedEmbedding z) (seedEmbedding z ^ p) (atX R) (atX R.derivative) f
  exact RingHom.mem_ker.mpr (he.symm.trans (RingHom.mem_ker.mp (h hmem)))
private abbrev SurfaceField (I : Ideal Ambient) := FractionRing (Ambient ⧸ I)
private def surfaceFractionMap (I : Ideal Ambient) : Ambient →+* SurfaceField I := by
  let q : Ambient →+* (Ambient ⧸ I) := Ideal.Quotient.mk I
  let ι : (Ambient ⧸ I) →+* SurfaceField I := algebraMap _ _
  exact ι.comp q
private theorem seedImage_ne_bot (I : Ideal Ambient) [I.IsPrime]
    [Module.Finite SeedField (OverSeeds I)] (hz : sectionDegree I 0 = 0) :
    seedImage I ≠ ⊥ := by
  intro hI
  let F := SurfaceField I
  let π := surfaceFractionMap I
  have hker : RingHom.ker π = I := by
    change RingHom.ker ((algebraMap (Ambient ⧸ I) (SurfaceField I)).comp
      (Ideal.Quotient.mk I)) = I
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective (Ambient ⧸ I) (SurfaceField I)),
      Ideal.mk_ker]
  have hseed : Function.Injective (π.comp seedIncl) := by
    rw [RingHom.injective_iff_ker_eq_bot, ← RingHom.comap_ker, hker]
    exact hI
  let ρ : SeedField →+* F := IsFractionRing.lift hseed
  have hρ (f : Seeds) : ρ (algebraMap Seeds SeedField f) = π (seedIncl f) :=
    IsFractionRing.lift_algebraMap hseed f
  let e : FibreRing →+* F := MvPolynomial.eval₂Hom ρ
    ![π (MvPolynomial.X 2), π (MvPolynomial.X 3)]
  have hcomp : e.comp mapGenericSeed = π := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, mapGenericSeed, MvPolynomial.eval₂Hom_C, e]
      have hC : seedIncl (MvPolynomial.C a) = MvPolynomial.C a := by
        change MvPolynomial.rename _ (MvPolynomial.rename _ (MvPolynomial.C a)) = _
        rw [MvPolynomial.rename_C, MvPolynomial.rename_C]
      rw [IsScalarTower.algebraMap_apply FX Seeds SeedField, MvPolynomial.algebraMap_eq]
      exact (hρ _).trans (congrArg π hC)
    · intro i
      fin_cases i
      · simpa [RingHom.comp_apply, e, mapGenericSeed, generic, seedIncl, rootSeeds, rootIncl]
          using hρ (MvPolynomial.X 0)
      · simpa [RingHom.comp_apply, e, mapGenericSeed, generic, seedIncl, rootSeeds, rootIncl]
          using hρ (MvPolynomial.X 1)
      · simp [e, mapGenericSeed]; rfl
      · simp [e, mapGenericSeed]; rfl
  have hmap : I.map mapGenericSeed ≤ RingHom.ker e := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hcomp, hker]
  have htop : I.map mapGenericSeed = ⊤ :=
    Ideal.Quotient.subsingleton_iff.mp
      ((Module.finrank_eq_zero_iff_of_free SeedField (OverSeeds I)).mp hz)
  exact RingHom.ker_ne_top e (top_unique (htop ▸ hmap))
private theorem seedImage_principal (I : Ideal Ambient) [I.IsPrime]
    (hn : seedImage I ≠ ⊥) (hm : ¬ (seedImage I).IsMaximal) :
    ∃ f : Seeds, f ≠ 0 ∧ seedImage I = Ideal.span {f} := by
  let P := seedImage I
  let : P.IsPrime := seedImage_prime I
  have hlo : 1 ≤ P.height := by
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hn)
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal (Ideal.IsPrime.ne_top ‹P.IsPrime›)
  let : M.IsPrime := hM.isPrime
  have hlt : P < M := lt_of_le_of_ne hPM fun h => by
    have he : seedImage I = M := h
    exact hm (he.symm ▸ hM)
  have hdim : ringKrullDim Seeds = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    norm_num [Nat.card_eq_fintype_card]
  have hMheight : M.height ≤ 2 := by
    have h := Ideal.height_le_ringKrullDim_of_isPrime (I := M)
    rw [hdim] at h
    exact WithBot.coe_le_coe.mp h
  have hle : P.height ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
      ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hMheight)
  have : UniqueFactorizationMonoid FX := PrincipalIdealRing.to_uniqueFactorizationMonoid
  have : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  obtain ⟨f, hmem, hf⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (seedImage_prime I) hn
  exact ⟨f, hf.ne_zero, Ideal.eq_span_singleton_of_height_eq_one (hle.antisymm hlo) hmem hf⟩
private theorem same_seed {I : Ideal Ambient} (hI : (seedImage I).IsMaximal)
    {z w : K} {R S : Polynomial K} (hz : OnJet I z R) (hw : OnJet I w S) :
    (seedEmbedding z, seedEmbedding z ^ p) = (seedEmbedding w, seedEmbedding w ^ p) := by
  have hker := hI.eq_of_le (RingHom.ker_ne_top (graphEval z)) (seed_image_eval hz)
  have hx : (MvPolynomial.X 0 - MvPolynomial.C (seedEmbedding z) : Seeds) ∈ seedImage I := by
    rw [hker]
    apply RingHom.mem_ker.mpr
    simp [graphEval]
  have he := RingHom.mem_ker.mp (seed_image_eval hw hx)
  have he' : seedEmbedding w = seedEmbedding z := by
    simpa [graphEval, sub_eq_zero] using he
  rw [he']
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_2_2.c6 := by
  classical
  intro I hI hdim hfinite hz
  let : I.IsPrime := hI
  let : Module.Finite SeedField (OverSeeds I) := hfinite.seeds
  let : Module.Finite SectionField (OverMixed I) := hfinite.mixed
  by_cases hm : (seedImage I).IsMaximal
  · by_cases hmark : ∃ (z : K) (R : Polynomial K), OnJet I z R
    · obtain ⟨z, R, hon⟩ := hmark
      refine ⟨⟨1, one_ne_zero, {(seedEmbedding z, seedEmbedding z ^ p)}⟩, by simp,
        ?_, ?_⟩
      · simp only [Finset.card_singleton]
        exact Nat.succ_le_of_lt (h2 I hI hdim hm hfinite.jets ⟨z, R, hon⟩)
      · intro w S hw
        exact Or.inr (Finset.mem_singleton.mpr (same_seed hm hw hon))
    · exact ⟨⟨1, one_ne_zero, ∅⟩, by simp, by simp, fun w S hw => (hmark ⟨w, S, hw⟩).elim⟩
  · obtain ⟨f, hf, hgen⟩ := seedImage_principal I (seedImage_ne_bot I hz) hm
    obtain ⟨e, he⟩ := h1 I hI hdim hfinite.mixed f hf hgen
    have hdegree : (mixedSeedRestriction f).natDegree = f.totalDegree := by
      rw [mixedSeedRestriction, Polynomial.natDegree_map_eq_of_injective seedParameters.injective,
        K1_14_2_3_1.totalDegree_lineRestriction]
    have hbound := LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap) he
    rw [finrank_quotient_span_eq_natDegree, hdegree] at hbound
    refine ⟨⟨f, hf, ∅⟩, hbound, by simp, ?_⟩
    intro z R hon
    have hmem : f ∈ seedImage I := by
      rw [hgen]
      exact Ideal.subset_span (Set.mem_singleton f)
    exact Or.inl (RingHom.mem_ker.mp (seed_image_eval hon hmem))
end
end K1_14_2_2_2_6
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_3_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3
open scoped Polynomial
abbrev Raw (n : ℕ) := MvPolynomial (Fin n) FX
abbrev Over (n : ℕ) := MvPolynomial (Fin n) SeedField
local instance (n : ℕ) (I : Ideal (Raw n)) : CommRing (Polynomial (CoordinateRing I)) :=
  @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
abbrev sectionIdeal {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n) : Ideal (Over n) :=
  I.map (MvPolynomial.map (algebraMap FX SeedField)) ⊔ Ideal.span {seedLine i j}
abbrev Slice {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n) := Over n ⧸ sectionIdeal I i j
abbrev coord {n : ℕ} (I : Ideal (Raw n)) (k : Fin n) : CoordinateRing I :=
  Ideal.Quotient.mk I (MvPolynomial.X k)
def parameterMap {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n) :
    Seeds →+* (Polynomial (CoordinateRing I)) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX (CoordinateRing I)))
    ![Polynomial.X, Polynomial.C (coord I i) + Polynomial.X * Polynomial.C (coord I j)]
def toSlice {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n) : CoordinateRing I →+* Slice I i j :=
  Ideal.quotientMap (sectionIdeal I i j) (MvPolynomial.map (algebraMap FX SeedField))
    (Ideal.map_le_iff_le_comap.mp le_sup_left)
def slopeToSlice {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n) :
    (Polynomial (CoordinateRing I)) →+* Slice I i j :=
  Polynomial.eval₂RingHom (toSlice I i j) (algebraMap SeedField (Slice I i j) (generic 0))
theorem sliceLine {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n) :
    toSlice I i j (coord I i) +
      algebraMap SeedField (Slice I i j) (generic 0) * toSlice I i j (coord I j) =
      algebraMap SeedField (Slice I i j) (generic 1) := by
  have h : Ideal.Quotient.mk (sectionIdeal I i j) (seedLine i j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show Ideal.span {seedLine i j} ≤ sectionIdeal I i j from le_sup_right)
        (Ideal.mem_span_singleton_self _))
  apply sub_eq_zero.mp
  simpa only [seedLine, map_sub, map_add, map_mul, ← MvPolynomial.algebraMap_eq,
    Ideal.Quotient.mk_algebraMap, toSlice, coord, Ideal.quotientMap_mk, MvPolynomial.map_X] using h
theorem parameter_commutes {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n) :
    (slopeToSlice I i j).comp (parameterMap I i j) =
      (algebraMap SeedField (Slice I i j)).comp (algebraMap Seeds SeedField) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [parameterMap, slopeToSlice, RingHom.comp_apply, toSlice, MvPolynomial.algebraMap_eq]
    rfl
  · intro k
    fin_cases k
    · simp [parameterMap, slopeToSlice, RingHom.comp_apply, generic]
    · have h := sliceLine I i j
      rw [mul_comm (algebraMap SeedField (Slice I i j) (generic 0)) (toSlice I i j (coord I j))] at h
      simpa [parameterMap, slopeToSlice, RingHom.comp_apply, generic] using h
theorem parameter_injective {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    [Nontrivial (Slice I i j)] : Function.Injective (parameterMap I i j) := by
  have h := (RingHom.injective (algebraMap SeedField (Slice I i j))).comp
    (IsFractionRing.injective Seeds SeedField)
  have hf : Function.Injective ((slopeToSlice I i j).comp (parameterMap I i j)) := by
    rw [parameter_commutes]
    exact h
  exact Function.Injective.of_comp (f := slopeToSlice I i j) (by rwa [← RingHom.coe_comp])
private abbrev FunctionField {n : ℕ} (I : Ideal (Raw n)) :=
  FractionRing ((Polynomial (CoordinateRing I)))
private def coefficientToFrac {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n) [I.IsPrime]
    [Nontrivial (Slice I i j)] : SeedField →+* FunctionField I :=
  IsFractionRing.lift (K := SeedField)
    (g := (algebraMap (Polynomial (CoordinateRing I)) (FunctionField I)).comp (parameterMap I i j))
    ((IsFractionRing.injective (Polynomial (CoordinateRing I)) (FunctionField I)).comp
      (parameter_injective I i j))
private theorem coefficientToFrac_base {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    [I.IsPrime] [Nontrivial (Slice I i j)] (d : Seeds) :
    coefficientToFrac I i j (algebraMap Seeds SeedField d) =
      algebraMap (Polynomial (CoordinateRing I)) (FunctionField I) (parameterMap I i j d) :=
  IsFractionRing.lift_algebraMap _ d
private theorem coefficientToFrac_generic {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    [I.IsPrime] [Nontrivial (Slice I i j)] (k : Fin 2) :
    coefficientToFrac I i j (generic k) =
      algebraMap (Polynomial (CoordinateRing I)) (FunctionField I) (parameterMap I i j (MvPolynomial.X k)) :=
  coefficientToFrac_base I i j _
private def polynomialToFrac {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    [I.IsPrime] [Nontrivial (Slice I i j)] : Over n →+* FunctionField I :=
  MvPolynomial.eval₂Hom (coefficientToFrac I i j)
    (fun k => algebraMap (Polynomial (CoordinateRing I)) (FunctionField I) (Polynomial.C (coord I k)))
private theorem originalToFrac {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    [I.IsPrime] [Nontrivial (Slice I i j)] :
    (polynomialToFrac I i j).comp (MvPolynomial.map (algebraMap FX SeedField)) =
      ((algebraMap (Polynomial (CoordinateRing I)) (FunctionField I)).comp Polynomial.C).comp
        (Ideal.Quotient.mk I) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.map_C, polynomialToFrac, MvPolynomial.eval₂Hom_C]
    have ha : algebraMap FX SeedField a = algebraMap Seeds SeedField (MvPolynomial.C a) := rfl
    rw [ha, coefficientToFrac_base]
    simp only [parameterMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    rfl
  · intro k
    simp [polynomialToFrac, RingHom.comp_apply]
private theorem map_seedLine {n : ℕ} {B : Type} [CommRing B] (f : Over n →+* B)
    (i j : Fin n) : f (seedLine i j) =
      f (MvPolynomial.X i) + f (MvPolynomial.C (generic 0)) * f (MvPolynomial.X j) -
        f (MvPolynomial.C (generic 1)) := by
  simp only [seedLine, map_sub, map_add, map_mul]
private theorem map_affine_relation {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (a b s : A) : f a + f s * f b - f (a + s * b) = 0 := by
  rw [f.map_add, f.map_mul, sub_self]
set_option maxHeartbeats 1500000 in
private def sliceToFrac {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    [I.IsPrime] [Nontrivial (Slice I i j)] : Slice I i j →+* FunctionField I :=
  Ideal.Quotient.lift (sectionIdeal I i j) (polynomialToFrac I i j) <| by
    change sectionIdeal I i j ≤ RingHom.ker (polynomialToFrac I i j)
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro x hx
      change ((polynomialToFrac I i j).comp (MvPolynomial.map (algebraMap FX SeedField))) x = 0
      rw [originalToFrac]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    · intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      apply RingHom.mem_ker.mpr
      let f := polynomialToFrac I i j
      let m : (Polynomial (CoordinateRing I)) →+* FunctionField I :=
        algebraMap (Polynomial (CoordinateRing I)) (FunctionField I)
      have hX (k : Fin n) : f (MvPolynomial.X k) = m (Polynomial.C (coord I k)) :=
        MvPolynomial.eval₂Hom_X' (coefficientToFrac I i j)
          (fun k => m (Polynomial.C (coord I k))) k
      have hC (k : Fin 2) : f (MvPolynomial.C (generic k)) =
          m (parameterMap I i j (MvPolynomial.X k)) :=
        (MvPolynomial.eval₂Hom_C (coefficientToFrac I i j)
          (fun k => m (Polynomial.C (coord I k))) (generic k)).trans
            (coefficientToFrac_generic I i j k)
      have hs : parameterMap I i j (MvPolynomial.X 0) = Polynomial.X := by
        simp only [parameterMap, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      have ht : parameterMap I i j (MvPolynomial.X 1) =
          Polynomial.C (coord I i) + Polynomial.X * Polynomial.C (coord I j) := by
        simp only [parameterMap, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero]
      have h := map_seedLine f i j
      rw [hX i, hX j, hC 0, hC 1, hs, ht] at h
      exact h.trans (map_affine_relation m _ _ _)
private theorem sliceToFrac_slope {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    [I.IsPrime] [Nontrivial (Slice I i j)] :
    (sliceToFrac I i j).comp (slopeToSlice I i j) =
      algebraMap (Polynomial (CoordinateRing I)) (FunctionField I) := by
  apply Polynomial.ringHom_ext
  · intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simpa [sliceToFrac, slopeToSlice, toSlice, RingHom.comp_apply] using
      RingHom.congr_fun (originalToFrac I i j) a
  · simp only [RingHom.comp_apply, slopeToSlice, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change sliceToFrac I i j (Ideal.Quotient.mk (sectionIdeal I i j) (MvPolynomial.C (generic 0))) = _
    simp only [sliceToFrac, Ideal.Quotient.lift_mk, polynomialToFrac, MvPolynomial.eval₂Hom_C,
      coefficientToFrac_generic, parameterMap, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
theorem slope_injective {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    [I.IsPrime] [Nontrivial (Slice I i j)] : Function.Injective (slopeToSlice I i j) := by
  have hf : Function.Injective ((sliceToFrac I i j).comp (slopeToSlice I i j)) := by
    rw [sliceToFrac_slope]
    exact IsFractionRing.injective (Polynomial (CoordinateRing I)) (FunctionField I)
  exact Function.Injective.of_comp hf
private theorem clear_denominator {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    (x : Slice I i j) :
    ∃ (q : (Polynomial (CoordinateRing I))) (d : Seeds), d ≠ 0 ∧
      x * algebraMap SeedField (Slice I i j) (algebraMap Seeds SeedField d) =
        slopeToSlice I i j q := by
  let : Algebra (MvPolynomial (Fin n) Seeds) (Over n) := MvPolynomial.algebraMvPolynomial
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨g, m⟩, hgm⟩ := IsLocalization.surj
    (M := (nonZeroDivisors Seeds).map (MvPolynomial.C (σ := Fin n))) f
  obtain ⟨d, hd, hdm⟩ := m.property
  let lift : MvPolynomial (Fin n) Seeds →+* (Polynomial (CoordinateRing I)) :=
    MvPolynomial.eval₂Hom (parameterMap I i j) (fun k => Polynomial.C (coord I k))
  have hcomp : (slopeToSlice I i j).comp lift =
      (Ideal.Quotient.mk (sectionIdeal I i j)).comp
        (MvPolynomial.map (algebraMap Seeds SeedField)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, lift, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact RingHom.congr_fun (parameter_commutes I i j) a
    · intro k
      simp [lift, slopeToSlice, toSlice, RingHom.comp_apply]
  refine ⟨lift g, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
  have hgm' : f * MvPolynomial.C (algebraMap Seeds SeedField d) =
      MvPolynomial.map (algebraMap Seeds SeedField) g := by
    simpa only [MvPolynomial.algebraMap_def, ← hdm, MvPolynomial.map_C] using hgm
  calc
    _ = Ideal.Quotient.mk (sectionIdeal I i j) (f * MvPolynomial.C (algebraMap Seeds SeedField d)) :=
      (map_mul _ _ _).symm
    _ = _ := (congrArg (Ideal.Quotient.mk (sectionIdeal I i j)) hgm').trans
      (RingHom.congr_fun hcomp g).symm
abbrev PlaneSlice (P : Ideal Seeds) := Slice P 0 1
private abbrev seedIncl := rootIncl.comp rootSeeds
private abbrev seedInclOver : Over 2 →ₐ[SeedField] Over 4 :=
  MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 4))
theorem seedImage_prime (I : Ideal Ambient) [I.IsPrime] : (seedImage I).IsPrime :=
  (inferInstance : I.IsPrime).comap seedIncl
private def seedToJet (I : Ideal Ambient) : CoordinateRing (seedImage I) →+* CoordinateRing I :=
  Ideal.quotientMap I seedIncl le_rfl
private theorem seedToJet_injective (I : Ideal Ambient) : Function.Injective (seedToJet I) :=
  Ideal.quotientMap_injective
theorem plane_parameter_injective (I : Ideal Ambient) [Nontrivial (JetSeedSection I)] :
    Function.Injective (parameterMap (seedImage I) 0 1) := by
  have h : (Polynomial.mapRingHom (seedToJet I)).comp (parameterMap (seedImage I) 0 1) =
      parameterMap I 0 1 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, parameterMap, MvPolynomial.eval₂Hom_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C, seedToJet]
      change Polynomial.C ((Ideal.Quotient.mk I)
        (seedIncl (MvPolynomial.C a))) = Polynomial.C (algebraMap FX (CoordinateRing I) a)
      rw [show seedIncl (MvPolynomial.C a) = MvPolynomial.C a by simp [rootIncl, rootSeeds]]
      rfl
    · intro k
      fin_cases k
      · simp [parameterMap]
      · simp [parameterMap, seedToJet, rootIncl, rootSeeds, coord, RingHom.comp_apply]
  have hinj : Function.Injective ((Polynomial.mapRingHom (seedToJet I)).comp
      (parameterMap (seedImage I) 0 1)) := by
    rw [h]
    exact parameter_injective I 0 1
  exact Function.Injective.of_comp (f := Polynomial.mapRingHom (seedToJet I)) (by rwa [← RingHom.coe_comp])
private theorem seedIncl_square :
    (seedInclOver.toRingHom).comp (MvPolynomial.map (algebraMap FX SeedField)) =
      (MvPolynomial.map (algebraMap FX SeedField)).comp seedIncl := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [rootIncl, rootSeeds, RingHom.comp_apply]
  · intro k
    simp [rootIncl, rootSeeds, RingHom.comp_apply]
private theorem seedLine_map : seedInclOver (seedLine 0 1) = seedLine 0 1 := by
  simp [seedLine]
private theorem plane_le (I : Ideal Ambient) :
    sectionIdeal (seedImage I) 0 1 ≤ (sectionIdeal I 0 1).comap seedInclOver := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    change (seedInclOver.toRingHom.comp (MvPolynomial.map (algebraMap FX SeedField))) p ∈
      sectionIdeal I 0 1
    rw [seedIncl_square]
    exact (show I.map (MvPolynomial.map (algebraMap FX SeedField)) ≤
      sectionIdeal I 0 1 from le_sup_left) (Ideal.mem_map_of_mem _ hp)
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    change seedInclOver (seedLine 0 1) ∈ sectionIdeal I 0 1
    rw [seedLine_map]
    exact (show Ideal.span {seedLine 0 1} ≤ sectionIdeal I 0 1 from le_sup_right)
      (Ideal.mem_span_singleton_self _)
def planeToJet (I : Ideal Ambient) : PlaneSlice (seedImage I) →ₐ[SeedField] JetSeedSection I :=
  Ideal.quotientMapₐ (sectionIdeal I 0 1) seedInclOver (plane_le I)
private theorem plane_slope_commutes (I : Ideal Ambient) :
    (planeToJet I).toRingHom.comp (slopeToSlice (seedImage I) 0 1) =
      (slopeToSlice I 0 1).comp (Polynomial.mapRingHom (seedToJet I)) := by
  apply Polynomial.ringHom_ext
  · intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change planeToJet I (slopeToSlice (seedImage I) 0 1
        (Polynomial.C (Ideal.Quotient.mk (seedImage I) a))) =
      slopeToSlice I 0 1 (Polynomial.map (seedToJet I)
        (Polynomial.C (Ideal.Quotient.mk (seedImage I) a)))
    simp only [slopeToSlice, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.map_C, toSlice, seedToJet, Ideal.quotientMap_mk,
      planeToJet, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
    have h := RingHom.congr_fun seedIncl_square a
    change seedInclOver (MvPolynomial.map (algebraMap FX SeedField) a) =
      MvPolynomial.map (algebraMap FX SeedField) (seedIncl a) at h
    exact congrArg (Ideal.Quotient.mk (sectionIdeal I 0 1)) h
  · simp [slopeToSlice, RingHom.comp_apply]
theorem planeToJet_injective (I : Ideal Ambient) [I.IsPrime] [Nontrivial (JetSeedSection I)] :
    Function.Injective (planeToJet I) := by
  apply (injective_iff_map_eq_zero (planeToJet I)).mpr
  intro x hx
  obtain ⟨q, d, hd, hq⟩ := clear_denominator (seedImage I) 0 1 x
  have hq' := congrArg (planeToJet I) hq
  rw [map_mul, hx, zero_mul] at hq'
  have hzero : slopeToSlice I 0 1 (Polynomial.map (seedToJet I) q) = 0 := by
    exact (RingHom.congr_fun (plane_slope_commutes I) q).symm.trans hq'.symm
  have hq0 : q = 0 := (Polynomial.map_eq_zero_iff (seedToJet_injective I)).mp
    ((injective_iff_map_eq_zero _).mp (slope_injective I 0 1) _ hzero)
  rw [hq0, map_zero] at hq
  have hd' : algebraMap Seeds SeedField d ≠ 0 :=
    fun h => hd (IsFractionRing.injective Seeds SeedField (h.trans (map_zero _).symm))
  exact ((isUnit_iff_ne_zero.mpr hd').map (algebraMap SeedField (PlaneSlice (seedImage I)))).mul_right_cancel
    (hq.trans (zero_mul _).symm)
end
end K1_14_2_3_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
namespace K1_14_2_2_2_6_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_3 Polynomial Algebra AlgebraicIndependent
open scoped Polynomial
abbrev Surface (I : Ideal Ambient) := CoordinateRing I
abbrev Image (I : Ideal Ambient) := CoordinateRing (seedImage I)
abbrev coord (I : Ideal Ambient) (i : Fin 4) : Surface I :=
  Ideal.Quotient.mk I (MvPolynomial.X i)
abbrev seedIncl : Seeds →+* Ambient := rootIncl.comp rootSeeds
def imageToSurface (I : Ideal Ambient) : Image I →+* Surface I :=
  Ideal.quotientMap I seedIncl le_rfl
theorem imageToSurface_injective (I : Ideal Ambient) :
    Function.Injective (imageToSurface I) :=
  Ideal.quotientMap_injective
private theorem finiteType_dimension (k R : Type) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] :
    ∃ n : ℕ, ringKrullDim R = n ∧ trdeg k R = n := by
  obtain ⟨n, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg k R
  let N := MvPolynomial (Fin n) k
  letI : Algebra N R := g.toRingHom.toAlgebra
  letI : IsScalarTower k N R := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  letI : FaithfulSMul N R := (faithfulSMul_iff_algebraMap_injective N R).mpr hg
  letI : Algebra.IsIntegral N R := ⟨hint⟩
  let h := PrimeSpectrum.comap (algebraMap N R)
  have hmono : StrictMono h := by
    intro a b hab
    letI : a.asIdeal.IsPrime := a.2
    exact Ideal.IsIntegral.under_lt_under (R := N) hab
  have hsurj : Function.Surjective h := Algebra.IsIntegral.comap_surjective N R
  have hdim : ringKrullDim R = ringKrullDim N := by
    refine (Order.krullDim_le_of_strictMono h hmono).antisymm ?_
    rw [Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
    apply WithBot.coe_le_coe.mpr
    apply iSup_le
    intro l
    obtain ⟨P, hP⟩ := hsurj l.head
    letI : P.asIdeal.IsPrime := P.2
    letI : P.asIdeal.LiesOver l.head.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hP).symm⟩
    obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
    exact hL ▸ le_iSup (fun L : LTSeries (PrimeSpectrum R) => (L.length : ℕ∞)) L
  refine ⟨n, ?_, ?_⟩
  · rw [hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have halg : Algebra.IsAlgebraic N R :=
      ⟨fun x => (show IsIntegral N x from hint x).isAlgebraic⟩
    have hzero : trdeg N R = 0 := @trdeg_eq_zero N R _ _ _ halg
    have hN : trdeg k N = n := by
      dsimp only [N]
      simp [MvPolynomial.trdeg_of_isDomain]
    calc
      trdeg k R = trdeg k N + trdeg N R := (trdeg_add_eq k N (A := R)).symm
      _ = n := by rw [hN, hzero, add_zero]
private theorem algebraic_polynomial_eval {k B A : Type} [CommRing k] [CommRing B]
    [IsDomain B] [CommRing A] [Algebra B A] {n : ℕ} (q : MvPolynomial (Fin n) k →+* A)
    (hC : ∀ a, IsAlgebraic B (q (MvPolynomial.C a)))
    (hX : ∀ i, IsAlgebraic B (q (MvPolynomial.X i)))
    (p : MvPolynomial (Fin n) k) : IsAlgebraic B (q p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p r hp hr =>
    rw [map_add]
    exact hp.add hr
  | mul_X p i hp =>
    rw [map_mul]
    exact hp.mul (hX i)
@[instance_reducible] local instance (priority := high) surfaceCommRing (I : Ideal Ambient) :
    CommRing (Surface I) := Ideal.Quotient.commRing I
@[instance_reducible] local instance (priority := high) imageCommRing (I : Ideal Ambient) :
    CommRing (Image I) := Ideal.Quotient.commRing (seedImage I)
private theorem relative_not_algebraic (I : Ideal Ambient) [I.IsPrime]
    (hdim : ringKrullDim (Surface I) = 2) (f : Seeds) (hf : f ≠ 0)
    (hgen : seedImage I = Ideal.span {f}) :
    letI : Algebra (Image I) (Surface I) :=
      RingHom.toAlgebra (R := Image I) (S := Surface I) (imageToSurface I)
    ¬ (IsAlgebraic (Image I) (coord I 2) ∧ IsAlgebraic (Image I) (coord I 3)) := by
  let B := Image I
  let A := Surface I
  letI : (seedImage I).IsPrime :=
    (inferInstance : I.IsPrime).comap seedIncl
  letI : Algebra B A := RingHom.toAlgebra (R := B) (S := A) (imageToSurface I)
  letI : FaithfulSMul B A :=
    (faithfulSMul_iff_algebraMap_injective B A).mpr (imageToSurface_injective I)
  letI : IsScalarTower FX B A := IsScalarTower.of_algebraMap_eq (S := B) (A := A) fun a => by
    change Ideal.Quotient.mk I (MvPolynomial.C a) =
      Ideal.Quotient.mk I (seedIncl (MvPolynomial.C a))
    simp [rootIncl, rootSeeds]
  intro ⟨hy, hv⟩
  have hseed (i : Fin 2) : IsAlgebraic B (coord I (Fin.castLE (by decide : 2 ≤ 4) i)) := by
    convert isAlgebraic_algebraMap (A := A) (Ideal.Quotient.mk (seedImage I) (MvPolynomial.X i)) using 1
    change coord I _ = imageToSurface I (Ideal.Quotient.mk (seedImage I) (MvPolynomial.X i))
    simp [coord, imageToSurface, rootIncl, rootSeeds, RingHom.comp_apply]
  have hcoord (i : Fin 4) : IsAlgebraic B (coord I i) := by
    fin_cases i
    · exact hseed 0
    · exact hseed 1
    · exact hy
    · exact hv
  have hC (a : FX) : IsAlgebraic B (Ideal.Quotient.mk I (MvPolynomial.C a)) := by
    change IsAlgebraic B (algebraMap FX A a)
    rw [IsScalarTower.algebraMap_apply FX B A]
    exact isAlgebraic_algebraMap _
  letI : Algebra.IsAlgebraic B A := ⟨fun z => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact algebraic_polynomial_eval (B := B) (A := A) (Ideal.Quotient.mk I) hC hcoord p⟩
  obtain ⟨n, hn, hnt⟩ := finiteType_dimension FX B
  obtain ⟨m, hm, hmt⟩ := finiteType_dimension FX A
  have htrdeg := trdeg_add_eq FX B (A := A)
  rw [trdeg_eq_zero (R := B) (A := A), add_zero, hnt, hmt] at htrdeg
  have hnm : n = m := by exact_mod_cast htrdeg
  have hBA : ringKrullDim B = ringKrullDim A := by rw [hn, hm, hnm]
  have hle := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hf)
  change ringKrullDim (CoordinateRing (Ideal.span {f})) + 1 ≤ ringKrullDim Seeds at hle
  rw [← hgen, hBA, hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field] at hle
  norm_num [Nat.card_eq_fintype_card] at hle
def lineEval {B A : Type} [CommRing B] [CommRing A] (i : B →+* A) (y v : A) :
    (Polynomial (Polynomial B)) →+* (Polynomial A) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom i) (Polynomial.C y + Polynomial.X * Polynomial.C v)
private theorem lineEval_injective {B A : Type} [CommRing B] [IsDomain B] [Infinite B]
    [CommRing A] [Algebra B A] (y v : A)
    (h : ¬ (IsAlgebraic B y ∧ IsAlgebraic B v)) :
    Function.Injective (lineEval (algebraMap B A) y v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra hp0
  have hex : ∃ j, p.coeff j ≠ 0 := by
    by_contra! h
    exact hp0 (Polynomial.ext fun j => (h j).trans (Polynomial.coeff_zero _).symm)
  obtain ⟨j, hj⟩ := hex
  let bad := {c : B | (p.coeff j).IsRoot c}
  have hbad : bad.Finite := Polynomial.finite_setOfPred_isRoot hj
  obtain ⟨c, hc⟩ := hbad.exists_notMem
  obtain ⟨d, hd⟩ := (hbad.insert c).exists_notMem
  have hdc : d ≠ c := fun e => hd (e ▸ Set.mem_insert c bad)
  have hd' : d ∉ bad := fun hb => hd (Set.mem_insert_of_mem _ hb)
  have alg (b : B) (hb : b ∉ bad) : IsAlgebraic B (y + b • v) := by
    let q := p.map (Polynomial.evalRingHom b)
    refine ⟨q, ?_, ?_⟩
    · intro hz
      apply hb
      change (p.coeff j).eval b = 0
      have h := congrArg (fun z : (Polynomial B) => z.coeff j) hz
      change (p.map (Polynomial.evalRingHom b)).coeff j = (0 : (Polynomial B)).coeff j at h
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h
      exact h
    · let E := Polynomial.evalRingHom (algebraMap B A b)
      have hcoeff : E.comp (Polynomial.mapRingHom (algebraMap B A)) =
          (algebraMap B A).comp (Polynomial.evalRingHom b) := by
        apply Polynomial.ringHom_ext
        · intro a
          simp [E, RingHom.comp_apply]
        · simp [E, RingHom.comp_apply]
      have hs : E (Polynomial.C y + Polynomial.X * Polynomial.C v) = y + b • v := by
        change (Polynomial.C y + Polynomial.X * Polynomial.C v).eval
          (algebraMap B A b) = y + b • v
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_C, Algebra.smul_def]
      have H := congrArg E hp
      change E (p.eval₂ (Polynomial.mapRingHom (algebraMap B A))
        (Polynomial.C y + Polynomial.X * Polynomial.C v)) = E 0 at H
      rw [Polynomial.hom_eval₂, hcoeff, hs, map_zero] at H
      rwa [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hvscaled := (alg d hd').sub (alg c hc)
  have he : (y + d • v) - (y + c • v) = (d - c) • v := by
    rw [sub_smul]
    abel
  rw [he] at hvscaled
  have hv := hvscaled.of_smul (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hdc))
  have hy := (alg c hc).sub (hv.smul c)
  rw [add_sub_cancel_right] at hy
  exact h ⟨hy, hv⟩
theorem jetEval_injective (I : Ideal Ambient) [I.IsPrime]
    (hdim : ringKrullDim (Surface I) = 2) (f : Seeds) (hf : f ≠ 0)
    (hgen : seedImage I = Ideal.span {f}) :
    Function.Injective (lineEval (B := Image I) (A := Surface I) (imageToSurface I) (coord I 2) (coord I 3)) := by
  letI : (seedImage I).IsPrime :=
    (inferInstance : I.IsPrime).comap seedIncl
  letI : Algebra (Image I) (Surface I) :=
      RingHom.toAlgebra (R := Image I) (S := Surface I) (imageToSurface I)
  letI : Infinite FX := Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) FX)
  letI : Infinite (Image I) := Infinite.of_injective _ (algebraMap FX (Image I)).injective
  exact lineEval_injective _ _ (relative_not_algebraic I hdim f hf hgen)
end
end K1_14_2_2_2_6_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_3_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3 Polynomial
open scoped Polynomial BigOperators
private theorem elimination_line : eliminate (seedLine 0 1) = 0 := by
  simp [eliminate, lineValues, seedLine, Polynomial.algebraMap_eq]
private def reconstruct (P : Ideal Seeds) : (Polynomial SeedField) →ₐ[SeedField] PlaneSlice P :=
  aeval (Ideal.Quotient.mk (sectionIdeal P 0 1) (MvPolynomial.X 1))
private theorem elimination_reconstruct (P : Ideal Seeds) :
    (reconstruct P).comp eliminate = Ideal.Quotient.mkₐ SeedField (sectionIdeal P 0 1) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · have h := sliceLine P 0 1
    simp only [toSlice, coord, Ideal.quotientMap_mk, MvPolynomial.map_X] at h
    simpa [eliminate, lineValues, reconstruct, sub_eq_iff_eq_add] using h.symm
  · simp [eliminate, lineValues, reconstruct]
def lineQuotientEquiv (P : Ideal Seeds) :
    PlaneSlice P ≃ₐ[SeedField] ((Polynomial SeedField) ⧸ P.map lineRestriction) := by
  let A := Ideal.Quotient.mkₐ SeedField (sectionIdeal P 0 1)
  let B := Ideal.Quotient.mkₐ SeedField (P.map lineRestriction)
  let f := B.comp eliminate
  let g := reconstruct P
  have hf : sectionIdeal P 0 1 ≤ RingHom.ker f.toRingHom := by
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro p hp
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem lineRestriction hp)
    · intro p hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact show B (eliminate (seedLine 0 1)) = 0 by rw [elimination_line, map_zero]
  have hg : P.map lineRestriction ≤ RingHom.ker g.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    have h := DFunLike.congr_fun (elimination_reconstruct P)
      (MvPolynomial.map (algebraMap FX SeedField) p)
    refine (show g (lineRestriction p) = A _ from h).trans ?_
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show P.map _ ≤ sectionIdeal P 0 1 from le_sup_left) (Ideal.mem_map_of_mem _ hp))
  let f' := Ideal.Quotient.liftₐ (sectionIdeal P 0 1) f (fun _ hx => hf hx)
  let g' := Ideal.Quotient.liftₐ (P.map lineRestriction) g (fun _ hx => hg hx)
  refine AlgEquiv.ofAlgHom f' g' ?_ ?_
  · apply AlgHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hfg : f'.comp g = B := by
      apply Polynomial.algHom_ext
      simp [f', f, g, reconstruct, eliminate, lineValues, Ideal.Quotient.liftₐ_apply]
    exact DFunLike.congr_fun hfg p
  · apply AlgHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change g' (f' (Ideal.Quotient.mk (sectionIdeal P 0 1) p)) =
      Ideal.Quotient.mk (sectionIdeal P 0 1) p
    rw [show f' (Ideal.Quotient.mk (sectionIdeal P 0 1) p) = B (eliminate p) by rfl]
    change (reconstruct P) (eliminate p) = Ideal.Quotient.mk (sectionIdeal P 0 1) p
    exact DFunLike.congr_fun (elimination_reconstruct P) p
end
end K1_14_2_3_1
end
section
namespace K1_14_2_4_1_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4_1
open scoped Polynomial
def genericSeedMap (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] :
    Seeds →+* ConstantSeedX C₀ :=
  MvPolynomial.eval₂Hom (extendX C₀) (insertConstant C₀ ∘ seedCoordinate C₀)
def seedCurveMap (C₀ : ConstantSeeds) [Fact (Irreducible C₀)]
    (h : RingHom.ker (genericSeedMap C₀) = seedEquation C₀) :
    (Seeds ⧸ seedEquation C₀) →+* ConstantSeedX C₀ :=
  Ideal.Quotient.lift (seedEquation C₀) (genericSeedMap C₀) fun _ hf =>
    RingHom.mem_ker.mp (h.symm ▸ hf)
structure SeedLocalization (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] : Prop where
  kernel : RingHom.ker (genericSeedMap C₀) = seedEquation C₀
  localized : letI : Algebra (Seeds ⧸ seedEquation C₀) (ConstantSeedX C₀) :=
    (seedCurveMap C₀ kernel).toAlgebra
    IsFractionRing (Seeds ⧸ seedEquation C₀) (ConstantSeedX C₀)
def rootView : RootAmbient ≃ₐ[FX] (Polynomial Seeds) :=
  (MvPolynomial.renameEquiv FX finSuccEquivLast).trans (MvPolynomial.optionEquivLeft FX (Fin 2))
end
end K1_14_2_4_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_4_1_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4_1 K1_14_2_3_1
open scoped Polynomial
private theorem root_index_zero : finSuccEquivLast (0 : Fin 3) = some 0 := rfl
private theorem root_index_one : finSuccEquivLast (1 : Fin 3) = some 1 := rfl
private theorem root_index_two : finSuccEquivLast (2 : Fin 3) = none := finSuccEquivLast_last
theorem rootView_seed : (rootView.toRingEquiv.toRingHom).comp rootSeeds = Polynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [rootView, rootSeeds]
  · intro i
    fin_cases i <;> simp [rootView, rootSeeds, root_index_zero, root_index_one]
theorem genericRootMap_eq (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] :
    genericRootMap C₀ =
      (Polynomial.mapRingHom (genericSeedMap C₀)).comp rootView.toRingEquiv.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [genericRootMap, genericSeedMap, rootView]
  · intro i
    fin_cases i <;> simp [genericRootMap, genericSeedMap, rootView, root_index_zero,
      root_index_one, root_index_two]
theorem exists_generic_prime (C₀ : ConstantSeeds) [Fact (Irreducible C₀)]
    (hC : SeedLocalization C₀) (J : Ideal RootAmbient) (hJ : J.IsPrime)
    (hseed : J.comap rootSeeds = seedEquation C₀) :
    ∃ P : Ideal (Polynomial (ConstantSeedX C₀)), P.IsPrime ∧ J = P.comap (genericRootMap C₀) := by
  let A := Seeds ⧸ seedEquation C₀
  let : CommRing A := Ideal.Quotient.commRing (seedEquation C₀)
  let : CommRing (Polynomial A) := AddMonoidAlgebra.commRing
  let u : Seeds →+* A := Ideal.Quotient.mk (seedEquation C₀)
  let φ : A →+* ConstantSeedX C₀ := seedCurveMap C₀ hC.kernel
  have hφ : φ.comp u = genericSeedMap C₀ := RingHom.ext fun _ => rfl
  let : (seedEquation C₀).IsPrime := hC.kernel ▸ RingHom.ker_isPrime (genericSeedMap C₀)
  let : IsDomain A := Ideal.Quotient.isDomain (seedEquation C₀)
  let : Algebra A (ConstantSeedX C₀) := φ.toAlgebra
  let : IsFractionRing A (ConstantSeedX C₀) := hC.localized
  let : Algebra (Polynomial A) (Polynomial (ConstantSeedX C₀)) := Polynomial.algebra A (ConstantSeedX C₀)
  let M : Submonoid (Polynomial A) := (nonZeroDivisors A).map Polynomial.C
  let : IsLocalization M (Polynomial (ConstantSeedX C₀)) :=
    Polynomial.isLocalization (nonZeroDivisors A) (ConstantSeedX C₀)
  let e := rootView.toRingEquiv
  let I₀ := J.comap e.symm.toRingHom
  let : I₀.IsPrime := hJ.comap e.symm.toRingHom
  have hseed' : I₀.comap Polynomial.C = seedEquation C₀ := by
    rw [← hseed]
    ext s
    have hcom : e (rootSeeds s) = Polynomial.C s := DFunLike.congr_fun rootView_seed s
    change e.symm (Polynomial.C s) ∈ J ↔ rootSeeds s ∈ J
    rw [← hcom, e.symm_apply_apply]
  let v := Polynomial.mapRingHom u
  have hv : Function.Surjective v := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hvker : RingHom.ker v ≤ I₀ := by
    change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk (seedEquation C₀))) ≤ I₀
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
    exact Ideal.map_le_iff_le_comap.mpr hseed'.symm.le
  let I := I₀.map v
  have hI : I.IsPrime := Ideal.map_isPrime_of_surjective hv hvker
  have hcomap : I.comap v = I₀ := by
    change (I₀.map v).comap v = I₀
    rw [Ideal.comap_map_of_surjective _ hv, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hvker]
  have hdisjoint : Disjoint (M : Set (Polynomial A)) (I : Set (Polynomial A)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ hmem
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hs : s ∈ (I.comap v).comap Polynomial.C := by
      change v (Polynomial.C s) ∈ I
      simpa only [SetLike.mem_coe, v, u, Polynomial.coe_mapRingHom, Polynomial.map_C] using hmem
    rw [hcomap, hseed'] at hs
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) (Ideal.Quotient.eq_zero_iff_mem.mpr hs)
  let P := I.map (algebraMap (Polynomial A) (Polynomial (ConstantSeedX C₀)))
  have hP : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M _ I hI hdisjoint
  have heq : P.comap (Polynomial.mapRingHom φ) = I :=
    IsLocalization.under_map_of_isPrime_disjoint M _ hI hdisjoint
  refine ⟨P, hP, ?_⟩
  rw [genericRootMap_eq, ← hφ, ← Polynomial.mapRingHom_comp,
    ← Ideal.comap_comap, ← Ideal.comap_comap, heq, hcomap]
  ext f
  change f ∈ J ↔ e.symm (e f) ∈ J
  rw [e.symm_apply_apply]
theorem seed_section_rank (C₀ : ConstantSeeds) :
    Module.finrank SeedField (PlaneSlice (seedEquation C₀)) = C₀.totalDegree := by
  rw [(lineQuotientEquiv (seedEquation C₀)).toLinearEquiv.finrank_eq,
    seedEquation, Ideal.map_span, Set.image_singleton, finrank_quotient_span_eq_natDegree,
    totalDegree_lineRestriction]
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ (RingHom.injective _)]
theorem seed_degree_pos (C₀ : ConstantSeeds) (hC : Irreducible C₀) : 0 < C₀.totalDegree := by
  by_contra! hn
  have h := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
  have hc : C₀.coeff 0 ≠ 0 := by
    intro hz
    exact hC.ne_zero (by simpa [hz] using h)
  exact hC.not_isUnit (h ▸ hc.isUnit.map MvPolynomial.C)
end
end K1_14_2_4_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_4_1_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4_1 K1_14_2_3_1
open scoped Polynomial
def c1 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)], SeedLocalization C₀
def c2 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient)
    (P : Ideal (Polynomial (ConstantSeedX C₀))), SeedLocalization C₀ →
    P.IsPrime → J = P.comap (genericRootMap C₀) →
    Module.Finite SeedField (RootSeedSection J) →
    0 < Module.finrank SeedField (RootSeedSection J) →
    Module.finrank SeedField (RootSeedSection J) =
      Module.finrank SeedField (PlaneSlice (seedEquation C₀)) *
        Module.finrank (ConstantSeedX C₀) ((Polynomial (ConstantSeedX C₀)) ⧸ P)
theorem primitive_equation (C₀ : ConstantSeeds) [Fact (Irreducible C₀)]
    (f : (Polynomial (ConstantSeedX C₀))) (hf : f ≠ 0) :
    ∃ q : (Polynomial ((Polynomial (ConstantSeedField C₀)))),
      q.IsPrimitive ∧ q.natDegree = f.natDegree ∧ Associated (q.map (insertX C₀)) f := by
  let : EuclideanDomain (Polynomial (ConstantSeedField C₀)) := Polynomial.instEuclideanDomain
  let : IsPrincipalIdealRing (Polynomial (ConstantSeedField C₀)) := EuclideanDomain.instIsPrincipalIdealRing
  let : UniqueFactorizationMonoid (Polynomial (ConstantSeedField C₀)) :=
    PrincipalIdealRing.to_uniqueFactorizationMonoid
  let : StrongNormalizationMonoid (Polynomial (ConstantSeedField C₀)) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid (Polynomial (ConstantSeedField C₀)) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  let D := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial (ConstantSeedField C₀))) f
  have hinj := IsFractionRing.injective (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)
  obtain ⟨b, hb, hbD⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial (ConstantSeedField C₀))) f
  have he : D.map (insertX C₀) = Polynomial.C (insertX C₀ b) * f := by
    exact hbD.trans (Algebra.smul_def _ _)
  have hbn : insertX C₀ b ≠ 0 := by
    exact (map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hD : D ≠ 0 := by
    intro hzero
    rw [hzero, Polynomial.map_zero] at he
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hbn) hf) he.symm
  have hcontent : insertX C₀ D.content ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr fun hc => hD (Polynomial.content_eq_zero_iff.mp hc)
  have hg : (D.map (insertX C₀)).natDegree = f.natDegree := by
    rw [he, Polynomial.natDegree_C_mul hbn]
  have hq : Associated (D.map (insertX C₀)) (D.primPart.map (insertX C₀)) := by
    conv_lhs => rw [D.eq_C_content_mul_primPart, Polynomial.map_mul, Polynomial.map_C]
    exact associated_unit_mul_left _ _
      ((isUnit_iff_ne_zero.mpr hcontent).map Polynomial.C)
  refine ⟨D.primPart, D.isPrimitive_primPart, ?_, ?_⟩
  · rw [Polynomial.natDegree_primPart, ← Polynomial.natDegree_map_eq_of_injective hinj D]
    exact hg
  · apply hq.symm.trans
    rw [he]
    exact associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hbn).map Polynomial.C)
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_4_1.c1 := by
  intro C₀ hC J g hJ hseed hfinite hrank hg
  have hCdeg := seed_degree_pos C₀ hC.out
  have hpos : 0 < Module.finrank SeedField (RootSeedSection J) := by
    rw [hrank]
    exact Nat.mul_pos hCdeg hg
  let hbase := h1 C₀
  obtain ⟨P, hP, hcontract⟩ := exists_generic_prime C₀ hbase J hJ hseed
  let : P.IsPrime := hP
  let : EuclideanDomain (Polynomial (ConstantSeedX C₀)) := Polynomial.instEuclideanDomain
  let : IsPrincipalIdealRing (Polynomial (ConstantSeedX C₀)) := EuclideanDomain.instIsPrincipalIdealRing
  let : P.IsPrincipal := IsPrincipalIdealRing.principal P
  let f := Submodule.IsPrincipal.generator P
  have hfspan : Ideal.span {f} = P := Ideal.span_singleton_generator P
  have hfdeg : f.natDegree = g := by
    have hquot :
        Module.finrank (ConstantSeedX C₀) ((Polynomial (ConstantSeedX C₀)) ⧸ P) = f.natDegree := by
      rw [← hfspan, finrank_quotient_span_eq_natDegree]
    have h := h2 C₀ J P hbase hP hcontract hfinite hpos
    rw [hrank, seed_section_rank C₀, hquot] at h
    exact Nat.mul_left_cancel hCdeg h.symm
  have hPne : P ≠ ⊥ := by
    intro hzero
    have hfzero : f = 0 := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero P).mp hzero
    rw [hfzero, Polynomial.natDegree_zero] at hfdeg
    exact (Nat.ne_of_gt hg) hfdeg.symm
  have hfi : Irreducible f := (Submodule.IsPrincipal.prime_generator_of_isPrime P hPne).irreducible
  obtain ⟨q, hq, hqdeg, hassoc⟩ := primitive_equation C₀ f hfi.ne_zero
  exact ⟨{
    equation := q
    primitive := hq
    degree := hqdeg.trans hfdeg
    irreducible := hassoc.symm.irreducible hfi
    contraction := hcontract.trans (congrArg (fun I => I.comap (genericRootMap C₀))
      (hfspan.symm.trans (Ideal.span_singleton_eq_span_singleton.mpr hassoc).symm)) }⟩
end
end K1_14_2_4_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace K1_14_2_2_2_6_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_3 K1_14_2_2_2_6 Polynomial
open scoped Polynomial
abbrev Params := MvPolynomial (Fin 4) FX
abbrev Double (R : Type) [CommRing R] := (Polynomial (Polynomial R))
private abbrev Triple (R : Type) [CommRing R] := (Polynomial (Polynomial (Polynomial R)))
private def constants {R : Type} [CommRing R] : R →+* Triple R :=
  Polynomial.C.comp (Polynomial.C.comp Polynomial.C)
def integralRestriction : Seeds →+* (Polynomial Params) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (K1_14_2_3_1.lineValues (MvPolynomial.X 0) (MvPolynomial.X 2))
private def parameterToTriple : Params →+* Triple Seeds :=
  let x : Fin 4 → Triple Seeds :=
    ![Polynomial.X, Polynomial.C (Polynomial.C Polynomial.X),
      constants (MvPolynomial.X (0 : Fin 2) : Seeds) +
        Polynomial.X * constants (MvPolynomial.X (1 : Fin 2) : Seeds),
      Polynomial.C Polynomial.X]
  MvPolynomial.eval₂Hom ((constants (R := Seeds)).comp (MvPolynomial.C : FX →+* Seeds)) x
private def toTriple : (Polynomial Params) →+* Triple Seeds :=
  Polynomial.eval₂RingHom parameterToTriple (constants (MvPolynomial.X 1))
private def fromTriple : Triple Seeds →+* (Polynomial Params) :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom integralRestriction (Polynomial.C (MvPolynomial.X 1)))
      (Polynomial.C (MvPolynomial.X 3)))
    (Polynomial.C (MvPolynomial.X 0))
private theorem fromTriple_constants (f : Seeds) :
    fromTriple (constants f) = integralRestriction f := by
  simp [fromTriple, constants, RingHom.comp_apply]
private theorem fromTriple_left : fromTriple.comp toTriple = RingHom.id _ := by
  have h : fromTriple.comp parameterToTriple = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [RingHom.comp_apply, parameterToTriple, fromTriple_constants, integralRestriction]
    · intro i
      fin_cases i <;>
        simp [RingHom.comp_apply, parameterToTriple, fromTriple, constants,
          integralRestriction, K1_14_2_3_1.lineValues]
      all_goals ring
  apply Polynomial.ringHom_ext
  · intro a
    simpa [RingHom.comp_apply, toTriple] using RingHom.congr_fun h a
  · simp [RingHom.comp_apply, toTriple, fromTriple_constants, integralRestriction,
      K1_14_2_3_1.lineValues]
private theorem toTriple_restriction (f : Seeds) :
    toTriple (integralRestriction f) = constants f := by
  suffices toTriple.comp integralRestriction = constants by
    exact RingHom.congr_fun this f
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [RingHom.comp_apply, toTriple, parameterToTriple, integralRestriction]
  · intro i
    fin_cases i
    · have h0 : integralRestriction (MvPolynomial.X (0 : Fin 2)) =
          Polynomial.C (MvPolynomial.X 2) - Polynomial.C (MvPolynomial.X 0) * Polynomial.X := by
        simp [integralRestriction, K1_14_2_3_1.lineValues]
      change toTriple (integralRestriction (MvPolynomial.X (0 : Fin 2))) = _
      rw [h0, map_sub toTriple, map_mul toTriple]
      simp [toTriple, parameterToTriple]
      exact add_sub_cancel_right (constants (MvPolynomial.X (0 : Fin 2) : Seeds)) _
    · simp [toTriple, integralRestriction, K1_14_2_3_1.lineValues]
abbrev coords (I : Ideal Ambient) (i : Fin 4) : Double (Surface I) :=
  Polynomial.C (Polynomial.C (coord I i))
def rawParameters (I : Ideal Ambient) : Params →+* Double (Surface I) :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp (Polynomial.C.comp (algebraMap FX (Surface I))))
    ![Polynomial.X, Polynomial.C Polynomial.X,
      coords I 0 + Polynomial.X * coords I 1,
      coords I 2 + Polynomial.C Polynomial.X * coords I 3]
def rawEval (I : Ideal Ambient) : (Polynomial Params) →+* Double (Surface I) :=
  Polynomial.eval₂RingHom (rawParameters I) (coords I 1)
private def tripleQuotient (I : Ideal Ambient) : Triple Seeds →+* Triple (Image I) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (Ideal.Quotient.mk (seedImage I))))
private def tripleJet (I : Ideal Ambient) : Triple (Image I) →+* Double (Surface I) :=
  Polynomial.mapRingHom
    (lineEval (B := Image I) (A := Surface I) (imageToSurface I) (coord I 2) (coord I 3))
private theorem rawEval_factor (I : Ideal Ambient) :
    rawEval I = (tripleJet I).comp ((tripleQuotient I).comp toTriple) := by
  have h : rawParameters I = (tripleJet I).comp ((tripleQuotient I).comp parameterToTriple) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [RingHom.comp_apply, rawParameters, parameterToTriple, constants, tripleQuotient,
        tripleJet, lineEval, imageToSurface, rootIncl, rootSeeds]
      all_goals rfl
    · intro i
      fin_cases i <;>
        simp [RingHom.comp_apply, rawParameters, parameterToTriple, constants, tripleQuotient,
          tripleJet, lineEval, coords, coord, imageToSurface, rootIncl, rootSeeds]
      all_goals ring
  apply Polynomial.ringHom_ext
  · intro a
    simpa [rawEval, RingHom.comp_apply, toTriple] using RingHom.congr_fun h a
  · simp [rawEval, RingHom.comp_apply, toTriple, constants, tripleQuotient,
      tripleJet, lineEval, coords, coord, imageToSurface, rootIncl, rootSeeds]
theorem rawEval_eq_zero_iff (I : Ideal Ambient) [I.IsPrime]
    (hdim : ringKrullDim (Surface I) = 2) (f : Seeds) (hf : f ≠ 0)
    (hgen : seedImage I = Ideal.span {f}) (q : (Polynomial Params)) :
    rawEval I q = 0 ↔ integralRestriction f ∣ q := by
  have hinj : Function.Injective (tripleJet I) :=
    Polynomial.map_injective _ (jetEval_injective I hdim f hf hgen)
  have hzero (x : Triple (Image I)) : tripleJet I x = 0 ↔ x = 0 :=
    ⟨(injective_iff_map_eq_zero _).mp hinj x, fun h => h.symm ▸ map_zero _⟩
  simp only [rawEval_factor, RingHom.comp_apply, hzero]
  rw [← (RingHom.mem_ker : toTriple q ∈ RingHom.ker (tripleQuotient I) ↔
    tripleQuotient I (toTriple q) = 0)]
  rw [tripleQuotient, Polynomial.ker_mapRingHom, Polynomial.ker_mapRingHom,
    Polynomial.ker_mapRingHom, Ideal.mk_ker, hgen, Ideal.map_span, Set.image_singleton,
    Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  change toTriple q ∈ (Ideal.span {constants f} : Ideal (Triple Seeds)) ↔ integralRestriction f ∣ q
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha⟩
    have h := congrArg fromTriple ha
    rw [map_mul, fromTriple_constants, show fromTriple (toTriple q) = q from
      RingHom.congr_fun fromTriple_left q] at h
    exact ⟨fromTriple a, h.symm.trans (mul_comm _ _)⟩
  · rintro ⟨a, ha⟩
    refine ⟨toTriple a, ?_⟩
    rw [ha, map_mul, toTriple_restriction]
    exact mul_comm (toTriple a) (constants f)
theorem seedParameters_generic (i : Fin 2) :
    seedParameters (generic i) = sliceParameter (![0, 2] i) := by
  unfold generic seedParameters
  rw [IsFractionRing.lift_algebraMap]
  simp [sliceParameter]
theorem seedParameters_base (a : FX) :
    seedParameters (algebraMap FX SeedField a) = algebraMap FX SectionField a := by
  change seedParameters (algebraMap Seeds SeedField (MvPolynomial.C a)) =
    algebraMap Params SectionField (MvPolynomial.C a)
  unfold seedParameters
  rw [IsFractionRing.lift_algebraMap]
  simp
theorem restriction_eval (f : Seeds) :
    mixedSeedRestriction f =
      MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX SectionField))
        (K1_14_2_3_1.lineValues (sliceParameter 0) (sliceParameter 2)) f := by
  suffices (Polynomial.mapRingHom seedParameters).comp K1_14_2_3_1.lineRestriction =
      MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX SectionField))
        (K1_14_2_3_1.lineValues (sliceParameter 0) (sliceParameter 2)) from
    RingHom.congr_fun this f
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [RingHom.comp_apply, K1_14_2_3_1.lineRestriction, K1_14_2_3_1.eliminate,
      Polynomial.algebraMap_eq, seedParameters_base]
  · intro i
    fin_cases i <;>
      simp [RingHom.comp_apply, K1_14_2_3_1.lineRestriction, K1_14_2_3_1.eliminate,
        K1_14_2_3_1.lineValues, seedParameters_generic]
theorem restriction_map (f : Seeds) :
    (integralRestriction f).map (algebraMap Params SectionField) = mixedSeedRestriction f := by
  rw [restriction_eval]
  suffices (Polynomial.mapRingHom (algebraMap Params SectionField)).comp integralRestriction =
      MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX SectionField))
        (K1_14_2_3_1.lineValues (sliceParameter 0) (sliceParameter 2)) from
    RingHom.congr_fun this f
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [RingHom.comp_apply, integralRestriction]
    all_goals rfl
  · intro i
    fin_cases i <;> simp [integralRestriction, K1_14_2_3_1.lineValues,
      sliceParameter]
theorem rawParameters_injective (I : Ideal Ambient) [I.IsPrime]
    (hdim : ringKrullDim (Surface I) = 2) (f : Seeds) (hf : f ≠ 0)
    (hgen : seedImage I = Ideal.span {f}) :
    Function.Injective (rawParameters I) := by
  have hp : 0 < (integralRestriction f).natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective Params SectionField),
      restriction_map, mixedSeedRestriction,
      Polynomial.natDegree_map_eq_of_injective seedParameters.injective,
      K1_14_2_3_1.totalDegree_lineRestriction]
    by_contra! he
    have he' := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
    have hconst : f.coeff 0 ≠ 0 := fun h0 => hf (by simpa [h0] using he')
    have hprime : (seedImage I).IsPrime := (inferInstance : I.IsPrime).comap K1_14_2_2_2_6_1.seedIncl
    have hu : IsUnit f := he' ▸ hconst.isUnit.map MvPolynomial.C
    exact hprime.ne_top (hgen.trans (Ideal.span_singleton_eq_top.mpr hu))
  apply (injective_iff_map_eq_zero _).mpr
  intro d hd
  have hz : rawEval I (Polynomial.C d) = 0 := by simpa [rawEval] using hd
  have hdiv := (rawEval_eq_zero_iff I hdim f hf hgen _).mp hz
  by_contra hn
  have := Polynomial.natDegree_le_of_dvd hdiv (Polynomial.C_ne_zero.mpr hn)
  simp at this
  omega
end
end K1_14_2_2_2_6_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_4_1_1_1
noncomputable section
open K1_14 K1_14_2_4_1 K1_14_2_4_1_1
open scoped Polynomial
private abbrev PolynomialSeeds := MvPolynomial (Fin 2) (Polynomial L)
private def exchangeX : (Polynomial ConstantSeeds) ≃+* PolynomialSeeds :=
  ((MvPolynomial.optionEquivLeft L (Fin 2)).symm.trans
    (MvPolynomial.optionEquivRight L (Fin 2))).toRingEquiv
private theorem exchange_constant (a : ConstantSeeds) :
    exchangeX (Polynomial.C a) = MvPolynomial.map Polynomial.C a := by
  have h : exchangeX.toRingHom.comp Polynomial.C = MvPolynomial.map Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change MvPolynomial.optionEquivRight L (Fin 2)
        ((MvPolynomial.optionEquivLeft L (Fin 2)).symm (Polynomial.C (MvPolynomial.C r))) = _
      simp
    · intro i
      change MvPolynomial.optionEquivRight L (Fin 2)
        ((MvPolynomial.optionEquivLeft L (Fin 2)).symm (Polynomial.C (MvPolynomial.X i))) = _
      simp
  exact DFunLike.congr_fun h a
private theorem exchange_indeterminate :
    exchangeX Polynomial.X = MvPolynomial.C Polynomial.X := by
  change MvPolynomial.optionEquivRight L (Fin 2)
    ((MvPolynomial.optionEquivLeft L (Fin 2)).symm Polynomial.X) = _
  simp
private def baseChange : PolynomialSeeds →+* Seeds :=
  MvPolynomial.map (algebraMap (Polynomial L) FX)
private def quotientPolynomial (C₀ : ConstantSeeds) :
    (Polynomial ConstantSeeds) →+* (Polynomial (ConstantSeedRing C₀)) :=
  Polynomial.mapRingHom (Ideal.Quotient.mk (constantIdeal C₀))
private def intoFunctionField (C₀ : ConstantSeeds) :
    (Polynomial (ConstantSeedRing C₀)) →+* ConstantSeedX C₀ :=
  (insertX C₀).comp (Polynomial.mapRingHom
    (algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)))
private theorem intoFunctionField_injective (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] :
    Function.Injective (intoFunctionField C₀) :=
  (IsFractionRing.injective (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)).comp
    (Polynomial.map_injective _ (IsFractionRing.injective
      (ConstantSeedRing C₀) (ConstantSeedField C₀)))
private theorem extend_on_polynomial (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (p : (Polynomial L)) :
    extendX C₀ (algebraMap (Polynomial L) FX p) = insertX C₀ (p.map (constToSeed C₀)) := by
  unfold extendX IsFractionRing.map
  rw [IsLocalization.map_eq]
  rfl
private theorem generic_comp (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] :
    (genericSeedMap C₀).comp (baseChange.comp exchangeX.toRingHom) =
      (intoFunctionField C₀).comp (quotientPolynomial C₀) := by
  apply Polynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext
    · intro r
      change genericSeedMap C₀ (baseChange (exchangeX (Polynomial.C (MvPolynomial.C r)))) =
        intoFunctionField C₀ (quotientPolynomial C₀ (Polynomial.C (MvPolynomial.C r)))
      simp [exchange_constant, baseChange, genericSeedMap, intoFunctionField, quotientPolynomial,
        extend_on_polynomial, constToSeed]
    · intro i
      change genericSeedMap C₀ (baseChange (exchangeX (Polynomial.C (MvPolynomial.X i)))) =
        intoFunctionField C₀ (quotientPolynomial C₀ (Polynomial.C (MvPolynomial.X i)))
      simp [exchange_constant, baseChange, genericSeedMap, intoFunctionField, quotientPolynomial,
        insertConstant, seedCoordinate]
  · change genericSeedMap C₀ (baseChange (exchangeX Polynomial.X)) =
      intoFunctionField C₀ (quotientPolynomial C₀ Polynomial.X)
    simp [exchange_indeterminate, baseChange, genericSeedMap, intoFunctionField,
      quotientPolynomial, extend_on_polynomial]
private theorem generic_kernel (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] :
    RingHom.ker (genericSeedMap C₀) = seedEquation C₀ := by
  let : Algebra PolynomialSeeds Seeds := MvPolynomial.algebraMvPolynomial
  let M : Submonoid PolynomialSeeds := (nonZeroDivisors (Polynomial L)).map MvPolynomial.C
  let : IsLocalization M Seeds := MvPolynomial.isLocalization (nonZeroDivisors (Polynomial L)) FX
  have hk : (RingHom.ker (genericSeedMap C₀)).comap baseChange =
      (Ideal.span {Polynomial.C C₀}).map exchangeX.toRingHom := by
    have h : ((RingHom.ker (genericSeedMap C₀)).comap baseChange).comap exchangeX.toRingHom =
        Ideal.span {Polynomial.C C₀} := by
      rw [RingHom.comap_ker, RingHom.comap_ker, RingHom.comp_assoc, generic_comp,
        RingHom.ker_comp_of_injective _ (intoFunctionField_injective C₀),
        quotientPolynomial, Polynomial.ker_mapRingHom, Ideal.mk_ker, Ideal.map_span,
        Set.image_singleton]
    rw [← h, Ideal.map_comap_of_surjective exchangeX.toRingHom exchangeX.surjective]
  have hlocal := IsLocalization.map_under M Seeds (RingHom.ker (genericSeedMap C₀))
  change ((RingHom.ker (genericSeedMap C₀)).comap baseChange).map baseChange =
    RingHom.ker (genericSeedMap C₀) at hlocal
  rw [← hlocal, hk, Ideal.map_map, Ideal.map_span, Set.image_singleton]
  change Ideal.span {baseChange (exchangeX (Polynomial.C C₀))} = seedEquation C₀
  rw [exchange_constant]
  simp only [baseChange, seedEquation, MvPolynomial.map_map]
attribute [local instance] Polynomial.algebra in
private theorem polynomial_fractions (R F E : Type*) [CommRing R] [Field F] [Field E]
    [Algebra R F] [IsFractionRing R F] [Algebra (Polynomial F) E] [IsFractionRing (Polynomial F) E]
    (z : E) :
    ∃ a b : (Polynomial R),
      z = algebraMap (Polynomial F) E (a.map (algebraMap R F)) /
        algebraMap (Polynomial F) E (b.map (algebraMap R F)) := by
  let M : Submonoid (Polynomial R) := (nonZeroDivisors R).map Polynomial.C
  let : IsLocalization M (Polynomial F) := Polynomial.isLocalization (nonZeroDivisors R) F
  obtain ⟨r, s, -, hz⟩ := IsFractionRing.div_surjective (Polynomial F) z
  obtain ⟨a, b, d, ha, hb⟩ := IsLocalization.surj₂ M (Polynomial F) r s
  let j := algebraMap (Polynomial F) E
  let t := algebraMap (Polynomial R) (Polynomial F) (d : (Polynomial R))
  have ht : j t ≠ 0 := ((IsLocalization.map_units (Polynomial F) d).map j).ne_zero
  have ha' : j r * j t = j (a.map (algebraMap R F)) := by
    rw [← map_mul]
    exact congrArg j ha
  have hb' : j s * j t = j (b.map (algebraMap R F)) := by
    rw [← map_mul]
    exact congrArg j hb
  refine ⟨a, b, ?_⟩
  rw [← ha', ← hb', mul_div_mul_right _ _ ht]
  exact hz.symm
private theorem quotient_isFractionRing {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) (I : Ideal R) (h : RingHom.ker f = I)
    (hfractions : ∀ z : F, ∃ a b : R, z = f a / f b) :
    letI : Algebra (R ⧸ I) F :=
      (Ideal.Quotient.lift I f fun _ hr => RingHom.mem_ker.mp (h.symm ▸ hr)).toAlgebra
    IsFractionRing (R ⧸ I) F := by
  let φ := Ideal.Quotient.lift I f fun _ hr => RingHom.mem_ker.mp (h.symm ▸ hr)
  let : Algebra (R ⧸ I) F := φ.toAlgebra
  have hinj : Function.Injective φ := RingHom.lift_injective_of_ker_le_ideal I _ h.le
  let : FaithfulSMul (R ⧸ I) F :=
    (faithfulSMul_iff_algebraMap_injective (R ⧸ I) F).mpr hinj
  change IsFractionRing (R ⧸ I) F
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a, b, hz⟩ := hfractions z
  exact ⟨Ideal.Quotient.mk I a, Ideal.Quotient.mk I b, hz⟩
theorem proof : K1_14_2_4_1_1.c1 := by
  intro C₀ hC
  let k := generic_kernel C₀
  refine ⟨k, quotient_isFractionRing (genericSeedMap C₀) (seedEquation C₀) k ?_⟩
  intro z
  obtain ⟨a, b, hz⟩ := polynomial_fractions (ConstantSeedRing C₀) (ConstantSeedField C₀)
    (ConstantSeedX C₀) z
  have hsurj : Function.Surjective (quotientPolynomial C₀) :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  refine ⟨baseChange (exchangeX a'), baseChange (exchangeX b'), ?_⟩
  change z = ((genericSeedMap C₀).comp (baseChange.comp exchangeX.toRingHom)) a' /
    ((genericSeedMap C₀).comp (baseChange.comp exchangeX.toRingHom)) b'
  rw [generic_comp]
  exact hz
end
end K1_14_2_4_1_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace K1_14_2_2_2_6_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_3 K1_14_2_2_2_6 Polynomial
open scoped Polynomial
private abbrev mixedIdeal (I : Ideal Ambient) :=
  I.map sectionBase ⊔ Ideal.span {sectionSeedLine, sectionJetLine}
private abbrev FieldOf (I : Ideal Ambient) [I.IsPrime] :=
  FractionRing (Double (Surface I))
private abbrev embed (I : Ideal Ambient) [I.IsPrime] :
    Double (Surface I) →+* FieldOf I := algebraMap _ _
private def coefficients (I : Ideal Ambient) [I.IsPrime]
    (h : Function.Injective (rawParameters I)) : SectionField →+* FieldOf I :=
  IsFractionRing.lift (g := (embed I).comp (rawParameters I))
    ((IsFractionRing.injective (Double (Surface I)) (FieldOf I)).comp h)
private theorem coefficients_apply (I : Ideal Ambient) [I.IsPrime]
    (h : Function.Injective (rawParameters I)) (d : Params) :
    coefficients I h (algebraMap Params SectionField d) = embed I (rawParameters I d) :=
  IsFractionRing.lift_algebraMap _ d
private def evalInField (I : Ideal Ambient) [I.IsPrime]
    (h : Function.Injective (rawParameters I)) : SectionAmbient →+* FieldOf I :=
  MvPolynomial.eval₂Hom (coefficients I h) (fun i => embed I (coords I i))
private theorem evalInField_base (I : Ideal Ambient) [I.IsPrime]
    (h : Function.Injective (rawParameters I)) :
    (evalInField I h).comp sectionBase =
      ((embed I).comp (Polynomial.C.comp Polynomial.C)).comp (Ideal.Quotient.mk I) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have ha : algebraMap FX SectionField a = algebraMap Params SectionField (MvPolynomial.C a) := rfl
    simp only [RingHom.comp_apply, evalInField, sectionBase, MvPolynomial.map_C,
      MvPolynomial.eval₂Hom_C, ha, coefficients_apply, rawParameters]
    rfl
  · intro i
    simp [evalInField, sectionBase, RingHom.comp_apply]
private def mixedToField (I : Ideal Ambient) [I.IsPrime]
    (h : Function.Injective (rawParameters I)) : OverMixed I →+* FieldOf I :=
  Ideal.Quotient.lift (mixedIdeal I) (evalInField I h) <| by
    change mixedIdeal I ≤ RingHom.ker (evalInField I h)
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro a ha
      change ((evalInField I h).comp sectionBase) a = 0
      simp [evalInField_base, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    · intro a ha
      rcases (show a = sectionSeedLine ∨ a = sectionJetLine by simpa using ha) with rfl | rfl
      all_goals
        simp [RingHom.mem_ker, sectionSeedLine, sectionJetLine, evalInField,
          sliceParameter, coefficients_apply, rawParameters, coords]
      all_goals ring
private theorem mixed_scalar (I : Ideal Ambient) (a : SectionField) :
    Ideal.Quotient.mk (mixedIdeal I) (MvPolynomial.C a) = algebraMap SectionField (OverMixed I) a := by
  simpa only [MvPolynomial.algebraMap_eq] using
    (Ideal.Quotient.mk_algebraMap (R₁ := SectionField) (mixedIdeal I) a)
private def seedEval (I : Ideal Ambient) : (Polynomial SectionField) →ₐ[SectionField] OverMixed I :=
  Polynomial.aeval (Ideal.Quotient.mk (mixedIdeal I) (MvPolynomial.X 1))
private theorem seedEval_restriction (I : Ideal Ambient) (f : Seeds)
    (hf : f ∈ seedImage I) : seedEval I (mixedSeedRestriction f) = 0 := by
  let π := Ideal.Quotient.mk (mixedIdeal I)
  have hline : π sectionSeedLine = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show Ideal.span {sectionSeedLine, sectionJetLine} ≤ mixedIdeal I from le_sup_right)
        (Ideal.subset_span (by simp)))
  have hcoord : π (MvPolynomial.X 0) =
      algebraMap SectionField (OverMixed I) (sliceParameter 2) -
        algebraMap SectionField (OverMixed I) (sliceParameter 0) * π (MvPolynomial.X 1) := by
    apply eq_sub_of_add_eq
    apply sub_eq_zero.mp
    simpa only [sectionSeedLine, map_sub, map_add, map_mul, π, mixed_scalar] using hline
  have he : (seedEval I).toRingHom.comp (MvPolynomial.eval₂Hom
      (Polynomial.C.comp (algebraMap FX SectionField))
      (K1_14_2_3_1.lineValues (sliceParameter 0) (sliceParameter 2))) =
        (π.comp sectionBase).comp K1_14_2_2_2_6_1.seedIncl := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [RingHom.comp_apply, sectionBase, seedEval, rootIncl, rootSeeds, mixed_scalar, π]
    · intro i
      fin_cases i
      · simpa [RingHom.comp_apply, sectionBase, seedEval, rootIncl, rootSeeds,
          K1_14_2_3_1.lineValues] using hcoord.symm
      · simp [RingHom.comp_apply, sectionBase, seedEval, rootIncl, rootSeeds,
          K1_14_2_3_1.lineValues, π]
  rw [restriction_eval]
  exact (RingHom.congr_fun he f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr
    ((show I.map sectionBase ≤ mixedIdeal I from le_sup_left)
      (Ideal.mem_map_of_mem sectionBase (show K1_14_2_2_2_6_1.seedIncl f ∈ I from hf))))
private theorem seedEval_toField (I : Ideal Ambient) [I.IsPrime]
    (h : Function.Injective (rawParameters I)) :
    (mixedToField I h).comp (seedEval I).toRingHom =
      Polynomial.eval₂RingHom (coefficients I h) (embed I (coords I 1)) := by
  apply Polynomial.ringHom_ext
  · intro a
    change mixedToField I h (seedEval I (Polynomial.C a)) = _
    have ha : seedEval I (Polynomial.C a) = algebraMap SectionField (OverMixed I) a := by
      simp [seedEval]
    rw [ha, ← mixed_scalar I a]
    simp [mixedToField, evalInField]
  · simp [mixedToField, evalInField, seedEval, RingHom.comp_apply]
theorem proof : K1_14_2_2_2_6.c1 := by
  intro I hI hdim _ f hf hgen
  let : I.IsPrime := hI
  have hparam := rawParameters_injective I hdim f hf hgen
  have hzF : seedEval I (mixedSeedRestriction f) = 0 :=
    seedEval_restriction I f (hgen.symm ▸ Ideal.mem_span_singleton_self f)
  let P : Ideal (Polynomial SectionField) := Ideal.span {mixedSeedRestriction f}
  let e := Ideal.Quotient.liftₐ P (seedEval I) (by
    intro p hp
    exact (Ideal.span_le.mpr (by simpa [RingHom.mem_ker] using hzF) :
      P ≤ RingHom.ker (seedEval I).toRingHom) hp)
  refine ⟨e, (injective_iff_map_eq_zero e).mpr ?_⟩
  intro z hz
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hz' : seedEval I q = 0 := hz
  have hzero : q.eval₂ (coefficients I hparam) (embed I (coords I 1)) = 0 := calc
    _ = mixedToField I hparam (seedEval I q) :=
      (RingHom.congr_fun (seedEval_toField I hparam) q).symm
    _ = 0 := by rw [hz', map_zero]
  let n := IsLocalization.integerNormalization (nonZeroDivisors Params) q
  have hnorm := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors Params)
    (coefficients I hparam) q hzero
  have hraw : rawEval I n = 0 := by
    apply (IsFractionRing.injective (Double (Surface I)) (FieldOf I))
    rw [map_zero]
    have hcomp : (embed I).comp (rawEval I) =
        Polynomial.eval₂RingHom ((coefficients I hparam).comp (algebraMap Params SectionField))
          (embed I (coords I 1)) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp [RingHom.comp_apply, rawEval, coefficients_apply]
      · simp [RingHom.comp_apply, rawEval]
    exact (RingHom.congr_fun hcomp n).trans hnorm
  have hdiv := map_dvd (Polynomial.mapRingHom (algebraMap Params SectionField))
    ((rawEval_eq_zero_iff I hdim f hf hgen n).mp hraw)
  change (integralRestriction f).map (algebraMap Params SectionField) ∣
    n.map (algebraMap Params SectionField) at hdiv
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors Params) q
  change n.map (algebraMap Params SectionField) = d • q at he
  rw [restriction_map, he, Algebra.smul_def, IsScalarTower.algebraMap_apply Params SectionField,
    Polynomial.algebraMap_eq] at hdiv
  have hdunit : IsUnit (algebraMap Params SectionField d) := isUnit_iff_ne_zero.mpr (by
    simpa only [map_zero] using (IsFractionRing.injective Params SectionField).ne
      (mem_nonZeroDivisors_iff_ne_zero.mp hd))
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr ((hdunit.map Polynomial.C).dvd_mul_left.mp hdiv))
end
end K1_14_2_2_2_6_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_4_1_1_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3_1 K1_14_2_4_1 K1_14_2_4_1_1
open scoped Polynomial
local instance (I : Ideal Seeds) : CommRing (Polynomial (CoordinateRing I)) :=
  @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
private theorem plane_denominator (I : Ideal Seeds) (x : PlaneSlice I) :
    ∃ (q : (Polynomial (CoordinateRing I))) (d : Seeds), d ∈ nonZeroDivisors Seeds ∧
      x * algebraMap SeedField (PlaneSlice I) (algebraMap Seeds SeedField d) =
        slopeToSlice I 0 1 q := by
  let : Algebra (MvPolynomial (Fin 2) Seeds) (Over 2) := MvPolynomial.algebraMvPolynomial
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨g, m⟩, hgm⟩ := IsLocalization.surj
    (M := (nonZeroDivisors Seeds).map (MvPolynomial.C (σ := Fin 2))) f
  obtain ⟨d, hd, hdm⟩ := m.property
  let lift : MvPolynomial (Fin 2) Seeds →+* (Polynomial (CoordinateRing I)) :=
    MvPolynomial.eval₂Hom (parameterMap I 0 1) (fun k => Polynomial.C (coord I k))
  have hcomp : (slopeToSlice I 0 1).comp lift =
      (Ideal.Quotient.mk (sectionIdeal I 0 1)).comp
        (MvPolynomial.map (algebraMap Seeds SeedField)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, lift, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact RingHom.congr_fun (parameter_commutes I 0 1) a
    · intro k
      simp [lift, slopeToSlice, toSlice, RingHom.comp_apply]
  have hgm' : f * MvPolynomial.C (algebraMap Seeds SeedField d) =
      MvPolynomial.map (algebraMap Seeds SeedField) g := by
    simpa only [MvPolynomial.algebraMap_def, ← hdm, MvPolynomial.map_C] using hgm
  refine ⟨lift g, d, hd, ?_⟩
  calc
    _ = Ideal.Quotient.mk (sectionIdeal I 0 1) (f * MvPolynomial.C (algebraMap Seeds SeedField d)) :=
      (map_mul _ _ _).symm
    _ = _ := (congrArg (Ideal.Quotient.mk (sectionIdeal I 0 1)) hgm').trans
      (RingHom.congr_fun hcomp g).symm
private theorem plane_domain (I : Ideal Seeds) [I.IsPrime] [Nontrivial (PlaneSlice I)] :
    IsDomain (PlaneSlice I) := by
  let : IsDomain (CoordinateRing I) := Ideal.Quotient.isDomain I
  let scale : Seeds →+* PlaneSlice I :=
    (algebraMap SeedField (PlaneSlice I)).comp (algebraMap Seeds SeedField)
  have numerator_ne (x : PlaneSlice I) (hx : x ≠ 0) (q : (Polynomial (CoordinateRing I))) (d : Seeds)
      (hd : d ∈ nonZeroDivisors Seeds) (he : x * scale d = slopeToSlice I 0 1 q) :
      q ≠ 0 := by
    intro hq
    rw [hq, map_zero] at he
    have hd' : algebraMap Seeds SeedField d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Seeds SeedField)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hd)
    have hu : IsUnit (scale d) :=
      ((isUnit_iff_ne_zero.mpr hd').map (algebraMap SeedField (PlaneSlice I)))
    exact hx (hu.mul_right_cancel (he.trans (zero_mul _).symm))
  let : NoZeroDivisors (PlaneSlice I) := ⟨by
    intro x y h
    by_contra! hne
    obtain ⟨q, d, hd, hq⟩ := plane_denominator I x
    obtain ⟨r, e, he, hr⟩ := plane_denominator I y
    have hprod : slopeToSlice I 0 1 (q * r) = 0 := by
      calc
        _ = (x * scale d) * (y * scale e) := by
          rw [map_mul, ← hq, ← hr]
          rfl
        _ = (x * y) * (scale d * scale e) := mul_mul_mul_comm x (scale d) y (scale e)
        _ = 0 := by rw [h, zero_mul]
    exact (mul_ne_zero (numerator_ne x hne.1 q d hd hq) (numerator_ne y hne.2 r e he hr))
      ((injective_iff_map_eq_zero _).mp (slope_injective I 0 1) _ hprod)⟩
  exact NoZeroDivisors.to_isDomain _
theorem plane_field (C₀ : ConstantSeeds) [h : Fact (Irreducible C₀)] (hC : SeedLocalization C₀) :
    IsField (PlaneSlice (seedEquation C₀)) := by
  have hpos : 0 < Module.finrank SeedField (PlaneSlice (seedEquation C₀)) := by
    rw [seed_section_rank]
    exact seed_degree_pos C₀ h.out
  let : (seedEquation C₀).IsPrime := hC.kernel ▸ RingHom.ker_isPrime (genericSeedMap C₀)
  let : Nontrivial (PlaneSlice (seedEquation C₀)) := Module.nontrivial_of_finrank_pos hpos
  let : IsDomain (PlaneSlice (seedEquation C₀)) := plane_domain (seedEquation C₀)
  let : Module.Finite SeedField (PlaneSlice (seedEquation C₀)) := Module.finite_of_finrank_pos hpos
  exact isField_of_isIntegral_of_isField' (S := PlaneSlice (seedEquation C₀))
    (Field.toIsField SeedField)
theorem toPlane_injective (I : Ideal Seeds) [I.IsPrime] [Nontrivial (PlaneSlice I)] :
    Function.Injective (toSlice I 0 1) := by
  intro a b hab
  apply Polynomial.C_injective
  apply slope_injective I 0 1
  simpa [slopeToSlice] using hab
end
end K1_14_2_4_1_1_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace K1_14_2_2_2_6_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_3
open scoped nonZeroDivisors
private abbrev JetPlane (k : Type) [CommRing k] := MvPolynomial (Fin 2) k
private theorem eval_seed_inclusion {k : Type} [CommRing k] (a b y v : k)
    (f : MvPolynomial (Fin 2) k) :
    MvPolynomial.eval ![a, b, y, v]
      (MvPolynomial.rename (Fin.castLE (by decide : 3 ≤ 4))
        (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3)) f)) =
      MvPolynomial.eval ![a, b] f := by
  let cast34 := Fin.castLE (by decide : 3 ≤ 4)
  let cast23 := Fin.castLE (by decide : 2 ≤ 3)
  rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
  have hvec : (![a, b, y, v] ∘ cast34) ∘ cast23 = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]
private theorem seedImage_eq_ker {I : Ideal Ambient} {z : K} {R : Polynomial K}
    (hm : (seedImage I).IsMaximal) (hmark : OnJet I z R) :
    seedImage I = RingHom.ker (graphEval z) := by
  apply hm.eq_of_le (RingHom.ker_ne_top (graphEval z))
  intro f hf
  have hmem : (rootIncl.comp rootSeeds) f ∈ I := hf
  have he : jetMarkHom z R ((rootIncl.comp rootSeeds) f) = graphEval z f :=
    eval_seed_inclusion (seedEmbedding z) (seedEmbedding z ^ p) (atX R) (atX R.derivative) f
  exact RingHom.mem_ker.mpr (he.symm.trans (RingHom.mem_ker.mp (hmark hmem)))
private theorem seedRelations {I : Ideal Ambient} {z : K} {R : Polynomial K}
    (hm : (seedImage I).IsMaximal) (hmark : OnJet I z R) :
    (MvPolynomial.X 0 - MvPolynomial.C (seedEmbedding z) : Ambient) ∈ I ∧
    (MvPolynomial.X 1 - MvPolynomial.C (seedEmbedding z ^ p) : Ambient) ∈ I := by
  have h₀ : (MvPolynomial.X 0 - MvPolynomial.C (seedEmbedding z) : Seeds) ∈ seedImage I := by
    rw [seedImage_eq_ker hm hmark]
    exact RingHom.mem_ker.mpr (by simp [graphEval])
  have h₁ : (MvPolynomial.X 1 - MvPolynomial.C (seedEmbedding z ^ p) : Seeds) ∈ seedImage I := by
    rw [seedImage_eq_ker hm hmark]
    exact RingHom.mem_ker.mpr (by simp [graphEval])
  have lift_mem (f : Seeds) (hf : f ∈ seedImage I) : rootIncl (rootSeeds f) ∈ I := hf
  exact ⟨by simpa [rootIncl, rootSeeds] using lift_mem _ h₀,
    by simpa [rootIncl, rootSeeds] using lift_mem _ h₁⟩
private def jetIncl {k : Type} [CommRing k] : JetPlane k →+* MvPolynomial (Fin 4) k :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 2, MvPolynomial.X 3]
private def fixSeed {k : Type} [CommRing k] (a b : k) : MvPolynomial (Fin 4) k →+* JetPlane k :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.C a, MvPolynomial.C b, MvPolynomial.X 0, MvPolynomial.X 1]
private theorem fixSeed_kills {k : Type} [Field k] {I : Ideal (MvPolynomial (Fin 4) k)}
    (hdim : ringKrullDim (CoordinateRing I) = 2) {a b : k}
    (h₀ : MvPolynomial.X 0 - MvPolynomial.C a ∈ I)
    (h₁ : MvPolynomial.X 1 - MvPolynomial.C b ∈ I) :
    I ≤ RingHom.ker (fixSeed a b) := by
  let q : MvPolynomial (Fin 4) k →+* CoordinateRing I := Ideal.Quotient.mk I
  let j : JetPlane k →+* CoordinateRing I := q.comp jetIncl
  have q₀ : q (MvPolynomial.X 0) = q (MvPolynomial.C a) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h₀
  have q₁ : q (MvPolynomial.X 1) = q (MvPolynomial.C b) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h₁
  have hcomp : j.comp (fixSeed a b) = q := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [j, jetIncl, fixSeed]
    · intro i
      fin_cases i
      · simpa [j, jetIncl, fixSeed] using q₀.symm
      · simpa [j, jetIncl, fixSeed] using q₁.symm
      · simp [j, jetIncl, fixSeed]
      · simp [j, jetIncl, fixSeed]
  have hsurj : Function.Surjective j := by
    intro x
    obtain ⟨f, rfl⟩ := (Ideal.Quotient.mk_surjective (I := I)) x
    exact ⟨fixSeed a b f, RingHom.congr_fun hcomp f⟩
  have hplane : ringKrullDim (JetPlane k) = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    norm_num [Nat.card_eq_fintype_card]
  have hinj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro f hjf
    by_contra hf
    have hreg : f ∈ (JetPlane k)⁰ := mem_nonZeroDivisors_of_ne_zero hf
    have hle := ringKrullDim_succ_le_of_surjective j hsurj hreg hjf
    rw [hdim, hplane] at hle
    norm_num at hle
  intro f hf
  apply RingHom.mem_ker.mpr
  apply hinj
  rw [map_zero]
  change (j.comp (fixSeed a b)) f = 0
  rw [hcomp]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
private theorem jetSection_pos (I : Ideal Ambient) [Module.Finite SeedField (OverJets I)]
    (a b : FX) (hI : I ≤ RingHom.ker (fixSeed a b)) : 0 < sectionDegree I 3 := by
  let e : FibreRing →+* SeedField :=
    MvPolynomial.eval ![algebraMap FX SeedField a, algebraMap FX SeedField b]
  have hC (c : FX) :
      algebraMap (JetPlane FX) SeedField (MvPolynomial.C c) = algebraMap FX SeedField c := by
    rw [IsScalarTower.algebraMap_apply FX (JetPlane FX) SeedField, MvPolynomial.algebraMap_eq]
  have hcomp :
      e.comp mapGenericJets = (algebraMap (JetPlane FX) SeedField).comp (fixSeed a b) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, mapGenericJets, fixSeed, MvPolynomial.eval₂Hom_C, e,
        MvPolynomial.eval_C, hC]
    · intro i
      simp only [RingHom.comp_apply, mapGenericJets, fixSeed, MvPolynomial.eval₂Hom_X']
      fin_cases i
      · change e (MvPolynomial.X 0) = algebraMap (JetPlane FX) SeedField (MvPolynomial.C a)
        rw [hC]
        exact MvPolynomial.eval_X 0
      · change e (MvPolynomial.X 1) = algebraMap (JetPlane FX) SeedField (MvPolynomial.C b)
        rw [hC]
        exact MvPolynomial.eval_X 1
      · change e (MvPolynomial.C (generic 0)) = generic 0
        exact MvPolynomial.eval_C (generic 0)
      · change e (MvPolynomial.C (generic 1)) = generic 1
        exact MvPolynomial.eval_C (generic 1)
  have hm : I.map mapGenericJets ≤ RingHom.ker e := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hcomp]
    intro f hf
    apply RingHom.mem_ker.mpr
    change algebraMap (JetPlane FX) SeedField (fixSeed a b f) = 0
    rw [RingHom.mem_ker.mp (hI hf), map_zero]
  have hn : I.map mapGenericJets ≠ ⊤ := fun ht =>
    RingHom.ker_ne_top e (top_unique (ht ▸ hm))
  let : Nontrivial (OverJets I) := Ideal.Quotient.nontrivial_iff.mpr hn
  change 0 < Module.finrank SeedField (OverJets I)
  exact (Module.finrank_pos_iff_of_free SeedField (OverJets I)).mpr inferInstance
theorem proof : K1_14_2_2_2_6.c2 := by
  intro I _ hdim hm hfinite hmark
  let : Module.Finite SeedField (OverJets I) := hfinite
  obtain ⟨z, R, hon⟩ := hmark
  obtain ⟨h₀, h₁⟩ := seedRelations hm hon
  exact jetSection_pos I _ _ (fixSeed_kills hdim h₀ h₁)
end
end K1_14_2_2_2_6_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_4_1_1_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3_1 K1_14_2_4_1 K1_14_2_4_1_1
open scoped Polynomial
local instance (I : Ideal Seeds) : CommRing (Polynomial (PlaneSlice I)) :=
  @AddMonoidAlgebra.commRing (PlaneSlice I) ℕ (Ideal.Quotient.commRing (sectionIdeal I 0 1)) _
private def rootPolynomial (R : Type) [CommRing R] :
    MvPolynomial (Fin 3) R ≃ₐ[R] (Polynomial (MvPolynomial (Fin 2) R)) :=
  (MvPolynomial.renameEquiv R finSuccEquivLast).trans (MvPolynomial.optionEquivLeft R (Fin 2))
private theorem root_index_two : finSuccEquivLast (2 : Fin 3) = none := finSuccEquivLast_last
private abbrev incl (R : Type) [CommRing R] :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 3) R :=
  (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3))).toRingHom
private theorem rootPolynomial_incl (R : Type) [CommRing R] :
    (rootPolynomial R).toRingEquiv.toRingHom.comp (incl R) = Polynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [rootPolynomial]
  · intro i
    fin_cases i <;> simp [rootPolynomial, root_index_zero, root_index_one]
private abbrev toOver (n : ℕ) : Raw n →+* Over n :=
  MvPolynomial.map (algebraMap FX SeedField)
private theorem incl_coeff :
    (incl SeedField).comp (toOver 2) = (toOver 3).comp rootSeeds := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [rootSeeds]
  · intro i
    simp [rootSeeds]
private theorem incl_line : incl SeedField (seedLine 0 1) = seedLine 0 1 := by
  simp [seedLine]
private theorem root_coeff :
    (rootPolynomial SeedField).toRingEquiv.toRingHom.comp (toOver 3) =
      (Polynomial.mapRingHom (toOver 2)).comp rootView.toRingEquiv.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [rootPolynomial, rootView]
  · intro i
    fin_cases i <;> simp [rootPolynomial, rootView, root_index_zero, root_index_one, root_index_two]
private theorem generic_ideal (C₀ : ConstantSeeds) [Fact (Irreducible C₀)]
    (hC : SeedLocalization C₀) (P : Ideal (Polynomial (ConstantSeedX C₀))) :
    (P.comap (genericRootMap C₀)).map (genericRootMap C₀) = P := by
  let A := Seeds ⧸ seedEquation C₀
  let T := ConstantSeedX C₀
  let : CommRing A := Ideal.Quotient.commRing (seedEquation C₀)
  let : CommRing (Polynomial A) := AddMonoidAlgebra.commRing
  let φ : A →+* T := seedCurveMap C₀ hC.kernel
  let : Algebra A T := φ.toAlgebra
  let : IsFractionRing A T := hC.localized
  let : Algebra (Polynomial A) (Polynomial T) := Polynomial.algebra A T
  let M : Submonoid (Polynomial A) := (nonZeroDivisors A).map Polynomial.C
  let : IsLocalization M (Polynomial T) := Polynomial.isLocalization (nonZeroDivisors A) T
  let u : RootAmbient →+* (Polynomial A) :=
    (Polynomial.mapRingHom (Ideal.Quotient.mk (seedEquation C₀))).comp
      rootView.toRingEquiv.toRingHom
  have hu : Function.Surjective u :=
    (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp rootView.surjective
  have hφ : φ.comp (Ideal.Quotient.mk (seedEquation C₀)) = genericSeedMap C₀ := rfl
  have h : genericRootMap C₀ = (algebraMap (Polynomial A) (Polynomial T)).comp u := by
    rw [genericRootMap_eq, ← hφ, ← Polynomial.mapRingHom_comp]
    rfl
  rw [h, ← Ideal.comap_comap, ← Ideal.map_map, Ideal.map_comap_of_surjective _ hu]
  exact IsLocalization.map_under M (Polynomial T) P
private theorem seed_le (C₀ : ConstantSeeds) [Fact (Irreducible C₀)]
    (hC : SeedLocalization C₀) (J : Ideal RootAmbient) (P : Ideal (Polynomial (ConstantSeedX C₀)))
    (hJ : J = P.comap (genericRootMap C₀)) :
    (seedEquation C₀).map rootSeeds ≤ J := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro s hs
  have hzero : genericSeedMap C₀ s = 0 := RingHom.mem_ker.mp (hC.kernel.symm ▸ hs)
  have hsC : rootView.toRingEquiv.toRingHom (rootSeeds s) = Polynomial.C s :=
    DFunLike.congr_fun rootView_seed s
  have h : genericRootMap C₀ (rootSeeds s) = 0 := by
    rw [genericRootMap_eq, RingHom.comp_apply, hsC]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_C, hzero, map_zero]
  rw [hJ]
  change genericRootMap C₀ (rootSeeds s) ∈ P
  rw [h]
  exact P.zero_mem
private def planePolynomial (I : Ideal Seeds) : Over 3 →ₐ[SeedField] (Polynomial (PlaneSlice I)) :=
  (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ SeedField (sectionIdeal I 0 1))).comp
    (rootPolynomial SeedField).toAlgHom
private theorem planePolynomial_surjective (I : Ideal Seeds) :
    Function.Surjective (planePolynomial I) :=
  (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp
    (rootPolynomial SeedField).surjective
private theorem planePolynomial_ker (I : Ideal Seeds) :
    RingHom.ker (planePolynomial I).toRingHom =
      (sectionIdeal I 0 1).map (incl SeedField) := by
  let e := (rootPolynomial SeedField).toRingEquiv
  change RingHom.ker ((Polynomial.mapRingHom (Ideal.Quotient.mk (sectionIdeal I 0 1))).comp
    e.toRingHom) = _
  rw [← RingHom.comap_ker, Polynomial.ker_mapRingHom, Ideal.mk_ker,
    ← rootPolynomial_incl SeedField, ← Ideal.map_map]
  exact Ideal.comap_map_of_bijective e.toRingHom e.bijective
private def rootSliceEquiv (I : Ideal Seeds) (J : Ideal RootAmbient)
    (hseed : I.map rootSeeds ≤ J) :
    RootSeedSection J ≃ₐ[SeedField]
      ((Polynomial (PlaneSlice I)) ⧸ (J.map (toOver 3)).map (planePolynomial I).toRingHom) := by
  let W := J.map (toOver 3)
  let f := planePolynomial I
  have hker : RingHom.ker f.toRingHom =
      (I.map rootSeeds).map (toOver 3) ⊔ Ideal.span {seedLine (0 : Fin 3) 1} := by
    rw [planePolynomial_ker]
    change ((I.map (toOver 2) ⊔ Ideal.span {seedLine (0 : Fin 2) 1}).map (incl SeedField)) = _
    rw [Ideal.map_sup, Ideal.map_map, incl_coeff, ← Ideal.map_map, Ideal.map_span,
      Set.image_singleton, incl_line]
  have hsmall : (I.map rootSeeds).map (toOver 3) ≤ W :=
    Ideal.map_mono (f := toOver 3) hseed
  have hsup : W ⊔ (I.map rootSeeds).map (toOver 3) = W := sup_eq_left.mpr hsmall
  have hW : W ⊔ RingHom.ker f.toRingHom = sectionIdeal J 0 1 := by
    rw [hker, ← sup_assoc, hsup]
  let g := (Ideal.Quotient.mkₐ SeedField (W.map f.toRingHom)).comp f
  have hf : Function.Surjective f.toRingHom := planePolynomial_surjective I
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
  have hgker : RingHom.ker g.toRingHom = sectionIdeal J 0 1 := by
    change RingHom.ker ((Ideal.Quotient.mk (W.map f.toRingHom)).comp f.toRingHom) = _
    rw [← RingHom.comap_ker, Ideal.mk_ker,
      Ideal.comap_map_of_surjective f.toRingHom hf W,
      ← RingHom.ker_eq_comap_bot, hW]
  exact (Ideal.quotientEquivAlgOfEq SeedField hgker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hg)
private theorem quotient_rank {T B : Type} [Field T] [Field B]
    (η : T →+* B) (P : Ideal (Polynomial T)) :
    Module.finrank B ((Polynomial B) ⧸ P.map (Polynomial.mapRingHom η)) =
      Module.finrank T ((Polynomial T) ⧸ P) := by
  let : EuclideanDomain (Polynomial T) := Polynomial.instEuclideanDomain
  let : IsPrincipalIdealRing (Polynomial T) := EuclideanDomain.instIsPrincipalIdealRing
  let : P.IsPrincipal := IsPrincipalIdealRing.principal P
  let p := Submodule.IsPrincipal.generator P
  have hp : Ideal.span {p} = P := Ideal.span_singleton_generator P
  rw [← hp, Ideal.map_span, Set.image_singleton, finrank_quotient_span_eq_natDegree,
    finrank_quotient_span_eq_natDegree]
  exact Polynomial.natDegree_map_eq_of_injective η.injective p
private theorem section_rank {F T B R : Type} [Field F] [Field T] [Field B]
    [CommRing R] [Algebra F R] [Algebra F B] (η : T →+* B) (P : Ideal (Polynomial T))
    (e : R ≃ₐ[F] ((Polynomial B) ⧸ P.map (Polynomial.mapRingHom η))) :
    Module.finrank F R = Module.finrank F B * Module.finrank T ((Polynomial T) ⧸ P) := by
  calc
    Module.finrank F R = Module.finrank F ((Polynomial B) ⧸ P.map (Polynomial.mapRingHom η)) :=
      e.toLinearEquiv.finrank_eq
    _ = Module.finrank F B * Module.finrank B ((Polynomial B) ⧸ P.map (Polynomial.mapRingHom η)) :=
      (Module.finrank_mul_finrank F B _).symm
    _ = _ := congrArg (Module.finrank F B * ·) (quotient_rank η P)
theorem proof : K1_14_2_4_1_1.c2 := by
  intro C₀ hC₀ J P hC _ hJ _ _
  let I := seedEquation C₀
  let A := CoordinateRing I
  let B := PlaneSlice I
  let T := ConstantSeedX C₀
  let : I.IsPrime := show (seedEquation C₀).IsPrime from
    hC.kernel ▸ RingHom.ker_isPrime (genericSeedMap C₀)
  let : Field B := (plane_field C₀ hC).toField
  let : CommRing A := Ideal.Quotient.commRing I
  let φ : A →+* T := seedCurveMap C₀ hC.kernel
  let b : A →+* B := toSlice I 0 1
  let u : Seeds →+* A := Ideal.Quotient.mk I
  let : Algebra A T := φ.toAlgebra
  let : IsFractionRing A T := hC.localized
  have hb : Function.Injective b := toPlane_injective I
  let η : T →+* B := IsFractionRing.lift (A := A) (K := T) (L := B) (g := b) hb
  have hηbase : η.comp φ = b := by
    apply RingHom.ext
    intro x
    change η (algebraMap A T x) = b x
    exact IsFractionRing.lift_algebraMap (A := A) (K := T) (L := B) (g := b) hb x
  have hφ : φ.comp u = genericSeedMap C₀ := rfl
  have hbu : b.comp u = (Ideal.Quotient.mk (sectionIdeal I 0 1)).comp (toOver 2) := rfl
  have hη : η.comp (genericSeedMap C₀) = (Ideal.Quotient.mk (sectionIdeal I 0 1)).comp (toOver 2) := by
    rw [← hφ, ← RingHom.comp_assoc, hηbase, hbu]
  have hcomp : (planePolynomial I).toRingHom.comp (toOver 3) =
      (Polynomial.mapRingHom η).comp (genericRootMap C₀) := by
    change (Polynomial.mapRingHom (Ideal.Quotient.mk (sectionIdeal I 0 1))).comp
      ((rootPolynomial SeedField).toRingEquiv.toRingHom.comp (toOver 3)) = _
    rw [root_coeff, genericRootMap_eq, ← RingHom.comp_assoc, Polynomial.mapRingHom_comp,
      ← hη, ← Polynomial.mapRingHom_comp, RingHom.comp_assoc]
  have hmap : (J.map (toOver 3)).map (planePolynomial I).toRingHom =
      P.map (Polynomial.mapRingHom η) := by
    rw [Ideal.map_map, hcomp, ← Ideal.map_map, hJ, generic_ideal C₀ hC]
  let e := (rootSliceEquiv I J (seed_le C₀ hC J P hJ)).trans
    (Ideal.quotientEquivAlgOfEq SeedField hmap)
  exact section_rank η P e
end
end K1_14_2_4_1_1_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
namespace K1_14_2_2_7_2_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_7_2
open K1_14_2_3_1 (coord parameterMap slopeToSlice toSlice parameter_commutes)
open scoped Polynomial nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev seedIncl : Seeds →+* Ambient := rootIncl.comp rootSeeds
private theorem seed_dominant {I : Ideal Ambient} (hI : Active I) :
    Function.Injective ((Ideal.Quotient.mk I).comp seedIncl) := by
  let q := (Ideal.Quotient.mk (I.map mapGenericSeed)).comp mapGenericSeed
  let e : SeedField →+* OverSeeds I := algebraMap SeedField (OverSeeds I)
  have he : q.comp seedIncl = e.comp (algebraMap Seeds SeedField) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply FX Seeds SeedField]
      simp [q, rootIncl, rootSeeds, mapGenericSeed]
      rfl
    · intro i
      fin_cases i <;> simp [q, seedIncl, rootIncl, rootSeeds, mapGenericSeed, e, generic] <;> rfl
  let : Nontrivial (OverSeeds I) := Module.nontrivial_of_finrank_pos hI.seed_size.1
  apply (injective_iff_map_eq_zero ((Ideal.Quotient.mk I).comp seedIncl)).2
  intro f hf
  have hmem : seedIncl f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hf
  have hz : q (seedIncl f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem mapGenericSeed hmem)
  have hzero : (e.comp (algebraMap Seeds SeedField)) f = 0 := by
    rw [← he]
    exact hz
  have hinj : Function.Injective (e.comp (algebraMap Seeds SeedField)) :=
    e.injective.comp (IsFractionRing.injective Seeds SeedField)
  exact hinj (hzero.trans (map_zero (e.comp (algebraMap Seeds SeedField))).symm)
theorem parameter_injective_of_active {I : Ideal Ambient} (hI : Active I) :
    Function.Injective (parameterMap I 0 1) := by
  let u : Seeds →+* (Polynomial Seeds) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      ![Polynomial.X, Polynomial.C (MvPolynomial.X 0) + Polynomial.X * Polynomial.C (MvPolynomial.X 1)]
  let v : Seeds →+* (Polynomial FX) :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]
  let e := MvPolynomial.finSuccEquiv FX 1
  let w := MvPolynomial.uniqueAlgEquiv FX (Fin 1)
  have hv : (Polynomial.mapRingHom v).comp u =
      (Polynomial.mapRingHom w.toRingHom).comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [u, v, e, w, MvPolynomial.finSuccEquiv_apply, MvPolynomial.uniqueAlgEquiv_apply,
        RingHom.comp_apply]
    · intro j
      fin_cases j
      · simp [u, e, MvPolynomial.finSuccEquiv_X_zero, RingHom.comp_apply]
      · change Polynomial.mapRingHom v (u (MvPolynomial.X 1)) =
          Polynomial.mapRingHom w.toRingHom (e (MvPolynomial.X (0 : Fin 1).succ))
        rw [show e (MvPolynomial.X (0 : Fin 1).succ) = Polynomial.C (MvPolynomial.X (0 : Fin 1)) from
          MvPolynomial.finSuccEquiv_X_succ (R := FX) (j := (0 : Fin 1))]
        simp [u, v, w, MvPolynomial.uniqueAlgEquiv_apply]
  have hu : Function.Injective u := by
    apply Function.Injective.of_comp (f := Polynomial.mapRingHom v)
    change Function.Injective ((Polynomial.mapRingHom v).comp u)
    rw [hv]
    exact (Polynomial.map_injective w.toRingHom w.injective).comp e.injective
  let g := (Ideal.Quotient.mk I).comp seedIncl
  have hg : (Polynomial.mapRingHom g).comp u = parameterMap I 0 1 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g, u, parameterMap, seedIncl, rootIncl, rootSeeds, RingHom.comp_apply]
      rfl
    · intro j
      fin_cases j <;>
        simp [g, u, parameterMap, seedIncl, rootIncl, rootSeeds, coord, RingHom.comp_apply]
  rw [← hg]
  exact (Polynomial.map_injective g (seed_dominant hI)).comp hu
private abbrev BeforeLocalization := MvPolynomial (Fin 4) Seeds
private abbrev denominators : Submonoid BeforeLocalization :=
  Seeds⁰.map (MvPolynomial.C (σ := Fin 4))
private def beforeBase : Ambient →+* BeforeLocalization := MvPolynomial.map MvPolynomial.C
private def beforeLine : BeforeLocalization :=
  MvPolynomial.X 0 + MvPolynomial.C (MvPolynomial.X 0) * MvPolynomial.X 1 -
    MvPolynomial.C (MvPolynomial.X 1)
private def beforeEval (I : Ideal Ambient) : BeforeLocalization →+* (Polynomial (CoordinateRing I)) :=
  MvPolynomial.eval₂Hom (parameterMap I 0 1) (fun i => Polynomial.C (coord I i))
private theorem beforeEval_comp (I : Ideal Ambient) :
    (beforeEval I).comp beforeBase = Polynomial.C.comp (Ideal.Quotient.mk I) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [beforeEval, beforeBase, parameterMap]
    rfl
  · intro i
    simp [beforeEval, beforeBase, coord]
private theorem beforeEval_surjective (I : Ideal Ambient) : Function.Surjective (beforeEval I) := by
  let u := Polynomial.eval₂RingHom beforeBase
    (MvPolynomial.C (MvPolynomial.X 0) : BeforeLocalization)
  have he : (beforeEval I).comp u = Polynomial.mapRingHom (Ideal.Quotient.mk I) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, u, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      exact RingHom.congr_fun (beforeEval_comp I) a
    · simp [u, beforeEval, parameterMap]
  have hs : Function.Surjective ((beforeEval I).comp u) := by
    rw [he]
    exact Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  exact Function.Surjective.of_comp (f := beforeEval I) (g := u) hs
private theorem localized_beforeBase :
    (algebraMap BeforeLocalization SeedAmbient).comp beforeBase = seedBase := by
  change (MvPolynomial.map (algebraMap Seeds SeedField)).comp beforeBase = seedBase
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, beforeBase, seedBase, MvPolynomial.map_C]
    rfl
  · intro i
    simp only [RingHom.comp_apply, beforeBase, seedBase, MvPolynomial.map_X]
private theorem localized_beforeLine :
    algebraMap BeforeLocalization SeedAmbient beforeLine = seedLine 0 1 := by
  change MvPolynomial.map (algebraMap Seeds SeedField) beforeLine = seedLine 0 1
  simp only [beforeLine, map_add, map_mul, map_sub, MvPolynomial.map_X, MvPolynomial.map_C,
    seedLine, generic]
private theorem evaluation_square (I : Ideal Ambient) :
    (Ideal.Quotient.mk (seedIdeal I)).comp (algebraMap BeforeLocalization SeedAmbient) =
      (slopeToSlice I 0 1).comp (beforeEval I) := by
  change (Ideal.Quotient.mk (seedIdeal I)).comp (MvPolynomial.map (algebraMap Seeds SeedField)) = _
  apply MvPolynomial.ringHom_ext
  · intro a
    change Ideal.Quotient.mk (seedIdeal I)
        (MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.C a)) =
      slopeToSlice I 0 1 (beforeEval I (MvPolynomial.C a))
    rw [MvPolynomial.map_C, beforeEval, MvPolynomial.eval₂Hom_C]
    have h := (RingHom.congr_fun (parameter_commutes I 0 1) a).symm
    change Ideal.Quotient.mk (K1_14_2_3_1.sectionIdeal I 0 1)
        (MvPolynomial.C (algebraMap Seeds SeedField a)) =
      slopeToSlice I 0 1 (parameterMap I 0 1 a) at h
    change Ideal.Quotient.mk (K1_14_2_3_1.sectionIdeal I 0 1)
        (MvPolynomial.C (algebraMap Seeds SeedField a)) =
      slopeToSlice I 0 1 (parameterMap I 0 1 a)
    exact h
  · intro i
    change Ideal.Quotient.mk (seedIdeal I)
        (MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.X i)) =
      slopeToSlice I 0 1 (beforeEval I (MvPolynomial.X i))
    rw [MvPolynomial.map_X, beforeEval, MvPolynomial.eval₂Hom_X', slopeToSlice,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, toSlice, coord, Ideal.quotientMap_mk,
      MvPolynomial.map_X]
    rfl
abbrev sectionAlgebra (I : Ideal Ambient) :
    Algebra ((Polynomial (CoordinateRing I))) (JetSeedSection I) :=
  (slopeToSlice I 0 1).toAlgebra
abbrev seedDenominators (I : Ideal Ambient) : Submonoid ((Polynomial (CoordinateRing I))) :=
  Seeds⁰.map (parameterMap I 0 1)
theorem localization_of_seed_section (I : Ideal Ambient) :
    letI : Algebra ((Polynomial (CoordinateRing I))) (JetSeedSection I) := sectionAlgebra I
    IsLocalization (seedDenominators I) (JetSeedSection I) := by
  let : Algebra ((Polynomial (CoordinateRing I))) (JetSeedSection I) := sectionAlgebra I
  have hden : denominators.map (beforeEval I) = seedDenominators I := by
    change (Seeds⁰.map (MvPolynomial.C (σ := Fin 4)).toMonoidHom).map
      (beforeEval I).toMonoidHom = Seeds⁰.map (parameterMap I 0 1).toMonoidHom
    rw [Submonoid.map_map]
    congr 1
    apply MonoidHom.ext
    intro a
    exact MvPolynomial.eval₂Hom_C _ _ _
  rw [← hden]
  apply IsLocalization.of_surjective (S' := JetSeedSection I) denominators SeedAmbient
    (beforeEval I) (beforeEval_surjective I) (Ideal.Quotient.mk (seedIdeal I))
    Ideal.Quotient.mk_surjective (evaluation_square I)
  rw [Ideal.mk_ker, seedIdeal]
  apply sup_le
  · rw [← localized_beforeBase, ← Ideal.map_map]
    apply Ideal.map_mono
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change beforeEval I (beforeBase a) = 0
    rw [show beforeEval I (beforeBase a) = Polynomial.C (Ideal.Quotient.mk I a)
        from RingHom.congr_fun (beforeEval_comp I) a,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · rw [← localized_beforeLine, Ideal.span_singleton_le_iff_mem]
    apply Ideal.mem_map_of_mem
    change beforeEval I beforeLine = 0
    simp [beforeEval, beforeLine, parameterMap]
private theorem affine_dimension (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) ∧ Algebra.trdeg k A = (d : Cardinal) := by
  obtain ⟨d, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin d) k
  let : Algebra R A := g.toRingHom.toAlgebra
  let : Module.Finite R A := hfin
  let : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  let : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  let : IsScalarTower k R A := IsScalarTower.of_algHom g
  have hdim : ringKrullDim R = (d : WithBot ℕ∞) := by
    simp [R, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  refine ⟨d, ?_, ?_⟩
  · rw [← hdim]
    apply le_antisymm
    · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
      intro a b hab
      exact Ideal.IsIntegral.under_lt_under (R := R) (show a.asIdeal < b.asIdeal from hab)
    · rw [hdim]
      obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hdim.ge
      let : l.head.asIdeal.IsPrime := l.head.isPrime
      have hbot : (⊥ : Ideal A).under R ≤ l.head.asIdeal := by
        change Ideal.comap (algebraMap R A) ⊥ ≤ l.head.asIdeal
        rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp
          (FaithfulSMul.algebraMap_injective R A)]
        exact bot_le
      obtain ⟨P, _, hP, hhead⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal A) hbot
      let : P.IsPrime := hP
      let : P.LiesOver l.head.asIdeal := ⟨hhead.symm⟩
      obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
      exact Order.le_krullDim_iff.mpr ⟨L, hL.trans hl⟩
  · let : Algebra.IsAlgebraic R A := Algebra.IsAlgebraic.of_finite R A
    simpa [R, trdeg_eq_zero (R := R) (A := A), Cardinal.mk_fin] using
      (trdeg_add_eq (A := A) k R).symm
private theorem trdeg_seedField : Algebra.trdeg FX SeedField = 2 := by
  have : FaithfulSMul Seeds SeedField := (faithfulSMul_iff_algebraMap_injective Seeds SeedField).mpr (IsFractionRing.injective Seeds SeedField)
  let : Algebra.IsAlgebraic Seeds SeedField := IsLocalization.isAlgebraic SeedField Seeds⁰
  simpa [Seeds, trdeg_eq_zero (R := Seeds) (A := SeedField), Cardinal.mk_fin] using
    (trdeg_add_eq (A := SeedField) FX Seeds).symm
private theorem regular_denominators {I : Ideal Ambient} [I.IsPrime] (hI : Active I) :
    seedDenominators I ≤ (Polynomial (CoordinateRing I))⁰ :=
  map_le_nonZeroDivisors_of_injective (parameterMap I 0 1) (parameter_injective_of_active hI) le_rfl
private theorem seed_section_domain {I : Ideal Ambient} [I.IsPrime] (hI : Active I) :
    IsDomain (JetSeedSection I) := by
  let : Algebra ((Polynomial (CoordinateRing I))) (JetSeedSection I) := sectionAlgebra I
  let : IsLocalization (seedDenominators I) (JetSeedSection I) := localization_of_seed_section I
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (JetSeedSection I) (regular_denominators hI)
private theorem section_constants (I : Ideal Ambient) (a : FX) :
    algebraMap FX (JetSeedSection I) a =
      slopeToSlice I 0 1 (algebraMap FX (Polynomial (CoordinateRing I)) a) := by
  change Ideal.Quotient.mk (seedIdeal I) (MvPolynomial.C (algebraMap FX SeedField a)) =
    slopeToSlice I 0 1 (Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.C a)))
  rw [slopeToSlice, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, toSlice,
    Ideal.quotientMap_mk, MvPolynomial.map_C]
  rfl
private theorem trdeg_of_localization (k R S : Type) [Field k] [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Algebra k R] [Algebra k S] [hAlg : Algebra R S]
    [FaithfulSMul k R] (M : Submonoid R) [hLoc : IsLocalization M S]
    (hM : M ≤ R⁰)
    (hcomp : ∀ x : k, algebraMap k S x = algebraMap R S (algebraMap k R x)) :
    Algebra.trdeg k S = Algebra.trdeg k R := by
  let : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq hcomp
  let : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr
    (IsLocalization.injective S hM)
  let : Algebra.IsAlgebraic R S := IsLocalization.isAlgebraic S M
  simpa only [trdeg_eq_zero (R := R) (A := S), add_zero] using
    (trdeg_add_eq (A := S) k R).symm
private theorem trdeg_polynomial (k R : Type) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [FaithfulSMul k R] :
    Algebra.trdeg k (Polynomial R) = Algebra.trdeg k R + 1 := by
  let : FaithfulSMul R (Polynomial R) := (faithfulSMul_iff_algebraMap_injective R (Polynomial R)).mpr
    Polynomial.C_injective
  simpa only [Polynomial.trdeg_of_isDomain] using (trdeg_add_eq (A := (Polynomial R)) k R).symm
private theorem trdeg_section_over_constants {I : Ideal Ambient} [I.IsPrime]
    [IsDomain (JetSeedSection I)] (hI : Active I) :
    Algebra.trdeg FX (JetSeedSection I) = Algebra.trdeg FX (CoordinateRing I) + 1 := by
  let R := CoordinateRing I
  let S := JetSeedSection I
  let : FaithfulSMul FX R :=
    (faithfulSMul_iff_algebraMap_injective FX R).mpr (algebraMap FX R).injective
  let : FaithfulSMul FX (Polynomial R) :=
    (faithfulSMul_iff_algebraMap_injective FX (Polynomial R)).mpr (algebraMap FX (Polynomial R)).injective
  have hloc := trdeg_of_localization FX (Polynomial R) S (hAlg := sectionAlgebra I)
    (seedDenominators I) (hLoc := localization_of_seed_section I)
    (regular_denominators hI) (section_constants I)
  exact hloc.trans (trdeg_polynomial FX R)
theorem proof : K1_14_2_2_7_2.c1 := by
  intro I hI
  let S := JetSeedSection I
  let : I.IsPrime := hI.prime
  let : IsDomain S := seed_section_domain hI
  refine ⟨?_, ?_⟩
  · intro htop
    have hsub : Subsingleton S := Ideal.Quotient.subsingleton_iff.mpr htop
    exact zero_ne_one (hsub.elim (0 : S) 1)
  obtain ⟨d, hd, ht⟩ := affine_dimension FX (CoordinateRing I)
  have hd' : d = 2 := by
    rw [hI.dimension] at hd
    exact_mod_cast hd.symm
  have htotal : Algebra.trdeg FX S = 3 := by
    rw [trdeg_section_over_constants hI, ht, hd']
    norm_num
  let : FaithfulSMul SeedField S :=
    (faithfulSMul_iff_algebraMap_injective SeedField S).mpr (algebraMap SeedField S).injective
  have htower := trdeg_add_eq (A := S) FX SeedField
  rw [trdeg_seedField, htotal] at htower
  have hrel : Algebra.trdeg SeedField S = 1 := by
    apply Cardinal.eq_of_add_eq_add_left (a := 2)
    · exact htower.trans (by norm_num)
    · simp
  obtain ⟨e, he, hte⟩ := affine_dimension SeedField S
  have he' : e = 1 := by
    rw [hrel] at hte
    exact_mod_cast hte.symm
  simpa [he'] using he
end
end K1_14_2_2_7_2_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_3_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_3
open scoped Polynomial
private theorem seedImage_ne_bot (I : Ideal Ambient) [I.IsPrime] [Nontrivial (JetSeedSection I)]
    [Module.Finite SeedField (JetSeedSection I)] : seedImage I ≠ ⊥ := by
  have hf := Module.Finite.of_injective (planeToJet I).toLinearMap (planeToJet_injective I)
  intro h
  rw [h] at hf
  let e := lineQuotientEquiv (⊥ : Ideal Seeds)
  have he : (⊥ : Ideal Seeds).map lineRestriction = ⊥ := Ideal.map_bot
  have e' : PlaneSlice (⊥ : Ideal Seeds) ≃ₐ[SeedField]
      ((Polynomial SeedField) ⧸ (⊥ : Ideal (Polynomial SeedField))) := he ▸ e
  exact Polynomial.not_finite
    (Module.Finite.equiv (e'.trans (AlgEquiv.quotientBot SeedField (Polynomial SeedField))).toLinearEquiv)
private theorem seedImage_not_maximal (I : Ideal Ambient) [Nontrivial (JetSeedSection I)] :
    ¬ (seedImage I).IsMaximal := by
  intro hM
  let P := seedImage I
  let B := CoordinateRing P
  let : P.IsMaximal := hM
  let : Field B := Ideal.Quotient.field P
  let : Module.Finite FX B := finite_of_finite_type_of_isJacobsonRing FX B
  let f : Seeds →ₐ[FX] (Polynomial B) :=
    ⟨parameterMap P 0 1, by
      intro a
      change parameterMap P 0 1 (MvPolynomial.C a) = Polynomial.C (algebraMap FX B a)
      simp [parameterMap]
      rfl⟩
  have hdim := trdeg_le_of_injective f (plane_parameter_injective I)
  rw [MvPolynomial.trdeg_of_isDomain, ← trdeg_add_eq FX B (A := (Polynomial B)),
    trdeg_eq_zero (R := FX) (A := B), Polynomial.trdeg_of_isDomain, zero_add] at hdim
  have hbad : (2 : Cardinal.{0}) ≤ 1 := by
    simpa only [Cardinal.lift_id, Cardinal.mk_fin, Nat.cast_ofNat] using hdim
  have hn : (2 : ℕ) ≤ 1 := by exact_mod_cast hbad
  omega
private theorem seedImage_height (I : Ideal Ambient) [I.IsPrime] [Nontrivial (JetSeedSection I)]
    [Module.Finite SeedField (JetSeedSection I)] : (seedImage I).height = 1 := by
  let P := seedImage I
  let : P.IsPrime := seedImage_prime I
  have hP0 : (⊥ : Ideal Seeds) < P := bot_lt_iff_ne_bot.mpr (seedImage_ne_bot I)
  have hlo : 1 ≤ P.height := by
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime hP0
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal (Ideal.IsPrime.ne_top ‹P.IsPrime›)
  let : M.IsPrime := hM.isPrime
  have hlt : P < M := lt_of_le_of_ne hPM (by
    intro h
    have hmax : P.IsMaximal := by rw [h]; exact hM
    exact seedImage_not_maximal I hmax)
  have hdim : ringKrullDim Seeds = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    norm_num [Nat.card_eq_fintype_card]
  have hhi : M.height ≤ 2 := by
    have h := Ideal.height_le_ringKrullDim_of_isPrime (I := M)
    rw [hdim] at h
    exact WithBot.coe_le_coe.mp h
  have hP := (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hhi
  have hle : P.height ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hP
  exact hle.antisymm hlo
theorem proof : K1_14_2_3.c1 := by
  intro I h
  let : I.IsPrime := h.1
  let : Module.Finite SeedField (JetSeedSection I) := h.2.2.1
  let : Nontrivial (JetSeedSection I) := Module.nontrivial_of_finrank_pos h.2.2.2
  let P := seedImage I
  let : P.IsPrime := seedImage_prime I
  have : UniqueFactorizationMonoid FX := PrincipalIdealRing.to_uniqueFactorizationMonoid
  have : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  obtain ⟨F, hmem, hprime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot
    (seedImage_prime I) (seedImage_ne_bot I)
  have hspan : P = Ideal.span {F} :=
    Ideal.eq_span_singleton_of_height_eq_one (seedImage_height I) hmem hprime
  refine ⟨F, hprime.irreducible, hspan, ?_, ?_⟩
  · by_contra! hz
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
    have hc : F.coeff 0 ≠ 0 := by
      intro h0
      exact hprime.ne_zero (by simpa [h0] using he)
    exact hprime.not_isUnit (he ▸ hc.isUnit.map MvPolynomial.C)
  · have hbound := LinearMap.finrank_le_finrank_of_injective
      (f := (planeToJet I).toLinearMap) (planeToJet_injective I)
    have hd : Module.finrank SeedField (PlaneSlice P) = F.totalDegree := by
      rw [(lineQuotientEquiv P).toLinearEquiv.finrank_eq, hspan, Ideal.map_span, Set.image_singleton,
        finrank_quotient_span_eq_natDegree, totalDegree_lineRestriction]
    exact hd ▸ hbound
end
end K1_14_2_3_1
end
end
end UnitLegacyPart146

section UnitLegacyPart149
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace K1_14_2_2_4_5
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 Polynomial
open MvPolynomial (weightedTotalDegree weightedTotalDegree_mul_le weightedTotalDegree_pow_le restrictWeightedDegree mem_restrictWeightedDegree_iff_weightedTotalDegree_le)
private abbrev expandSeed : Seeds →+* Ambient := rootIncl.comp rootSeeds
private theorem rootIncl_X (i : Fin 3) :
    rootIncl (MvPolynomial.X i) = MvPolynomial.X (Fin.castLE (by decide) i) := by
  simp [rootIncl]
private theorem row_sum (P : Jet) :
    toJet P = P.sum fun j g =>
      (g.sum fun i c => expandSeed c * MvPolynomial.X 2 ^ i) * MvPolynomial.X 3 ^ j := by
  simp only [toJet, toRoot, coe_eval₂RingHom, eval₂_eq_sum, RingHom.comp_apply,
    Polynomial.sum, map_sum, map_mul, map_pow, expandSeed, rootIncl_X]
  rfl
private def substitute {F : Type} [Field F] [Algebra FX F] (x : Fin 4 → Plane F) : Ambient →+* Plane F :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX F)) x
private theorem seed_substitution {F : Type} [Field F] [Algebra FX F] (x : Fin 4 → Plane F) (c : Seeds) :
    substitute x (expandSeed c) =
      MvPolynomial.aeval (fun i : Fin 2 => x (Fin.castLE (by decide) i))
        (MvPolynomial.map (algebraMap FX F) c) := by
  have he : (substitute x).comp expandSeed =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX F))
        (fun i : Fin 2 => x (Fin.castLE (by decide) i)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [substitute, expandSeed, rootSeeds, rootIncl]
    · intro i
      fin_cases i <;> simp [substitute, expandSeed, rootSeeds, rootIncl]
  rw [← RingHom.comp_apply, he, MvPolynomial.aeval_def]
  apply (MvPolynomial.eval₂Hom_map_hom (algebraMap FX F) _ MvPolynomial.C c).symm
private theorem row_weight_le {F : Type} [Field F] [Algebra FX F] (w : Fin 2 → ℕ) (x : Fin 4 → Plane F)
    {P : Jet} {s : Shape} (hP : RowCaps P s) (a b c D : ℕ)
    (hseed : ∀ i : Fin 2, weightedTotalDegree w (x (Fin.castLE (by decide) i)) ≤ a)
    (hy : weightedTotalDegree w (x 2) ≤ b) (hv : weightedTotalDegree w (x 3) ≤ c)
    (hcap : ∀ j i, i + j ≤ s.B → j ≤ s.J → a * s.U + i * b + j * c ≤ D) :
    weightedTotalDegree w (substitute x (toJet P)) ≤ D := by
  classical
  have hcoeff (q : Seeds) : weightedTotalDegree w (substitute x (expandSeed q)) ≤
      a * q.totalDegree := by
    rw [seed_substitution]
    refine (MvPolynomial.weightedTotalDegree_aeval_le_of_le (fun _ : Fin 2 => a) w _ _
      hseed).trans ?_
    apply Finset.sup_le
    intro m hm
    have hdeg := MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset _ _ hm)
    have hweight : Finsupp.weight (fun _ : Fin 2 => a) m = a * m.degree := by
      simp only [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, smul_eq_mul,
        Finset.mul_sum, Nat.mul_comm]
    rw [hweight]
    exact Nat.mul_le_mul_left _ hdeg
  rw [row_sum]
  simp only [Polynomial.sum, map_sum, map_mul, map_pow, substitute, MvPolynomial.eval₂Hom_X']
  change weightedTotalDegree w (∑ j ∈ P.support,
    (∑ i ∈ (P.coeff j).support, substitute x (expandSeed ((P.coeff j).coeff i)) * x 2 ^ i) *
      x 3 ^ j) ≤ D
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply Submodule.sum_mem
  intro j _
  rw [Finset.sum_mul]
  apply Submodule.sum_mem
  intro i hi
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  obtain ⟨hij, hj, hseeddeg⟩ := hP j i (Polynomial.mem_support_iff.mp hi)
  refine (weightedTotalDegree_mul_le _ _ _).trans (le_trans ?_ (hcap j i hij hj))
  exact Nat.add_le_add
    ((weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add
      ((hcoeff _).trans (Nat.mul_le_mul_left _ hseeddeg))
      ((weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hy))))
    ((weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hv))
private theorem weight_X {F : Type} [Field F] (w : Fin 2 → ℕ) (i : Fin 2) :
    weightedTotalDegree w (MvPolynomial.X i : Plane F) = w i := by
  rw [MvPolynomial.X, MvPolynomial.weightedTotalDegree_monomial _ _ _ one_ne_zero,
    Finsupp.weight_single, one_smul]
private theorem weight_line {F : Type} [Field F] (w : Fin 2 → ℕ) (a b : F) (i : Fin 2) :
    weightedTotalDegree w (MvPolynomial.C a - MvPolynomial.C b * MvPolynomial.X i : Plane F) ≤ w i := by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply Submodule.sub_mem
  · simp
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    exact (weightedTotalDegree_mul_le _ _ _).trans (by simp [weight_X])
private abbrev seedValues : Fin 4 → Plane SeedField :=
  ![MvPolynomial.C (generic 0), MvPolynomial.C (generic 1), MvPolynomial.X 0, MvPolynomial.X 1]
private abbrev jetValues : Fin 4 → Plane SeedField :=
  ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C (generic 0), MvPolynomial.C (generic 1)]
theorem seedSlice_total {P : Jet} {s : Shape} (hP : RowCaps P s) :
    (mapGenericSeed (toJet P)).totalDegree ≤ s.B := by
  rw [← MvPolynomial.weightedTotalDegree_one]
  exact row_weight_le (F := SeedField) 1 seedValues hP 0 1 1 s.B
    (fun i => by fin_cases i <;> simp)
    (by simp [weight_X]) (by simp [weight_X]) (fun j i hij _ => by simpa using hij)
theorem seedSlice_derivative {P : Jet} {s : Shape} (hP : RowCaps P s) :
    (mapGenericSeed (toJet P)).degreeOf 1 ≤ s.J := by
  rw [← MvPolynomial.weightedTotalDegree_piSingle]
  exact row_weight_le (F := SeedField) (Pi.single 1 1) seedValues hP 0 0 1 s.J
    (fun i => by fin_cases i <;> simp)
    (by simp [MvPolynomial.degreeOf_X]) (by simp) (fun j i _ hj => by simpa using hj)
theorem jetSlice_total {P : Jet} {s : Shape} (hP : RowCaps P s) :
    (mapGenericJets (toJet P)).totalDegree ≤ s.U := by
  rw [← MvPolynomial.weightedTotalDegree_one]
  exact row_weight_le (F := SeedField) 1 jetValues hP 1 0 0 s.U
    (fun i => by fin_cases i <;> simp [weight_X])
    (by simp) (by simp) (by simp)
theorem lineSlice_seed (mixed : Bool) {P : Jet} {s : Shape} (hP : RowCaps P s) :
    (lineMap mixed (toJet P)).degreeOf 0 ≤ s.U := by
  rw [← MvPolynomial.weightedTotalDegree_piSingle]
  refine row_weight_le (F := SectionField) (Pi.single 0 1) (lineValues mixed) hP 1 0 0 s.U ?_ ?_ ?_ (by simp)
  · intro i
    fin_cases i
    · exact (weight_line (Pi.single 0 1) _ _ 0).trans (by simp)
    · simp [lineValues]
  · cases mixed
    · simp [lineValues]
    · exact (weight_line (Pi.single 0 1) _ _ 1).trans (by simp)
  · simp [lineValues, MvPolynomial.degreeOf_X]
theorem ordinateSlice_derivative {P : Jet} {s : Shape} (hP : RowCaps P s) :
    (lineMap false (toJet P)).degreeOf 1 ≤ s.J := by
  rw [← MvPolynomial.weightedTotalDegree_piSingle]
  refine row_weight_le (F := SectionField) (Pi.single 1 1) (lineValues false) hP 0 0 1 s.J ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact (weight_line (Pi.single 1 1) _ _ 0).trans (by simp)
    · simp [lineValues, MvPolynomial.degreeOf_X]
  · simp [lineValues]
  · simp [lineValues]
  · intro j i _ hj
    simpa using hj
theorem mixedSlice_jet {P : Jet} {s : Shape} (hP : RowCaps P s) :
    (lineMap true (toJet P)).degreeOf 1 ≤ s.B := by
  rw [← MvPolynomial.weightedTotalDegree_piSingle]
  refine row_weight_le (F := SectionField) (Pi.single 1 1) (lineValues true) hP 0 1 1 s.B ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact (weight_line (Pi.single 1 1) _ _ 0).trans (by simp)
    · simp [lineValues, MvPolynomial.degreeOf_X]
  · exact (weight_line (Pi.single 1 1) _ _ 1).trans (by simp)
  · simp [lineValues]
  · intro j i hij _
    simpa using hij
end
end K1_14_2_2_4_5
end
section
set_option autoImplicit false
namespace K1_14_2_2_4_5
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4
def c1 : Prop :=
  ∀ (F : Type) [Field F] (φ : Ambient →+* Plane F) (k : Fin 4),
    SectionChart F φ k →
    ∀ (P Q : Jet) (S : Finset (Ideal Ambient)) (d : ℕ),
      Module.Finite F (PlaneSection φ (RowIdeal P Q)) → 0 < d →
      (∀ I ∈ S, ∃ hI : Active I,
        sectionDegree I k ≠ 0 → (d : ℕ∞) ≤ localLength P Q I hI.prime) →
      d * mass S k ≤ Module.finrank F (PlaneSection φ (RowIdeal P Q))
def c2 : Prop :=
  SectionChart SeedField mapGenericSeed 0 ∧ SectionChart SeedField mapGenericJets 3
def c3 : Prop :=
  SectionChart SectionField (lineMap false) 1 ∧
    SectionChart SectionField (lineMap true) 2
def c4 : Prop :=
  ∀ (F : Type) [Field F] (f g : Plane F) (a b c e : ℕ),
    IsRelPrime f g → f.degreeOf 0 ≤ a → f.degreeOf 1 ≤ b →
    g.degreeOf 0 ≤ c → g.degreeOf 1 ≤ e →
    Module.Finite F (PlaneIntersection f g) ∧
      Module.finrank F (PlaneIntersection f g) ≤ a * e + c * b
def c5 : Prop :=
  ∀ (F : Type) [Field F] (f g : Plane F) (b j c e : ℕ),
    IsRelPrime f g → j ≤ b → e ≤ c →
    f.totalDegree ≤ b → f.degreeOf 1 ≤ j → g.totalDegree ≤ c → g.degreeOf 1 ≤ e →
    Module.Finite F (PlaneIntersection f g) ∧
      Module.finrank F (PlaneIntersection f g) ≤ b * e + c * j - j * e
private theorem map_rowIdeal {F : Type} [Field F] (φ : Ambient →+* Plane F) (P Q : Jet) :
    (RowIdeal P Q).map φ = Ideal.span {φ (toJet P), φ (toJet Q)} := by
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
theorem of_children (h1 : c1) (h2 : c2) (h3 : c3) (h4 : c4) (h5 : c5) :
    K1_14_2_2_4.c5 := by
  intro P Q s t S k d _ _ hrel hs ht hP hQ hd hlocal
  have apply_cap {F : Type} [Field F] (φ : Ambient →+* Plane F) (k : Fin 4)
      (chart : SectionChart F φ k)
      (cap : Module.Finite F (PlaneIntersection (φ (toJet P)) (φ (toJet Q))) ∧
        Module.finrank F (PlaneIntersection (φ (toJet P)) (φ (toJet Q))) ≤ pairCap s t k)
      (hlocal : ∀ I ∈ S, ∃ hI : Active I,
        sectionDegree I k ≠ 0 → (d : ℕ∞) ≤ localLength P Q I hI.prime) :
      d * mass S k ≤ pairCap s t k := by
    obtain ⟨hfinite, hdim⟩ := cap
    have hmap := map_rowIdeal φ P Q
    have hfinite' : Module.Finite F (PlaneSection φ (RowIdeal P Q)) := by
      change Module.Finite F (Plane F ⧸ (RowIdeal P Q).map φ)
      rwa [hmap]
    refine (h1 F φ k chart P Q S d hfinite' hd hlocal).trans ?_
    change Module.finrank F (Plane F ⧸ (RowIdeal P Q).map φ) ≤ pairCap s t k
    rwa [hmap]
  fin_cases k
  · apply apply_cap mapGenericSeed 0 h2.1 _ hlocal
    exact h5 SeedField _ _ s.B s.J t.B t.J (h2.1.relPrime _ _ hrel) hs ht
      (seedSlice_total hP) (seedSlice_derivative hP) (seedSlice_total hQ) (seedSlice_derivative hQ)
  · apply apply_cap (lineMap false) 1 h3.1 _ hlocal
    exact h4 SectionField _ _ s.U s.J t.U t.J (h3.1.relPrime _ _ hrel)
      (lineSlice_seed false hP) (ordinateSlice_derivative hP)
      (lineSlice_seed false hQ) (ordinateSlice_derivative hQ)
  · apply apply_cap (lineMap true) 2 h3.2 _ hlocal
    exact h4 SectionField _ _ s.U s.B t.U t.B (h3.2.relPrime _ _ hrel)
      (lineSlice_seed true hP) (mixedSlice_jet hP) (lineSlice_seed true hQ) (mixedSlice_jet hQ)
  · apply apply_cap mapGenericJets 3 h2.2 _ hlocal
    have htotalP := jetSlice_total hP
    have htotalQ := jetSlice_total hQ
    obtain ⟨hfinite, hdim⟩ := h5 SeedField _ _ s.U s.U t.U t.U (h2.2.relPrime _ _ hrel)
      le_rfl le_rfl htotalP ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans htotalP)
      htotalQ ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans htotalQ)
    refine ⟨hfinite, ?_⟩
    change _ ≤ s.U * t.U
    simpa [Nat.mul_comm t.U s.U] using hdim
end
end K1_14_2_2_4_5
end
section
set_option autoImplicit false
namespace K1_14_2_2_4_5_3
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4_5
open MvPolynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev WithSlopes := MvPolynomial Bool Ambient
private abbrev Params := MvPolynomial (Fin 4) FX
private abbrev BeforeLocalization := MvPolynomial (Fin 2) Params
private abbrev Target := Plane SectionField
private def toChart {R : Type} [CommRing R] (mixed : Bool) :
    MvPolynomial Bool (MvPolynomial (Fin 4) R) →+*
      MvPolynomial (Fin 2) (MvPolynomial (Fin 4) R) :=
  eval₂Hom
    (eval₂Hom (C.comp C)
      ![C (MvPolynomial.X 2) - C (MvPolynomial.X 0) * MvPolynomial.X 0, MvPolynomial.X 0,
        if mixed then C (MvPolynomial.X 3) - C (MvPolynomial.X 1) * MvPolynomial.X 1
        else C (MvPolynomial.X 3), MvPolynomial.X 1])
    (fun i => if i then C (MvPolynomial.X 1) else C (MvPolynomial.X 0))
private def fromChart {R : Type} [CommRing R] (mixed : Bool) :
    MvPolynomial (Fin 2) (MvPolynomial (Fin 4) R) →+*
      MvPolynomial Bool (MvPolynomial (Fin 4) R) :=
  eval₂Hom
    (eval₂Hom (C.comp C)
      ![MvPolynomial.X false, MvPolynomial.X true,
        C (MvPolynomial.X 0) + MvPolynomial.X false * C (MvPolynomial.X 1),
        if mixed then C (MvPolynomial.X 2) + MvPolynomial.X true * C (MvPolynomial.X 3)
        else C (MvPolynomial.X 2)])
    ![C (MvPolynomial.X 1), C (MvPolynomial.X 3)]
private def shear {R : Type} [CommRing R] (mixed : Bool) :
    MvPolynomial Bool (MvPolynomial (Fin 4) R) ≃+*
      MvPolynomial (Fin 2) (MvPolynomial (Fin 4) R) := by
  refine RingEquiv.ofRingHom (toChart mixed) (fromChart mixed) ?_ ?_
  · apply MvPolynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro a
        simp [toChart, fromChart]
      · intro i
        fin_cases i <;> cases mixed <;> simp [toChart, fromChart]
    · intro i
      fin_cases i <;> simp [toChart, fromChart]
  · apply MvPolynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro a
        simp [toChart, fromChart]
      · intro i
        fin_cases i <;> cases mixed <;>
          simp [toChart, fromChart, -MvPolynomial.coe_eval₂Hom]
    · intro i
      cases i <;> simp [toChart, fromChart]
private abbrev denominators : Submonoid BeforeLocalization :=
  (nonZeroDivisors Params).map C
private abbrev extendedMap (mixed : Bool) : WithSlopes →+* Target :=
  (algebraMap BeforeLocalization Target).comp (shear mixed).toRingHom
private theorem lineMap_eq (mixed : Bool) :
    lineMap mixed = (extendedMap mixed).comp C := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change lineMap mixed (C a) =
      MvPolynomial.map (algebraMap Params SectionField) (toChart mixed (C (C a)))
    simp [lineMap, toChart]
    rfl
  · intro i
    change lineMap mixed (MvPolynomial.X i) =
      MvPolynomial.map (algebraMap Params SectionField) (toChart mixed (C (MvPolynomial.X i)))
    fin_cases i <;> cases mixed <;>
      simp [lineMap, lineValues, toChart, sliceParameter]
private theorem polynomial_prime {R : Type} [CommRing R] (I : Ideal R) (hI : I.IsPrime) :
    (I.map (C : R →+* MvPolynomial Bool R)).IsPrime ∧
      (I.map (C : R →+* MvPolynomial Bool R)).comap C = I := by
  let _ : I.IsPrime := hI
  let q : MvPolynomial Bool R →+* MvPolynomial Bool (R ⧸ I) :=
    MvPolynomial.map (Ideal.Quotient.mk I)
  have hker : RingHom.ker q = I.map C := calc
    RingHom.ker q = (RingHom.ker (Ideal.Quotient.mk I)).map C :=
      MvPolynomial.ker_map (σ := Bool) (Ideal.Quotient.mk I)
    _ = I.map C := by rw [Ideal.mk_ker]
  rw [← hker]
  constructor
  · rw [RingHom.ker_eq_comap_bot]
    exact Ideal.comap_isPrime q ⊥
  · rw [RingHom.comap_ker]
    have hq : q.comp C = C.comp (Ideal.Quotient.mk I) := by
      apply RingHom.ext
      intro a
      simp [q]
    rw [hq, RingHom.ker_comp_of_injective _ (MvPolynomial.C_injective _ _), Ideal.mk_ker]
private theorem flat_and_prime (mixed : Bool) :
    @Module.Flat Ambient Target _ _ (@Algebra.toModule _ _ _ _ (lineMap mixed).toAlgebra) ∧
    (∀ I : Ideal Ambient, I.IsPrime → I.map (lineMap mixed) ≠ ⊤ →
      (I.map (lineMap mixed)).IsPrime ∧ (I.map (lineMap mixed)).comap (lineMap mixed) = I) := by
  let slopeAlgebra : Algebra WithSlopes Target := (extendedMap mixed).toAlgebra
  let _ : Algebra WithSlopes Target := slopeAlgebra
  let S : Submonoid WithSlopes := denominators.comap (shear mixed).toMulEquiv.toMonoidHom
  let _ : IsLocalization S Target := by
    apply IsLocalization.of_ringEquiv_left (shear mixed) (M₁ := denominators)
    · change S.map (shear mixed).toMulEquiv.toMonoidHom = denominators
      exact Submonoid.map_comap_eq_of_surjective (shear mixed).surjective _
    · intro x
      rfl
  constructor
  · let ambientAlgebra : Algebra Ambient Target := (lineMap mixed).toAlgebra
    let _ : Algebra Ambient Target := ambientAlgebra
    let _ : Module Ambient Target := @Algebra.toModule _ _ _ _ ambientAlgebra
    let _ : Module WithSlopes Target := @Algebra.toModule _ _ _ _ slopeAlgebra
    let _ : IsScalarTower Ambient WithSlopes Target :=
      IsScalarTower.of_algebraMap_eq' (lineMap_eq mixed)
    let _ : Module.Flat WithSlopes Target := IsLocalization.flat Target S
    exact Module.Flat.trans Ambient WithSlopes Target
  · intro I hI hproper
    rw [lineMap_eq, ← Ideal.map_map] at hproper ⊢
    rw [← Ideal.comap_comap]
    obtain ⟨hprime, hcontract⟩ := polynomial_prime I hI
    let J : Ideal WithSlopes := I.map C
    have hd : Disjoint (S : Set WithSlopes) (J : Set WithSlopes) :=
      (IsLocalization.map_algebraMap_ne_top_iff_disjoint S Target J).mp hproper
    exact ⟨IsLocalization.isPrime_of_isPrime_disjoint S Target J hprime hd,
      (congrArg (fun D : Ideal WithSlopes => D.comap C)
        (IsLocalization.under_map_of_isPrime_disjoint S Target hprime hd)).trans hcontract⟩
private theorem relPrime_of_prime_over {R T : Type} [CommRing R] [CommRing T]
    [IsDomain R] [IsDomain T] [UniqueFactorizationMonoid R] [UniqueFactorizationMonoid T]
    (φ : R →+* T)
    (hφ : ∀ I : Ideal R, I.IsPrime → I.map φ ≠ ⊤ →
      (I.map φ).IsPrime ∧ (I.map φ).comap φ = I)
    (a b : R) (hab : IsRelPrime a b) : IsRelPrime (φ a) (φ b) := by
  have hinj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_comap_bot]
    simpa using (hφ ⊥ Ideal.isPrime_bot (by simp)).2
  by_cases ha : a = 0
  · subst a
    simp only [map_zero, isRelPrime_zero_left] at hab ⊢
    exact hab.map φ
  have ha' : φ a ≠ 0 := fun h => ha (hinj (h.trans (map_zero φ).symm))
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ha').mpr
  intro d hda hdb hd
  have liftFactor (x : R) : x ≠ 0 → d ∣ φ x →
      ∃ p : R, Prime p ∧ p ∣ x ∧ d ∣ φ p := by
    induction x using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ u hu => exact fun _ hdu => (hd.not_isUnit (isUnit_of_dvd_unit hdu (hu.map φ))).elim
    | h₃ x p hx hp ih =>
      intro _ hdp
      rw [map_mul] at hdp
      rcases hd.dvd_mul.mp hdp with h | h
      · exact ⟨p, hp, dvd_mul_right p x, h⟩
      · obtain ⟨q, hq, hqx, hdq⟩ := ih hx h
        exact ⟨q, hq, hqx.trans (dvd_mul_left x p), hdq⟩
  obtain ⟨p, hp, hpa, hdp⟩ := liftFactor a ha hda
  have hproper : (Ideal.span {p}).map φ ≠ ⊤ := by
    intro htop
    rw [Ideal.map_span, Set.image_singleton] at htop
    exact hd.not_isUnit (isUnit_of_dvd_unit hdp (Ideal.span_singleton_eq_top.mp htop))
  obtain ⟨hprime, hcontract⟩ := hφ _ (Ideal.isPrime_span_singleton_of_prime hp) hproper
  have hp' : φ p ≠ 0 := fun h => hp.ne_zero (hinj (h.trans (map_zero φ).symm))
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_prime hp'] at hprime
  have hpb : φ p ∣ φ b :=
    ((hd.dvd_prime_iff_associated hprime).mp hdp).dvd'.trans hdb
  apply hp.not_isUnit (hab hpa ?_)
  rw [← Ideal.mem_span_singleton, ← hcontract, Ideal.mem_comap, Ideal.map_span,
    Set.image_singleton, Ideal.mem_span_singleton]
  exact hpb
private theorem elim_eq_lineMap (mixed : Bool) :
    (K1_14_2_2_2_5.lineElim mixed).toRingHom.comp sectionBase = lineMap mixed := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [K1_14_2_2_2_5.lineElim, sectionBase, lineMap, MvPolynomial.algebraMap_eq]
  · intro i
    fin_cases i <;> cases mixed <;>
      simp [K1_14_2_2_2_5.lineElim, sectionBase, lineMap, lineValues]
private theorem finite_rank_of_equiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module SectionField A] [Module SectionField B] (e : A ≃ₗ[SectionField] B)
    (h : Module.Finite SectionField A) :
    Module.Finite SectionField B ∧ Module.finrank SectionField B = Module.finrank SectionField A :=
  letI := h
  ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, e.finrank_eq.symm⟩
theorem proof : K1_14_2_2_4_5.c3 := by
  obtain ⟨hf₁, hp₁⟩ := flat_and_prime false
  obtain ⟨hf₂, hp₂⟩ := flat_and_prime true
  refine ⟨⟨hf₁, ?_, hp₁, relPrime_of_prime_over _ hp₁⟩,
    ⟨hf₂, ?_, hp₂, relPrime_of_prime_over _ hp₂⟩⟩
  · intro I hI
    have e := (K1_14_2_2_2_5.ordinateEquiv I).toLinearEquiv
    have h := finite_rank_of_equiv e hI.ordinate_finite
    change Module.Finite SectionField (PlaneSection
      ((K1_14_2_2_2_5.lineElim false).toRingHom.comp sectionBase) I) ∧
      Module.finrank SectionField (PlaneSection
        ((K1_14_2_2_2_5.lineElim false).toRingHom.comp sectionBase) I) =
        Module.finrank SectionField (OverOrdinate I) at h
    rwa [elim_eq_lineMap] at h
  · intro I hI
    have e := (K1_14_2_2_2_5.mixedEquiv I).toLinearEquiv
    have h := finite_rank_of_equiv e hI.mixed_finite
    change Module.Finite SectionField (PlaneSection
      ((K1_14_2_2_2_5.lineElim true).toRingHom.comp sectionBase) I) ∧
      Module.finrank SectionField (PlaneSection
        ((K1_14_2_2_2_5.lineElim true).toRingHom.comp sectionBase) I) =
        Module.finrank SectionField (OverMixed I) at h
    rwa [elim_eq_lineMap] at h
end
end K1_14_2_2_4_5_3
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace K1_14_2_2_4_5_4
noncomputable section
open K1_14_2_2_4_5 MvPolynomial
private abbrev BoxPlane (F : Type) [Field F] := MvPolynomial (Option (Fin 1)) F
private abbrev box (F : Type) [Field F] :=
  restrictBidegree (Fin 1) F
variable {F : Type} [Field F]
private theorem mem_box {p : BoxPlane F} {i j : ℕ} :
    p ∈ box F i j ↔ p.degreeOf none ≤ i ∧ p.degreeOf (some 0) ≤ j := by
  simp only [mem_restrictBidegree, degreeOf_le_iff, Finsupp.degree_eq_sum, Fin.sum_univ_one,
    Finsupp.some_apply]
  exact ⟨fun h => ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2⟩,
    fun h m hm => ⟨h.1 m hm, h.2 m hm⟩⟩
private theorem finrank_box (i j : ℕ) :
    Module.finrank F (box F i j) = (i + 1) * (j + 1) := by
  simp [box, finrank_restrictBidegree, Nat.card_eq_fintype_card]
private abbrev multiples (p : BoxPlane F) (i j : ℕ) : Submodule F (BoxPlane F) :=
  (box F i j).map (LinearMap.mulLeft F p)
private theorem finrank_multiples {p : BoxPlane F} (hp : p ≠ 0) (i j : ℕ) :
    Module.finrank F (multiples p i j) = (i + 1) * (j + 1) := by
  rw [multiples, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj, finrank_box]
  intro u v huv
  change p * (u : BoxPlane F) = p * (v : BoxPlane F) at huv
  exact Subtype.ext (mul_left_cancel₀ hp huv)
private theorem multiples_le_box {p : BoxPlane F} (i j : ℕ) :
    multiples p i j ≤ box F (p.degreeOf none + i) (p.degreeOf (some 0) + j) := by
  rintro _ ⟨q, hq, rfl⟩
  exact mul_mem_restrictBidegree (mem_box.mpr ⟨le_rfl, le_rfl⟩) hq
private theorem overlap_le {f g : BoxPlane F}
    (hg : g ≠ 0) (hrel : IsRelPrime f g) (i j : ℕ) :
    multiples f (g.degreeOf none + i) (g.degreeOf (some 0) + j) ⊓
      multiples g (f.degreeOf none + i) (f.degreeOf (some 0) + j) ≤
      multiples (f * g) i j := by
  let : UniqueFactorizationMonoid F := PrincipalIdealRing.to_uniqueFactorizationMonoid
  let : UniqueFactorizationMonoid (BoxPlane F) :=
    MvPolynomial.uniqueFactorizationMonoid (Option (Fin 1))
  rintro p ⟨⟨u, hu, hpu⟩, ⟨v, _, hpv⟩⟩
  change f * u = p at hpu
  change g * v = p at hpv
  have hd : g ∣ f * u := ⟨v, hpu.trans hpv.symm⟩
  have hd' := UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors hg
    (fun h₁ h₂ hprime => hprime.not_isUnit (hrel h₂ h₁)) hd
  obtain ⟨w, rfl⟩ := hd'
  have hw : w ∈ box F i j := by
    by_cases hz : w = 0
    · simp [hz]
    rcases mem_box.mp hu with ⟨h₀, h₁⟩
    rw [degreeOf_mul_eq hg hz] at h₀
    rw [degreeOf_mul_eq hg hz] at h₁
    exact mem_box.mpr ⟨Nat.le_of_add_le_add_left h₀, Nat.le_of_add_le_add_left h₁⟩
  exact ⟨w, hw, (mul_assoc f g w).trans hpu⟩
private theorem box_image_le {f g : BoxPlane F} (hf : f ≠ 0) (hg : g ≠ 0)
    (hrel : IsRelPrime f g) (i j : ℕ) :
    Module.finrank F (quotientBidegreeLE (Ideal.span {f, g})
      (f.degreeOf none + g.degreeOf none + i) (f.degreeOf (some 0) + g.degreeOf (some 0) + j)) ≤
      f.degreeOf none * g.degreeOf (some 0) + g.degreeOf none * f.degreeOf (some 0) := by
  let a := f.degreeOf none
  let b := f.degreeOf (some 0)
  let c := g.degreeOf none
  let e := g.degreeOf (some 0)
  let W := box F (a + c + i) (b + e + j)
  let U := multiples f (c + i) (e + j)
  let V := multiples g (a + i) (b + j)
  let I : Ideal (BoxPlane F) := Ideal.span {f, g}
  let T := quotientBidegreeLE I (a + c + i) (b + e + j)
  let π := (Ideal.Quotient.mkₐ F I).toLinearMap.domRestrict W
  have hUW : U ≤ W := by
    simpa only [U, W, a, b, c, e, Nat.add_assoc] using
      (multiples_le_box (p := f) (c + i) (e + j))
  have hVW : V ≤ W := by
    simpa only [V, W, a, b, c, e, Nat.add_left_comm, Nat.add_assoc] using
      (multiples_le_box (p := g) (a + i) (b + j))
  have hW : U ⊔ V ≤ W := sup_le hUW hVW
  have hker : (U ⊔ V).comap W.subtype ≤ LinearMap.ker π := by
    have hUI : U ≤ I.restrictScalars F := by
      rintro _ ⟨p, _, rfl⟩
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    have hVI : V ≤ I.restrictScalars F := by
      rintro _ ⟨p, _, rfl⟩
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    intro x hx
    have hx' : (x : BoxPlane F) ∈ U ⊔ V := hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((sup_le hUI hVI) hx')
  have hk := Submodule.finrank_mono hker
  rw [(Submodule.comapSubtypeEquivOfLe hW).finrank_eq] at hk
  have hover := Submodule.finrank_mono (overlap_le hg hrel i j)
  rw [finrank_multiples (mul_ne_zero hf hg)] at hover
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [show U = multiples f (c + i) (e + j) from rfl,
    show V = multiples g (a + i) (b + j) from rfl,
    finrank_multiples hf, finrank_multiples hg] at hsum
  have hrank := π.finrank_range_add_finrank_ker
  rw [show LinearMap.range π = T from LinearMap.range_domRestrict _ _] at hrank
  change _ + _ = Module.finrank F (box F (a + c + i) (b + e + j)) at hrank
  rw [finrank_box] at hrank
  have htotal : Module.finrank F T + Module.finrank F (U ⊔ V : Submodule F (BoxPlane F)) ≤
      (a + c + i + 1) * (b + e + j + 1) :=
    (Nat.add_le_add_left hk (Module.finrank F T)).trans_eq hrank
  have hpair : (c + i + 1) * (e + j + 1) + (a + i + 1) * (b + j + 1) ≤
      Module.finrank F (U ⊔ V : Submodule F (BoxPlane F)) + (i + 1) * (j + 1) :=
    hsum.symm.trans_le (Nat.add_le_add_left hover _)
  have harith :
      (a + c + i + 1) * (b + e + j + 1) + (i + 1) * (j + 1) =
      (c + i + 1) * (e + j + 1) + (a + i + 1) * (b + j + 1) + (a * e + c * b) := by
    ring
  change Module.finrank F T ≤ a * e + c * b
  omega
private theorem plane_bound (f g : BoxPlane F) (hrel : IsRelPrime f g) :
    Module.Finite F (BoxPlane F ⧸ Ideal.span {f, g}) ∧
    Module.finrank F (BoxPlane F ⧸ Ideal.span {f, g}) ≤
      f.degreeOf none * g.degreeOf (some 0) + g.degreeOf none * f.degreeOf (some 0) := by
  classical
  let I : Ideal (BoxPlane F) := Ideal.span {f, g}
  let Q := BoxPlane F ⧸ I
  let k := f.degreeOf none * g.degreeOf (some 0) + g.degreeOf none * f.degreeOf (some 0)
  change Module.Finite F Q ∧ Module.finrank F Q ≤ k
  have hfI : f ∈ I := Ideal.subset_span (by simp)
  have hgI : g ∈ I := Ideal.subset_span (by simp)
  by_cases ht : I = ⊤
  · let : Subsingleton Q := Ideal.Quotient.subsingleton_iff.mpr ht
    exact ⟨Module.Finite.of_injective (0 : Q →ₗ[F] F) (fun x y _ => Subsingleton.elim x y),
      (Module.finrank_eq_zero_of_subsingleton F Q).le.trans (Nat.zero_le k)⟩
  have hf : f ≠ 0 := by
    intro hz
    rw [hz] at hrel
    exact ht (Ideal.eq_top_of_isUnit_mem I hgI (isRelPrime_zero_left.mp hrel))
  have hg : g ≠ 0 := by
    intro hz
    rw [hz] at hrel
    exact ht (Ideal.eq_top_of_isUnit_mem I hfI (isRelPrime_zero_right.mp hrel))
  have hdim (n : ℕ) (x : Fin n → Q) (hx : LinearIndependent F x) : n ≤ k := by
    choose p hp using fun t => (Ideal.Quotient.mk_surjective (I := I) (x t))
    let i := Finset.univ.sup fun t : Fin n => (p t).degreeOf none
    let j := Finset.univ.sup fun t : Fin n => (p t).degreeOf (some 0)
    let A := f.degreeOf none + g.degreeOf none + i
    let B := f.degreeOf (some 0) + g.degreeOf (some 0) + j
    let S := quotientBidegreeLE I A B
    have hmem (t : Fin n) : x t ∈ S := by
      refine mem_quotientBidegreeLE.mpr ⟨p t, mem_box.mpr ⟨?_, ?_⟩, hp t⟩
      · have hi : (p t).degreeOf none ≤ i :=
          Finset.le_sup (f := fun u => (p u).degreeOf none) (Finset.mem_univ t)
        exact hi.trans (Nat.le_add_left _ _)
      · have hj : (p t).degreeOf (some 0) ≤ j :=
          Finset.le_sup (f := fun u => (p u).degreeOf (some 0)) (Finset.mem_univ t)
        exact hj.trans (Nat.le_add_left _ _)
    let y (t : Fin n) : S := ⟨x t, hmem t⟩
    have hy : LinearIndependent F y := LinearIndependent.of_comp S.subtype hx
    have hy' : n ≤ Module.finrank F S := by simpa using hy.fintype_card_le_finrank
    exact hy'.trans (box_image_le hf hg hrel i j)
  have hfinite : Module.Finite F Q := by
    apply Module.rank_lt_aleph0_iff.mp
    by_contra! h
    have hn : ((k + 1 : ℕ) : Cardinal) ≤ Module.rank F Q :=
      Cardinal.natCast_lt_aleph0.le.trans h
    obtain ⟨x, hx⟩ := exists_linearIndependent_of_le_rank hn
    have hh := hdim (k + 1) x hx
    omega
  obtain ⟨x, hx⟩ := exists_linearIndependent_of_le_finrank
    (le_rfl : Module.finrank F Q ≤ Module.finrank F Q)
  exact ⟨hfinite, hdim _ x hx⟩
theorem proof : K1_14_2_2_4_5.c4 := by
  intro F _ f g a b c e hrel hf₀ hf₁ hg₀ hg₁
  let ρ := MvPolynomial.renameEquiv F (finSuccEquiv 1)
  have hrel' : IsRelPrime (ρ f) (ρ g) := by
    apply IsRelPrime.of_map ρ.symm
    simpa using hrel
  have degree₀ (p : Plane F) : (ρ p).degreeOf none = p.degreeOf 0 := by
    simp only [ρ, renameEquiv_apply, ← show finSuccEquiv 1 0 = none from rfl,
      degreeOf_rename_of_injective (finSuccEquiv 1).injective]
  have degree₁ (p : Plane F) : (ρ p).degreeOf (some 0) = p.degreeOf 1 := by
    simp only [ρ, renameEquiv_apply, ← show finSuccEquiv 1 1 = some 0 from rfl,
      degreeOf_rename_of_injective (finSuccEquiv 1).injective]
  let q := Ideal.quotientEquivAlg (Ideal.span ({f, g} : Set (Plane F))) ρ (J :=
    Ideal.span {ρ f, ρ g}) (by simp [Ideal.map_span, Set.image_insert_eq, Set.image_singleton])
  obtain ⟨hfinite, hbound⟩ := plane_bound (ρ f) (ρ g) hrel'
  let _ := hfinite
  refine ⟨Module.Finite.of_surjective q.symm.toLinearMap q.symm.surjective, ?_⟩
  refine q.toLinearEquiv.finrank_eq.trans_le (hbound.trans ?_)
  simp only [degree₀, degree₁]
  exact Nat.add_le_add (Nat.mul_le_mul hf₀ hg₁) (Nat.mul_le_mul hg₀ hf₁)
end
end K1_14_2_2_4_5_4
end
section
set_option autoImplicit false
namespace K1_14_2_2_4_5_5
noncomputable section
open K1_14_2_2_4_5 (Plane PlaneIntersection)
open MvPolynomial
variable {F : Type} [Field F]
private abbrev cap (F : Type) [Field F] (B J : ℕ) : Submodule F (Plane F) :=
  restrictCappedDegree (Fin 2) F 1 B J
private theorem mem_cap {p : Plane F} {B J : ℕ} :
    p ∈ cap F B J ↔ p.totalDegree ≤ B ∧ p.degreeOf 1 ≤ J := by
  rw [mem_restrictCappedDegree, degreeOf_le_iff, totalDegree, Finset.sup_le_iff]
  exact ⟨fun h => ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2⟩,
    fun h m hm => ⟨h.1 m hm, h.2 m hm⟩⟩
private abbrev multiples (f : Plane F) (B J : ℕ) : Submodule F (Plane F) :=
  (cap F B J).map (LinearMap.mulLeft F f)
private theorem mem_multiples {f p : Plane F} (hf : f ≠ 0) {B J : ℕ} :
    p ∈ multiples f B J ↔
      p ∈ cap F (f.totalDegree + B) (f.degreeOf 1 + J) ∧ f ∣ p := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨mul_mem_restrictCappedDegree (mem_cap.mpr ⟨le_rfl, le_rfl⟩) hq, ⟨q, rfl⟩⟩
  · rintro ⟨hp, q, rfl⟩
    refine ⟨q, ?_, rfl⟩
    by_cases hq : q = 0
    · rw [hq]
      exact Submodule.zero_mem _
    · rw [mem_cap, totalDegree_mul_of_isDomain hf hq, degreeOf_mul_eq hf hq] at hp
      exact mem_cap.mpr ⟨by omega, by omega⟩
private abbrev capCount (B J : ℕ) : ℕ :=
  (cappedDegreeExponents (Fin 2) 1 B J).ncard
private theorem finrank_multiples {f : Plane F} (hf : f ≠ 0) (B J : ℕ) :
    Module.finrank F (multiples f B J) = capCount B J := by
  rw [multiples, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj,
    finrank_restrictCappedDegree]
  intro p q h
  exact Subtype.ext (mul_left_cancel₀ hf h)
private theorem capCount_mixed (B J b j c e : ℕ)
    (hJB : J ≤ B) (hjb : j ≤ b) (hec : e ≤ c) :
    capCount (B + b + c) (J + j + e) + capCount B J =
      capCount (B + c) (J + e) + capCount (B + b) (J + j) +
        cappedDegreeMixedVolume b j c e := by
  have h00 := two_mul_ncard_cappedDegreeExponents_fin_two B J hJB
  have h10 := two_mul_ncard_cappedDegreeExponents_fin_two (B + b) (J + j) (by omega)
  have h01 := two_mul_ncard_cappedDegreeExponents_fin_two (B + c) (J + e) (by omega)
  have h11 := two_mul_ncard_cappedDegreeExponents_fin_two (B + b + c) (J + j + e) (by omega)
  have hcalc :
      (J + j + e + 1) * (2 * (B + b + c) + 2 - (J + j + e)) +
        (J + 1) * (2 * B + 2 - J) =
      (J + e + 1) * (2 * (B + c) + 2 - (J + e)) +
        (J + j + 1) * (2 * (B + b) + 2 - (J + j)) +
        2 * cappedDegreeMixedVolume b j c e := by
    unfold cappedDegreeMixedVolume
    zify [hec, show J + j + e ≤ 2 * (B + b + c) + 2 by omega,
      show J ≤ 2 * B + 2 by omega, show J + e ≤ 2 * (B + c) + 2 by omega,
      show J + j ≤ 2 * (B + b) + 2 by omega]
    ring
  change 2 * capCount B J = _ at h00
  change 2 * capCount (B + b) (J + j) = _ at h10
  change 2 * capCount (B + c) (J + e) = _ at h01
  change 2 * capCount (B + b + c) (J + j + e) = _ at h11
  rw [← h00, ← h10, ← h01, ← h11] at hcalc
  omega
private theorem filtered_bound {f g : Plane F} (hf : f ≠ 0) (hg : g ≠ 0)
    (hrel : IsRelPrime f g) (B J : ℕ) (hJB : J ≤ B) :
    Module.finrank F
      ((cap F (B + f.totalDegree + g.totalDegree) (J + f.degreeOf 1 + g.degreeOf 1)).map
        (Ideal.Quotient.mkₐ F (Ideal.span {f, g})).toLinearMap) ≤
      cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) g.totalDegree (g.degreeOf 1) := by
  let I : Ideal (Plane F) := Ideal.span {f, g}
  let V := cap F (B + f.totalDegree + g.totalDegree) (J + f.degreeOf 1 + g.degreeOf 1)
  let q := (Ideal.Quotient.mkₐ F I).toLinearMap
  let π := q.domRestrict V
  let K := (LinearMap.ker π).map V.subtype
  let U := multiples f (B + g.totalDegree) (J + g.degreeOf 1)
  let W := multiples g (B + f.totalDegree) (J + f.degreeOf 1)
  let T := multiples (f * g) B J
  have hU {p : Plane F} : p ∈ U ↔ p ∈ V ∧ f ∣ p := by
    simpa [U, V, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (mem_multiples hf (p := p) (B := B + g.totalDegree) (J := J + g.degreeOf 1))
  have hW {p : Plane F} : p ∈ W ↔ p ∈ V ∧ g ∣ p := by
    simpa [W, V, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (mem_multiples hg (p := p) (B := B + f.totalDegree) (J := J + f.degreeOf 1))
  have hT {p : Plane F} : p ∈ T ↔ p ∈ V ∧ f * g ∣ p := by
    simpa [T, V, totalDegree_mul_of_isDomain hf hg, degreeOf_mul_eq hf hg,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (mem_multiples (mul_ne_zero hf hg) (p := p) (B := B) (J := J))
  have hUW : U ⊓ W = T := by
    ext p
    simp only [Submodule.mem_inf, hU, hW, hT]
    exact ⟨fun ⟨⟨hp, hf'⟩, ⟨_, hg'⟩⟩ => ⟨hp, hrel.mul_dvd hf' hg'⟩,
      fun ⟨hp, hd⟩ => ⟨⟨hp, (dvd_mul_right f g).trans hd⟩, ⟨hp, (dvd_mul_left g f).trans hd⟩⟩⟩
  have hinK {p : Plane F} (hp : p ∈ V) (hI : p ∈ I) : p ∈ K := by
    refine ⟨⟨p, hp⟩, ?_, rfl⟩
    exact LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hI)
  have hfI : f ∈ I := Ideal.subset_span (by simp)
  have hgI : g ∈ I := Ideal.subset_span (by simp)
  have hle : U ⊔ W ≤ K := by
    apply sup_le
    · intro p hp
      obtain ⟨hp, d, rfl⟩ := hU.mp hp
      exact hinK hp (Ideal.mul_mem_right _ _ hfI)
    · intro p hp
      obtain ⟨hp, d, rfl⟩ := hW.mp hp
      exact hinK hp (Ideal.mul_mem_right _ _ hgI)
  have hdim := Submodule.finrank_mono hle
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hUW, finrank_multiples hf, finrank_multiples hg, finrank_multiples (mul_ne_zero hf hg)]
    at hsum
  have hnull := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, finrank_restrictCappedDegree] at hnull
  change Module.finrank F (V.map q) + Module.finrank F (LinearMap.ker π) =
    capCount (B + f.totalDegree + g.totalDegree) (J + f.degreeOf 1 + g.degreeOf 1) at hnull
  rw [Submodule.finrank_map_subtype_eq] at hdim
  have hcount := capCount_mixed B J f.totalDegree (f.degreeOf 1) g.totalDegree (g.degreeOf 1)
    hJB (degreeOf_le_totalDegree f 1) (degreeOf_le_totalDegree g 1)
  change Module.finrank F (V.map q) ≤ _
  omega
private theorem finite_of_exhaustion {M : Type} [AddCommGroup M] [Module F M]
    (V : ℕ → Submodule F M) [∀ N, Module.Finite F (V N)] (hmono : Monotone V)
    (hex : ∀ x : M, ∃ N, x ∈ V N) (d : ℕ)
    (hb : ∀ N, Module.finrank F (V N) ≤ d) :
    Module.Finite F M ∧ Module.finrank F M ≤ d := by
  classical
  let P : ℕ → Prop := fun k => ∃ N, Module.finrank F (V N) = k
  obtain ⟨N, hN⟩ := Nat.findGreatest_spec (P := P) (hb 0) ⟨0, rfl⟩
  have htop : V N = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨n, hn⟩ := hex x
    have hle : V N ≤ V (max N n) := hmono (le_max_left _ _)
    have hdim : Module.finrank F (V (max N n)) ≤ Module.finrank F (V N) := by
      rw [hN]
      exact Nat.le_findGreatest (P := P) (hb _) ⟨_, rfl⟩
    rw [Submodule.eq_of_le_of_finrank_le hle hdim]
    exact hmono (le_max_right _ _) hn
  let E : V N ≃ₗ[F] M := (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  exact ⟨Module.Finite.of_surjective E.toLinearMap E.surjective, E.finrank_eq.symm.trans_le (hb N)⟩
private theorem top_quotient (f g : Plane F) (htop : Ideal.span {f, g} = ⊤) (d : ℕ) :
    Module.Finite F (PlaneIntersection f g) ∧ Module.finrank F (PlaneIntersection f g) ≤ d := by
  let : Subsingleton (PlaneIntersection f g) := Ideal.Quotient.subsingleton_iff.mpr htop
  exact ⟨inferInstance, (Module.finrank_eq_zero_of_subsingleton F _).trans_le (Nat.zero_le d)⟩
theorem proof : K1_14_2_2_4_5.c5 := by
  intro F _ f g b j c e hrel hjb hec hfb hfj hgc hge
  have hfI : f ∈ Ideal.span ({f, g} : Set (Plane F)) := Ideal.subset_span (by simp)
  have hgI : g ∈ Ideal.span ({f, g} : Set (Plane F)) := Ideal.subset_span (by simp)
  by_cases hf : f = 0
  · have hu : IsUnit g := hrel (hf ▸ dvd_zero g) dvd_rfl
    exact top_quotient f g (Ideal.eq_top_of_isUnit_mem _ hgI hu) _
  by_cases hg : g = 0
  · have hu : IsUnit f := hrel dvd_rfl (hg ▸ dvd_zero f)
    exact top_quotient f g (Ideal.eq_top_of_isUnit_mem _ hfI hu) _
  let I : Ideal (Plane F) := Ideal.span {f, g}
  let q := (Ideal.Quotient.mkₐ F I).toLinearMap
  let V (N : ℕ) :=
    (cap F (2 * N + f.totalDegree + g.totalDegree) (N + f.degreeOf 1 + g.degreeOf 1)).map q
  have hmono : Monotone V := by
    intro N M hNM
    apply Submodule.map_mono
    intro p hp
    obtain ⟨ht, hj⟩ := mem_cap.mp hp
    exact mem_cap.mpr ⟨by omega, by omega⟩
  have hex (x : PlaneIntersection f g) : ∃ N, x ∈ V N := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨p.totalDegree, p, mem_cap.mpr ⟨by omega, ?_⟩, rfl⟩
    have := degreeOf_le_totalDegree p 1
    omega
  obtain ⟨hfin, hle⟩ := finite_of_exhaustion V hmono hex _ fun N =>
    filtered_bound hf hg hrel (2 * N) N (by omega)
  have hpad := (cappedDegreeMixedVolume_mono_left (c := e) (b := c) hfb hfj)
  have hmix := cappedDegreeMixedVolume_mono_right (degreeOf_le_totalDegree f 1)
    (degreeOf_le_totalDegree g 1) hec hgc hge
  have hcap : cappedDegreeMixedVolume b j c e = b * e + c * j - j * e := by
    have hsub : j * e ≤ b * e + c * j :=
      (Nat.mul_le_mul_right _ hjb).trans (Nat.le_add_right _ _)
    unfold cappedDegreeMixedVolume
    zify [hec, hsub]
    ring
  exact ⟨hfin, hle.trans ((hmix.trans hpad).trans_eq hcap)⟩
end
end K1_14_2_2_4_5_5
end
section
set_option autoImplicit false
namespace K1_14_2_2_4_5_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_5
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev SplitPoly := MvPolynomial (Fin 2) Seeds
private abbrev seedVariables : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  (finSumFinEquiv (m := 2) (n := 2)).symm.trans (Equiv.sumComm (Fin 2) (Fin 2))
private def seedChart : Ambient ≃+* SplitPoly :=
  ((MvPolynomial.renameEquiv FX seedVariables).trans
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
private theorem seed_map_eq : mapGenericSeed =
    (algebraMap SplitPoly FibreRing).comp seedChart.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [mapGenericSeed, seedChart]
    rfl
  · intro i
    rw [RingHom.comp_apply, mapGenericSeed, MvPolynomial.eval₂Hom_X']
    change _ = algebraMap SplitPoly FibreRing
      (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
        (MvPolynomial.renameEquiv FX seedVariables (MvPolynomial.X i)))
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.algebraMap_def]
    trans Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (generic j)) (seedVariables i)
    · fin_cases i <;> rfl
    · cases seedVariables i <;> simp [generic]
private abbrev denominators : Submonoid SplitPoly :=
  (nonZeroDivisors Seeds).map MvPolynomial.C
private theorem chart_localization (e : Ambient ≃+* SplitPoly) :
    letI := ((algebraMap SplitPoly FibreRing).comp e.toRingHom).toAlgebra
    IsLocalization (denominators.map e.symm) FibreRing :=
  IsLocalization.isLocalization_of_base_ringEquiv denominators FibreRing e.symm
private theorem relPrime_localization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [DecompositionMonoid R] (M : Submonoid R) [IsLocalization M S] {a b : R}
    (hab : IsRelPrime a b) : IsRelPrime (algebraMap R S a) (algebraMap R S b) := by
  intro d ha hb
  obtain ⟨c, u, rfl⟩ := IsLocalization.exists_mk'_eq M d
  have hcu := IsLocalization.mk'_spec S c u
  have clear_denominator (x : R) (hx : IsLocalization.mk' S c u ∣ algebraMap R S x) :
      ∃ t : M, c ∣ (t : R) * x := by
    have hmem : algebraMap R S x ∈ (Ideal.span {c}).map (algebraMap R S) := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, ← hcu,
        (IsLocalization.map_units S u).mul_right_dvd]
      exact hx
    obtain ⟨t, ht, htx⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff M S _ _).mp hmem
    exact ⟨⟨t, ht⟩, Ideal.mem_span_singleton.mp htx⟩
  obtain ⟨m, hm⟩ := clear_denominator a ha
  obtain ⟨n, hn⟩ := clear_denominator b hb
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hm
  have hyn : y ∣ (n : R) :=
    (hab.of_dvd_left hy).dvd_of_dvd_mul_right ((dvd_mul_left y x).trans hn)
  have hu : IsUnit (algebraMap R S (x * y)) := by
    rw [map_mul]
    exact (isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.map_units S m)).mul
      (isUnit_of_dvd_unit (map_dvd _ hyn) (IsLocalization.map_units S n))
  apply isUnit_of_dvd_unit _ hu
  rw [← hcu]
  exact dvd_mul_right _ _
private theorem chart_of_localization (φ : Ambient →+* FibreRing) (k : Fin 4)
    (e : Ambient ≃+* SplitPoly)
    (hφ : φ = (algebraMap SplitPoly FibreRing).comp e.toRingHom)
    (hfinite : ∀ I : Ideal Ambient, Active I →
      Module.Finite SeedField (PlaneSection φ I) ∧
        Module.finrank SeedField (PlaneSection φ I) = sectionDegree I k) :
    SectionChart SeedField φ k := by
  subst φ
  let : Algebra Ambient FibreRing :=
    ((algebraMap SplitPoly FibreRing).comp e.toRingHom).toAlgebra
  let M : Submonoid Ambient := denominators.map e.symm
  let : IsLocalization M FibreRing := chart_localization e
  refine ⟨IsLocalization.flat FibreRing M, hfinite, ?_, ?_⟩
  · intro I hI hproper
    change I.map (algebraMap Ambient FibreRing) ≠ ⊤ at hproper
    change (I.map (algebraMap Ambient FibreRing)).IsPrime ∧
      (I.map (algebraMap Ambient FibreRing)).comap (algebraMap Ambient FibreRing) = I
    have hd := (IsLocalization.map_algebraMap_ne_top_iff_disjoint M FibreRing I).mp hproper
    exact ⟨IsLocalization.isPrime_of_isPrime_disjoint M FibreRing I hI hd,
      IsLocalization.under_map_of_isPrime_disjoint M FibreRing hI hd⟩
  · intro a b hab
    exact relPrime_localization M hab
theorem proof : K1_14_2_2_4_5.c2 := by
  constructor
  · refine chart_of_localization mapGenericSeed 0 seedChart seed_map_eq ?_
    intro I hI
    exact ⟨hI.seed_finite, rfl⟩
  · refine chart_of_localization mapGenericJets 3 seedPresentation ?_ ?_
    · exact mapGenericJets_eq
    · intro I hI
      exact ⟨hI.jet_finite, rfl⟩
end
end K1_14_2_2_4_5_2
end
section
set_option autoImplicit false
namespace K1_14_2_2_2_4_3
theorem proof : K1_14_2_2_2_4.c3 := by
  intro F _ P Q u j v k hproper hP₀ hP₁ hQ₀ hQ₁
  let : UniqueFactorizationMonoid F := PrincipalIdealRing.to_uniqueFactorizationMonoid
  let : UniqueFactorizationMonoid (K1_14_2_2_2_4.Plane F) :=
    MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  have hrel : IsRelPrime P Q :=
    WfDvdMonoid.isRelPrime_of_no_irreducible_factors
      (fun h => hproper.left_ne h.1) hproper.no_common
  exact K1_14_2_2_4_5_4.proof F P Q u j v k hrel hP₀ hP₁ hQ₀ hQ₁
end K1_14_2_2_2_4_3
end
section
set_option autoImplicit false
namespace K1_14_2_2_2_4_2
theorem proof : K1_14_2_2_2_4.c2 := by
  intro F _ P Q b j c k hj hk hProper hPb hPj hQc hQk
  have hRel : IsRelPrime P Q :=
    WfDvdMonoid.isRelPrime_of_no_irreducible_factors
      (fun h => hProper.left_ne h.1) hProper.no_common
  exact K1_14_2_2_4_5_5.proof F P Q b j c k hRel hj hk hPb hPj hQc hQk
end K1_14_2_2_2_4_2
end
section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_3_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_3
open scoped Polynomial
private theorem degree_tower {F A B : Type} [Field F] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] [IsDomain A] [Nontrivial B]
    [Module.Finite F A] [Module.Finite F B] (f : A →ₐ[F] B) :
    ∃ g : ℕ, 0 < g ∧ Module.finrank F B = Module.finrank F A * g := by
  let : Field A := fieldOfFiniteDimensional F A
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let : Module.Finite A B := Module.Finite.of_restrictScalars_finite F A B
  exact ⟨Module.finrank A B, Module.finrank_pos, (Module.finrank_mul_finrank F A B).symm⟩
theorem assemble
    (seedTower : ∀ I : Ideal Ambient, I.IsPrime → Nontrivial (JetSeedSection I) →
      IsDomain (JetSeedSection I) ∧
      ∃ (f : PlaneSeedSection (seedImage I) →ₐ[SeedField] RootSeedSection (rootImage I))
        (j : RootSeedSection (rootImage I) →ₐ[SeedField] JetSeedSection I),
        Function.Injective f ∧ Function.Injective j)
    (planeDegree : ∀ Q : Seeds, Q ≠ 0 →
      Module.finrank SeedField (PlaneSeedSection (Ideal.span {Q})) = Q.totalDegree)
    (yInclusion : ∀ I : Ideal Ambient,
      ∃ j : RootYSection (rootImage I) →ₐ[SeedField] JetYSection I, Function.Injective j) :
    K1_14_2_3.c2 := by
  intro I C hI hY hC hImg
  obtain ⟨hPrime, _, hFinite, hPositive⟩ := hI
  let := hPrime
  let := hFinite
  let := hY
  have : Nontrivial (JetSeedSection I) := (Module.finrank_pos_iff_of_free _ _).mp hPositive
  obtain ⟨hDomain, f, j, hf, hj⟩ := seedTower I hPrime inferInstance
  have := hDomain
  have : IsDomain (RootSeedSection (rootImage I)) := hj.isDomain j
  have : IsDomain (PlaneSeedSection (seedImage I)) := hf.isDomain f
  have : Module.Finite SeedField (RootSeedSection (rootImage I)) :=
    Module.Finite.of_injective j.toLinearMap hj
  have : Module.Finite SeedField (PlaneSeedSection (seedImage I)) :=
    Module.Finite.of_injective f.toLinearMap hf
  have hQ : MvPolynomial.map constantCoefficients C ≠ 0 := by
    have hinj : Function.Injective constantCoefficients :=
      (IsFractionRing.injective (Polynomial L) FX).comp Polynomial.C_injective
    exact fun h => hC.ne_zero ((MvPolynomial.map_injective constantCoefficients hinj) (h.trans (map_zero _).symm))
  have hD : Module.finrank SeedField (PlaneSeedSection (seedImage I)) = C.totalDegree := by
    rw [hImg, planeDegree _ hQ, constant_map_degree]
  obtain ⟨g, hg, hmul⟩ := degree_tower f
  rw [hD] at hmul
  obtain ⟨y, hy⟩ := yInclusion I
  have hrY : Module.Finite SeedField (RootYSection (rootImage I)) :=
    Module.Finite.of_injective y.toLinearMap hy
  refine ⟨g, hg, ⟨Ideal.IsPrime.comap rootIncl, C, hC, hImg, inferInstance, hmul, hrY, ?_⟩, ?_⟩
  · exact LinearMap.finrank_le_finrank_of_injective (f := y.toLinearMap) hy
  · rw [← hmul]
    exact LinearMap.finrank_le_finrank_of_injective (f := j.toLinearMap) hj
end
end K1_14_2_3_2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 Polynomial
open scoped BigOperators
private def bivariate {R : Type*} [CommSemiring R] :
    Polynomial (Polynomial R) →+* MvPolynomial (Fin 2) R :=
  (MvPolynomial.finSuccEquiv R 1).symm.toRingHom.comp
    (Polynomial.mapRingHom (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom)
private theorem coeff_bivariate {R : Type*} [CommSemiring R]
    (P : Polynomial (Polynomial R)) (d : Fin 2 →₀ ℕ) :
    (bivariate P).coeff d = (P.coeff (d 0)).coeff (d 1) := by
  let Q := (P.map (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom)
  change ((MvPolynomial.finSuccEquiv R 1).symm Q).coeff d = _
  rw [← Finsupp.cons_tail d, ← MvPolynomial.finSuccEquiv_coeff_coeff,
    AlgEquiv.apply_symm_apply]
  simp only [Q, Polynomial.coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm (P.coeff (d 0))).coeff d.tail = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
  rfl
private theorem bivariate_injective {R : Type*} [CommSemiring R] :
    Function.Injective (bivariate (R := R)) := by
  exact (MvPolynomial.finSuccEquiv R 1).symm.injective.comp
    (Polynomial.map_injective _ (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.injective)
private theorem sum_exponents (d : Fin 2 →₀ ℕ) : (d.sum fun _ e => e) = d 1 + d 0 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, Nat.add_comm]
private theorem bivariate_totalDegree_le_iff {R : Type*} [CommSemiring R]
    (P : Polynomial (Polynomial R)) (B : ℕ) :
    (bivariate P).totalDegree ≤ B ↔
      ∀ j i, (P.coeff j).coeff i ≠ 0 → i + j ≤ B := by
  constructor
  · intro h j i hji
    let d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![j, i]
    have hd : d ∈ (bivariate P).support := by
      rw [MvPolynomial.mem_support_iff, coeff_bivariate]
      exact hji
    have hsum := (MvPolynomial.le_totalDegree hd).trans h
    rw [sum_exponents] at hsum
    exact hsum
  · intro h
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro d hd
    rw [sum_exponents]
    rw [MvPolynomial.mem_support_iff, coeff_bivariate] at hd
    exact h _ _ hd
private theorem coeff_fixedIncl (G : ODE) (j i : ℕ) :
    ((fixedIncl G).coeff j).coeff i = MvPolynomial.C ((G.coeff j).coeff i) := by
  simp only [fixedIncl, K1_14_3.fixedEmbedding, Polynomial.coe_mapRingHom, coeff_map]
private theorem fixedIncl_natDegree (G : ODE) : (fixedIncl G).natDegree = G.natDegree := by
  exact Polynomial.natDegree_map_eq_of_injective
    (Polynomial.map_injective _ (MvPolynomial.C_injective (Fin 2) FX)) G
private theorem fixedCaps {P : Jet} {G : ODE} {s : Shape}
    (hP : P ≠ 0) (hCaps : RowCaps P s) (hd : fixedIncl G ∣ P) :
    ODECaps G s.B s.J := by
  have hG : G ≠ 0 := by
    intro h
    exact hP (zero_dvd_iff.mp (by simpa only [h, map_zero] using hd))
  have hJ : P.natDegree ≤ s.J := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    apply Polynomial.ext
    intro i
    rw [coeff_zero]
    by_contra hi
    exact (Nat.not_le_of_lt hj) (hCaps j i hi).2.1
  have hB : (bivariate P).totalDegree ≤ s.B :=
    (bivariate_totalDegree_le_iff P s.B).mpr (fun j i h => (hCaps j i h).1)
  have hfixedB : (bivariate (fixedIncl G)).totalDegree ≤ s.B := by
    apply (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd bivariate hd) _).trans hB
    exact fun h => hP (bivariate_injective (h.trans (map_zero bivariate).symm))
  refine ⟨hG, ?_, ?_⟩
  · rw [← fixedIncl_natDegree G]
    exact (natDegree_le_of_dvd hd hP).trans hJ
  · intro j i hji
    apply (bivariate_totalDegree_le_iff (fixedIncl G) s.B).mp hfixedB j i
    rw [coeff_fixedIncl]
    exact fun h => hji ((MvPolynomial.C_injective (Fin 2) FX) (h.trans (map_zero _).symm))
private theorem extract (P : Jet) : P ≠ 0 →
    ∃ (G : ODE) (R : Jet), P = fixedIncl G * R ∧
      ∀ D : ODE, Irreducible (fixedIncl D) → ¬ fixedIncl D ∣ R := by
  classical
  refine (wellFounded_dvdNotUnit (α := Jet)).induction
    (C := fun P => P ≠ 0 → ∃ (G : ODE) (R : Jet), P = fixedIncl G * R ∧
      ∀ D : ODE, Irreducible (fixedIncl D) → ¬ fixedIncl D ∣ R) P ?_
  intro P ih hP
  by_cases h : ∃ D : ODE, Irreducible (fixedIncl D) ∧ fixedIncl D ∣ P
  · obtain ⟨D, hD, Q, hQ⟩ := h
    have hQ0 : Q ≠ 0 := by
      intro hz
      exact hP (by simpa [hz] using hQ)
    have hlt : DvdNotUnit Q P := ⟨hQ0, fixedIncl D, hD.not_isUnit, hQ.trans (mul_comm _ _)⟩
    obtain ⟨G, R, hR, hstrip⟩ := ih Q hlt hQ0
    refine ⟨D * G, R, ?_, hstrip⟩
    rw [map_mul, mul_assoc, ← hR, ← hQ]
  · refine ⟨1, P, by rw [map_one, one_mul], ?_⟩
    exact fun D hD hdiv => h ⟨D, hD, hdiv⟩
theorem proof : K1_14_2_2.c1 := by
  intro P s hP hCaps
  obtain ⟨G, R, hfac, hstrip⟩ := extract P hP
  exact ⟨⟨G, fixedCaps hP hCaps ⟨R, hfac⟩, R, hfac, hstrip⟩⟩
end
end K1_14_2_2_1
end
end
end UnitLegacyPart149
