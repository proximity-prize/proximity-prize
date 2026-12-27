-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart140
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_14_3_7
noncomputable section
open K1_14 K1_14_3 Polynomial
open scoped Polynomial
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 8
private abbrev toSeed : Seeds →+* SeedField := algebraMap _ _
private abbrev toClosure : SeedField →+* SeedClosure := algebraMap _ _
private theorem toSeed_injective : Function.Injective toSeed :=
  IsFractionRing.injective Seeds SeedField
private theorem seedGeneric_injective : Function.Injective seedGeneric :=
  toClosure.injective.comp toSeed_injective
private theorem pair_pow_le {S : Type*} [CommRing S] (I J : Ideal S) (n j : ℕ) :
    (I ⊔ J) ^ (n+j) ≤ I ^ n ⊔ J ^ (j+1) := by
  rw [← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i hi
  by_cases hn : n ≤ i
  · exact Ideal.mul_le_left.trans
      (Ideal.mul_le_left.trans ((Ideal.pow_le_pow_right hn).trans le_sup_left))
  · refine Ideal.mul_le_left.trans
      (Ideal.mul_le_right.trans ((Ideal.pow_le_pow_right ?_).trans le_sup_right))
    omega
private theorem leading_dvd_of_contact {S : Type*} [CommRing S]
    (a b : S) (G : Polynomial S) (k : ℕ)
    (h : G ∈ (Ideal.span ({C a, Polynomial.X - C b} : Set (Polynomial S))) ^ k) :
    a ^ (k - G.natDegree) ∣ G.leadingCoeff := by
  let j := G.natDegree
  change a ^ (k-j) ∣ G.coeff j
  by_cases hj : k ≤ j
  · simp [Nat.sub_eq_zero_of_le hj]
  let B : (Polynomial S) := Polynomial.X - C b
  have hpair : Ideal.span ({C a, B} : Set (Polynomial S)) =
      Ideal.span {C a} ⊔ Ideal.span {B} := by
    rw [← Ideal.span_union, Set.singleton_union]
  change G ∈ Ideal.span ({C a, B} : Set (Polynomial S)) ^ k at h
  rw [hpair] at h
  have hle := pair_pow_le (Ideal.span ({C a} : Set (Polynomial S))) (Ideal.span {B}) (k-j) j
  rw [Nat.sub_add_cancel (by omega : j ≤ k)] at hle
  have hsum : G ∈ Ideal.span ({C (a ^ (k-j))} : Set (Polynomial S)) ⊔
      Ideal.span {B ^ (j+1)} := by
    simpa only [Ideal.span_singleton_pow, ← C_pow] using hle h
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hsum
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hr
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hs
  let I : Ideal S := Ideal.span {a ^ (k-j)}
  let π := Ideal.Quotient.mk I
  let φ := Polynomial.mapRingHom π
  have hπ : π (a ^ (k-j)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let B' : (Polynomial (S ⧸ I)) := Polynomial.X - C (π b)
  have hφC : φ (C (a ^ (k-j))) = 0 := by
    change (C (a ^ (k-j))).map π = 0
    rw [Polynomial.map_C, hπ, C_0]
  have hφB : φ B = B' := by
    change B.map π = B'
    simp only [B, B', Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hmap : φ G = B' ^ (j+1) * φ d := by
    rw [← hrs, he, hd, map_add, map_mul, hφC, zero_mul, zero_add, map_mul, map_pow, hφB]
  have hzero : φ G = 0 := by
    by_contra hn
    have : Nontrivial (S ⧸ I) := by
      rcases subsingleton_or_nontrivial (S ⧸ I) with hsub | hnon
      · have := hsub
        exact False.elim (hn (Subsingleton.elim _ _))
      · exact hnon
    have hm : B'.Monic := monic_X_sub_C _
    have hdeg : (B' ^ (j+1)).natDegree = j+1 := by
      rw [hm.natDegree_pow, show B'.natDegree = 1 from natDegree_X_sub_C _, mul_one]
    have hlt : (φ G).natDegree < (B' ^ (j+1)).natDegree := by
      rw [hdeg]
      exact Nat.lt_succ_of_le (natDegree_map_le (p := G) (f := π))
    exact (hm.pow _).not_dvd_of_natDegree_lt hn hlt ⟨φ d, hmap⟩
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (G.coeff j) = 0
  rw [← coeff_map, show G.map π = 0 from hzero, coeff_zero]
private theorem fibre_leading_dvd {q : Surface} {y v : SeedClosure}
    (hq : OnSeedFibre q y v) {P : Jet} {k : ℕ} (h : OrderAt q P k) :
    (Polynomial.X - C y) ^ (k - P.natDegree) ∣ P.leadingCoeff.map seedGeneric := by
  have hi : Function.Injective (Polynomial.mapRingHom seedGeneric) :=
    Polynomial.map_injective _ seedGeneric_injective
  have hc := leading_dvd_of_contact (Polynomial.X - C y) (C v) (fibreRow P) k (h y v hq)
  unfold fibreRow at hc
  rw [natDegree_map_eq_of_injective hi, leadingCoeff_map_of_injective hi] at hc
  exact hc
private theorem minpoly_pow_dvd {y : SeedClosure} (hy : IsSeparable SeedField y)
    {n : ℕ} {g : (Polynomial SeedField)} (h : (Polynomial.X - C y) ^ n ∣ g.map toClosure) :
    minpoly SeedField y ^ n ∣ g := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    by_cases hg : g = 0
    · simp [hg]
    have hgmap : g.map toClosure ≠ 0 :=
      (Polynomial.map_ne_zero_iff toClosure.injective).mpr hg
    have hlin : Polynomial.X - C y ∣ g.map toClosure :=
      (dvd_pow_self _ (by omega : n+1 ≠ 0)).trans h
    have hroot : (g.map toClosure).IsRoot y := dvd_iff_isRoot.mp hlin
    have hmin : minpoly SeedField y ∣ g := by
      apply minpoly.dvd
      simpa only [IsRoot.def, eval_map, aeval_def] using hroot
    obtain ⟨g', rfl⟩ := hmin
    have hsep : ((minpoly SeedField y).map toClosure).Separable :=
      Polynomial.Separable.map hy
    have hle := rootMultiplicity_le_one_of_separable hsep y
    rw [Polynomial.map_mul] at hgmap h
    have hmul := (le_rootMultiplicity_iff (a := y) hgmap).mpr h
    rw [rootMultiplicity_mul hgmap] at hmul
    have hg'map : g'.map toClosure ≠ 0 := right_ne_zero_of_mul hgmap
    have hrest : (Polynomial.X - C y) ^ n ∣ g'.map toClosure :=
      (le_rootMultiplicity_iff (a := y) hg'map).mp (by omega)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih hrest)
@[instance_reducible] private def seedGCD : NormalizedGCDMonoid Seeds := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (σ := Fin 2)
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := Seeds)
  exact UniqueFactorizationMonoid.toNormalizedGCDMonoid Seeds
private theorem primitive_model (g : (Polynomial SeedField)) (hg : g ≠ 0) :
    ∃ f : Equation, f.IsPrimitive ∧ Associated (f.map toSeed) g := by
  classical
  let := seedGCD
  let D : Equation := IsLocalization.integerNormalization (nonZeroDivisors Seeds) g
  obtain ⟨a, ha, hD⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors Seeds) g
  have hD0 : D ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := Seeds) (p := g)).not.mpr hg
  have hcontent : IsUnit (C (toSeed D.content)) := by
    apply isUnit_C.mpr
    exact ((map_ne_zero_iff toSeed toSeed_injective).mpr (content_eq_zero_iff.not.mpr hD0)).isUnit
  have ha' : IsUnit (C (toSeed a)) :=
    isUnit_C.mpr ((map_ne_zero_iff toSeed toSeed_injective).mpr (nonZeroDivisors.ne_zero ha)).isUnit
  have hscale : C (toSeed D.content) * D.primPart.map toSeed = C (toSeed a) * g := by
    calc
      _ = D.map toSeed := by
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← D.eq_C_content_mul_primPart]
      _ = _ := by
        simpa only [Algebra.smul_def, Polynomial.algebraMap_apply] using hD
  refine ⟨D.primPart, D.isPrimitive_primPart, ?_⟩
  have hunit : Associated (C (toSeed a) * g) g := associated_unit_mul_left _ _ ha'
  rw [← hscale] at hunit
  exact (associated_unit_mul_right _ _ hcontent).trans hunit
private theorem eval_at_fibre_C (f : Equation) (y v : SeedClosure) :
    seedFibreEval y v (C f) = aeval y (f.map toSeed) := by
  change (eval₂RingHom (eval₂RingHom seedGeneric y) v) (C f) = _
  rw [coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, aeval_def, eval₂_map]
  rfl
def ordinateProduct {E : Type*} [Field E] [Algebra SeedField E]
    (qs : Finset Surface) (y : ↥qs → E) : Polynomial SeedField := by
  classical
  exact ∏ u ∈ qs.attach.image (fun q=>minpoly SeedField (y q)), u
theorem projected_from_points (qs : Finset Surface) (hqs : qs.Nonempty)
    (y v : ↥qs → SeedClosure) (hpoint : ∀ q,OnSeedFibre q.val (y q) (v q))
    (hy : ∀ q,IsSeparable SeedField (y q)) :
    ∃ f : Equation, ProjectedProduct qs f ∧
      Associated (f.map (algebraMap Seeds SeedField)) (ordinateProduct qs y) := by
  classical
  let m (q : ↥qs) := minpoly SeedField (y q)
  let factors : Finset ((Polynomial SeedField)) := qs.attach.image m
  have hmem (q : ↥qs) : m q ∈ factors :=
    Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, rfl⟩
  have hpre {u : (Polynomial SeedField)} (hu : u ∈ factors) : ∃ q : ↥qs, m q = u := by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hu
    exact ⟨q, hq⟩
  have hmonic (u : (Polynomial SeedField)) (hu : u ∈ factors) : u.Monic := by
    obtain ⟨q, rfl⟩ := hpre hu
    exact minpoly.monic (hy q).isIntegral
  have hirr (u : (Polynomial SeedField)) (hu : u ∈ factors) : Irreducible u := by
    obtain ⟨q, rfl⟩ := hpre hu
    exact minpoly.irreducible (hy q).isIntegral
  have hpair (u : (Polynomial SeedField)) (hu : u ∈ factors) (w : (Polynomial SeedField)) (hw : w ∈ factors)
      (hne : u ≠ w) : IsCoprime u w := by
    apply (hirr u hu).coprime_iff_not_dvd.mpr
    intro hd
    exact hne (eq_of_monic_of_associated (hmonic u hu) (hmonic w hw)
      (associated_of_dvd_dvd hd ((hirr u hu).dvd_symm (hirr w hw) hd)))
  let g : (Polynomial SeedField) := ∏ u ∈ factors, u
  have hg : g ≠ 0 := (monic_prod_of_monic _ _ hmonic).ne_zero
  have hsep : g.Separable := by
    apply separable_prod' hpair
    intro u hu
    obtain ⟨q, rfl⟩ := hpre hu
    exact hy q
  have hm_dvd (q : ↥qs) : m q ∣ g := Finset.dvd_prod_of_mem id (hmem q)
  obtain ⟨f, hprim, hassoc⟩ := primitive_model g hg
  have hfmap : f.map toSeed ≠ 0 :=
    (Polynomial.map_ne_zero_iff toSeed_injective).mpr hprim.ne_zero
  refine ⟨f, ⟨?_, hprim, hsep.of_dvd hassoc.dvd, ?_, ?_⟩,hassoc⟩
  · obtain ⟨q, hq⟩ := hqs
    have hdeg := natDegree_le_of_dvd ((hm_dvd ⟨q, hq⟩).trans hassoc.dvd') hfmap
    rw [natDegree_map_eq_of_injective toSeed_injective] at hdeg
    exact (hirr _ (hmem ⟨q, hq⟩)).natDegree_pos.trans_le hdeg
  · intro q hq
    let q' : ↥qs := ⟨q, hq⟩
    rw [← hpoint q', RingHom.mem_ker, eval_at_fibre_C]
    exact minpoly.dvd_iff.mp ((hm_dvd q').trans hassoc.dvd')
  · intro P k _ horder
    let n := k - P.natDegree
    have hdiv : g ^ n ∣ P.leadingCoeff.map toSeed := by
      rw [show g ^ n = ∏ u ∈ factors, u ^ n from (Finset.prod_pow factors n id).symm]
      apply Finset.prod_dvd_of_coprime
      · intro u hu w hw hne
        exact (hpair u hu w hw hne).pow
      · intro u hu
        obtain ⟨q, rfl⟩ := hpre hu
        have hc := fibre_leading_dvd (hpoint q) (horder q q.property)
        rw [show seedGeneric = toClosure.comp toSeed from rfl, ← Polynomial.map_map] at hc
        exact minpoly_pow_dvd (hy q) hc
    let := seedGCD
    have hpow (e : ℕ) : (f ^ e).IsPrimitive := by
      induction e with
      | zero => simpa only [pow_zero] using (isPrimitive_one : (1 : Equation).IsPrimitive)
      | succ e ih => rw [pow_succ]; exact ih.mul hprim
    apply (hpow n).dvd_of_fraction_map_dvd_fraction_map (K := SeedField)
    rw [Polynomial.map_pow]
    exact hassoc.pow_pow.dvd.trans hdiv
theorem proof : K1_14_3.c7 := by
  classical
  intro qs hqs hparents
  choose y v hpoint hy _hv using fun q : ↥qs => (hparents q q.property).seed_side
  obtain ⟨f,product,_⟩ := projected_from_points qs hqs y v hpoint hy
  exact ⟨f,product⟩
end
end K1_14_3_7
end
section
set_option autoImplicit false
namespace K1_13_6_3_6
noncomputable section
open K1_13_6
open scoped BigOperators
section Quotients
variable {R : Type} [CommRing R]
def quotientMul (I : Ideal R) (g : R) :
    (R ⧸ I.colon {g}) →ₗ[R] (R ⧸ I) :=
  (I.colon {g}).liftQ (LinearMap.toSpanSingleton R (R ⧸ I) (Ideal.Quotient.mk I g))
    fun a ha => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      change Ideal.Quotient.mk I a * Ideal.Quotient.mk I g = 0
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mp ha)
@[simp]
theorem quotientMul_mk (I : Ideal R) (g a : R) :
    quotientMul I g (Ideal.Quotient.mk (I.colon {g}) a) = Ideal.Quotient.mk I (a * g) := by
  change quotientMul I g (Submodule.Quotient.mk a) = _
  rw [quotientMul, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
  exact (map_mul (Ideal.Quotient.mk I) a g).symm
theorem quotientMul_injective (I : Ideal R) (g : R) : Function.Injective (quotientMul I g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientMul_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mpr ha)
end Quotients
end
end K1_13_6_3_6
end
section
set_option autoImplicit false
namespace K1_13_6_3_4
noncomputable section
open MvPolynomial
def boundaryIdeal {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k)) :
    Ideal (MvPolynomial σ k) :=
  Ideal.span {q | ∃ (p : MvPolynomial σ k) (n : ℕ),
    p ∈ I ∧ p.totalDegree ≤ n ∧ q = homogeneousComponent n p}
def boundaryChart {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k)) (i : σ) :
    Ideal (MvPolynomial σ k) :=
  boundaryIdeal I ⊔ Ideal.span {MvPolynomial.X i - 1}
def ValueReduction {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k))
    (ℓ : MvPolynomial σ k) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ quotientDegreeLE I (n + 1),
    ∃ a ∈ quotientDegreeLE I n, ∃ b ∈ quotientDegreeLE I n,
      z = a + Ideal.Quotient.mk I ℓ * b
end
end K1_13_6_3_4
end
section
set_option autoImplicit false
namespace K1_13_5_4_4_2
noncomputable section
open MvPolynomial K1_13_6_3_4
open scoped MonomialOrder
variable {k σ : Type*} [Field k]
theorem component_mul_homogeneous {p q : MvPolynomial σ k} {d : ℕ}
    (hq : q.IsHomogeneous d) (n : ℕ) :
    homogeneousComponent n (p * q) =
      if d ≤ n then homogeneousComponent (n - d) p * q else 0 := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent p, Finset.sum_mul, map_sum]
  simp only [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous _ _).mul hq)]
  by_cases hd : d ≤ n
  · rw [ite_eq_left hd]
    by_cases hr : n - d ∈ Finset.range (p.totalDegree + 1)
    · rw [Finset.sum_eq_single_of_mem (n - d) hr]
      · simp [Nat.sub_add_cancel hd]
      · intro b _ hb
        rw [ite_eq_right (by omega)]
    · have hlt : p.totalDegree < n - d := by
        rw [Finset.mem_range] at hr
        omega
      rw [homogeneousComponent_eq_zero _ _ hlt, zero_mul]
      exact Finset.sum_eq_zero fun b hb => ite_eq_right (by
        have := Finset.mem_range.mp hb
        omega)
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right (by omega)
theorem lift_boundary_component (I : Ideal (MvPolynomial σ k)) {q : MvPolynomial σ k}
    (hq : q ∈ boundaryIdeal I) (n : ℕ) :
    ∃ p ∈ I, p.totalDegree ≤ n ∧ homogeneousComponent n p = homogeneousComponent n q := by
  revert n
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨p, d, hp, hd, rfl⟩ := hq
    intro n
    by_cases h : n = d
    · subst n
      exact ⟨p, hp, hd, (homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous d p)).symm⟩
    · exact ⟨0, I.zero_mem, by simp, by
        rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous d p), ite_eq_right h, map_zero]⟩
  | zero => exact fun _ => ⟨0, I.zero_mem, by simp, rfl⟩
  | add q r _ _ hq hr =>
    intro n
    obtain ⟨p, hp, hn, he⟩ := hq n
    obtain ⟨s, hs, hm, hf⟩ := hr n
    exact ⟨p + s, I.add_mem hp hs, (totalDegree_add _ _).trans (max_le hn hm), by
      rw [map_add, map_add, he, hf]⟩
  | smul a q _ hq =>
    intro n
    change ∃ p ∈ I, p.totalDegree ≤ n ∧ homogeneousComponent n p = homogeneousComponent n (a * q)
    induction a using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [mul_comm, component_mul_homogeneous (isHomogeneous_monomial c rfl)]
      split_ifs with h
      · obtain ⟨p, hp, hn, he⟩ := hq (n - e.degree)
        refine ⟨p * monomial e c, I.mul_mem_right _ hp,
          (totalDegree_mul _ _).trans ?_, ?_⟩
        · have hmono := (isHomogeneous_monomial c (rfl : e.degree = e.degree)).totalDegree_le
          omega
        · rw [component_mul_homogeneous (isHomogeneous_monomial c rfl), ite_eq_left h, he]
      · exact ⟨0, I.zero_mem, by simp, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨p, hp, hn, he⟩ := ha
      obtain ⟨s, hs, hm, hf⟩ := hb
      exact ⟨p + s, I.add_mem hp hs, (totalDegree_add _ _).trans (max_le hn hm), by
        rw [add_mul, map_add, map_add, he, hf]⟩
theorem boundary_component_mem (I : Ideal (MvPolynomial σ k)) {q : MvPolynomial σ k}
    (hq : q ∈ boundaryIdeal I) (n : ℕ) : homogeneousComponent n q ∈ boundaryIdeal I := by
  obtain ⟨p, hp, hd, he⟩ := lift_boundary_component I hq n
  exact Ideal.subset_span ⟨p, n, hp, hd, he.symm⟩
private theorem leading_component [LinearOrder σ] [WellFoundedGT σ]
    {p : MvPolynomial σ k} (hp : p ≠ 0) :
    (homogeneousComponent p.totalDegree p) ≠ 0 ∧
      MonomialOrder.degLex.degree (homogeneousComponent p.totalDegree p) =
        MonomialOrder.degLex.degree p := by
  let m := MonomialOrder.degLex (σ := σ)
  have hmem := m.degree_mem_support hp
  have htop : m.degree p ∈ (homogeneousComponent p.totalDegree p).support := by
    rw [support_homogeneousComponent, Finset.mem_filter]
    exact ⟨hmem, degree_degLexDegree⟩
  have hne : (homogeneousComponent p.totalDegree p) ≠ 0 := by
    intro h
    simp [h] at htop
  refine ⟨hne, m.toSyn.injective (le_antisymm ?_ (m.le_degree htop))⟩
  apply m.le_degree
  have h := m.degree_mem_support hne
  rw [support_homogeneousComponent, Finset.mem_filter] at h
  exact h.1
theorem hilbertPolynomial_boundary [LinearOrder σ] [WellFoundedGT σ] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) :
    affineHilbertPolynomial (boundaryIdeal I) = affineHilbertPolynomial I := by
  have he : MonomialOrder.degLex.standardExponents (boundaryIdeal I) =
      MonomialOrder.degLex.standardExponents I := by
    ext e
    constructor
    · intro h p hp hp₀ hle
      obtain ⟨hq, hd⟩ := leading_component hp₀
      exact h _ (Ideal.subset_span ⟨p, p.totalDegree, hp, le_rfl, rfl⟩) hq (hd.symm ▸ hle)
    · intro h q hq hq₀ hle
      obtain ⟨p, hp, hn, htop⟩ := lift_boundary_component I hq q.totalDegree
      obtain ⟨hne, hd⟩ := leading_component hq₀
      have heq : p.totalDegree = q.totalDegree := by
        by_contra h
        rw [homogeneousComponent_eq_zero _ _ (lt_of_le_of_ne hn h)] at htop
        exact hne htop.symm
      have hp₀ : p ≠ 0 := fun h => hne (by simpa [h] using htop.symm)
      have hd' := (leading_component hp₀).2
      rw [heq, htop, hd] at hd'
      exact h p hp hp₀ (hd'.symm ▸ hle)
  obtain ⟨N, hN⟩ := exists_eval_affineHilbertPolynomial I
  symm
  apply eq_affineHilbertPolynomial_of_eval_eq (N₀ := N)
  intro n hn
  rw [affineHilbertFunction_eq_standard_count, he, ← affineHilbertFunction_eq_standard_count]
  exact hN n hn
end
end K1_13_5_4_4_2
end
section
set_option autoImplicit false
namespace K1_13_5_4_4_2
noncomputable section
open MvPolynomial K1_13_6_3_4
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]
private theorem linear_cut_regular (I : Ideal (MvPolynomial σ k)) (i : σ) :
    IsLeftRegular (Ideal.Quotient.mk (boundaryIdeal I) (MvPolynomial.X i - 1)) := by
  rw [isLeftRegular_iff_right_eq_zero_of_mul]
  intro z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hz
  have h (n : ℕ) : homogeneousComponent n p ∈ boundaryIdeal I := by
    induction n with
    | zero =>
      have h₀ := boundary_component_mem I hz 0
      rw [sub_mul, one_mul, map_sub, mul_comm (MvPolynomial.X i),
        component_mul_homogeneous (isHomogeneous_X k i), ite_eq_right (by omega), zero_sub] at h₀
      exact neg_mem_iff.mp h₀
    | succ n ih =>
      have hn := boundary_component_mem I hz (n + 1)
      rw [sub_mul, one_mul, map_sub, mul_comm (MvPolynomial.X i),
        component_mul_homogeneous (isHomogeneous_X k i), ite_eq_left (by omega),
        Nat.add_sub_cancel] at hn
      exact (Submodule.sub_mem_iff_right (boundaryIdeal I) (Ideal.mul_mem_right _ _ ih)).mp hn
  rw [Ideal.Quotient.eq_zero_iff_mem, ← sum_homogeneousComponent p]
  exact (boundaryIdeal I).sum_mem fun n _ => h n
theorem boundaryChart_dimension [Finite σ] [LinearOrder σ] [WellFoundedGT σ]
    (I : Ideal (MvPolynomial σ k)) (hI : (affineHilbertPolynomial I).natDegree = 1) (i : σ) :
    (affineHilbertPolynomial (boundaryChart I i)).natDegree = 0 := by
  have hdeg : (MvPolynomial.X i - 1 : MvPolynomial σ k).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_X i).le (by simp))
  have h := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le
    (linear_cut_regular I i) hdeg).1
  rw [hilbertPolynomial_boundary I, hI] at h
  exact Nat.eq_zero_of_le_zero h
private theorem drop_component {p : MvPolynomial σ k} {n : ℕ} (h : p.totalDegree ≤ n + 1) :
    (p - homogeneousComponent (n + 1) p).totalDegree ≤ n := by
  refine Finset.sup_le fun d hd => ?_
  change d.degree ≤ n
  rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_homogeneousComponent] at hd
  by_contra! hnd
  have hs : n + 1 ≤ d.degree := Nat.succ_le_of_lt hnd
  rcases eq_or_lt_of_le hs with he | hlt
  · simp [← he] at hd
  · have hp := coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt h hlt)
    simp [hp] at hd
theorem valueReduction_of_geometric [Finite σ] [IsAlgClosed K] (I : Ideal (MvPolynomial σ k))
    {l : MvPolynomial σ k} (hl : l.IsHomogeneous 1)
    (hfree : ∀ x : σ → K, x ∈ zeroLocus K (boundaryIdeal I) → aeval x l = 0 → x = 0) :
    ValueReduction I l := by
  let J := boundaryIdeal I ⊔ Ideal.span {l}
  have hrad : idealOfVars σ k ≤ J.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    rw [aeval_X, hfree x (zeroLocus_anti_mono (le_sup_left : boundaryIdeal I ≤ J) hx)
      (hx l (Ideal.mem_sup_right (Ideal.mem_span_singleton_self l)))]
    rfl
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (idealOfVars_fg σ k)
  refine ⟨N, fun n hn z hz => ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_quotientDegreeLE.mp hz
  have hm : homogeneousComponent (n + 1) p ∈ J := by
    apply hN
    apply (mem_pow_idealOfVars_iff N _).2
    intro e he
    have heq : e.degree = n + 1 := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp he) ((homogeneousComponent_isHomogeneous (n + 1) p).coeff_eq_zero hne)
    omega
  obtain ⟨q, hq, r, hr, he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  obtain ⟨u, hu, hdu, huc⟩ := lift_boundary_component I hq (n + 1)
  have hc : homogeneousComponent (n + 1) (p - u - l * homogeneousComponent n s) = 0 := by
    have ht := congrArg (homogeneousComponent (n + 1)) he
    rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _),
      map_add, component_mul_homogeneous hl, ite_eq_left (by omega), Nat.add_sub_cancel] at ht
    rw [map_sub, map_sub, huc, ← ht, add_sub_cancel_left, mul_comm l,
      homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous _ _).mul hl), sub_self]
  let a := p - u - l * homogeneousComponent n s
  have ha : a.totalDegree ≤ n + 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le hp hdu))
      ((totalDegree_mul _ _).trans (by
        have hs := (homogeneousComponent_isHomogeneous n s).totalDegree_le
        have hld := hl.totalDegree_le
        omega)))
  have ha' : a.totalDegree ≤ n := by simpa [a, hc] using drop_component ha
  refine ⟨Ideal.Quotient.mk I a, mk_mem_quotientDegreeLE ha',
    Ideal.Quotient.mk I (homogeneousComponent n s),
    mk_mem_quotientDegreeLE ((homogeneousComponent_isHomogeneous _ _).totalDegree_le), ?_⟩
  rw [← map_mul, ← map_add]
  dsimp only [a]
  rw [sub_add_cancel, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hu, sub_zero]
end
end K1_13_5_4_4_2
end
section
set_option autoImplicit false
namespace K1_13_6_3_5_3
noncomputable section
open K1_13 K1_13_6 MvPolynomial
open scoped Polynomial WithZero
variable (k L : Type) [Field k] [Field L] [Algebra k L]
def CurveField : Prop :=
  ∃ t : L, Transcendental k t ∧ Module.Finite (IntermediateField.adjoin k {t}) L
structure CurvePlace where
  value : Valuation L ℤᵐ⁰
  normalized : Function.Surjective value
  on_constants : ∀ c : k, c ≠ 0 → value (algebraMap k L c) = 1
variable {L} in
def poleOrder (v : Valuation L ℤᵐ⁰) (x : L) : ℕ :=
  (WithZero.log (v x)).toNat
end
end K1_13_6_3_5_3
end
section
set_option autoImplicit false
namespace K1_13_6_3_5_3_2
open K1_13_6_3_5_3
variable (k L : Type) [Field k] [Field L] [Algebra k L]
abbrev ParameterRing (x : L) := Algebra.adjoin k ({x} : Set L)
abbrev Normalization (x : L) := integralClosure (ParameterRing k L x) L
def origin (x : L) : Ideal (ParameterRing k L x) :=
  Ideal.span {⟨x, Algebra.self_mem_adjoin_singleton k x⟩}
end K1_13_6_3_5_3_2
end
section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace K1_13_6_3_5_3_2
noncomputable section
open K1_13_6_3_5_3 IntermediateField
open scoped WithZero Polynomial algebraAdjoinAdjoin nonZeroDivisors
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem parameterRing_pid {x : L} (hx : Transcendental k x) :
    IsPrincipalIdealRing (ParameterRing k L x) :=
  IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
    (Polynomial.algEquivOfTranscendental k x hx).surjective
private def originEquiv {x : L} (hx : Transcendental k x) :
    (ParameterRing k L x ⧸ origin k L x) ≃ₐ[k] k := by
  let e := Polynomial.algEquivOfTranscendental k x hx
  refine (Ideal.quotientEquivAlg (Ideal.span {Polynomial.X}) (origin k L x) e ?_).symm.trans ?_
  · rw [Ideal.map_span, Set.image_singleton]
    unfold origin
    change Ideal.span {⟨x, Algebra.self_mem_adjoin_singleton k x⟩} = Ideal.span {e Polynomial.X}
    simp only [e, Polynomial.algEquivOfTranscendental_apply_X]
  · rw [show (Ideal.span {Polynomial.X} : Ideal (Polynomial k)) =
        Ideal.span {Polynomial.X - Polynomial.C (0 : k)} by rw [map_zero, sub_zero]]
    exact Polynomial.quotientSpanXSubCAlgEquiv (0 : k)
theorem origin_isMaximal {x : L} (hx : Transcendental k x) :
    (origin k L x).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _ ((originEquiv hx).toRingEquiv.isField (Field.toIsField k))
end
end K1_13_6_3_5_3_2
end
section
set_option autoImplicit false
namespace K1_13_6_3_5_3_3
noncomputable section
open K1_13_6_3_5_3
open scoped WithZero
variable {k L σ : Type} [Field k] [Field L] [Algebra k L] [Fintype σ]
theorem finite_of_transcendental (h : CurveField k L) {z : L} (hz : Transcendental k z) :
    Module.Finite (IntermediateField.adjoin k {z}) L := by
  obtain ⟨t, ht, hfin⟩ := h
  let E := IntermediateField.adjoin k {t}
  let e : RatFunc k ≃ₐ[k] E := RatFunc.algEquivOfTranscendental t ht
  let g : RatFunc k →ₐ[k] L := E.val.comp e.toAlgHom
  let : Algebra (RatFunc k) L := g.toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq
    fun x => (g.commutes x).symm
  have : Module.Finite E L := hfin
  have : FunctionField k L :=
    ((Module.finBasis E L).mapCoeffs e.symm fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def]
      change (e (e.symm c) : L) * x = (c : L) * x
      rw [e.apply_symm_apply]).finiteDimensional_of_finite
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hz
theorem poleOrder_eq_zero_iff (v : Valuation L ℤᵐ⁰) (x : L) :
    poleOrder v x = 0 ↔ v x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, poleOrder]
  have hv := (v.ne_zero_iff).2 hx
  rw [poleOrder, Int.toNat_eq_zero]
  simpa only [WithZero.exp_zero] using (WithZero.log_le_iff_le_exp (a := 0) hv)
end
end K1_13_6_3_5_3_3
end
end
