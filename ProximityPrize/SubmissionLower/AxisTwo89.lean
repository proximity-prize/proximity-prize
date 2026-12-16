import ProximityPrize.SubmissionLower.Fast053
import ProximityPrize.SubmissionLower.R6966ProofPadeRank
set_option Elab.async false
set_option autoImplicit false
namespace Research6966.AxisWitness89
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
private theorem eval_at_fibre_C (f : Equation) (y v : SeedClosure) :
    seedFibreEval y v (C f) = aeval y (f.map toSeed) := by
  change (eval₂RingHom (eval₂RingHom seedGeneric y) v) (C f) = _
  rw [coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, aeval_def, eval₂_map]
  rfl

private theorem twice_over {S : Type*} [CommRing S] (a b c : S)
    (diff : IsUnit (b - c)) (G : Polynomial S) (k j : ℕ) (cap : G.natDegree ≤ j)
    (u : G ∈ (Ideal.span ({C a, Polynomial.X - C b} : Set (Polynomial S))) ^ k)
    (v : G ∈ (Ideal.span ({C a, Polynomial.X - C c} : Set (Polynomial S))) ^ k) :
    a ^ (k-j/2) ∣ G.coeff j := by
  by_cases hj : k ≤ j/2
  · simp [Nat.sub_eq_zero_of_le hj]
  let I : Ideal S := Ideal.span {a ^ (k-j/2)}
  let π := Ideal.Quotient.mk I
  let φ := Polynomial.mapRingHom π
  have hπ : π (a ^ (k-j/2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hφC : φ (C (a ^ (k-j/2))) = 0 := by
    change (C (a ^ (k-j/2))).map π = 0
    rw [Polynomial.map_C, hπ, C_0]
  have div (b : S) (h : G ∈ (Ideal.span ({C a, Polynomial.X - C b} : Set (Polynomial S))) ^ k) :
      (Polynomial.X - C (π b)) ^ (j/2+1) ∣ φ G := by
    let B : (Polynomial S) := Polynomial.X - C b
    have hpair : Ideal.span ({C a, B} : Set (Polynomial S)) =
        Ideal.span {C a} ⊔ Ideal.span {B} := by
      rw [← Ideal.span_union, Set.singleton_union]
    change G ∈ Ideal.span ({C a, B} : Set (Polynomial S)) ^ k at h
    rw [hpair] at h
    have hle := pair_pow_le (Ideal.span ({C a} : Set (Polynomial S))) (Ideal.span {B}) (k-j/2) (j/2)
    rw [Nat.sub_add_cancel (by omega : j/2 ≤ k)] at hle
    have hsum : G ∈ Ideal.span ({C (a ^ (k-j/2))} : Set (Polynomial S)) ⊔
        Ideal.span {B ^ (j/2+1)} := by
      simpa only [Ideal.span_singleton_pow, ← C_pow] using hle h
    obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hsum
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hr
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hs
    have hφB : φ B = Polynomial.X - C (π b) := by
      change B.map π = _
      simp only [B, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine ⟨φ d, ?_⟩
    rw [← hrs, he, hd, map_add, map_mul, hφC, zero_mul, zero_add, map_mul, map_pow, hφB]
  have hzero : φ G = 0 := by
    by_contra hn
    have : Nontrivial (S ⧸ I) := by
      rcases subsingleton_or_nontrivial (S ⧸ I) with hsub | hnon
      · have := hsub
        exact False.elim (hn (Subsingleton.elim _ _))
      · exact hnon
    have un : IsUnit (π b - π c) := by rw [← map_sub]; exact diff.map π
    have big := ((isCoprime_X_sub_C_of_isUnit_sub un).pow_left.pow_right).mul_dvd (div _ u) (div _ v)
    have mb := (monic_X_sub_C (π b)).pow (j/2+1)
    have mc := (monic_X_sub_C (π c)).pow (j/2+1)
    refine (mb.mul mc).not_dvd_of_natDegree_lt hn ?_ big
    rw [mb.natDegree_mul mc, (monic_X_sub_C _).natDegree_pow, (monic_X_sub_C _).natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C, mul_one]
    have deg : (φ G).natDegree ≤ j := (natDegree_map_le (p := G) (f := π)).trans cap
    omega
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (G.coeff j) = 0
  rw [← coeff_map, show G.map π = 0 from hzero, coeff_zero]

theorem assoc_hit89 {q : Surface} {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible (H.map (algebraMap Seeds SeedField)))
    {y v : SeedClosure} (hit : OnSeedFibre q y v) :
    Associated (H.map (algebraMap Seeds SeedField)) (minpoly SeedField y) := by
  have van := prod.vanishes q (Finset.mem_singleton_self _)
  rw [← hit, RingHom.mem_ker, eval_at_fibre_C] at van
  have alg : IsAlgebraic SeedField y := ⟨_,irr.ne_zero,van⟩
  exact ((minpoly.irreducible alg.isIntegral).associated_of_dvd irr (minpoly.dvd _ _ van)).symm

theorem two_slope {q r : Surface} {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible (H.map (algebraMap K1_14.Seeds SeedField)))
    {y v w : SeedClosure} (hit : OnSeedFibre q y v) (bad : OnSeedFibre r y w)
    (neq : v ≠ w) {Q : Jet} {k : ℕ} (a : OrderAt q Q k) (b : OrderAt r Q k)
    (j : ℕ) (cap : Q.natDegree ≤ j) : H^(k-j/2) ∣ Q.coeff j := by
  have un : IsUnit (C v - C w) := by rw [← C_sub];exact (sub_ne_zero.mpr neq).isUnit.map C
  have hd := twice_over (Polynomial.X - C y) (C v) (C w) un (fibreRow Q) k j
    (natDegree_map_le.trans cap) (a _ _ hit) (b _ _ bad)
  unfold fibreRow at hd
  rw [coeff_map] at hd
  change (Polynomial.X - C y)^(k-j/2) ∣ (Q.coeff j).map seedGeneric at hd
  rw [show seedGeneric = toClosure.comp toSeed from rfl, ← Polynomial.map_map] at hd
  have asso := assoc_hit89 prod irr hit
  have sep : IsSeparable SeedField y := prod.separable.of_dvd asso.dvd'
  let := seedGCD
  have hpow (e : ℕ) : (H ^ e).IsPrimitive := by
    induction e with
    | zero => simpa only [pow_zero] using (isPrimitive_one : (1 : Equation).IsPrimitive)
    | succ e ih => rw [pow_succ]; exact ih.mul prod.primitive
  apply (hpow _).dvd_of_fraction_map_dvd_fraction_map (K := SeedField)
  rw [Polynomial.map_pow]
  exact asso.pow_pow.dvd.trans (minpoly_pow_dvd sep hd)
end
end Research6966.AxisWitness89

