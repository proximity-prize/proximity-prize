import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Weighted82
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 K1_14_2_2_4_5
open scoped Classical
def Projection : Prop :=
  ∀ (F : Type) [Field F] (φ : Ambient →+* Plane F) (k : Fin 4),
    SectionChart F φ k →
    ∀ (P Q : Jet) (S : Finset (Ideal Ambient)) (d : Ideal Ambient → ℕ),
      Module.Finite F (PlaneSection φ (RowIdeal P Q)) → (∀ I ∈ S, 0 < d I) →
      (∀ I ∈ S, ∃ hI : Active I,
        sectionDegree I k ≠ 0 → (d I : ℕ∞) ≤ localLength P Q I hI.prime) →
      (∑ I ∈ S, d I * sectionDegree I k) ≤ Module.finrank F (PlaneSection φ (RowIdeal P Q))
private theorem minimal_of_section {F : Type} [Field F] {φ : Ambient →+* Plane F}
    {k : Fin 4} (chart : SectionChart F φ k) {J I : Ideal Ambient}
    [Module.Finite F (PlaneSection φ J)] (hI : I.IsPrime) (hIJ : J ≤ I)
    (hsurv : I.map φ ≠ ⊤) : I ∈ J.minimalPrimes := by
  refine ⟨⟨hI, hIJ⟩, ?_⟩
  intro H hH hHI
  have hmap : H.map φ ≤ I.map φ := Ideal.map_mono hHI
  have hHsurv : H.map φ ≠ ⊤ := ne_top_of_le_ne_top hsurv hmap
  obtain ⟨hHprime, hHcomap⟩ := chart.prime_over H hH.1 hHsurv
  have hIcomap := (chart.prime_over I hI hsurv).2
  have hle : J.map φ ≤ H.map φ := Ideal.map_mono hH.2
  let : Module.Finite F (PlaneSection φ H) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ F hle).toLinearMap
      (Ideal.Quotient.factor_surjective hle)
  let : (H.map φ).IsPrime := hHprime
  let : IsArtinianRing (PlaneSection φ H) := IsArtinianRing.of_finite F _
  have hmax : (H.map φ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have heq : H.map φ = I.map φ := hmax.eq_of_le hsurv hmap
  exact ((hIcomap.symm.trans (congrArg (Ideal.comap φ) heq.symm)).trans hHcomap).le
theorem projection : Projection := by
  classical
  intro F _ φ k chart P Q S d hfin hd hlocal
  let : Algebra Ambient (Plane F) := φ.toAlgebra
  let : Module.Flat Ambient (Plane F) := chart.flat
  let J := RowIdeal P Q
  let : Module.Finite F (PlaneSection φ J) := hfin
  let T := S.filter fun I => sectionDegree I k ≠ 0
  have active (I : T) : Active (I : Ideal Ambient) :=
    (hlocal I (Finset.mem_filter.mp I.property).1).choose
  let point : T ↪ PrimeSpectrum Ambient :=
    ⟨fun I => ⟨I, (active I).prime⟩, fun _ _ h => Subtype.ext (congrArg PrimeSpectrum.asIdeal h)⟩
  have rank_eq (I : T) : Module.finrank F (PlaneSection φ I) = sectionDegree I k :=
    (chart.finite_rank I (active I)).2
  have length_ge (I : T) : (d I : ℕ∞) ≤ K1_14_3_4_4.localColength (point I) J := by
    exact (hlocal I (Finset.mem_filter.mp I.property).1).choose_spec
      (Finset.mem_filter.mp I.property).2
  have survives (I : T) : (I : Ideal Ambient).map φ ≠ ⊤ := by
    intro htop
    let : Subsingleton (PlaneSection φ I) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact (Finset.mem_filter.mp I.property).2
      ((rank_eq I).symm.trans (Module.finrank_eq_zero_of_subsingleton F _))
  have minimal (I : T) : (point I).asIdeal ∈ J.minimalPrimes := by
    have hle : J ≤ (point I).asIdeal := by
      by_contra hn
      have h := length_ge I
      rw [K1_14_3_4_4.localColength_eq_zero_of_not_le hn] at h
      exact (hd I (Finset.mem_filter.mp I.property).1).not_ge (ENat.natCast_le_natCast.mp (show (d I : ℕ∞) ≤ (0 : ℕ) from h))
    exact minimal_of_section chart (active I).prime hle (survives I)
  let qs := T.attach.map point
  have hmin (q : PrimeSpectrum Ambient) (hq : q ∈ qs) : q.asIdeal ∈ J.minimalPrimes := by
    obtain ⟨I, _, rfl⟩ := Finset.mem_map.mp hq
    exact minimal I
  have hweighted := K1_14_3_4_4.weighted_lengths
    (S := Plane F) (k := F) J qs hmin J le_rfl
  change (∑ q ∈ qs, K1_14_3_4_4.localColength q J *
    Module.length F (PlaneSection φ q.asIdeal)) ≤ Module.length F (PlaneSection φ J)
    at hweighted
  rw [Module.length_eq_finrank F (PlaneSection φ J),
    show qs = T.attach.map point from rfl, Finset.sum_map] at hweighted
  have hsum : (∑ I ∈ T.attach, (d I : ℕ∞) * (sectionDegree (I : Ideal Ambient) k : ℕ∞)) ≤
      (Module.finrank F (PlaneSection φ J) : ℕ∞) := by
    refine (Finset.sum_le_sum fun I _ => ?_).trans hweighted
    change _ ≤ K1_14_3_4_4.localColength (point I) J * Module.length F (PlaneSection φ I)
    let : Module.Finite F (PlaneSection φ I) := (chart.finite_rank I (active I)).1
    rw [Module.length_eq_finrank, rank_eq I]
    exact mul_le_mul_left (length_ge I) _

  rw [Finset.sum_attach T (fun I => (d I : ℕ∞) * (sectionDegree I k : ℕ∞))] at hsum
  have ht : (∑ I ∈ T, d I * sectionDegree I k) ≤ Module.finrank F (PlaneSection φ J) := by
    apply ENat.natCast_le_natCast.mp
    simpa only [Nat.cast_sum, Nat.cast_mul] using hsum
  rw [show (∑ I ∈ S, d I * sectionDegree I k) = ∑ I ∈ T, d I * sectionDegree I k from by
    dsimp [T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hh : sectionDegree I k = 0 <;> simp [hh]]
  exact ht
open K1_14_2_2_4_5
def Residual : Prop :=
  ∀ (P Q : Jet) (s t : Shape) (S : Finset (Ideal Ambient)) (k : Fin 4) (d : Ideal Ambient → ℕ),
    P ≠ 0 → Q ≠ 0 → IsRelPrime (toJet P) (toJet Q) →
    s.J ≤ s.B → t.J ≤ t.B → RowCaps P s → RowCaps Q t → (∀ I ∈ S, 0 < d I) →
    (∀ I ∈ S, ∃ hI : Active I,
      sectionDegree I k ≠ 0 → (d I : ℕ∞) ≤ localLength P Q I hI.prime) →
    (∑ I ∈ S, d I * sectionDegree I k) ≤ pairCap s t k
private theorem map_rowIdeal {F : Type} [Field F] (φ : Ambient →+* Plane F) (P Q : Jet) :
    (RowIdeal P Q).map φ = Ideal.span {φ (toJet P), φ (toJet Q)} := by
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
theorem residual_aux (h1 : Projection) (h2 : K1_14_2_2_4_5.c2) (h3 : K1_14_2_2_4_5.c3) (h4 : K1_14_2_2_4_5.c4) (h5 : K1_14_2_2_4_5.c5) :
    Residual := by
  intro P Q s t S k d _ _ hrel hs ht hP hQ hd hlocal
  have apply_cap {F : Type} [Field F] (φ : Ambient →+* Plane F) (k : Fin 4)
      (chart : SectionChart F φ k)
      (cap : Module.Finite F (PlaneIntersection (φ (toJet P)) (φ (toJet Q))) ∧
        Module.finrank F (PlaneIntersection (φ (toJet P)) (φ (toJet Q))) ≤ pairCap s t k)
      (hlocal : ∀ I ∈ S, ∃ hI : Active I,
        sectionDegree I k ≠ 0 → (d I : ℕ∞) ≤ localLength P Q I hI.prime) :
      (∑ I ∈ S, d I * sectionDegree I k) ≤ pairCap s t k := by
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
theorem residual : Residual :=
  residual_aux projection K1_14_2_2_4_5_2.proof K1_14_2_2_4_5_3.proof
    K1_14_2_2_4_5_4.proof K1_14_2_2_4_5_5.proof
open Polynomial K1_14_2_2R
private theorem seed_le (f : Equation) (i : ℕ) :
    (f.coeff i).totalDegree ≤ seedDegree f := by
  by_cases h : i ∈ f.support
  · exact Finset.le_sup (f := fun j => (f.coeff j).totalDegree) h
  · simp [Polynomial.notMem_support_iff.mp h]
private theorem as_seed_degree (f : Equation) : seedDegree f = K1_14_4.seedDegree f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (K1_14_4.seedDegree_le_iff f _).mp le_rfl i
  · exact (K1_14_4.seedDegree_le_iff f _).mpr (seed_le f)
private theorem high_add (x z y w : ℕ) (k : Fin 4) :
    highCap x z k + highCap y w k ≤ highCap (x+y) (z+w) k := by
  fin_cases k <;> simp [highCap] <;> nlinarith
private theorem high_mul (r x z : ℕ) (k : Fin 4) :
    highScale r k * highCap x z k = highCap (r*x) (r*z) k := by
  fin_cases k <;> simp [highCap, highScale] <;> ring
private theorem cancel_power {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    {e f T : R} {r b : ℕ} (h : IsRelPrime e f) (hd : e^r ∣ f^b * T) : e^r ∣ T :=
  h.pow.dvd_of_dvd_mul_left hd
private theorem residual_power {e f T : Equation} {r b : ℕ} (h : IsRelPrime e f)
    (hd : e^r ∣ f^b * T) : e^r ∣ T := by
  let : UniqueFactorizationMonoid FX := PrincipalIdealRing.to_uniqueFactorizationMonoid
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid
  exact cancel_power h hd
theorem weighted_high (lengths : K1_14_2_2_4.c4) (sections : K1_14_2_2_4.c5)
    (H : Equation) (P Q : Jet) (S : Finset (Ideal Ambient)) (d : Ideal Ambient → ℕ)
    (hH : H ≠ 0) (hp : H.natDegree < p) (hr : ∀ I ∈ S, 0 < d I)
    (hP : C H ∣ P) (hQ : C H ∣ Q)
    (hS : ∀ I ∈ S, Active I ∧ chainCompatible P Q I ∧ HighOn H (d I) I) (k : Fin 4) :
    (∑ I ∈ S, highScale (d I) k * sectionDegree I k) ≤ highCap (seedDegree H) H.natDegree k := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image S d hs
    let r := d I
    have hposr : 0 < r := hr I hI
    obtain ⟨f, hf, hpos, hpow, _⟩ := (hS I hI).2.2
    obtain ⟨T, hfac⟩ := hpow
    change H = f ^ r * T at hfac
    have hT : T ≠ 0 := by
      intro hz
      exact hH (by simp [hfac, hz])
    have hdeg : H.natDegree = r * f.natDegree + T.natDegree := by
      rw [hfac, natDegree_mul (pow_ne_zero _ hf.ne_zero) hT, natDegree_pow]
    have hseed : seedDegree H = r * seedDegree f + seedDegree T := by
      simp only [as_seed_degree, hfac, K1_14_4.seedDegree_mul (pow_ne_zero _ hf.ne_zero) hT,
        K1_14_4.seedDegree_pow hf.ne_zero]
    have hfd : f ∣ H := (dvd_pow_self f hposr.ne').trans ⟨T, hfac⟩
    have hTd : T ∣ H := ⟨f ^ r, hfac.trans (mul_comm _ _)⟩
    let on (J : Ideal Ambient) := toJet (C f) ∈ J

    have hg := high_graph_mass lengths sections f P Q (S.filter on) 1 hf.ne_zero
      ((natDegree_le_of_dvd hfd hH).trans_lt hp) (by decide)
      ((_root_.map_dvd (C : Equation →+* Jet) hfd).trans hP)
      ((_root_.map_dvd (C : Equation →+* Jet) hfd).trans hQ)
      (fun J hJ => by
        obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hJ
        exact ⟨(hS J hm).1, (hS J hm).2.1, f, hf, hpos, by simp, ho⟩) k
    have hg' : mass (S.filter on) k ≤ highCap (seedDegree f) f.natDegree k := by
      simpa only [show highScale 1 k = 1 from by fin_cases k <;> decide, one_mul] using hg
    have hw : (∑ J ∈ S.filter on, highScale (d J) k * sectionDegree J k) ≤
        highScale r k * highCap (seedDegree f) f.natDegree k := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ hg')
      unfold mass
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun J hJ => Nat.mul_le_mul_right _ ?_
      have hle : d J ≤ r := hmax J (Finset.mem_filter.mp hJ).1
      fin_cases k <;> simp [highScale] <;> first | exact hle | exact Nat.pow_le_pow_left hle _
    have ht := weighted_high lengths sections T P Q (S.filter fun J => ¬ on J) d hT
      ((natDegree_le_of_dvd hTd hH).trans_lt hp) (fun J hJ => hr J (Finset.mem_filter.mp hJ).1)
      ((_root_.map_dvd (C : Equation →+* Jet) hTd).trans hP) ((_root_.map_dvd (C : Equation →+* Jet) hTd).trans hQ) (by
        intro J hJ
        obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hJ
        obtain ⟨active, comp, e, he, hy, hd, hmem⟩ := hS J hm
        have hcop : IsRelPrime e f := he.isRelPrime_iff_not_dvd.mpr (by
          rintro ⟨b, hb⟩
          apply ho
          change toJet (C f) ∈ J
          rw [hb, map_mul, map_mul]
          exact J.mul_mem_right _ hmem)
        refine ⟨active, comp, e, he, hy, residual_power (b:=r) hcop ?_, hmem⟩
        simpa only [← hfac] using hd) k

    rw [← Finset.sum_filter_add_sum_filter_not _ on, hseed, hdeg]
    exact (Nat.add_le_add hw ht).trans
      (by rw [high_mul]; exact high_add _ _ _ _ _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
termination_by H.natDegree
decreasing_by
  have := Nat.mul_pos hposr hpos
  omega
end
end Weighted82
